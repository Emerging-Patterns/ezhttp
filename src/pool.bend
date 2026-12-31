# ezhttp/src/pool: GETs over connections kept open between them. A new
# connection costs a name lookup, a TCP handshake and a TLS handshake before
# the request goes out, so asking one server for many files is mostly that.
#
# Trusted, not proved: this module acts on src/keep.bend's answers in order.
# It builds the exchange with `wire.plan.kept` (a `NoUrl` is answered
# `Err` with its reason, and opens nothing), and takes a connection that is
# waiting in the pool, if there is one. One made to another server
# (`keep.same`) is put back. One that is no longer quiet (`Wire.idle`: the
# server closed it or sent something nobody asked for) is closed. In both
# cases, and when none was waiting, the GET goes over a new connection, as
# src/wire.bend makes it. Otherwise it goes over the kept one, and is made
# again on a new one when `keep.again` says so. When a response was heard,
# its connection is put in the pool if `packed.reply` marked it to be kept
# (`keep.reply`) and there is room, and is closed if not; a lost one is
# closed already. A pool that is closed takes no more connections. Every
# call is bounded by the deadline `wire.ms.of` gives, as for any other
# exchange, and the response is read as src/client.bend reads one. It is IO
# sequencing over channels and bend-kit-wire's sockets, which no law can
# state. `Wire.idle` (bend-kit-wire@0.4.9.0) does what its comment says: it
# is true when no octet and no end of stream waits on the socket, and reads
# nothing. Every decision is src/keep.bend's or src/wirespec.bend's, proved
# under laws/ (laws/KeptConnectionIsOneServers.bend,
# laws/KeptOnlyWhenReadExactly.bend, laws/KeptRequestAskedAgainOnce.bend,
# laws/KeptGetIsAGet.bend).
import Base
import bend-kit-wire@0.4.9.0/wire.bend as W
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./url.bend as Url
import ./http.bend as Http
import ./wire.bend as Wire
import ./wirespec.bend as Spec
import ./packed.bend as Packed
import ./limit.bend as Limit
import ./keep.bend as Keep
import ./client.bend as Client

# an open connection, and the server it was made to
type Kept is Type:  # noqa: L001 holds a Socket, which no law reaches (trusted above)
  Kept{origin: Keep.Origin, sock: Socket}

# connections waiting for another request, at most `room` of them
type Pool is Data:  # noqa: L001 holds a channel of sockets, which no law reaches (trusted above)
  Pool{room: U32, kept: Chan(Kept)}

# --- the pool ---

# a pool with room for this many connections
def pool.new(+room: U32) -> IO(Pool):
  do IO<Pool>:
    kept : Chan(Kept) <- Chan.new(Kept, room)
    return Pool{room, kept}

# whether an origin is over TLS
def pool.secure(o: Keep.Origin) -> Bool:
  match o:
    case Keep.Origin{secure, _host, _port}:
      secure

# close a connection
def pool.drop(k: Kept) -> IO(Unit):
  Kept{origin, s} = k
  Wire.wire.close(pool.secure(origin), s)

# a connection the pool took, or one it had no room for, which is closed
def pool.put.on(
  r: Poll<&1, &1, Result<&1, &1, Kept, Unit>, Kept>
) -> IO(Unit):
  match r:
    case Ready{Done{_u}}:
      IO.pure(Unit, Unit{})
    case Ready{Fail{k}}:
      pool.drop(k)
    case Wait{k}:
      pool.drop(k)

# put a connection in the pool, or close it when there is no room
def pool.put(kept: Chan(Kept), k: Kept) -> IO(Unit):
  IO.bind(Poll<&1, &1, Result<&1, &1, Kept, Unit>, Kept>, Unit,
    Chan.try_send(Kept, kept, k, 0), pool.put.on)

# a connection to the right server, used only while it is quiet
def pool.quiet(
  origin: Keep.Origin,
  r: Socket & Bool
) -> IO(Maybe<&1, Socket>):
  (s, quiet) = r
  match quiet:
    case True{}:
      IO.pure(Maybe<&1, Socket>, Some{s})
    case False{}:
      IO.bind(Unit, Maybe<&1, Socket>, pool.drop(Kept{origin, s}),
        _u => IO.pure(Maybe<&1, Socket>, None{}))

# a connection from the pool, put back when it goes to another server
def pool.fit(
  same: Bool,
  kept: Chan(Kept),
  origin: Keep.Origin,
  s: Socket
) -> IO(Maybe<&1, Socket>):
  match same:
    case True{}:
      IO.bind(Socket & Bool, Maybe<&1, Socket>, W.idle(s),
        r => pool.quiet(origin, r))
    case False{}:
      IO.bind(Unit, Maybe<&1, Socket>, pool.put(kept, Kept{origin, s}),
        _u => IO.pure(Maybe<&1, Socket>, None{}))

# what waited in the pool, if anything did
def pool.took(
  kept: Chan(Kept),
  want: Keep.Origin,
  r: Poll<&1, &1, Maybe<&1, Kept>, Unit>
) -> IO(Maybe<&1, Socket>):
  match r:
    case Ready{Some{Kept{+origin, s}}}:
      pool.fit(Keep.keep.same(origin, want), kept, origin, s)
    case Ready{None{}}:
      IO.pure(Maybe<&1, Socket>, None{})
    case Wait{_u}:
      IO.pure(Maybe<&1, Socket>, None{})

# a waiting connection to this server, or none
def pool.take(+kept: Chan(Kept), want: Keep.Origin) -> IO(Maybe<&1, Socket>):
  IO.bind(Poll<&1, &1, Maybe<&1, Kept>, Unit>, Maybe<&1, Socket>,
    Chan.try_recv(Kept, kept, 0), r => pool.took(kept, want, r))

# a connection left in a closed pool, closed while the rest are; none ends it
def pool.drain.on(m: Maybe<&1, Kept>, more: Unit -> IO(Unit)) -> IO(Unit):
  match m:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{k}:
      do IO<Unit>:
        +closing : Chan(Unit) <- IO.fork(Unit, pool.drop(k))
        more(Unit{})
        IO.join(Unit, closing)

# close the connections left in a closed pool, side by side
def pool.drain(fuel: Nat, +kept: Chan(Kept)) -> IO(Unit):
  match fuel:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+f:
      IO.bind(Maybe<&1, Kept>, Unit, Chan.recv(Kept, kept),
        m => pool.drain.on(m, _u => pool.drain(f, kept)))

# --- one GET ---

# a connection after its response: kept for the next, or closed
def pool.after(
  keep: Bool,
  kept: Chan(Kept),
  origin: Keep.Origin,
  s: Socket
) -> IO(Unit):
  match keep:
    case True{}:
      pool.put(kept, Kept{origin, s})
    case False{}:
      pool.drop(Kept{origin, s})

# a response read, and its connection dealt with
def pool.read(
  g: Packed.Got,
  kept: Chan(Kept),
  origin: Keep.Origin,
  s: Socket
) -> IO(Client.Response):
  match g:
    case Packed.Torn{why}:
      IO.bind(Unit, Client.Response, pool.drop(Kept{origin, s}),
        _u => IO.pure(Client.Response, Client.Err{why}))
    case Packed.Got{status, headers, reason, +keep, body}:
      IO.bind(Unit, Client.Response, pool.after(keep, kept, origin, s),
        _u => IO.pure(Client.Response,
          Client.from.got(Packed.Got{status, headers, reason, keep, body})))

# how an exchange ended, as a response
def pool.end(
  e: Wire.End,
  method: String,
  kept: Chan(Kept),
  origin: Keep.Origin
) -> IO(Client.Response):
  match e:
    case Wire.Broken{_got, answer}:
      IO.pure(Client.Response, Client.Err{Spec.wire.failed(answer)})
    case Wire.Heard{octets, s}:
      IO.bind(U32, Client.Response, Limit.limit.narrow(0),
        narrow => pool.read(Packed.packed.reply.within(method, octets, narrow),
          kept, origin, s))

# a kept connection lost, by a failure or a close: the exchange made again on
# a new one, or its end
def pool.lost(
  again: Bool,
  got: U32,
  answer: String,
  more: Unit -> IO(Wire.End)
) -> IO(Wire.End):
  match again:
    case True{}:
      more(Unit{})
    case False{}:
      IO.pure(Wire.End, Wire.Broken{got, answer})

# octets heard over a kept connection, or its close with none
def pool.heard(
  again: Bool,
  octets: Bytes.Bytes,
  origin: Keep.Origin,
  s: Socket,
  more: Unit -> IO(Wire.End)
) -> IO(Wire.End):
  match again:
    case True{}:
      IO.bind(Unit, Wire.End, pool.drop(Kept{origin, s}), more)
    case False{}:
      IO.pure(Wire.End, Wire.Heard{octets, s})

# the octets heard counted, to judge them
def pool.heard.of(
  r: Bytes.Bytes & U32,
  origin: Keep.Origin,
  s: Socket,
  more: Unit -> IO(Wire.End)
) -> IO(Wire.End):
  (octets, n) = r
  pool.heard(Keep.keep.again(True{}, U32.to_nat(n), False{}), octets, origin,
    s, more)

# how an exchange over a kept connection ended, or its second try
def pool.tried(
  e: Wire.End,
  origin: Keep.Origin,
  more: Unit -> IO(Wire.End)
) -> IO(Wire.End):
  match e:
    case Wire.Broken{+got, +answer}:
      pool.lost(Keep.keep.again(True{}, U32.to_nat(got),
        Spec.wire.timed_out(Spec.wire.failed(answer))), got, answer, more)
    case Wire.Heard{octets, s}:
      pool.heard.of(Bytes.length(octets), origin, s, more)

# a request with no body, over a kept connection when there is one
def pool.over(
  m: Maybe<&1, Socket>,
  +secure: Bool,
  +ms: U32,
  +host: String,
  +port: U32,
  +method: String,
  +req: String
) -> IO(Wire.End):
  match m:
    case None{}:
      Wire.wire.fresh(secure, ms, host, port, method,
        Wire.wire.octets(req, Bytes.new(0)))
    case Some{s}:
      IO.bind(Wire.End, Wire.End,
        Wire.wire.put(secure, s, host, port, ms, method,
          Wire.wire.octets(req, Bytes.new(0))),
        e => pool.tried(e, Keep.Origin{secure, host, port},
          _u => Wire.wire.fresh(secure, ms, host, port, method,
            Wire.wire.octets(req, Bytes.new(0)))))

# an exchange as wirespec.bend wrote it, over the pool
def pool.send(
  +kept: Chan(Kept),
  ex: Spec.Exchange,
  +ms: U32
) -> IO(Client.Response):
  match ex:
    case Spec.NoUrl{why}:
      IO.pure(Client.Response, Client.Err{why})
    case Spec.Exchange{+secure, +host, +port, +method, +req}:
      do IO<Client.Response>:
        m : Maybe<&1, Socket> <- pool.take(kept,
          Keep.Origin{secure, host, port})
        e : Wire.End <- pool.over(m, secure, ms, host, port, method, req)
        pool.end(e, method, kept, Keep.Origin{secure, host, port})

# a GET over the pool, every call of it bounded by a timeout in milliseconds
def pool.get(
  pool: Pool,
  url: String,
  headers: List<&2, Http.Header>,
  ms: U32
) -> IO(Client.Response):
  match pool:
    case Pool{_room, kept}:
      pool.send(kept, Spec.wire.plan.kept(Url.parse(url), headers),
        Spec.wire.ms.of(Some{ms}))

# close a pool and every connection waiting in it
def pool.close(pool: Pool) -> IO(Unit):
  match pool:
    case Pool{room, +kept}:
      IO.bind(Unit, Unit, Chan.close(Kept, kept),
        _u => pool.drain(U32.to_nat(room), kept))
