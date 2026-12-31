# A reply that ends its connection is not lost to what the client sends while
# it is on the way: closing a socket with octets unread resets the connection,
# and the reset takes the reply with it (RFC 9112 §9.6). So after the last
# reply it writes on a connection, a handler's or its own, the server ends the
# sending side, then reads what still comes and drops it, until the client
# closes, a receive fails or the time is over, and only then closes. One
# case is closed at once: the client's own request said it sends no more
# (Connection: close, or HTTP/1.0 without keep-alive), the handler's reply is
# short (under 65536 characters, or octets), and nothing of the client's waits
# to be received. Only a client that sends on against its own word can lose
# such a reply. Every other end is read out: one the server chose, of a client
# that may still be sending, a reply of the server's own, a long reply and a
# streamed one. The time:
# a receive waits at most 1000 ms, and none goes past 5000 ms after the
# reply, so a client that says nothing holds its slot for 1 s and one that
# never stops for 5 s. Here the time is proved.
#
# Whether a handler's text reply is short is looked for only when its
# connection ends, so that a reply on one that goes on is not walked for it; the
# False said of that one is asked by nothing.
#
# Trusted, not proved: that src/server.bend asks step.lingers as said
# (server.end, with False for a stream and the server's own replies), that it
# asks only after a reply whose connection ends (server.after) and does
# with the time what is said (server.linger); what waits on a socket and the
# end of the sending side are foreign effects (src/shut.bend). The flake check
# `cut` asks a running server.
#
# also rests on: laws/ConnectionGoesOnWhenAsked.bend
import Base
import ../src/next.bend as Next
import ../src/http.bend as Http
import ../src/step.bend as Step

# LAW: a client has said it sends no more exactly when its version and
# Connection fields do not ask for the connection to go on
law done_as_asked:
  for old: Bool
  for method: String
  for target: String
  for +headers: List<&2, Http.Header>
  for body: String
  {Step.step.done(old, Http.Request{method, target, headers, body})
    == Bool.not(Next.next.asked(Bool.pick(String, old, "HTTP/1.0", "HTTP/1.1"),
      Next.next.values(headers, "connection"))) : Bool}

# LAW: that is read off the fields alone, which is all the server keeps of a
# request once the handler has it
law done_by_fields:
  for old: Bool
  for method: String
  for target: String
  for headers: List<&2, Http.Header>
  for body: String
  {Step.step.done(old, Http.Request{method, target, headers, body})
    == Step.step.done(old, Http.Request{"", "", headers, ""}) : Bool}

# LAW: an end is closed at once exactly when the client is done, the reply is
# short and nothing waits; every other is read out
law lingers_unless_quiet:
  for done: Bool
  for short: Bool
  for waits: Bool
  {Step.step.lingers(done, short, waits)
    == Bool.or(waits, Bool.not(Bool.and(done, short))) : Bool}

# LAW: of a reply that ends its connection, short is what step.short says of the
# body, which is written as it is
law short_at_an_end:
  for body: String
  {Step.step.short.known(Next.Ends{}, body)
    == (Next.Ends{}, (body, Step.step.short(body)))
    : Next.Next & (String & Bool)}

# LAW: a reply on a connection that goes on is not looked at: its body is
# written as it is, and what comes next is as it was
law not_looked_at_going_on:
  for old: Bool
  for left: String
  for body: String
  {Step.step.short.known(Next.Goes{old, left}, body)
    == (Next.Goes{old, left}, (body, False{}))
    : Next.Next & (String & Bool)}

# LAW: no receive waits longer than 1000 ms
law each_wait:
  for spent: Nat
  {Nat.is_lt(1000n, Step.step.linger.ms(spent)) == False{} : Bool}

# LAW: nor past what is left of the 5000 ms
law no_later:
  for spent: Nat
  {Nat.is_lt(Nat.sub(5000n, spent), Step.step.linger.ms(spent)) == False{}
    : Bool}

# LAW: after 5000 ms the time is over, however long ago that was
law over:
  for more: Nat
  {Step.step.linger.ms(Nat.add(5000n, more)) == 0n : Nat}
