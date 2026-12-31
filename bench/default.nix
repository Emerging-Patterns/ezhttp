# ureq/hyper vs ezhttp bench: native Bend driver + Rust ref + Nix-embedded harness.
# No checked-in *.py / *.rs — compare + Rust sources live in .nix and are written
# with pkgs.writeText at eval time.
#
# Fairness: client and server timings are in-process. hey generates load outside
# the servers. Timing is not part of the flake check.
{
  pkgs,
  lib,
  bend,
  bend-cc,
  self,
  ez,
}:

let
  llvm = pkgs.llvmPackages_19;
  bendLib = ez.bendLib (self + "/ez.lock.toml");

  # Sandbox-safe CC: nixpkgs clang (native ELF). BEND_LIB is the locked ezjson
  # tree, so src/json.bend resolves without a hub publish.
  drv = pkgs.stdenv.mkDerivation {
    pname = "ezhttp-bench-drv";
    version = "0.1.0";
    dontUnpack = true;
    nativeBuildInputs = [ bend llvm.clang ];
    buildPhase = ''
      cp ${self}/main.bend ./main.bend
      cp -r ${self}/src ./src
      mkdir -p bench
      cp ${./main.bend} bench/main.bend
      cp ${./fix.bend} bench/fix.bend
      cp ${./parse.bend} bench/parse.bend
      cd bench
      export CC=${llvm.clang}/bin/clang
      export BEND_LIB=${bendLib}
      export BEND_NO_TELEMETRY=1
      bend main.bend -o ezhttp-bench
    '';
    installPhase = ''
      mkdir -p $out/bin
      cp ezhttp-bench $out/bin/ezhttp-bench
    '';
    meta = {
      description = "Native ELF driver for ezhttp client/server/load benches";
      mainProgram = "ezhttp-bench";
    };
  };

  rustRef = import ./rust.nix { inherit pkgs lib; };

  compareText = import ./compare.nix {
    drvBin = "ezhttp-bench";
    rustBin = "ezhttp-rust-ref";
    heyBin = "hey";
  };
  comparePy = pkgs.writeText "ezhttp-http-compare.py" compareText;

  py = pkgs.python3;
  hey = pkgs.hey;

  makeRunner = mode: pkgs.writeShellApplication {
    name = if mode == "correctness" then "ezhttp-http-check" else "ezhttp-http-bench";
    runtimeInputs = [ drv rustRef py ] ++ lib.optional (mode != "correctness") hey;
    text = ''
      set -euo pipefail
      export EZHTTP_BENCH_DRV=${drv}/bin/ezhttp-bench
      export EZHTTP_BENCH_RUST=${rustRef}/bin/ezhttp-rust-ref
      export EZHTTP_BENCH_HEY=${hey}/bin/hey
      export EZHTTP_BENCH_WORK="''${EZHTTP_BENCH_WORK:-$(mktemp -d)}"
      export EZHTTP_BENCH_MODE=${mode}
      mkdir -p "$EZHTTP_BENCH_WORK"
      exec ${py}/bin/python ${comparePy} "$@"
    '';
  };

  checkBin = makeRunner "correctness";
  benchBin = makeRunner "all";

  # Flake check: correctness must pass. Timing is not part of this derivation.
  httpCheck = pkgs.runCommand "ezhttp-http-compare" {
    nativeBuildInputs = [ checkBin ];
  } ''
    export EZHTTP_BENCH_WORK="$PWD/work"
    mkdir -p "$EZHTTP_BENCH_WORK"
    ezhttp-http-check | tee $out
  '';

  # A client that waits for `100 Continue` longer than it has in all gets its
  # answer, whether its body has a length or is chunked. That it is sent when
  # it should be is laws/ContinueIsSentWhenAsked.bend's; this is that it is sent.
  expectContinue = pkgs.runCommand "ezhttp-expect-continue" {
    nativeBuildInputs = [ pkgs.curl ];
    __darwinAllowLocalNetworking = true;
  } ''
    ${webProgram} &
    at=http://127.0.0.1:3000
    for _ in {1..100}; do curl -s -m 1 -o /dev/null $at && break; sleep 0.1; done
    for framing in "X-Framing: length" "Transfer-Encoding: chunked"; do
      curl -sS -m 10 --expect100-timeout 30 -o reply -D head \
        -H "Expect: 100-continue" -H "$framing" --data-binary '{"items":' $at/deserialization
      grep -F "100 Continue" head
    done
    kill $!
    touch $out
  '';

  # A program may hold two versions of ezhttp, when one of its dependencies
  # imports another version than it does. Both copies of the foreign code are
  # then in one C file, and have to compile there.
  twoCopies = pkgs.runCommand "ezhttp-two-copies" {
    nativeBuildInputs = [ bend llvm.clang ];
  } ''
    for copy in one two; do
      mkdir $copy
      cp ${self}/main.bend $copy/main.bend
      cp -r ${self}/src $copy/src
    done
    cat > main.bend <<'EOF'
    import Base
    import ./one/main.bend as One
    import ./one/src/client.bend as OneClient
    import ./two/main.bend as Two
    import ./two/src/client.bend as TwoClient
    import ./one/src/server.bend as OneServer
    import ./two/src/server.bend as TwoServer

    def one(_state: Unit, req: OneServer.Raw) -> IO(OneServer.Answer):
      IO.pure(OneServer.Answer, One.text_reply(200, [], ""))

    def two(_state: Unit, req: TwoServer.Raw) -> IO(TwoServer.Answer):
      IO.pure(TwoServer.Answer, Two.text_reply(200, [], ""))

    @unsafe def main() -> IO(Unit):
      do IO<Unit>:
        _a : OneClient.Response <- One.http.get("http://127.0.0.1/")
        _b : TwoClient.Response <- Two.http.get("http://127.0.0.1/")
        One.http.serve_forever_octets(~Unit, ~one, Unit{}, "127.0.0.1", 1, 0, 0)
        Two.http.serve_forever_octets(~Unit, ~two, Unit{}, "127.0.0.1", 2, 0, 0)
        IO.print("both")
    EOF
    export BEND_LIB=${bendLib}
    export BEND_NO_TELEMETRY=1
    bend main.bend -o main.c
    test "$(grep -c '^  io_eff(CID_.*_socket_nodelay, ' main.c)" = 2
    clang -std=c11 -fsyntax-only -Wno-unused-command-line-argument main.c
    touch $out
  '';

  # A JavaScript build answers a head it cannot take and goes on
  # (laws/JavaScriptHeadsAreSmaller.bend). The sizes it takes rest on how much
  # stack Bun has, which no law reaches: this sends heads of those sizes.
  jsHeads = pkgs.runCommand "ezhttp-js-heads" {
    nativeBuildInputs = [ bend pkgs.bun py ];
    __darwinAllowLocalNetworking = true;
  } ''
    cp ${self}/main.bend ${./jsheads.py} .
    cp -r ${self}/src src
    mv *jsheads.py heads.py
    cat > server.bend <<'EOF'
    import Base
    import ./main.bend as Http
    import ./src/http.bend as Msg
    import ./src/qs.bend as Qs
    import ./src/server.bend as Server

    def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
      Server.Raw{_method, target, _headers, _body} = req
      Server.server.text(Msg.Reply{200, [], Qs.unquote(target)})

    def main() -> IO(Unit):
      Http.http.serve_forever_octets_within(~Unit, ~handle, Unit{}, "127.0.0.1",
        3000, 0, 60000, 65536)
    EOF
    export BEND_LIB=${bendLib}
    export BEND_NO_TELEMETRY=1
    export HOME=$TMPDIR
    bend server.bend -o server.js
    bun server.js &
    python heads.py
    kill $!
    cp ${./jsclient.py} client.py
    cat > client.bend <<'EOF'
    import Base
    import ./main.bend as Http
    import ./src/client.bend as Client

    def show(res: Client.Response) -> IO(Unit):
      match res:
        case Client.Response{status, _headers, _reason, _bytes}:
          IO.print("status " ++ U32.show(status))
        case Client.Err{why}:
          IO.print("failed " ++ why)

    def main() -> IO(Unit):
      IO.bind(Client.Response, Unit, Http.http.get("http://127.0.0.1:18872/"),
        res => show(res))
    EOF
    bend client.bend -o client.js
    python client.py
    touch $out
  '';

  # A connection's end (laws/ReplyIsNotCut.bend): a running server is asked
  # that its last reply arrives whole and that it does not wait for long.
  cut = pkgs.runCommand "ezhttp-cut" {
    nativeBuildInputs = [ bend llvm.clang pkgs.bun py ];
  } ''
    cp ${self}/main.bend .
    cp -r ${self}/src src
    cat > server.bend <<'EOF'
    import Base
    import ./main.bend as Http
    import ./src/server.bend as Server

    def lit(n: Nat, acc: String) -> String:
      match n:
        case 0n:
          acc
        case 1n+k:
          lit(k, SCon{'x', acc})

    def reply(path: String) -> IO(Server.Answer):
      match path:
        case "/big":
          IO.pure(Server.Answer, Http.text_reply(200, [], lit(4000000n, "")))
        case _:
          IO.pure(Server.Answer, Http.text_reply(200, [], "ok"))

    def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
      Server.Raw{_method, target, _headers, _body} = req
      reply(target)

    # serve <max> <wait_ms>, or limit <connections>
    @unsafe def mode(args: List<String>) -> IO(Unit):
      match args:
        case _ <> "limit" <> n <> []:
          Http.http.serve_octets(~Unit, ~handle, Unit{}, "127.0.0.1", 3000,
            Maybe.default(&2, U32, U32.read(n), 1), 0, 60000)
        case _ <> "serve" <> max <> wait <> []:
          Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1", 3000,
            Maybe.default(&2, U32, U32.read(max), 0),
            Maybe.default(&2, U32, U32.read(wait), 60000))
        case _:
          IO.print("usage: serve <max> <wait_ms> | limit <connections>")

    @unsafe def main() -> IO(Unit):
      do IO<Unit>:
        args : List<String> <- IO.args()
        mode(args)
    EOF
    export BEND_LIB=${bendLib}
    export BEND_NO_TELEMETRY=1
    export HOME=$TMPDIR CC=${llvm.clang}/bin/clang
    bend server.bend -o server
    bend server.bend -o server.js
    python ${./cut.py} ./server
    python ${./cut.py} bun server.js
    touch $out
  '';

  # A server told to stop (laws/StopsAreBounded.bend). The laws end at what is
  # to be done; this asks a running server that it is.
  stops = pkgs.runCommand "ezhttp-stops" {
    nativeBuildInputs = [ bend llvm.clang pkgs.bun py ];
  } ''
    cp ${self}/main.bend .
    cp -r ${self}/src src
    cat > server.bend <<'EOF'
    import Base
    import ./main.bend as Http
    import ./src/server.bend as Server

    @unsafe def spin(n: U32) -> U32:
      spin(U32.add(n, 1))

    def later(ms: U32) -> IO(Server.Answer):
      IO.bind(Unit, Server.Answer, IO.sleep(ms),
        _u => IO.pure(Server.Answer, Http.text_reply(200, [], "slept")))

    @unsafe def work(done: Bool, +n: U32, +seen: U32) -> U32:
      match done:
        case True{}:
          seen
        case False{}:
          work(U32.is_eq(n, 1), U32.sub(n, 1),
            U32.xor(U32.add(U32.mul(seen, 1103515245), n),
              U32.shrn(seen, 3n)))

    @unsafe def route(path: String) -> IO(Server.Answer):
      match path:
        case "/busy":
          IO.pure(Server.Answer,
            Http.text_reply(200, [], U32.show(work(False{}, 500000000, 1))))
        case "/short":
          later(1000)
        case "/long":
          later(60000)
        case "/stuck":
          IO.pure(Server.Answer,
            Http.text_reply(200, [], U32.show(spin(0))))
        case _:
          IO.pure(Server.Answer, Http.text_reply(200, [], "ok"))

    @unsafe def handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
      Server.Raw{_method, target, _headers, _body} = req
      route(target)

    @unsafe def serve(+port: U32) -> IO(Unit):
      do IO<Unit>:
        Http.http.serve_forever_octets(~Unit, ~handle, Unit{}, "127.0.0.1",
          port, 0, 60000)
        IO.print(String.append("returned ", U32.show(port)))

    @unsafe def mode(args: List<String>) -> IO(Unit):
      match args:
        case _ <> "off" <> []:
          do IO<Unit>:
            Http.http.stop.within(0)
            serve(3000)
        case _ <> "short" <> []:
          do IO<Unit>:
            Http.http.stop.within(2000)
            serve(3000)
        case _ <> "two" <> []:
          do IO<Unit>:
            IO.spawn(Unit, serve(3001))
            serve(3000)
        case _:
          serve(3000)

    @unsafe def main() -> IO(Unit):
      do IO<Unit>:
        args : List<String> <- IO.args()
        mode(args)
    EOF
    export BEND_LIB=${bendLib}
    export BEND_NO_TELEMETRY=1
    export HOME=$TMPDIR CC=${llvm.clang}/bin/clang
    bend server.bend -o server
    bend server.bend -o server.js
    printf '#!%s\nexec %s -DEZ_STOP_TAKE_MOST=2 "$@"\n' ${pkgs.runtimeShell} \
      ${llvm.clang}/bin/clang > few-cc
    chmod +x few-cc
    CC=$PWD/few-cc bend server.bend -o server-few
    python ${./stops.py} ./server ./server-few bun server.js
    touch $out
  '';

  # What src/chunkscan.bend trusts: its walk over packed octets against
  # Line.scan over the text, on random bodies cut at random places
  chunkWalk = pkgs.runCommand "ezhttp-chunk-walk" {
    nativeBuildInputs = [ bend llvm.clang ];
  } ''
    cp -r ${self}/src src
    mkdir bench
    cp ${./chunk.bend} bench/chunk.bend
    cd bench
    export HOME=$TMPDIR CC=${llvm.clang}/bin/clang
    export BEND_LIB=${bendLib}
    export BEND_NO_TELEMETRY=1
    bend chunk.bend -o walk
    ./walk > seen
    cat seen
    test "$(cat seen)" = "cases 6000"
    touch $out
  '';

  # The JSON routes of the web-frameworks benchmark (./web): the program that
  # serves them, its table in README.md, and the specifications as a check.
  web = import ./web { inherit pkgs; };
  webProgram = pkgs.runCommand "ezhttp-web" {
    nativeBuildInputs = [ bend llvm.clang ];
    src = lib.fileset.toSource {
      root = ./..;
      fileset = lib.fileset.unions [ ../main.bend ../src ./web/main.bend ];
    };
    BEND_LIB = bendLib;
    BEND_NO_TELEMETRY = "1";
  } ''
    export HOME=$TMPDIR CC=${llvm.clang}/bin/clang
    cp -r $src src && chmod -R u+w src
    bend src/bench/web/main.bend -o $out
  '';
  webBench = web.bench {
    label = "ezhttp (Bend)";
    program = webProgram;
    beside = [ "hyper" "nethttp" "node" "uvicorn" ];
  };
in
{
  inherit drv rustRef httpCheck web;
  packages = {
    ezhttp-bench-drv = drv;
    ezhttp-rust-ref = rustRef;
    ezhttp-http-check = checkBin;
    ezhttp-http-bench = benchBin;
  };
  apps = lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
    # it gives each server a core of its own, which macOS can't
    bench = {
      type = "app";
      program = "${webBench}/bin/bench";
    };
  } // {
    bench-latest = {
      type = "app";
      program = lib.getExe (web.latest "Emerging-Patterns/ezhttp");
    };
    http-check = {
      type = "app";
      program = "${checkBin}/bin/ezhttp-http-check";
    };
    http-bench = {
      type = "app";
      program = "${benchBin}/bin/ezhttp-http-bench";
    };
  };
  checks = {
    http = httpCheck;
    web = web.check { program = webProgram; };
    two-copies = twoCopies;
    expect-continue = expectContinue;
    js-heads = jsHeads;
    chunk-walk = chunkWalk;
  } // lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
    stops = stops;
    cut = cut;
  };
}
