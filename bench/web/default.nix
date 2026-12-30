# The JSON routes of the web-frameworks benchmark
# (https://github.com/the-benchmarker/web-frameworks), for a program and for
# known servers beside it. Each server is the benchmark's own program for it, at
# one revision, as it is there; node.mjs is the only one it has none for. Every
# one listens on port 3000.
{ pkgs }:

let
  inherit (pkgs) lib;

  web-frameworks = pkgs.fetchFromGitHub {
    owner = "the-benchmarker";
    repo = "web-frameworks";
    rev = "da58c72d51fb141462000591e5496db0716ebd55";
    hash = "sha256-hpfrO0nJnbFx3fm47jCYJvLTYYqh3zonRii7hW2klDk=";
  };

  # with the release profile that the benchmark builds every Rust server with
  rust = name: lock: pkgs.rustPlatform.buildRustPackage {
    inherit name;
    src = "${web-frameworks}/rust/${name}";
    cargoLock.lockFile = lock;
    postPatch = "cp ${lock} Cargo.lock";
    env = {
      CARGO_PROFILE_RELEASE_LTO = "true";
      CARGO_PROFILE_RELEASE_CODEGEN_UNITS = "1";
      CARGO_PROFILE_RELEASE_PANIC = "abort";
    };
    doCheck = false;
  };

  go = name: { files ? "", vendorHash ? null }: pkgs.buildGoModule {
    inherit name vendorHash;
    src = "${web-frameworks}/go/${name}";
    postPatch = files;
    doCheck = false;
  };

  express =
    let
      packageLock = lib.importJSON ./express-lock.json;
      modules = pkgs.importNpmLock.buildNodeModules {
        inherit packageLock;
        package = packageLock.packages."";
        inherit (pkgs) nodejs;
      };
    in
    pkgs.runCommand "express" { } ''
      mkdir $out
      cp ${web-frameworks}/javascript/express/{app,upload}.mjs $out
      ln -s ${modules}/node_modules $out/node_modules
    '';

  node = file: "NODE_ENV=production exec ${lib.getExe pkgs.nodejs} ${file}";

  python = pkgs.python3.withPackages (ps: [ ps.fastapi ps.python-multipart ps.uvicorn ps.uvloop ps.httptools ]);
  uvicorn = name: ''
    exec ${python}/bin/uvicorn server:app --app-dir ${web-frameworks}/python/${name} \
      --host 0.0.0.0 --port 3000 --no-access-log --log-level critical'';

  # what each is called in the table, and what starts it
  servers = {
    axum = { label = "Axum (Rust)"; start = "exec ${rust "axum" ./axum.lock}/bin/server"; };
    hyper = { label = "hyper (Rust)"; start = "exec ${rust "hyper" ./hyper.lock}/bin/server"; };
    gin = {
      label = "Gin (Go)";
      start = "exec ${go "gin" { files = "cp ${./gin.mod} go.mod; cp ${./gin.sum} go.sum"; vendorHash = "sha256-UCcu86Etrp9OPw2vFTTA4y0s4OimOnjfyquF1YdFOZQ="; }}/bin/main";
    };
    nethttp = { label = "net/http (Go)"; start = "exec ${go "nethttp" { }}/bin/main"; };
    express = { label = "Express (Node.js)"; start = node "${express}/app.mjs"; };
    node = { label = "node:http (Node.js)"; start = node ./node.mjs; };
    fastapi = { label = "FastAPI (Python)"; start = uvicorn "peregrine-fastapi"; };
    uvicorn = { label = "uvicorn (Python)"; start = uvicorn "peregrine"; };
  };

  # the benchmark's specifications for its JSON routes, asked of a server. Those
  # that have one of the payloads in `without` are left out.
  specs = without: pkgs.runCommand "specs" { } ''
    mkdir $out
    cp -r ${web-frameworks}/{deserialization.json,.spec} $out
    chmod -R u+w $out
    leave=(${lib.escapeShellArgs (map (payload: "| ${payload}") without)})
    for payload in "''${leave[@]}"; do
      grep -vF -- "$payload" $out/.spec/v2/deserialization.feature > left || true
      if cmp -s left $out/.spec/v2/deserialization.feature; then echo "no $payload" >&2; exit 1; fi
      cp left $out/.spec/v2/deserialization.feature
    done
  '';
  meets = without: pkgs.writeShellApplication {
    name = "meets";
    runtimeInputs = [ pkgs.cucumber ];
    text = ''
      cd ${specs without}
      RUBYLIB=${lib.concatMapStringsSep ":" (gem: "${gem}/${pkgs.ruby.gemPath}/gems/${gem.pname}-${gem.version}/lib")
        (with pkgs.rubyPackages; [ rspec-expectations rspec-support diff-lcs ])}
      export RUBYLIB BENCHMARK_URL=$1
      exec cucumber --publish-quiet --format progress \
        --require .spec/support --require .spec/step_definitions \
        .spec/v2/{routing,serialization,deserialization}.feature
    '';
  };

  into = pkgs.writeShellApplication {
    name = "into";
    runtimeInputs = [ pkgs.gawk ];
    text = builtins.readFile ./into.sh;
  };
in
{
  # The command that measures a server and those beside it, and writes the
  # table; for Linux.
  #   label    what the server is called in the table
  #   program  the program: it serves the routes on port 3000
  #   beside   names of `servers`
  #   without  payloads of the specifications that the server answers otherwise
  bench = { label, program, beside, without ? [ ] }:
    let all = [ { inherit label; start = "exec ${program}"; } ] ++ map (name: servers.${name}) beside;
    in pkgs.writeShellApplication {
      name = "bench";
      runtimeInputs = [ into (meets without) pkgs.wrk pkgs.curl pkgs.jq pkgs.util-linux pkgs.getconf pkgs.gawk ];
      text = ''
        labels=(${lib.escapeShellArgs (map (server: server.label) all)})
        starts=(${toString (map (server: pkgs.writeShellScript "start" server.start) all)})
        contract=${web-frameworks} lua=${./load.lua} table=${./table.jq}
      '' + builtins.readFile ./bench.sh;
    };

  # The command that takes the table a repository of GitHub's measured last,
  # `owner/name`, instead of measuring.
  latest = repository: pkgs.writeShellApplication {
    name = "bench-latest";
    runtimeInputs = [ into pkgs.curl ];
    text = "repository=${lib.escapeShellArg repository}\n" + builtins.readFile ./latest.sh;
  };

  # A flake check: that a server meets the specifications.
  check = { program, without ? [ ] }: pkgs.runCommand "web-routes" {
    nativeBuildInputs = [ (meets without) pkgs.curl ];
    __darwinAllowLocalNetworking = true;
  } ''
    ${program} &
    for _ in {1..100}; do curl -s -m 1 -o /dev/null http://127.0.0.1:3000 && break; sleep 0.1; done
    meets http://127.0.0.1:3000
    kill $!
    touch $out
  '';
}
