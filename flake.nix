{
  description = "ezhttp: HTTP client and server for Bend 2";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  # bendlang/bend's flake at the commit that packages 2.0.41 (the v2.0.41 tag
  # may still package 2.0.40)
  inputs.bend = {
    url = "github:bendlang/bend/24cb8940881f80e3123d868f57f18c60592c7a8b";
    inputs.nixpkgs.follows = "nixpkgs";
  };
  inputs.ez = {
    url = "github:Emerging-Patterns/ez";
    inputs.nixpkgs.follows = "nixpkgs";
    inputs.bend.follows = "bend";
  };

  outputs = { self, nixpkgs, ... }@inputs:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      forEach = nixpkgs.lib.genAttrs systems;
      outputsFor = system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          version = "0.38.0"; # x-release-please-version
          ez = inputs.ez.lib.${system};
          ezBin = inputs.ez.packages.${system}.default;
          bend = inputs.bend.packages.${system}.default;
          bolt = ez.toolPackage { name = "bolt"; src = self; inherit bend; wrapFlags = ez.rtsFlags bend [ "--gpu" "off" ]; };
          bend-cc = ez.bend-cc;

          bench = import ./bench {
            inherit pkgs bend bend-cc self ez;
            lib = pkgs.lib;
          };
        in {
          packages = {
            inherit bend bend-cc;
            ez = ezBin;
            inherit bolt;
          } // bench.packages;

          apps = bench.apps;

          # bench/web for another program: `bench` and `check`
          lib.web = bench.web;

          checks = {
            proofs = ez.mkProofs { ez = ezBin; src = self; };
            lint = ez.mkLint { src = self; };
          } // bench.checks;

          devShells.default = ez.mkShell {
            src = self;
            packages = [
              bend
              bend-cc
              ezBin
              pkgs.openssl
              pkgs.cacert
              pkgs.python3
              pkgs.hey
              bench.packages.ezhttp-bench-drv
              bench.packages.ezhttp-rust-ref
              bench.packages.ezhttp-http-check
              bench.packages.ezhttp-http-bench
            ];
            extraHook = ''
              export BEND_LIBSSL=${pkgs.openssl.out}/lib/libssl.so.3
              export SSL_CERT_FILE=''${SSL_CERT_FILE:-${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt}
            '';
          };
        };
      perSystem = forEach outputsFor;
      each = name: forEach (system: perSystem.${system}.${name});
    in {
      packages = each "packages";
      checks = each "checks";
      apps = each "apps";
      lib = each "lib";
      devShells = each "devShells";
    };
}
