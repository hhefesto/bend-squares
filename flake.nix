{
  description = "bend-squares: functors, squares, Galois connections and adjunctions between two languages, by Denotational Design: two languages, the translations between them and the levels of the functor approach (homomorphism, functor, squares, the way back, adjunction, equivalence; Free -| U), stated once in Bend, by denotational design";

  inputs = {
    # the pinned Bend (2.0.39, with BendTT for --verdict), as bend-libs
    bend-frp.url = "github:hhefesto/bend-frp";
    nixpkgs.follows = "bend-frp/nixpkgs";
    # upstream Bend at 0e2f38f7 (2026-11-18, 2.0.40), as ~/src/bendbis-laws
    # builds it: every proof is also checked with it
    bend-src = {
      url = "github:bendlang/bend/0e2f38f759cc830849e489307f3d256a7d148288";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, bend-frp, bend-src }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      lib = pkgs.lib;
      bend = bend-frp.packages.${system}.bend;
      # BendTT for upstream's commit, from the same Lean v4.34.0 bend-frp
      # builds, written as bendbis-laws writes it (so the same derivation)
      bendtt40 = pkgs.runCommandCC "bendtt" { nativeBuildInputs = [ bend-frp.packages.${system}.lean4 ]; } ''
        export HOME=$TMPDIR LEAN_CC=${pkgs.stdenv.cc}/bin/cc
        cp ${bend-src}/bend2/bendtt.lean .
        lean -c bendtt.c bendtt.lean
        leanc -O3 -DNDEBUG bendtt.c -o bendtt
        install -Dm755 bendtt $out/bin/bendtt
      '';
      bend40 = pkgs.writeShellScriptBin "bend" ''
        export BEND_NO_TELEMETRY=1 BUN_JSC_maxPerThreadStackUsage=33554432
        export BENDTT="''${BENDTT:-${bendtt40}/bin/bendtt}"
        export PATH=${pkgs.clang}/bin:$PATH
        exec ${pkgs.bun}/bin/bun ${bend-src}/bend2/main.ts "$@"
      '';

      # what a check sees: the library, its examples, the hub entry, the
      # scripts
      src = lib.fileset.toSource {
        root = ./.;
        fileset = lib.fileset.unions [
          ./Order.bend ./Square.bend ./Functor.bend ./Back.bend
          ./Galois.bend ./Adj.bend ./Equiv.bend ./Free.bend
          ./Rel.bend ./RSquare.bend ./RAdj.bend ./Fuel.bend ./RNat.bend
          ./examples ./hub ./LICENSE
          ./check.zsh ./mutants.zsh ./mutants.txt
        ];
      };
      # run `script` in a writable copy of the source, with bend' on PATH
      inSource = name: bend': script:
        pkgs.runCommand "bend-squares-${name}" {
          nativeBuildInputs = [ bend' pkgs.zsh pkgs.findutils pkgs.gnutar pkgs.gnugrep pkgs.coreutils ];
        } ''
          export HOME=$TMPDIR BEND_NO_TELEMETRY=1
          cp -r ${src} src
          chmod -R u+w src
          cd src
          ${script}
          touch $out
        '';
    in {
      packages.${system} = {
        inherit bend bend40;
        # the library's source, to copy beside a Bend program
        default = pkgs.runCommand "bend-squares" { } "mkdir -p $out; cp -r ${src}/. $out/";
        # the package for the Bend hub (`bend $(nix build .#hub
        # --print-out-paths)/Functor.bend --publish hhefesto-squares@VERSION`;
        # 1.0.0.0 published 12-08 at 959f9c7, without the relational layer;
        # this tree's entry says 1.1.0.0, NOT published): the entry over the
        # library at bend-squares/, the LICENSE beside the entry and the
        # library
        hub = pkgs.runCommand "bend-squares-hub" { } ''
          mkdir -p $out/bend-squares
          cp ${self}/hub/Functor.bend ${self}/LICENSE $out/
          cp ${self}/Order.bend ${self}/Square.bend ${self}/Functor.bend ${self}/Back.bend \
             ${self}/Galois.bend ${self}/Adj.bend ${self}/Equiv.bend ${self}/Free.bend \
             ${self}/Rel.bend ${self}/RSquare.bend ${self}/RAdj.bend ${self}/Fuel.bend ${self}/RNat.bend \
             ${self}/LICENSE $out/bend-squares/
          cp -r ${self}/examples $out/bend-squares/
        '';
      };

      checks.${system} = {
        # every module and every example's proofs: Bend's checker, then
        # BendTT's kernel, a process each, at once; with 2.0.39 and with
        # upstream's 0e2f38f7
        proofs = inSource "proofs" bend "zsh ./check.zsh";
        proofs-upstream = inSource "proofs-upstream" bend40 "zsh ./check.zsh";
        # every module checks (Bend's checker alone)
        modules = inSource "modules" bend "MODE=--check-only zsh ./check.zsh";
        # every wrong variant of a law is refused, with both
        mutants = inSource "mutants" bend "zsh ./mutants.zsh";
        mutants-upstream = inSource "mutants-upstream" bend40 "zsh ./mutants.zsh";
        # the hub's package checks as it would be published: its entry and
        # all it imports, under --verdict, and nothing else is in it
        hub = pkgs.runCommand "bend-squares-hub-check" { nativeBuildInputs = [ bend pkgs.findutils pkgs.coreutils pkgs.gnugrep ]; } ''
          export HOME=$TMPDIR BEND_NO_TELEMETRY=1
          cp -r ${self.packages.${system}.hub} w
          chmod -R u+w w
          cd w
          bend Functor.bend --verdict 2>&1 | tee log
          grep -qx 'ALL PROOFS CHECK' log
          find . -type f ! -name log | sort > ../files
          cat ../files
          test "$(wc -l < ../files)" = 34
          touch $out
        '';
      };
    };
}
