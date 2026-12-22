{
  description = "newlang: a total language with a point-free core and cost programs";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  inputs.bend.url = "github:bendlang/bend/0ba4e5ec0d3c9e93d653883b9184488468040001";

  # bend/ (newlang's core in Bend) reads its files with bend-libm's
  # tools/Io.bend; only that source is used
  inputs.bend-libm = {
    url = "github:hhefesto/bend-libm";
    flake = false;
  };

  # compare/ runs the same programs in telomare-laws' language. This is
  # telomare-laws at the tree of its 76ecb5b (a local repository): a6da84c
  # on stand-in-language's branch telomare-laws-blind has that tree. Only
  # its source is used
  inputs.telomare-laws = {
    url = "github:hhefesto/stand-in-language/a6da84c0728bc149248cb4e5b683ce81d7ca7b2b";
    flake = false;
  };

  outputs = { self, nixpkgs, bend, bend-libm, telomare-laws }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAllSystems = f:
        nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
      # Only the files the build needs, so that editing docs or examples
      # that the tests do not read does not rebuild the compiler.
      src = nixpkgs.lib.fileset.toSource {
        root = ./.;
        fileset = nixpkgs.lib.fileset.unions [
          ./newlang.cabal
          ./src
          ./app
          ./self-host
          ./test
          ./lib
          ./runtime
          ./examples
          # The checked-test suite shares these modules with the arena studies.
          ./experiments/CheckedStudy.hs
          ./experiments/DispatchFamilies.hs
          ./experiments/PredictionCases.hs
        ];
      };
      newlangFor = pkgs: pkgs.haskellPackages.callCabal2nix "newlang" src { };
      # Keep Bend's own locked nixpkgs for the Lean kernel toolchain.
      proofSystem = "x86_64-linux";
      proofPkgs = bend.inputs.nixpkgs.legacyPackages.${proofSystem};
      checker = bend.packages.${proofSystem}.default;
      kernel = proofPkgs.runCommand "newlang-bendtt" {
        nativeBuildInputs = [ proofPkgs.lean4 ];
      } ''
        cp ${checker}/libexec/bend/bend2/bendtt.lean .
        lean -c bendtt.c bendtt.lean
        mkdir -p $out/bin
        leanc -O2 -o $out/bin/bendtt bendtt.c
      '';
      proofTools = proofPkgs.writeShellScriptBin "bend" ''
        export BENDTT="${kernel}/bin/bendtt"
        exec "${checker}/bin/bend" "$@"
      '';
      proofSources = nixpkgs.lib.fileset.toSource {
        root = ./proofs/bend;
        fileset = nixpkgs.lib.fileset.fileFilter (f: f.hasExt "bend" || f.name == "check.sh") ./proofs/bend;
      };
      proofs = proofPkgs.runCommand "newlang-proofs" {
        nativeBuildInputs = [ proofTools ];
      } ''
        cp -r ${proofSources} model
        bash model/check.sh
        touch "$out"
      '';
      # bend/: newlang's core in Bend. nl is its command line; the checks
      # are its laws (Bend's checker, then BendTT's kernel), every module,
      # and its agreement with newlang itself, line by line.
      nlSources = nixpkgs.lib.fileset.toSource {
        root = ./bend;
        fileset = nixpkgs.lib.fileset.unions [
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "bend") ./bend)
          ./bend/test
        ];
      };
      inBend = name: tools: script: proofPkgs.runCommandCC "newlang-bend-${name}" {
        nativeBuildInputs = [ proofTools proofPkgs.llvmPackages.clang ] ++ tools;
      } ''
        export HOME=$TMPDIR BEND_NO_TELEMETRY=1
        cp -r ${nlSources} bend
        chmod -R u+w bend
        cd bend
        cp -r ${bend-libm} bend-libm
        chmod -R u+w bend-libm
        ${script}
      '';
      nl = inBend "nl" [ ] ''
        mkdir -p $out/bin
        bend Main.bend -o $out/bin/nl
        test -x $out/bin/nl
      '';
      nlProofs = inBend "proofs" [ ] ''
        bend PROOF.bend --verdict > proof.log 2>&1 &
        for f in Core Text Cost Main; do
          bend $f.bend --check-only > $f.log 2>&1 &
        done
        wait
        cat proof.log Core.log Text.log Cost.log Main.log | tee $out
        grep -qx 'ALL PROOFS CHECK' proof.log
        for f in Core Text Cost Main; do grep -q 'ALL PROOFS CHECK' $f.log; done
      '';
      # nl by its path: coreutils has an nl of its own
      nlParity = inBend "parity" [ (newlangFor nixpkgs.legacyPackages.${proofSystem}) proofPkgs.diffutils proofPkgs.findutils ] ''
        bash test/parity.sh "$(command -v newlang)" ${nl}/bin/nl ${./examples} test/inputs | tee $out
      '';
      # compare/: counter, gcd and sumlist in telomare-laws' language.
      # telomare is telomare-laws' own command, built from its source;
      # tlb prints its bounds for a session; the check runs the .tel
      # programs beside newlang's and nl's, answer by answer.
      cmpSources = nixpkgs.lib.fileset.toSource {
        root = ./compare;
        fileset = nixpkgs.lib.fileset.unions [
          (nixpkgs.lib.fileset.fileFilter (f: f.hasExt "bend" || f.hasExt "tel" || f.hasExt "in") ./compare)
          ./compare/parity.sh
        ];
      };
      inCompare = name: tools: script: proofPkgs.runCommandCC "newlang-compare-${name}" {
        nativeBuildInputs = [ proofTools proofPkgs.llvmPackages.clang ] ++ tools;
      } ''
        export HOME=$TMPDIR BEND_NO_TELEMETRY=1
        cp -r ${cmpSources} compare
        chmod -R u+w compare
        cd compare
        cp -r ${telomare-laws} telomare-laws
        chmod -R u+w telomare-laws
        ${script}
      '';
      # the two binaries at once, a process each
      telomare = inCompare "telomare" [ ] ''
        mkdir -p $out/bin
        (cd telomare-laws/impl && bend Main.bend -o $out/bin/telomare) > telomare.log 2>&1 &
        bend Tlb.bend -o $out/bin/tlb > tlb.log 2>&1 &
        wait
        cat telomare.log tlb.log
        test -x $out/bin/telomare
        test -x $out/bin/tlb
      '';
      telParity = inCompare "parity" [ (newlangFor nixpkgs.legacyPackages.${proofSystem}) proofPkgs.diffutils proofPkgs.findutils ] ''
        bash parity.sh "$(command -v newlang)" ${nl}/bin/nl ${telomare}/bin/telomare ${./examples} inputs | tee $out
      '';
      # dependent/bend: three laws of newlang's prelude that its checker
      # does not accept, proved by hand in Bend (dependent/README.md)
      dependentProofs = proofPkgs.runCommandCC "newlang-dependent-proofs" {
        nativeBuildInputs = [ proofTools ];
      } ''
        export HOME=$TMPDIR BEND_NO_TELEMETRY=1
        cp -r ${./dependent/bend} d
        chmod -R u+w d
        cd d
        bend PROOF.bend --verdict 2>&1 | tee $out
        grep -qx 'ALL PROOFS CHECK' $out
      '';
      onProofSystem = pkgs: nixpkgs.lib.optionalAttrs (pkgs.stdenv.hostPlatform.system == proofSystem);
    in
    {
      packages = forAllSystems (pkgs: rec {
        newlang = newlangFor pkgs;
        default = newlang;
      } // onProofSystem pkgs {
        proof-tools = proofTools;
        inherit nl telomare;
      });

      checks = forAllSystems (pkgs: {
        newlang = newlangFor pkgs;
      } // onProofSystem pkgs {
        inherit proofs;
        nl-proofs = nlProofs;
        nl-parity = nlParity;
        tel-parity = telParity;
        dependent-proofs = dependentProofs;
      });

      apps = forAllSystems (pkgs: {
        default = {
          type = "app";
          program = "${newlangFor pkgs}/bin/newlang";
        };
      });

      devShells = forAllSystems (pkgs: {
        default = pkgs.haskellPackages.shellFor {
          packages = _: [ (newlangFor pkgs) ];
          nativeBuildInputs = [ pkgs.cabal-install pkgs.haskellPackages.haskell-language-server ];
        };
      });
    };
}
