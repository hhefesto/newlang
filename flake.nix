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
      # cli-test runs `newlang` from PATH (build-tool-depends newlang:newlang),
      # which callCabal2nix cannot supply for the package itself: put the
      # executable just built on PATH before the test suites run.
      newlangFor = pkgs: pkgs.haskell.lib.overrideCabal
        (pkgs.haskellPackages.callCabal2nix "newlang" src { })
        (old: { preCheck = (old.preCheck or "") + ''
          export PATH=$PWD/dist/build/newlang:$PATH
        ''; });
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
        # Vec.bend: the index in the type; the two wrong uses of
        # probe/Bad.surface and Bad2.surface must be refused
        bend Vec.bend --check-only > Vec.out 2>&1
        cat Vec.out >> $out
        grep -qx 'ALL PROOFS CHECK' Vec.out
        cp Vec.bend Bad.bend; cp Vec.bend Bad2.bend
        printf '\ndef badFirst(n: Nat, +x: Nat) -> Nat:\n  vhead(Nat, n, rep(Nat, n, x))\n' >> Bad.bend
        printf '\ndef badZip(n: Nat, +x: Nat, +y: Nat) -> Vec(Nat & Nat, n):\n  zipSame(Nat, Nat, n, rep(Nat, n, x), rep(Nat, 1n+n, y))\n' >> Bad2.bend
        for b in Bad Bad2; do
          bend $b.bend --check-only > $b.out 2>&1 || true
          grep -qx 'SOME PROOFS FAIL' $b.out
          echo "$b.bend refused" >> $out
        done
        # probe/: what Bend's checker accepts and refuses (README.md)
        for b in TypeInType Positivity; do
          bend probe/$b.bend --check-only > $b.out 2>&1
          grep -qx 'ALL PROOFS CHECK' $b.out
          echo "probe/$b.bend accepted" >> $out
        done
        for b in Affine Erased Mutual NonTerm; do
          bend probe/$b.bend --check-only > $b.out 2>&1 || true
          grep -qx 'SOME PROOFS FAIL' $b.out
          echo "probe/$b.bend refused" >> $out
        done
      '';
      # dependent/agda: the same three laws and Vec, in Agda (--safe, no
      # library); the two wrong uses of Vec and a wrong sum law refused
      dependentAgda = proofPkgs.runCommand "newlang-dependent-agda" {
        nativeBuildInputs = [ nixpkgs.legacyPackages.${proofSystem}.agda ];
      } ''
        export HOME=$TMPDIR LC_ALL=C.UTF-8
        agda --version > $out
        cp ${./dependent/agda/Laws.agda} Laws.agda
        chmod u+w Laws.agda
        agda Laws.agda 2>&1 | tee -a $out
        for b in bad bad2 sumw; do
          mkdir $b; cp Laws.agda $b/
        done
        printf '\nbadFirst : Nat -> Nat -> Nat\nbadFirst n x = vhead (rep n x)\n' >> bad/Laws.agda
        printf '\nbadZip : (n x y : Nat) -> Vec (Nat × Nat) n\nbadZip n x y = zipSame (rep n x) (rep (suc n) y)\n' >> bad2/Laws.agda
        printf '\nsumWrong : (xs ys : List Nat) -> sum (append xs ys) == sum xs + sum xs\nsumWrong xs ys = trans (go-append xs zero ys) (go-shift ys (sum-go xs zero))\n' >> sumw/Laws.agda
        for b in bad bad2 sumw; do
          if (cd $b && agda Laws.agda > out 2>&1); then echo "$b accepted"; exit 1; fi
          echo "$b refused: $(grep -m1 error $b/out)" >> $out
        done
        # probe/: what Agda accepts and refuses (README.md)
        cp -r ${./dependent/agda/probe} probe
        chmod -R u+w probe
        cd probe
        for b in Linear Mutual; do
          agda $b.agda > $b.out 2>&1
          echo "probe/$b.agda accepted" >> $out
        done
        for b in TypeInType Positivity Erased NonTerm; do
          if agda $b.agda > $b.out 2>&1; then echo "$b accepted"; exit 1; fi
          echo "probe/$b.agda refused: $(grep -m1 -o 'error: \[[A-Za-z.]*\]' $b.out)" >> $out
        done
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
        dependent-agda = dependentAgda;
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
