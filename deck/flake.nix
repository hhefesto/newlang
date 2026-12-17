{
  description = "newlang and telomare-laws, compared: a bend-frp deck whose animations are the translations between the two cores, computed";

  # bend-frp brings the pinned Bend (2.0.39, with BendTT for --verdict) and
  # the web layer the page is written in
  inputs.bend-frp.url = "github:hhefesto/bend-frp";
  inputs.nixpkgs.follows = "bend-frp/nixpkgs";
  # bend-deck: what a deck is and how it is drawn (Doc.bend, with the
  # rewrites, Morph), the page (Page.bend), and how a reader moves
  # (Nav.bend), with its laws proved; on this flake's bend-frp
  inputs.bend-deck = {
    url = "github:hhefesto/bend-deck";
    inputs.bend-frp.follows = "bend-frp";
  };
  # bend-squares (~/src/bend-functor): examples/newtel has the two languages' cores, the
  # translations G and F(w), and their laws up to adjunction; only its
  # source is used
  inputs.bend-functor = {
    url = "github:hhefesto/bend-squares";
    flake = false;
  };

  outputs =
    { self, nixpkgs, bend-frp, bend-deck, bend-functor }:
    let
      systems = [ "x86_64-linux" ];
      each = f: nixpkgs.lib.genAttrs systems (system: f system nixpkgs.legacyPackages.${system});
      fs = nixpkgs.lib.fileset;
      src = fs.toSource {
        root = ./.;
        fileset = fs.unions [
          ./Deck.bend
          ./Moves.bend
          ./LawsCode.bend
          ./Render.bend
          ./Claims.bend
          ./LAWS.bend
          ./PROOF.bend
          ./probe/Show.bend
          ./probe/LawLines.bend
          ./web/App.bend
          ./web/index.html
        ];
      };
      modules = "Deck.bend Moves.bend LawsCode.bend web/App.bend Render.bend Claims.bend probe/Show.bend probe/LawLines.bend";
      # run `script` in a writable copy of the source, with bend-frp,
      # bend-deck and bend-functor beside it (the .bend files import
      # ./bend-frp/Web.bend, ./bend-deck/Doc.bend and
      # ./bend-functor/examples/newtel/*.bend) and bend on PATH
      inSource =
        pkgs: name: script:
        pkgs.runCommandCC "newtel-site-${name}"
          { nativeBuildInputs = [ bend-frp.packages.${pkgs.stdenv.hostPlatform.system}.bend ]; }
          ''
            export HOME=$TMPDIR BEND_NO_TELEMETRY=1
            cp -r ${src} w
            chmod -R u+w w
            cd w
            cp -r ${bend-frp} bend-frp
            chmod -R u+w bend-frp
            cp -r ${bend-deck} bend-deck
            chmod -R u+w bend-deck
            cp -r ${bend-functor} bend-functor
            chmod -R u+w bend-functor
            ${script}
          '';
    in
    {
      packages = each (
        system: pkgs: rec {
          # the site: index.html with the whole deck already in it as HTML
          # (Render.bend), for a reader with no script, and the page's
          # script (web/App.bend and bend-frp, compiled to JavaScript),
          # which replaces it with the deck it runs
          www = inSource pkgs "www" ''
            bend Render.bend > deck.html
            grep -q 'two total languages over the same trees' deck.html
            sed -e '/<!--ssr-->/{r deck.html' -e 'd}' web/index.html > index.html
            mv index.html web/index.html
            bend web/index.html -o $out
            grep -q 'two total languages over the same trees' $out/index.html
          '';
          # every claim, table, card and animation with its kind and source
          claims = inSource pkgs "claims" ''
            bend Claims.bend > $out
          '';
          # the animations' frames and the computed tables, as text
          frames = inSource pkgs "frames" ''
            bend probe/Show.bend > $out
          '';
          default = www;
        }
      );

      checks = each (
        system: pkgs: {
          # the laws hold, Bend's checker and then BendTT's kernel: the
          # deck's own (PROOF.bend: every animation ends at what the
          # translation or the meaning answers), bend-deck's (how a reader
          # moves) and bend-functor's examples/newtel (the 31 laws the deck
          # reports), the three at once
          proofs = inSource pkgs "proofs" ''
            bend PROOF.bend --verdict > own.log 2>&1 &
            bend bend-deck/PROOF.bend --verdict > deck.log 2>&1 &
            (cd bend-functor && bend examples/newtel/PROOF.bend --verdict > ../newtel.log 2>&1) &
            wait
            cat own.log deck.log newtel.log | tee $out
            grep -qx 'ALL PROOFS CHECK' own.log
            grep -qx 'ALL PROOFS CHECK' deck.log
            grep -qx 'ALL PROOFS CHECK' newtel.log
          '';
          # every module checks: a process each, all at once
          modules = inSource pkgs "modules" ''
            for f in ${modules}; do
              bend $f --check-only > $(echo $f | tr / _).log 2>&1 &
            done
            wait
            for f in ${modules}; do
              echo "== $f"
              cat $(echo $f | tr / _).log
              grep -q 'ALL PROOFS CHECK' $(echo $f | tr / _).log
              cat $(echo $f | tr / _).log >> $out
            done
          '';
          # every line of the laws the deck shows (LawsCode.bend) is a line
          # of bend-functor's examples/newtel/LAWS.bend
          lawtext = inSource pkgs "lawtext" ''
            bend probe/LawLines.bend > lines.txt
            test "$(grep -c '^law ' lines.txt)" = 29
            if grep -vxFf bend-functor/examples/newtel/LAWS.bend lines.txt; then
              echo "lines the deck shows that LAWS.bend does not have"
              exit 1
            fi
            cp lines.txt $out
          '';
          inherit (self.packages.${system}) www;
        }
      );
    };
}
