# newlang and telomare-laws, compared

A bend-frp deck (32 slides, on [bend-deck](https://github.com/hhefesto/bend-deck))
that sets [newlang](https://github.com/sfultong/newlang) (at e676e31) beside
telomare-laws (at 76ecb5b): what the two share, where their cores differ
(branching and repetition), and what carrying programs from one to the
other shows. Every claim on a slide says what kind it is (proved, measured,
tested, open) and where it comes from; `nix build .#claims` lists them.

Two parts were added on 2026-12-17, before the last slide: newlang's
surface language (slides 14 to 17: what you write, the boundary, what the
compiler proves, recursion and fuel), and newlang's core written again in
Bend (slides 18 to 20: what `bend/` on this branch ports and what it does
not, its speed against the Haskell original's, and the two calculating
the same bounds). A third part, the same day (slides 21 to 23): three of
newlang's programs written again in telomare-laws' language and run in
telomare-laws, newlang and `nl`, with graphs of their speed, of what a
bound costs to know in each, and of how much of it a run uses
(`compare/` on this branch).

A fourth part, 2026-12-18 (slides 24 to 31): newtel, a language built
from laws alone (`newtel-laws/` on the branch `newtel-laws` of
hhefesto/newlang, at e699ac5). Its laws were written first, in Bend, with
the three's numbers as the ones to beat; an implementer that saw only
them built it. The slides show how (a diagram), its core beside the
others form by form and where each new form comes from (a table and a
diagram: `If` is the floor's, `Iter` and `Prim` are the code newlang's
host runs, put in the language), what is proved and what
measured (tiles), its speed and its bounds beside the three's, its
threads (M6, which fails on this machine and why), and its surface
language with the laws it checks.

It is served at <https://newtel.hhefesto.dev>. It lives here, in `deck/` on
the branch `telomare-laws-deck` of hhefesto/newlang, a fork of
sfultong/newlang; the branch is newlang's master at e676e31 with this
directory and `bend/` added, and the root `flake.nix` and `flake.lock`
extended with `bend/`'s package (`nl`) and checks (`nl-proofs`,
`nl-parity`) and `compare/`'s (`telomare`, `tel-parity`); nothing else
is changed. The commands below are run in
`deck/`.

    nix build .#www      # the site (static files)
    nix build .#frames   # every animation's frames and every computed table, as text
    nix flake check      # proofs, modules, lawtext, www

## The animations are computed

The translations are bend-squares' (`bend-functor/examples/newtel`, at
269e6b5): G takes telomare-laws' floor to newlang's core, and F(w) takes
newlang to the floor at a fuel w. `Moves.bend` runs them a layer at a time
and hands the frames to bend-deck's `Morph` block; no frame is written by
hand.

| slide | animation | what it shows | this deck's law for its end |
| --- | --- | --- | --- |
| 4 | `iter` | newlang's `Iter` on (3, 2): the input says how many turns | `iter_end` |
| 4 | `twice` | the floor's `Twice{Twice{p}}` on 2: the text says how many runs | `twice_end` |
| 5 | `gif` | G on `If{Left, Right, Drop}`: `cond`, arms swapped, then three `Iter`s | `g_if_end`, `g_if_done` |
| 6 | `gtwice` | G on three `Twice`s: the text doubles at each | `g_twice_end`, `g_twice_done` |
| 7 | `fiter` | F(2) on `Iter{Snd}`: a guarded step under two `Twice`s | `f_iter_end`, `f_iter_done` |
| 8 | `cut` | F(1)'s loop on (1, 2) and on (3, 2): newlang's answer, then a cut one | `cut_end`, `cut_end_short`, `cut_is_cut`, `cut_answers`, `short_answers` |
| 9 | `back` | `Twice{Left}` out through G and back through F(1): a `Then` returns | `back_end`, `back_done`, `back_text` |
| 11 | `ladder` | how the languages sit: G lands, F(w) is turned back, fuelled newlang and the floor are equivalent | bend-functor's laws, named on the slide |
| 24 | `meta` | how newtel was made: the laws, the implementer, the two gates (the proofs, the judge), M6 turned back, the branch | none: a diagram written by hand from the branch's files |
| 26 | `ast` | where newtel's new forms come from: `If` from the floor, `Iter` from newlang's `KRepeat`, `Prim` from its `KPrim`; `cond` and `Twice` turned back | none: a diagram written by hand from the four languages' sources |

`LAWS.bend` has 19 laws, each proved by computing (`PROOF.bend`; `bend
PROOF.bend --verdict` prints ALL PROOFS CHECK): the deck's three (every
claim sourced, every animation drawable, every page's address leads back
to it) and the sixteen above. A law of the form `..._end` says the last
frame is what `X.G`, `X.F`, `N.eval` or `T.mean` answers; `..._done` says
no `G(...)`, `F(...)`, `cond`, `step` or `tower` is left in it. They are
about the terms shown, not about every term: that every step of the
stepper keeps G's answer, for all programs, is not proved.

The tables on slides 6, 8 and 10 are computed too (`M.size.rows`,
`M.cut.table`, `M.reach.rows`), when the deck is built.

## What is whose

- The 31 laws about G and F(w), up to adjunction, are bend-functor's
  (`examples/newtel/LAWS.bend`, proved in its `PROOF.bend`). The check
  `proofs` runs that proof again beside the deck's own, and `lawtext` finds
  every line of the laws shown on slide 12 (`LawsCode.bend`) in that file.
- What the deck says about the two projects beyond their cores (slides 2
  and 13) is from reading and running both repositories on olimpo on
  2026-12-16; the times on slide 13 are one run each.
- `Morph`, the block the rewrites are drawn with, is bend-deck's (9dc1401).
- What slides 14 to 17 say about the surface language is from newlang's
  `surface-language.md` and `spec.txt` at e676e31, and from running
  `newlang check` and `newlang types` on the nine small files in
  `probe/surface/` (olimpo, 2026-12-17); the compiler's answers on the
  slides are the ones it printed.
- The numbers on slides 21 to 23 are `compare/`'s: `speed.tsv`,
  `bounds.tsv`, `ahead.tsv` and `counted.tsv` (olimpo, 16 cores,
  2026-12-17, best of 3), and its check `tel-parity` (39 answers the
  same). The graphs are bend-deck's `Runs`, `Ratios` and `Shares`; their
  numbers are copied onto the slides by hand, not computed when the deck
  is built.
- The numbers on slides 24 to 31 are newtel-laws' `impl/MEASURED.md`
  (olimpo, 8 cores and 16 threads, 2026-12-18, best of ten) and, for
  the three, its README's tables (2026-12-17, best of three); its 18
  laws are proved by its `PROOF.bend` (`--verdict`: ALL PROOFS CHECK).
  They are copied onto the slides by hand, not computed when the deck
  is built.
- Slides 25 and 26 set newtel's `type T` (its Spec.bend) beside
  telomare-laws' floor, newlang's `Term` and the `Code` its host runs
  (src/Core/Term.hs, Library.hs, Eval.hs; `nl`'s bend/Core.bend). The
  sizes of newlang's library terms there (add 45 forms, divmod 228, the
  number 100 201) are `nl`'s `size`, newlang's `termSize`, run once on
  2026-12-18 and copied by hand.
- The numbers on slides 18 to 20 are `bend/`'s: `bend/test/bench.tsv` and
  `bend/test/bench2.tsv` (olimpo, 16 cores, 2026-12-17, best of 3), its
  parity check (40 of 40 runs the same) and its 18 laws. They are copied
  onto the slides by hand, not computed when the deck is built.

## Limits

- Meaning only: neither language's cost laws are in the comparison of the
  two cores (slides 1 to 13).
- `bend/` runs the files newlang builds; the surface compiler and the
  generator of cost programs are not ported, and that it agrees with
  newlang is tested on five programs, not proved.
- The two languages here are bend-squares' copies of the two specs' terms
  and meanings; newlang's compiler and telomare-laws' implementation are
  tied to those specs by their own proofs and tests, not by this deck.
- "newlang cut at w" is the example's own definition.
- The site is `nix build .#www`, static files; enc's nginx on xty serves
  them (the flake input `newtel-site`, this branch's `deck/`).
