# newlang and telomare-laws, compared

A bend-frp deck of 16 slides, on [bend-deck](https://github.com/hhefesto/bend-deck),
that sets [newlang](https://github.com/sfultong/newlang) beside
telomare-laws: the two cores and the one real difference between them,
the translations between them, what newlang changed from e676e31 to
6f9d830, the same three programs run in five implementations (telomare-laws,
newlang's interpreter, arena and native code, `nl` and newtel) with their
speed and their bounds, the bound across four iterations (where each is
stronger and where it lacks), newtel (a language built from laws
alone), dependent types in newlang beside Bend and Agda, what changed on
the branch ouro (newlang 6f9d830 and one commit: certified bounds for
gcd and sumlist, Bend proofs about the compiler's own output, the three
list laws proved), and what newlang could take from this work. Every
claim on a slide says what kind it is (proved, measured, tested, decided,
open) and where it comes from. `nix build .#claims` lists them.

This is the short deck of 2026-12-22. The 32-slide deck of 2026-12-16 to
18 is this directory at 19265c6. The slides it drops are newlang's
surface language, `nl` beside newlang alone, the translations' rewrites
one by one, the ladder of laws level by level, and newtel's laws,
threads and surface. Their animations and laws are still in `Moves.bend`
and `LAWS.bend`, and `nix build .#frames` still prints them.

It is served at <https://newtel.hhefesto.dev>. It lives in `deck/` on
the branch `telomare-laws-deck` of hhefesto/newlang, a fork of
sfultong/newlang. Since 2026-12-22 the branch is newlang's master at
6f9d830 merged with these directories:

- `deck/`: this deck.
- `bend/`: `nl`, newlang's core in Bend.
- `compare/`: the three programs in telomare-laws' language, and the
  bench.
- `dependent/`: the exploration of dependent types.

The root `flake.nix` and `flake.lock` are extended with their packages
and checks (`nl-proofs`, `nl-parity`, `tel-parity`, `dependent-proofs`,
`dependent-agda`).
The commands below are run in `deck/`.

    nix build .#www      # the site (static files)
    nix build .#frames   # every animation's frames and every computed table, as text
    nix flake check      # proofs, modules, lawtext, www

## The slides

| slide | what | where its numbers come from |
| --- | --- | --- |
| 1 | the two languages, and four numbers | below |
| 2 | the two cores, form by form | newlang's Term (e676e31, the same at 6f9d830) and Bend model; telomare-laws' Spec.bend |
| 3 | where the turns come from: two animations, `iter` and `twice` | computed (`Moves.bend`), laws `iter_end`, `twice_end` |
| 4 | how the languages sit: G lands, F(w) is turned back, fuelled newlang and the floor are equivalent | bend-functor's laws, named on the slide |
| 5 | what newlang changed, e676e31 to 6f9d830 | its log and docs; `--all-inputs` and `compile` run on the three programs |
| 6 | speed, seven runners | `../compare/speed.tsv`, 2026-12-22 |
| 7 | the bound in each | `../compare/bounds.tsv`, `ahead.tsv`, `counted.tsv`, `certified.tsv`, 2026-12-22; newtel's closeness from its `impl/MEASURED.md` |
| 8 | the bound across four iterations (telomare-laws, newlang e676e31, newtel, newlang 6f9d830): a diagram (`bounds`), how much of each bound a run uses, and 6f9d830's time to know a bound against e676e31's | the same tables; the diagram is written by hand from them |
| 9 | how newtel was made: a diagram | written by hand from the branch newtel-laws |
| 10 | newtel's core beside the others | the four languages' sources |
| 11 | dependent types in newlang, Bend and Agda: twelve capabilities, a proof line by line (`proof`), the three laws newlang refuses | `../dependent/` and its two checks; the proof's goals copied from the checker |
| 12 | ouro: the three changes, a diagram (`ouro`), certified per program and model before and after | the branch ouro of hhefesto/newlang (ebea286) |
| 13 | Bounds 1: the numeric loop rules (`numeric`), certified against measured, how loose | `test/certified.zsh` on ouro, 50 records; 6f9d830 on the same records |
| 14 | Proofs 2: the three list laws proved with cited lemmas (`lemma`), nine tests, and a correction to slide 11 | `examples/surface/ListLaws.surface`, `test/cli/Typed.hs`; `newlang check` with both compilers |
| 15 | Proofs 1: Bend proofs about the compiled counter (`artifact`, `addloop`), six refused changes | `proofs/bend/artifact/` on ouro; the goals copied from the checker |
| 16 | what newlang could take from this work | `../dependent/README.md`, the slides before |

`LAWS.bend` has 19 laws, each proved by computing (`PROOF.bend`; `bend
PROOF.bend --verdict` prints ALL PROOFS CHECK):

- the deck's three: every claim is sourced, every animation can be
  drawn, and every page's address leads back to it;
- sixteen about the animations. A law named `..._end` says the last
  frame is what `X.G`, `X.F`, `N.eval` or `T.mean` answers; one named
  `..._done` says no `G(...)`, `F(...)`, `cond`, `step` or `tower` is
  left in it.

The laws are about the terms shown, not about every term. That every
step of the stepper keeps G's answer, for all programs, is not proved.
The rewrites but one are computed from bend-squares' translations
(`bend-functor/examples/newtel`, at 269e6b5), a layer at a time, and
drawn by bend-deck's `Morph` (9dc1401). The one that is not, `proof`
(slide 11), shows `../dependent/bend/PROOF.bend`'s lines with the goals
its checker prints for each, copied. The diagrams (`ladder`, `bounds`,
`meta`) are written by hand from the laws and tables they cite.

## Numbers, and a correction

- **The numbers on slides 6 and 7** are `../compare/`'s tables. The
  bench ran on olimpo (8 cores, 16 threads) on 2026-12-22, best of 3,
  one run at a time. Load average was 2 to 5 from other one-thread jobs.
- **Versions:** newlang 6f9d830, telomare-laws 76ecb5b, `nl` de75af2,
  newtel e699ac5. Slides 12 to 15: the branch ouro at ebea286
  (<https://github.com/hhefesto/newlang/tree/ouro>).
- **Copied by hand:** the graphs' numbers are copied from the tables,
  not computed when the deck is built.
- **A correction:** the tables of 2026-12-17 that the long deck drew on
  (its slides 21 to 23) timed newlang's interpreter and arena with an
  empty input in two runs of three. The whole call was redirected, so
  only the first run read the input. Their "best of 3" was the process's
  start: 4.6 ms to add ten million, where a run takes 1.0 s. Slide 6
  says so and withdraws what was said from those numbers.
  `../compare/bench.zsh` now gives every run its own input. `nl`'s and
  telomare-laws' columns were not affected: `nl` reads its input from a
  file argument, and telomare-laws read the whole input in every run.
- **A second correction:** slide 11 said newlang 6f9d830 cannot prove
  the three list laws and has no way past its prover. With a lemma
  written as a total function and cited by the law, 6f9d830 proves all
  three (checked with its own compiler on 2026-12-22). Slide 11 now
  says so, and slide 14 shows it. `lemma` and `addloop` are written like
  `proof`: the lines are the files', the steps copied from the checker
  (Bend) or written from the spec's rules (newlang, which prints no
  goals).

## Limits

- **Meaning only:** neither language's cost laws are in the comparison
  of the two cores (slides 2 to 4).
- **Copies of the specs:** the two languages here are bend-squares'
  copies of the two specs' terms and meanings. newlang's compiler and
  telomare-laws' implementation are tied to those specs by their own
  proofs and tests, not by this deck.
- **Three programs:** each is one loop, on numbers or a list of numbers,
  so nothing here can use more than one core. They are not a survey.
- **The site:** `nix build .#www`, static files; enc's nginx on xty
  serves them (the flake input `newtel-site`, this branch's `deck/`).
