# newlang's core, in Bend

`nl` is newlang's interpreter host written again in
[Bend](https://github.com/bendlang/bend) (2.0.39): it reads the `.core`
and `.cost.core` files that `newlang build` writes and answers what
`newlang eval` and `newlang stream --backend interpreter --cost --measure`
(`run` before 6f9d830) answer, line for line.

Written against newlang at e676e31 (2026-12-17). On 2026-12-22 it was
checked again against newlang at 6f9d830, 91 commits later, whose core
is the same seven forms: `test/parity.sh` gives 40 runs of 40 the same,
with only `run` changed to `stream` in the script. The speed tables below
are still those of e676e31.

```sh
nix build .#nl                       # the binary, result/bin/nl
newlang build examples/gcd.surface -o /tmp/g
printf '(1071, 462)\n(17, 5)\n' > /tmp/g/in
result/bin/nl run reference /tmp/g/gcd.core /tmp/g/gcd.cost.core 0 /tmp/g/in
# bound:    time 155678, space 6026  (reference model)
# measured: time 132051, space 87  (reference model)
# 21
# ...
result/bin/nl          # the other commands: eval, step, bound, measure, ...
nix flake check        # nl-proofs and nl-parity, with newlang's own checks
```

## What is here

| File | What it is | newlang's source |
|---|---|---|
| `Core.bend` | terms, the library's defining terms, values, the code a term is prepared into, the intrinsics, the meaning of code | `src/Core/Term.hs`, `Value.hs`, `Library.hs`, `Eval.hs` |
| `Cost.bend` | the reference machine: a step's exact time, live storage and allocation, under the reference and the digits model | `src/Core/Cost.hs` |
| `Text.bend` | core files, the host's notation for values | `src/Core/Text.hs` (the parser), `Value.hs` |
| `Main.bend` | the command line, the host's loop, a cost file's header and report | `app/Main.hs`, `src/Core/Report.hs` |
| `LAWS.bend`, `PROOF.bend` | 18 laws and their proofs | |
| `test/parity.sh` | the comparison with newlang itself | |
| `test/bench.zsh`, `test/bench2.zsh` | the times of the two: the host, and one bound | |

Not here: the surface compiler, the generator of cost programs
(`src/Core/CostProgram.hs`, `Build.hs`, `Demand.hs`, `Opt.hs`), the
printer of core files, and the arena and x86 back ends. `nl` runs the
files newlang builds; it does not build them. `Eval.hs`'s two native
shortcuts for the predictor (`nativeSpine`, `nativeSpace`) are not here
either: a cost program runs as any other term, with the library native.

## How it differs from the Haskell

* **A term is the list of its factors.** `f ; g` is an append and `id`
  the empty list, so a term is always in `Term.hs`'s canonical form, and
  the three-factor forms the compiler looks for (`IfZero`, `Repeat`) and
  the library's defining terms are prefixes of a list.
* **Every recursion is on a part of its input.** Bend checks
  termination, so nothing here has fuel it does not need and nothing is
  `@unsafe`. The compiler writes out the code of the terms `Library.hs`
  builds on the way (a branch's arms, a loop's tagged body); both
  parsers fold over their tokens with a stack of open brackets; a loop
  counts the length of its fuel's spine down.
* **The cost machine's state is threaded by hand** and is affine. Live
  storage is counted by marking cells in an array with an epoch per
  observation, where `Cost.hs` builds an `IntSet` each time.
* **Numerals stop at 2^48 - 1.** Bend's `Nat` is a machine number; past
  that the program stops with `a Nat past the largest immediate`.
  Haskell's `Natural` has no limit.

## What is checked

* `nix flake check`'s `nl-parity` (`test/parity.sh`): for the five
  example programs with a cost file (counter, gcd, sumlist, shapes,
  tree; tictactoe's cost file did not build in 10 GB) and the two cost
  models, newlang's interpreter host and `nl` run the same inputs four
  ways (bound and exact cost, only the bound, only the cost, neither).
  All 40 runs print the same 672 lines: 84 steps, each with its bound,
  its measured time and space, and its output.
* `nl-proofs`: `bend PROOF.bend --verdict` prints ALL PROOFS CHECK
  (Bend's checker, then BendTT's kernel), and each module checks.
  The laws: `pairV` is a pair (`fst_pair`, `snd_pair`, `nodes_pair`),
  composition is associative with unit `id` (`cat_assoc`, `cat_id`),
  `KThen`, `KId` and `KPair` mean what `KSeq` and `KPair` do
  (`run_then`, `run_id`, `run_pair`), a loop with no fuel answers its
  payload (`repeat_zero`), each of the six defining terms agrees with
  its intrinsic on one pair of numerals, and three of them compile to
  their intrinsic.
* Not proved: that `nl` agrees with newlang on every program and input
  (only the runs above), the cost machine, the parsers.

## Speed

On olimpo (16 cores), 2026-12-17, one run at a time, best of 3, wall
seconds, newlang (GHC, e676e31) / `nl` (Bend 2.0.39, C back end). The
tables are `test/bench.tsv` and `test/bench2.tsv` as the two scripts
printed them.

**The host on `test/inputs`** (`test/bench.zsh`), a whole run with its
start:

| program | model | neither | only the bound | only the cost | bound and cost |
|---|---|---|---|---|---|
| counter | reference | 0.003 / 0.002 | 0.090 / 0.180 | 0.008 / 0.003 | 0.093 / 0.182 |
| counter | digits | 0.003 / 0.002 | 0.022 / 0.037 | 0.004 / 0.002 | 0.023 / 0.038 |
| gcd | reference | 0.007 / 0.006 | 2.000 / 4.613 | 0.130 / 0.085 | 2.112 / 4.656 |
| gcd | digits | 0.004 / 0.003 | 0.169 / 0.099 | 0.006 / 0.004 | 0.169 / 0.107 |
| sumlist | reference | 0.003 / 0.002 | 0.184 / 0.222 | 0.009 / 0.004 | 0.192 / 0.227 |
| sumlist | digits | 0.003 / 0.002 | 0.125 / 0.081 | 0.007 / 0.004 | 0.126 / 0.078 |
| shapes | reference | 0.004 / 0.009 | 9.976 / 0.663 | 0.014 / 0.016 | 10.028 / 0.646 |
| shapes | digits | 0.005 / 0.009 | 8.145 / 0.519 | 0.011 / 0.013 | 8.150 / 0.544 |
| tree | reference | 0.009 / 0.028 | 21.079 / 6.503 | 0.554 / 0.380 | 21.466 / 6.423 |
| tree | digits | 0.006 / 0.017 | 16.417 / 1.637 | 0.063 / 0.053 | 16.259 / 1.599 |

* Running a step with neither, both take milliseconds; `nl` is behind
  on the two larger steps (shapes, tree: 9 and 28 ms against 4 and 9),
  where reading and preparing the `.core` file is most of its time.
  Measuring a step's exact cost, `nl` is level with newlang or ahead
  of it in all ten rows (tree, reference: 0.38 s against 0.55 s).
* With `--cost`, newlang's host makes the cost program again from the
  step at every start (as long as `newlang build`: 12 s for shapes, 23 s
  for tree), and `nl` reads the built `.cost.core`. The shapes and tree
  columns compare that, not two interpreters.

**One bound from the built cost file** (`test/bench2.zsh`):
`newlang eval FILE.cost.core X` against `nl eval FILE.cost.core X` on
one boundary X, so neither makes the cost program. The two bounds are
equal in all ten rows.

| program | model | bound (time, space) | newlang | nl | nl: read + prepare + run, ms |
|---|---|---|---|---|---|
| counter | reference | (279997, 8085) | 0.423 | 1.640 | 33 + 6 + 1600 |
| counter | digits | (63, 72) | 0.012 | 0.051 | 24 + 2 + 24 |
| gcd | reference | (155678, 6026) | 0.371 | 1.183 | 72 + 37 + 1107 |
| gcd | digits | (585, 84) | 0.033 | 0.068 | 39 + 12 + 14 |
| sumlist | reference | (18776, 268) | 0.069 | 0.198 | 39 + 13 + 143 |
| sumlist | digits | (452, 68) | 0.030 | 0.064 | 51 + 11 + 8 |
| shapes | reference | (7256, 425) | 0.649 | 0.536 | 155 + 279 + 127 |
| shapes | digits | (4265, 254) | 0.519 | 0.432 | 155 + 238 + 78 |
| tree | reference | (313514, 9446) | 1.840 | 3.225 | 267 + 552 + 2483 |
| tree | digits | (13583, 709) | 1.046 | 0.875 | 246 + 454 + 234 |

* Where the bound is a long loop (counter, gcd, sumlist and tree under
  the reference model), `nl` takes 1.8 to 3.9 times as long. On the
  plain loop `iter(add 2)` with 2*10^7 turns and no intrinsics it is
  1.17 s against 3.2 s; about half of `nl`'s time there is Bend's
  memory management (`perf`: 37% in `exec`).
* Where it is short, `nl` is level or a little ahead (shapes, tree under
  digits), and its time is reading the file (a cost file is a term of
  up to 7.6 million forms, 11,398 of them distinct) and preparing it.
* The worst case tried: gcd's bound at (2000, 1999), (36362025, 18038),
  75 s in newlang; the input file with it, 85.8 s against 288.4 s.

What runs in parallel: a step's bound and the step itself (measured or
not) are two tasks at once (`one` in `Main.bend`); `parity.sh` runs its
40 runs on all cores; `nl-proofs` checks its five files at once. What
does not: the turns of an `iter` each need the one before, and a pair's
two components are too small to pay for a task, so one step is one core.
(Running every pair's components as two tasks left the time unchanged:
1.20 s against 1.21 s.)
