# newlang, nl, newtel and telomare-laws, run on the same programs

Three of newlang's example programs written again in telomare-laws' own
language, and the same inputs through seven runners:

- telomare-laws' command (`telomare`, Bend, at 76ecb5b);
- newlang at 6f9d830 (GHC, C and x86-64): its interpreter, its arena,
  and the native executable `newlang compile` writes;
- newtel's command (`impl/bin/newtel`, Bend, the branch `newtel-laws` at
  e699ac5) on its implementer's own versions of the programs
  (`impl/examples/*.nt`);
- `nl`, newlang's core in Bend (`../bend`), with the library native and
  with nothing native.

What is compared is speed, and the bound each gives for a step before
running it. The deck (`../deck`, slides 6 and 7) draws the tables here as
graphs.

```sh
nix build .#telomare                 # result/bin/telomare and result/bin/tlb
nix build .#checks.x86_64-linux.tel-parity -L    # the same answers, 39 of them
# newtel's columns need NEWTEL and NEWTEL_EXAMPLES; the native column a C compiler on PATH
NEWTEL=.../newtel-laws/impl/bin/newtel NEWTEL_EXAMPLES=.../newtel-laws/impl/examples \
  zsh compare/bench.zsh NEWLANG NL result/bin/telomare result/bin/tlb   # the four tables
```

## What is here

| File | What it is |
|---|---|
| `counter.tel`, `gcd.tel`, `sumlist.tel` | newlang's `examples/counter.surface`, `gcd.surface` and `sumlist.surface`, in telomare-laws' language. Each is one loop written `^ 32`. `counter.tel` is telomare-laws' own `impl/examples/sum.tel`. |
| `gcd-mod.tel` | Euclid with a remainder loop inside Euclid's loop. Same answers; its bound cannot be computed (below). |
| `counter-short.tel` | `counter.tel` with its loop written `^ 13`, for numbers under 8192. |
| `Tlb.bend` | `tlb`: telomare-laws' `T.time` and `T.space` for each call of a session (`bound`), with the counted run `T.run` beside them (`count`), or without running the last call (`ahead`). It imports telomare-laws' `Spec.bend`, `impl/Telomare.bend` and `impl/Lang.bend`. |
| `parity.sh`, `inputs/` | the check: the five `.tel` files against newlang's interpreter and `nl`, answer by answer. |
| `bench.zsh` | the times and the bounds, written to the four tables. |
| `ouro.zsh` | newlang 6f9d830 against ouro (6f9d830 and ebea286, the branch `ouro`): `zsh ouro.zsh BASE OURO [REPS] [LIMIT] [build sessions]`, two newlang binaries. |
| `ouro-build.tsv`, `ouro.tsv` | as `ouro.zsh` printed them on olimpo on 2026-12-22 (reps 3, limit 60 s; the build table again under `nix shell nixpkgs#gcc` for the executables): each build's `--all-inputs` verdict and whether .core, .cost.core and the native executable are byte for byte the same (they are, for all twelve); and each session under `--max-time` 4e9 and 1e17, what bound it reports (certified or predicted), the measured time, the selection time and the session's wall time. |
| `speed.tsv`, `bounds.tsv`, `ahead.tsv`, `counted.tsv` | the tables, as `bench.zsh` printed them on olimpo (8 cores, 16 threads) on 2026-12-22, best of 3, one run at a time, newlang at 6f9d830 (those of 2026-12-17, newlang at e676e31, are in git at 19265c6; see the correction below). |

telomare-laws is a flake input of the root: the commit a6da84c of
hhefesto/stand-in-language (branch `telomare-laws-blind`), whose tree is
that of telomare-laws' 76ecb5b, a local repository. Beside this file it
is `./telomare-laws`, a link that is not committed.

## What the tables say (2026-12-22, newlang at 6f9d830)

Every row's answers are the same in every runner that answered in time
(`speed.tsv`, the column `answers`), and `nl` computes the same bounds
as newlang in every row where both answered (`bounds.tsv` has no
`DIFFER`).

**Speed** (`speed.tsv`: a session of one input, the whole process).

- **newlang's native executables:** 2.7 to 4.4 ms on all 17 sessions,
  their start included. They are the fastest runner on 15; newtel is on
  the other two, by 0.1 ms.
- **newtel:** 2.9 to 4.8 ms, and 20 ms to read and sum 10,000 numbers.
- **newlang's interpreter grows with its input:** 0.98 s to add ten
  million, 25 s to sum 1,000 numbers, and no answer in 60 s for 10,000.
- **newlang's arena** stays at 7 to 18 ms.
- **telomare-laws** grows with the numbers, about 0.18 microseconds a
  unit: 1.78 s to add ten million, 0.53 s for the gcd of 1346269 and
  832040, 1.77 s to sum ten thousand thousands.
- **`nl`:** 3.5 to 5.4 ms with the library native, except on long lists
  (18 ms for 1,000 numbers, 1.21 s for 10,000). With nothing native it
  is slower than telomare-laws: 2.9 s to add ten million.

**Bounds** (`bounds.tsv`, `ahead.tsv`, `counted.tsv`).

- **telomare-laws' bound:** a function of the program's text and the
  input's size. Knowing it costs 4 ms to 0.47 s, the process's start and
  the time to read the input; the program isn't run. For these programs
  it says little: 2.7 to 4.2 hours promised for runs of 3 ms to 1.8 s,
  since the loops are written `^ 32` and the bound counts all 2^32
  turns. Written `^ 13`, the counter's counted run goes through 33% to
  73% of the bounded steps.
- **newlang's predictor** follows the input and is close: the measured
  time is 80% to 98% of it in the 28 rows where both were had.
  - Under the digits model it takes 18 to 82 ms to compute, and 0.50 s
    for 10,000 numbers.
  - Under the reference model it is 3.4 to 4.1 times faster than at
    e676e31 on the rows that then took over a second: 0.30 s against
    1.03 to bound adding 10,000. It is still past 60 s for adding ten
    million, for the largest gcd and for lists of 100 numbers or more.
- **newlang's certificate** (new at 6f9d830, ec3c718: `stream` with
  `--max-time` or `--budget` proves a bound at start and skips the
  predictor): for counter under the reference model, time <= 468, 5,127,
  66,179, 780,218, 9,000,257, 106,000,309 and 1,180,000,348 from adding
  10 to adding ten million, 1.14 to 1.55 times the measured run, in
  about 13 microseconds (the `selection` line of `--measure`). At ten
  million, where the predictor gives nothing in 60 s, the whole session
  with its certificate takes 0.99 s. gcd and sumlist get none and fall
  back to the predictor. `build --proof-opt --all-inputs` prints a
  formula for counter, time <= 57 + 17D + 30L + 6LD in the boundary's
  logical size L; the host also runs a recurrence analysis and keeps the
  smaller bound (newlang's docs/optimization.md, "Skipping prediction
  with a time bound"). For gcd and sumlist both are inconclusive
  (`unbounded loop in cost program, loop body may grow magnitude
  multiplicatively`). Table: `certified.tsv`, from `zsh certified.zsh
  NEWLANG`. Correction: an earlier version of this file put L = 2n + 3
  into the formula by hand and called it 3.5 times the run; L counts
  logical nodes, not n, and the numbers above are newlang's own.
- **newtel's bound** comes with its session in 3 to 21 ms. Its
  closeness to the counted run is in newtel's own `impl/MEASURED.md`
  (its judge, 2026-12-18): exact, or within 6% in steps, on counter, gcd
  and sumlist.
- **ouro against 6f9d830** (`ouro.tsv`): the same builds, so the same
  runs. Where ouro's new certificate fits the budget it replaces the
  predictor, and the session reports a looser bound: counter under
  digits 2.5 to 199 006 times the run (6f9d830's predictor: 1.02 to
  1.10), gcd under digits 67 to 332 000 (1.11 to 1.13), sumlist with a
  budget of 1e17 26 million to 2.7 billion (1.18 to 1.21). Choosing is
  then faster (6 to 25 microseconds against 0.04 to 1.2 ms). Where it
  tries and fails, choosing is slower: gcd under reference 11 times at
  fib 10, 1.04 at 25; sumlist under digits up to 2.5 times.
- **`nl`'s predictor runs** are 1.7 times newlang's at the smallest
  inputs and hundreds of times at the largest, since it lacks the
  predictor's two native shortcuts.

## A correction: the tables of 2026-12-17

Until 2026-12-22, `best` took its command's input from a redirection of
the whole call (`guard KEY best CMD... < $i`):

- **What that did:** a command that reads fd 0 read the input in the
  first of the three runs. The other two saw an empty input, and "the
  best of three" was then the process's start.
- **Who was hit:** that was so for newlang's interpreter and arena.
  `nl` reads its input from a file argument, and telomare-laws read the
  whole input in every run (timed: 1.84, 1.85 and 1.82 s to add ten
  million), so their columns were not affected. The bound columns
  were not affected either: the boundary is an argument.
- **The check:** timed both ways on 2026-12-22, newlang's interpreter
  adding ten million took 1.003 s in the first run, then 6.5 ms and
  4.8 ms on the empty input.

So the 2026-12-17 tables' newlang_interpreter_s and newlang_arena_s
were the start, not the run (4.6 ms to add ten million), and what was
said from them is withdrawn:

- newlang's interpreter stays flat;
- telomare-laws and it cross between 10,000 and 100,000;
- the unexplained sumlist row: 1,000 numbers take 25 s, not 4.5 ms.

`best` now takes the input file as its first argument and redirects
each run itself.

## Limits

- Three small programs, each one loop on numbers or a list of numbers.
  Nothing here has trees or branching data, and nothing telomare-laws'
  `many` or `gpu` could split: it ran on one core.
- The programs are not translations by G or F (`../deck`, slides 3
  and 4): they are written by hand in each language, as one would write
  them. Only their answers are checked to agree, on the inputs in
  `inputs/` and the 17 timed sessions; nothing is proved about them.
- telomare's first answer, to its call on the atom, has no counterpart
  in newlang's host and is left out of every comparison.
- Seconds against seconds is not compared for the bounds: telomare-laws
  states constants and newlang does not.
- The times are wall times of whole processes on one machine, best of
  three; the smallest are the processes' starts. Nothing was timed side
  by side, because the times would disturb each other, so the bench
  uses one core at a time. The check (`parity.sh`) runs its five
  sessions at once, and the flake builds `telomare` and `tlb` at once.
- `bench.zsh` is zsh, not Bend: it only starts processes and reads a
  clock. In `bounds.tsv` and `speed.tsv` the first sumlist row was
  printed as size 1 by an earlier version of the script whose list of
  one number had three; the row is the list of three it ran, and is
  labelled so. The same version printed `n` for `none` in three cells of
  `bounds.tsv`; they are written `none`.
