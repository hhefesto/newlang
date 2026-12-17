# newlang, nl and telomare-laws, run on the same programs

Three of newlang's example programs written again in telomare-laws' own
language, and the same inputs through four runners: telomare-laws'
command (`telomare`, Bend, at 76ecb5b), newlang's interpreter and its
arena (GHC and C, at e676e31), and `nl`, newlang's core in Bend
(`../bend`). What is compared is speed, and the bound each gives for a
step before running it. The deck (`../deck`, slides 21 to 23) draws the
tables here as graphs.

```sh
nix build .#telomare                 # result/bin/telomare and result/bin/tlb
nix build .#checks.x86_64-linux.tel-parity -L    # the same answers, 39 of them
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
| `speed.tsv`, `bounds.tsv`, `ahead.tsv`, `counted.tsv` | the tables, as `bench.zsh` printed them on olimpo (16 cores) on 2026-12-17, best of 3, one run at a time. |

telomare-laws is a flake input of the root: the commit a6da84c of
hhefesto/stand-in-language (branch `telomare-laws-blind`), whose tree is
that of telomare-laws' 76ecb5b, a local repository. Beside this file it
is `./telomare-laws`, a link that is not committed.

## What the tables say

**Speed** (`speed.tsv`: a session of one input, the whole process).

- On small inputs all four take 3 to 7 ms: their start.
- telomare-laws' time grows with the numbers themselves, since the
  number n is n pairs: about 0.17 microseconds a unit. 1.67 s to add ten
  million, 0.47 s for the gcd of 1346269 and 832040, 1.62 s to sum ten
  thousand thousands. newlang holds integers and stays at 5 to 7 ms. On
  the counter the two cross between 10,000 and 100,000.
- `nl` stays with newlang when the library is native (the digits
  model's step). On the reference model's step, where nothing is native,
  it is slower than telomare-laws (2.85 s against 1.67 s to add ten
  million; summing a list: 0.71 s for 100 numbers, over 60 s for 1000).
  With the library native its time on a long list still grows faster
  than the list (17 ms for 1000 numbers, 1.15 s for 10,000).
- Not explained: newlang's interpreter did not sum 10,000 numbers in
  60 s (nor 3000 in 100 s, one run by hand), where it sums 1000 in
  4.5 ms and its arena sums 10,000 in 7 ms.

**Bounds** (`bounds.tsv`, `ahead.tsv`, `counted.tsv`).

- telomare-laws' bound is a function of the program's text and the
  input's size. Knowing it costs a process's start, 4 ms, then the time
  to read the input (0.48 s for ten million cells); the program is not
  run.
- For these programs it says little. `T.time` is about 10^11 steps
  whatever the input, which its constants (100 ns a step and 5 ms;
  32 bytes a cell and 8 MB) turn into 2.9 hours and 1.6 TB for the
  counter, 4.2 hours for gcd and 2.7 for sumlist, for runs of 3 ms to
  1.7 s. The loops are written `^ 32` and the bound counts all 2^32
  turns. With the loop written `^ 13` the counter is promised 25 to
  27 ms and takes 3 to 5, and its counted run goes through 33% to 73%
  of the bounded steps.
- `gcd-mod.tel`'s bound cannot be computed: it doubles at each of
  Euclid's turns (the bound reads sizes only, and cannot see that a
  remainder is smaller than its divisor), and at 32 turns `tlb` stops
  with `a Nat past the largest immediate 2^48-1`. `gcd.tel` is written
  as one loop that only moves cells for that reason.
- newlang's bound is a second program run on the input. It is close:
  the measured time is 80% to 98% of it in the 27 rows where both were
  had. Under the reference model, where a numeral costs its length, it
  is dear: 1 s to bound adding 10,000, 10 s for 100,000, over 60 s for
  a million, for a step that runs in 5 ms. Under the digits model
  newlang computes it in 14 to 52 ms up to a list of a hundred numbers.
- `nl` computes the same bounds in every row where both answered, 2 to
  4 times slower under the reference model; under digits its time grows
  with the numbers (6 s at a million) where newlang's does not.

## Limits

- Three small programs, each one loop on numbers or a list of numbers.
  Nothing here has trees or branching data, and nothing telomare-laws'
  `many` or `gpu` could split: it ran on one core.
- The programs are not translations by G or F (`../deck`, slides 5 to
  9): they are written by hand in each language, as one would write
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
