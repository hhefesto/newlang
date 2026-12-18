# The measured laws, as measured

Measured on 2026-12-18 on olimpo: an AMD Ryzen 7 3700X, 8 cores with two
threads each (16 threads), shared with other work (load average 1.0 to
1.3 from it while this ran). Bend 2.0.39, as `flake.nix` pins it;
`impl/build.sh` built the two commands. `bend PROOF.bend --verdict`
printed `ALL PROOFS CHECK` on the code measured here.

How: `impl/measure.sh rows` runs every row of the README's table,
`impl/measure.sh cost` the counted runs, `impl/measure.sh session` M8 and
`impl/measure.sh laws` M9. Wall time is the whole process, the best of
ten, in ms; `ms` is what the judge prints, inside the process; memory is
GNU `time -f %M`, in kB. What these printed is kept as it was in
`impl/measured/rows.txt` and `impl/measured/cost.txt`.

| Law | Verdict |
|---|---|
| M1 the same answers | pass, 25 rows of 25 |
| M2 every row has a bound | pass, 25 of 25 |
| M3 the bound is close | pass on the 20 rows held to a ratio; `gcdmod` reported |
| M4 the bound is cheap | pass, 25 of 25 (`maptree`: 10 ms against a limit of 22.0) |
| M5 one core is fast | pass, 25 of 25 |
| M6 many cores are faster | **fail** on the ratio: 6.05 and 6.13, against 8. The other two parts pass. 8 is out of this machine's reach for these loops: see M6 |
| M7 bounds are real | pass, 25 of 25 |
| M8 a program in the world | pass |
| M9 laws are checked | pass: 4 accepted, 3 refused by name |

## The rows

The commands, for a row `P SIZES`:

    impl/bin/judge one   P SIZES +RTS --threads 1
    impl/bin/judge many  P SIZES +RTS --threads 16
    impl/bin/judge many  P SIZES +RTS --threads 1
    impl/bin/judge bound P SIZES +RTS --threads 1
    impl/bin/judge cost  P SIZES +RTS --threads 1

Columns: the answer of `one` on 1 thread and of `many` on 16; the bound
(steps, cells) and the counted cost (steps, cells); their two ratios;
`bound`'s ms and wall; `one`'s ms and wall; the wall of `many` on 16
threads and on 1; the peak memory of `one` on 1 thread and of `many` on
16.

| Row | one | many | bound | cost | steps ratio | cells ratio | bound ms | bound wall | one ms | one wall | many(16) wall | many(1) wall | one kB | many(16) kB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `counter 10` | 10 | 10 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.53 | 0 | 2.52 | 2.50 | 2.53 | 2476 | 2572 |
| `counter 100` | 100 | 100 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.54 | 0 | 2.53 | 2.54 | 2.55 | 2516 | 2556 |
| `counter 1000` | 1000 | 1000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.55 | 0 | 2.54 | 2.52 | 2.51 | 2572 | 2516 |
| `counter 10000` | 10000 | 10000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.82 | 0 | 2.52 | 2.52 | 2.53 | 2440 | 2552 |
| `counter 100000` | 100000 | 100000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.82 | 0 | 2.71 | 2.78 | 2.70 | 2516 | 2516 |
| `counter 1000000` | 1000000 | 1000000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.84 | 0 | 2.58 | 2.83 | 2.71 | 2516 | 2476 |
| `counter 10000000` | 10000000 | 10000000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.67 | 0 | 2.70 | 2.81 | 2.74 | 2508 | 2524 |
| `gcd 10` | 1 | 1 | 141, 33 | 141, 31 | 1.000 | 1.065 | 0 | 3.04 | 0 | 2.55 | 2.55 | 2.75 | 2504 | 2520 |
| `gcd 15` | 1 | 1 | 213, 33 | 201, 31 | 1.060 | 1.065 | 0 | 2.64 | 0 | 2.57 | 2.57 | 2.55 | 2572 | 2516 |
| `gcd 20` | 1 | 1 | 261, 33 | 261, 31 | 1.000 | 1.065 | 0 | 2.72 | 0 | 2.59 | 2.64 | 2.61 | 2516 | 2516 |
| `gcd 25` | 1 | 1 | 333, 33 | 321, 31 | 1.037 | 1.065 | 0 | 2.79 | 0 | 2.59 | 2.67 | 2.59 | 2572 | 2568 |
| `gcd 30` | 1 | 1 | 381, 33 | 381, 31 | 1.000 | 1.065 | 0 | 2.86 | 0 | 2.77 | 2.79 | 2.79 | 2584 | 2548 |
| `gcdmod 10` | 1 | 1 | 10617, 42 | 305, 34 | 34.810 | 1.235 | 0 | 2.84 | 0 | 2.72 | 2.67 | 2.85 | 2564 | 2560 |
| `gcdmod 15` | 1 | 1 | 192033, 42 | 455, 34 | 422.051 | 1.235 | 0 | 2.94 | 0 | 2.86 | 2.79 | 2.76 | 2532 | 2584 |
| `gcdmod 20` | 1 | 1 | 2692561, 42 | 605, 34 | 4450.514 | 1.235 | 1 | 2.72 | 0 | 2.80 | 2.90 | 2.77 | 2600 | 2496 |
| `gcdmod 25` | 1 | 1 | 39284233, 42 | 755, 34 | 52032.097 | 1.235 | 0 | 2.87 | 0 | 2.91 | 2.82 | 2.77 | 2480 | 2568 |
| `gcdmod 30` | 1 | 1 | 505368417, 42 | 905, 34 | 558418.140 | 1.235 | 0 | 2.85 | 0 | 2.81 | 2.96 | 2.94 | 2568 | 2532 |
| `sumlist 3` | 3000 | 3000 | 55, 27 | 55, 25 | 1.000 | 1.080 | 0 | 2.58 | 0 | 2.86 | 2.91 | 2.69 | 2568 | 2576 |
| `sumlist 10` | 10000 | 10000 | 153, 55 | 153, 53 | 1.000 | 1.038 | 1 | 2.81 | 0 | 2.70 | 2.78 | 2.88 | 2480 | 2444 |
| `sumlist 100` | 100000 | 100000 | 1413, 415 | 1413, 413 | 1.000 | 1.005 | 0 | 2.81 | 0 | 2.85 | 2.76 | 2.86 | 2532 | 2556 |
| `sumlist 1000` | 1000000 | 1000000 | 14013, 4015 | 14013, 4013 | 1.000 | 1.000 | 0 | 2.97 | 0 | 3.19 | 3.21 | 3.13 | 2516 | 2552 |
| `sumlist 10000` | 10000000 | 10000000 | 140013, 40015 | 140013, 40013 | 1.000 | 1.000 | 1 | 4.25 | 4 | 6.49 | 7.05 | 6.36 | 3428 | 3396 |
| `loop 20000000` | 40000000 | 40000000 | 160000007, 9 | 160000007, 9 | 1.000 | 1.000 | 0 | 2.82 | 66 | 69.24 | 70.23 | 69.62 | 2476 | 2532 |
| `maptree 12 10000` | 204820484095 | 204820484095 | 409657343, 65536 | 409657343, 65536 | 1.000 | 1.000 | 10 | 13.44 | 220 | 213.68 | 35.33 | 213.76 | 5108 | 5100 |
| `sumrange 12 10000` | 300139325440 | 300139325440 | 493539323, 65535 | 493539323, 65535 | 1.000 | 1.000 | 10 | 13.51 | 256 | 253.68 | 41.39 | 253.96 | 5432 | 5420 |

## M1. The same answers: pass

`judge one ... --threads 1` and `judge many ... --threads 16` print the
same `answer` line on all 25 rows, and it is the README's: N for
`counter N`, 1 for `gcd` and `gcdmod`, 1000 * N for `sumlist N`, 40000000
for `loop 20000000`, 204820484095 for `maptree 12 10000`, 300139325440
for `sumrange 12 10000`.

## M2. Every row has a bound: pass

`judge bound` prints `bound STEPS CELLS` on all 25 rows, `gcdmod`
included. None prints `no bound`.

## M3. The bound is close: pass

Bound over counted cost, steps and cells:

| Rows | steps ratio | to beat | cells ratio | to beat |
|---|---|---|---|---|
| `counter`, all seven | 1.000 | 1.020 to 1.098 | 1.000 | 1.356 to 1.462 |
| `gcd` 10, 15, 20, 25, 30 | 1.000, 1.060, 1.000, 1.037, 1.000 | 1.106 to 1.128 | 1.065 | 1.328 to 1.341 |
| `sumlist` 3, 10, 100, 1000, 10000 | 1.000 | 1.186 to 1.250 | 1.080, 1.038, 1.005, 1.000, 1.000 | 1.183 to 1.333 |
| `loop 20000000` | 1.000 | 1.25 | 1.000 | 1.25 |
| `maptree 12 10000` | 1.000 | 1.25 | 1.000 | 1.25 |
| `sumrange 12 10000` | 1.000 | 1.25 | 1.000 | 1.25 |

`gcdmod`, reported and not held: its steps ratio is 34.8, 422, 4451,
52032 and 558418 at K = 10 to 30, its cells ratio 1.235. The bound takes
the inner loop's fuel, the dividend, for its turns.

## M4. The bound is cheap, and ahead of the run: pass

- On the 23 rows of `counter`, `gcd`, `gcdmod`, `sumlist` and `loop`,
  `judge bound ... --threads 1` prints `ms 0`, or `ms 1` (`gcdmod 20`,
  `sumlist 10`, `sumlist 10000`; limit 2); its wall time is 2.53 to
  3.04 ms, and 4.25 ms on `sumlist 10000` (limit 5). Pass.
- Largest size over smallest, wall: `counter` +0.14 ms, `gcd` -0.18,
  `gcdmod` +0.01, `sumlist` +1.67 (limit 2: this is the judge making the
  list of 10000). Pass.
- `maptree 12 10000`: `bound` prints `ms 10`, `one` prints `ms 220`: a
  tenth is 22.0. Pass. (Ten more runs: `bound` 10 to 12, `one` 211 to
  222.)
- `sumrange 12 10000`: `bound` prints `ms 10`, `one` prints `ms 256`: a
  tenth is 25.6. Pass.

What changed since the first measure (22 ms on `maptree`): the run on
shapes (`impl/Bound.bend`) now shares. A `Both` whose halves run the same
term, each on a part of the datum (`Both{Then{Left, T}, Then{Right, T}}`,
a map over a tree), or one half the other after a step
(`Both{T, Then{y, T}}`, a range split in two), has that term run on shapes
once, on a shape that holds what each half sees; both halves use the one
answer. Whether two terms are the same is a comparison of their text. So
the 4096 leaves of `maptree 12` are run on shapes 12 times, not 4096. The
bound it finds is the same, to the step and the cell, on every row. The
laws `closed`, `ahead`, `time`, `space`, `flat`, `exact_time` and
`exact_space` are proved of this sharing analysis (`PROOF.bend`: the
lemmas from `eqT_ok` to `flat_bq`, and from `jn_pl` to `both_q`).

## M5. One core is fast: pass

`judge one ... --threads 1`, wall: 2.52 to 3.19 ms on the rows held to
5 ms; 6.49 ms on `sumlist 10000` (limit 6.8); 69.24 ms on
`loop 20000000` (limit 1170); 213.68 ms on `maptree 12 10000` (limit
3000); 253.68 ms on `sumrange 12 10000` (limit 3600).

## M6. Many cores are faster: the ratio fails, and cannot pass here

Accepted as unreachable on this machine (AMD Ryzen 7 3700X, 8 cores,
16 threads), for the reason below: it does at most 7.2 times the work of
one thread on these loops, so a ratio of 8 cannot be measured here. M6
stays failed; it is not weakened.

| Row | `one`, 1 thread | `many`, 16 threads | ratio (8 or more) | `many`, 1 thread (1.1 times `one` or less) |
|---|---|---|---|---|
| `maptree 12 10000` | 213.68 ms | 35.33 ms | **6.05, fail** | 213.76 ms, pass |
| `sumrange 12 10000` | 253.68 ms | 41.39 ms | **6.13, fail** | 253.96 ms, pass |

On the 23 chain rows `many` on 16 threads is within 1.1 times `one` on 1
thread plus 2 ms: the largest gap is `sumlist 10000`, 7.05 ms against
6.49 (limit 9.14). Pass.

Why 8 is out of reach on this machine. The work of these two rows is
4096 loops that run in registers. This machine has 8 cores; its other 8
threads are each core's second hardware thread, and for these loops a
second thread on a core adds nothing:

| Measure | Result |
|---|---|
| `judge one maptree 12 10000`, 1 copy pinned to one CPU | `ms 214` |
| 8 copies at once, one a core (CPUs 0 to 7) | `ms` 218 to 228 each (twice: 219 to 273) |
| 2 copies at once on the two threads of one core (CPUs 2 and 10) | `ms 428` and `429`: each half as fast |
| 16 copies at once, on all 16 CPUs | `ms` 429 to 477 each |

So the machine does at most 16 * 214 / 477 = 7.2 times the work of one
thread in the time of one, on this loop: 8 cores, a little slower each
when all run. `judge many` on 1, 2, 4, 8, 12 and 16 threads prints (best
of five) `ms` 209, 109, 59, 33, 32, 32 on `maptree` and 252, 129, 69,
39, 40, 38 on `sumrange`: 8 threads already reach what 16 do, 6.5 and
6.6 times one thread inside the process. Of the 32 ms, about 5 are not
split (`judge many maptree 12 1 +RTS --threads 16` prints `ms 5`: the
judge's term and input and the compiling of the term), and the 2.5 ms
that a process takes to start count in both walls. Even with nothing
unsplit the whole process would be at best 2.5 + 209 / 7.2 = 31.5 ms
against 213.7: a ratio of 6.8.

Bend's own code has the same ceiling: a balanced tree of 4096 parallel
calls, each leaf a loop of 300000 turns on a `Nat` (no newtel in it),
takes 287 to 294 ms on 1 thread, 40 to 45 on 8 and 40 to 44 on 16 here:
7.2 times. The README's ceiling of about 12 times was measured on work
whose second hardware threads help; these loops do not.

What was tried on the unsplit part: compiling the two halves of a big
`Both` side by side (a parallel call in `compile`) took about 1 ms off
`many maptree` on 16 threads (39.7 against 40.5 in that build), far from
what 8 would need; it is not kept.

## M7. Bounds are real: pass

- Wall of `judge one ... --threads 1` against 5 ms + 100 ns * STEPS: the
  chain rows are 2.52 to 3.19 ms (limit 5 ms and more); `sumlist 10000`
  6.49 ms (limit 19.0); `loop 20000000` 69.24 ms (limit 16005);
  `maptree` 213.68 ms (limit 40971); `sumrange` 253.68 ms (limit 49359).
- Peak memory against 8 MB + 64 bytes * CELLS, of `one` on 1 thread and
  of `many` on 16: 2440 to 2600 kB on the rows of up to 4015 cells (limit
  8000 kB and more); 3428 and 3396 kB on `sumlist 10000` (limit 10561);
  5108 and 5100 kB on `maptree` (limit 12194); 5432 and 5420 kB on
  `sumrange` (limit 12194).

## M8. A program in the world: pass

    impl/bin/newtel impl/examples/counter.nt < impl/examples/lines/counter.in
    impl/bin/newtel impl/examples/gcd.nt     < impl/examples/lines/gcd.in
    impl/bin/newtel impl/examples/sumlist.nt < impl/examples/lines/sumlist.in

and the same with `+RTS --threads 16`, and with `--bound`. The lines in
are the README's (`impl/examples/lines/*.in`), the lines out compared
with the README's (`*.out`):

| Program | Lines out | 16 threads | With `--bound`: the bound of each step (steps cells) | Wall, whole session |
|---|---|---|---|---|
| counter | `5 12 12 312 4312 4324 1004324`: the README's | the same | 11 8; 11 10; 11 9; 11 10; 11 10; 11 10; 11 10 | 2.83 ms |
| gcd | `21 1 5 5 12 0 1 1 1 1`: the README's | the same | 369 39; 201 39; 145 32; 145 36; 201 39; 61 32; 341 39; 397 39; 369 39; 481 39 | 2.98 ms |
| sumlist | `6 0 210 7 3000 5`: the README's | the same | 55 27; 13 15; 97 39; 55 23; 55 27; 27 19 | 2.82 ms |

Each of the three texts is built by `I.build`, so its step has a bound
(`bounded`, proved); `--bound` prints one before each step.

A number the command cannot hold: `printf '5\n281474976710656\n' |
impl/bin/newtel impl/examples/counter.nt` prints 5, then
`newtel: not a datum: write 12, (a, b) or [a, b, c], each number under
2^48` and ends with status 1. A sum past the limit
(`281474976710000` twice into the counter) ends with
`bend: a Nat past the largest immediate 2^48-1` and status 1, and no
answer. That stop comes early: a pair carries its nodes, so the counter's
(total, total) stops from a total of 2^47.

## M9. Laws are checked, not tried: pass

    impl/bin/newtel impl/examples/laws.nt --check
    impl/bin/newtel impl/examples/refused/sub-add.nt --check     (and the other two)

| Law | Text | Printed | Status |
|---|---|---|---|
| for every n: (n + 1) - 1 = n | `(law add-sub (n) (= (- (+ n 1) 1) n))` | `accepted` (the four in one text) | 0 |
| the sum of the empty list is 0 | `(law sum-nil () (= (sum []) 0))` | | |
| for every n: the sum of [n] is n | `(law sum-one (n) (= (sum [n]) n))` | | |
| for every xs: the length of xs with 1 added to each is the length of xs | `(law map-length (xs) (= (length (map xs x (+ x 1))) (length xs)))` | | |
| for every n: (n - 1) + 1 = n | `(law sub-add (n) (= (+ (- n 1) 1) n))` | `newtel: refused: law sub-add: not proved` | 1 |
| for every a and b: a - b = b - a | `(law sub-swap (a b) (= (- a b) (- b a)))` | `newtel: refused: law sub-swap: not proved` | 1 |
| for every xs: the sum of xs is 0 | `(law sum-zero (xs) (= (sum xs) 0))` | `newtel: refused: law sum-zero: not proved` | 1 |

No law is tried on examples: a law is accepted when rewriting makes its
two sides the same expression, and that this means the law holds for
every argument is the law `lawful`, proved in `PROOF.bend`.

## A note on speed and code layout

The speed of the register loops (`maptree`, `sumrange`) moves with where
the C compiler places them, not with what they do: adding the sharing
code to the run on shapes, which these runs never execute, made
`one maptree` take 250 ms instead of 213 until the constructors `Bin` and
`Path` of `Code` were moved to the end of the type. The C of the loop is
the same in both builds. The numbers above are of the build delivered.
