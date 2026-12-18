# The measured laws, as measured

Measured on 2026-12-18 on olimpo: an AMD Ryzen 7 3700X, 8 cores with two
threads each (16 threads), shared with other work (load average 0.8 to
1.4 from it while this ran). Bend 2.0.39, as `flake.nix` pins it;
`impl/build.sh` built the two commands.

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
| M4 the bound is cheap | pass on the 23 chain rows; of the two rows that split, `sumrange` passes and **`maptree` fails** (22 ms against a limit of 20.9) |
| M5 one core is fast | pass, 25 of 25 |
| M6 many cores are faster | **fail** on the ratio: 5.9 and 6.2, against 8. The other two parts pass |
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
| `counter 10` | 10 | 10 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.54 | 0 | 2.68 | 2.57 | 2.62 | 2548 | 2592 |
| `counter 100` | 100 | 100 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.54 | 0 | 2.53 | 2.55 | 2.56 | 2532 | 2532 |
| `counter 1000` | 1000 | 1000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.51 | 0 | 2.53 | 2.60 | 2.53 | 2584 | 2568 |
| `counter 10000` | 10000 | 10000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.77 | 0 | 2.62 | 2.76 | 2.68 | 2524 | 2588 |
| `counter 100000` | 100000 | 100000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.68 | 0 | 2.79 | 2.82 | 2.81 | 2576 | 2552 |
| `counter 1000000` | 1000000 | 1000000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.84 | 0 | 2.72 | 2.73 | 2.80 | 2476 | 2352 |
| `counter 10000000` | 10000000 | 10000000 | 5, 3 | 5, 3 | 1.000 | 1.000 | 0 | 2.74 | 0 | 2.77 | 2.84 | 2.88 | 2576 | 2524 |
| `gcd 10` | 1 | 1 | 141, 33 | 141, 31 | 1.000 | 1.065 | 0 | 2.76 | 0 | 2.74 | 2.70 | 2.70 | 2548 | 2532 |
| `gcd 15` | 1 | 1 | 213, 33 | 201, 31 | 1.060 | 1.065 | 0 | 2.82 | 0 | 2.75 | 2.78 | 2.82 | 2548 | 2600 |
| `gcd 20` | 1 | 1 | 261, 33 | 261, 31 | 1.000 | 1.065 | 0 | 2.80 | 0 | 2.85 | 2.81 | 2.58 | 2548 | 2604 |
| `gcd 25` | 1 | 1 | 333, 33 | 321, 31 | 1.037 | 1.065 | 0 | 2.83 | 0 | 2.65 | 2.69 | 2.77 | 2580 | 2492 |
| `gcd 30` | 1 | 1 | 381, 33 | 381, 31 | 1.000 | 1.065 | 0 | 2.82 | 0 | 2.64 | 2.82 | 2.72 | 2532 | 2524 |
| `gcdmod 10` | 1 | 1 | 10617, 42 | 305, 34 | 34.810 | 1.235 | 0 | 2.73 | 0 | 2.79 | 2.82 | 2.75 | 2440 | 2524 |
| `gcdmod 15` | 1 | 1 | 192033, 42 | 455, 34 | 422.051 | 1.235 | 0 | 2.71 | 0 | 2.75 | 2.77 | 2.70 | 2532 | 2604 |
| `gcdmod 20` | 1 | 1 | 2692561, 42 | 605, 34 | 4450.514 | 1.235 | 0 | 2.85 | 0 | 2.68 | 2.80 | 2.73 | 2484 | 2552 |
| `gcdmod 25` | 1 | 1 | 39284233, 42 | 755, 34 | 52032.097 | 1.235 | 0 | 2.63 | 0 | 2.70 | 2.90 | 2.78 | 2600 | 2548 |
| `gcdmod 30` | 1 | 1 | 505368417, 42 | 905, 34 | 558418.140 | 1.235 | 0 | 2.91 | 0 | 2.74 | 2.71 | 2.74 | 2528 | 2532 |
| `sumlist 3` | 3000 | 3000 | 55, 27 | 55, 25 | 1.000 | 1.080 | 0 | 2.76 | 0 | 2.70 | 2.83 | 2.67 | 2552 | 2588 |
| `sumlist 10` | 10000 | 10000 | 153, 55 | 153, 53 | 1.000 | 1.038 | 0 | 2.77 | 0 | 2.79 | 2.69 | 2.83 | 2580 | 2548 |
| `sumlist 100` | 100000 | 100000 | 1413, 415 | 1413, 413 | 1.000 | 1.005 | 0 | 2.70 | 0 | 2.77 | 2.79 | 2.69 | 2600 | 2536 |
| `sumlist 1000` | 1000000 | 1000000 | 14013, 4015 | 14013, 4013 | 1.000 | 1.000 | 0 | 2.78 | 0 | 3.06 | 3.11 | 3.00 | 2588 | 2532 |
| `sumlist 10000` | 10000000 | 10000000 | 140013, 40015 | 140013, 40013 | 1.000 | 1.000 | 1 | 3.98 | 3 | 6.12 | 7.09 | 6.37 | 3408 | 3428 |
| `loop 20000000` | 40000000 | 40000000 | 160000007, 9 | 160000007, 9 | 1.000 | 1.000 | 0 | 2.80 | 71 | 75.12 | 74.31 | 74.43 | 2604 | 2532 |
| `maptree 12 10000` | 204820484095 | 204820484095 | 409657343, 65536 | 409657343, 65536 | 1.000 | 1.000 | 22 | 26.27 | 209 | 213.15 | 35.97 | 213.08 | 5272 | 5240 |
| `sumrange 12 10000` | 300139325440 | 300139325440 | 493539323, 65535 | 493539323, 65535 | 1.000 | 1.000 | 23 | 25.70 | 255 | 254.13 | 40.88 | 256.22 | 5364 | 5548 |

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

## M4. The bound is cheap, and ahead of the run: 24 rows pass, one fails

- On the 23 rows of `counter`, `gcd`, `gcdmod`, `sumlist` and `loop`,
  `judge bound ... --threads 1` prints `ms 0`, but `ms 1` on
  `sumlist 10000` (limit 2); its wall time is 2.51 to 2.91 ms, and
  3.98 ms on `sumlist 10000` (limit 5). Pass.
- Largest size over smallest, wall: `counter` +0.20 ms, `gcd` +0.06,
  `gcdmod` +0.18, `sumlist` +1.22 (limit 2; this is the judge making the
  list of 10000). Pass.
- `sumrange 12 10000`: `bound` prints `ms 23`, `one` prints `ms 255`: a
  tenth is 25.5. Pass.
- `maptree 12 10000`: `bound` prints `ms 22`, `one` prints `ms 209`: a
  tenth is 20.9. **Fail**, by 1.1 ms. Over five more runs: 22 each
  time, against 208 to 214. Of the 22 ms, about 14 are the bound's
  analysis of the 4096 leaves, one by one, 4 the compiling of the bound's
  term and 2 its run.

## M5. One core is fast: pass

`judge one ... --threads 1`, wall: 2.53 to 3.06 ms on the rows held to
5 ms; 6.12 ms on `sumlist 10000` (limit 6.8); 75.12 ms on
`loop 20000000` (limit 1170); 213.15 ms on `maptree 12 10000` (limit
3000); 254.13 ms on `sumrange 12 10000` (limit 3600).

## M6. Many cores are faster: the ratio fails

| Row | `one`, 1 thread | `many`, 16 threads | ratio (8 or more) | `many`, 1 thread (1.1 times `one` or less) |
|---|---|---|---|---|
| `maptree 12 10000` | 213.15 ms | 35.97 ms | **5.93, fail** | 213.08 ms, pass |
| `sumrange 12 10000` | 254.13 ms | 40.88 ms | **6.22, fail** | 256.22 ms, pass |

On the 23 chain rows `many` on 16 threads is within 1.1 times `one` on 1
thread plus 2 ms: the largest gap is `sumlist 10000`, 7.09 ms against
6.12 (limit 8.73). Pass.

Why the ratio stops near 6: `judge many maptree 12 10000` prints ms 209,
109, 58, 38 and 35 on 1, 2, 4, 8 and 16 threads (the best of three each).
The machine has 8 cores; their second threads add little to these loops,
which run in registers. Of the 35 ms about 5 are not split
(`judge many maptree 12 1 +RTS --threads 16` prints `ms 5`): the judge
making the term and the input, and the compiling of the term, on one
thread. Other work held one to two of the 16 threads while this ran.

## M7. Bounds are real: pass

- Wall of `judge one ... --threads 1` against 5 ms + 100 ns * STEPS: the
  chain rows are 2.53 to 3.06 ms (limit 5 ms and more); `sumlist 10000`
  6.12 ms (limit 19.0); `loop 20000000` 75.12 ms (limit 16005);
  `maptree` 213.15 ms (limit 40971); `sumrange` 254.13 ms (limit 49359).
- Peak memory against 8 MB + 64 bytes * CELLS, of `one` on 1 thread and
  of `many` on 16: 2352 to 2604 kB on the rows of up to 4015 cells (limit
  8000 kB and more); 3408 and 3428 kB on `sumlist 10000` (limit 10561);
  5272 and 5240 kB on `maptree` (limit 12194); 5364 and 5548 kB on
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
| counter | `5 12 12 312 4312 4324 1004324`: the README's | the same | 11 8; 11 10; 11 9; 11 10; 11 10; 11 10; 11 10 | 2.71 ms |
| gcd | `21 1 5 5 12 0 1 1 1 1`: the README's | the same | 369 39; 201 39; 145 32; 145 36; 201 39; 61 32; 341 39; 397 39; 369 39; 481 39 | 2.81 ms |
| sumlist | `6 0 210 7 3000 5`: the README's | the same | 55 27; 13 15; 97 39; 55 23; 55 27; 27 19 | 2.78 ms |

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
