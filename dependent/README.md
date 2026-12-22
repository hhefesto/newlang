# Dependent types in newlang: what is already there, and what it would take

An exploration, 2026-12-22, against newlang at 6f9d830 (sfultong/newlang
master). Nothing here changes newlang's compiler. `probe/` holds small
`.surface` files run through `newlang check`, and `bend/` holds three laws
that newlang does not accept, proved by hand in Bend.

## What newlang already has: refinements, not dependent types

newlang's types are inferred, Hindley–Milner style (rank-one
generalization, spec 9.6), and erased before Core. Beside them it has a
refinement layer (spec 9.1–9.5): `requires` and `ensures` clauses, domains
such as `Positive` and `NonEmpty a`, `assert`, Boolean laws quantified
over every argument, and equations (`===`) inside interfaces. A bounded
symbolic prover discharges all of these at compile time, and nothing is
left at run time.

That is enough to write length-indexed lists, with the index in contracts
instead of in the type. `probe/Vec.surface`:

```haskell
rep n x ensures \r -> length r == n
rep 0 _ = []
rep n x = x : rep (n - 1) x

vhead xs requires length xs > 0
vhead (x:_) = x

zipSame xs ys requires length xs == length ys
              ensures \r -> length r == length xs
zipSame [] [] = []
zipSame (x:xs) (y:ys) = (x, y) : zipSame xs ys

firstOf :: Nat -> Nat -> Nat
firstOf n x = vhead (rep (n + 1) x)

law zipLen n x y = length (zipSame (rep n x) (rep n y)) == n
```

| File | What it asks | `newlang check` |
|---|---|---|
| `Vec.surface` | the above: `rep`'s promise discharges `vhead`'s and `zipSame`'s requirements, and the law `zipLen` | `ok` |
| `Bad.surface` | `firstOf n x = vhead (rep n x)`: `rep n` may be empty | `cannot prove: the precondition of @Bad.vhead must hold` |
| `Bad2.surface` | `zipSame (rep n x) (rep (n + 1) y)`: lengths differ | `cannot prove: the precondition of @Bad2.zipSame must hold` |

So a dependent function in the refinement sense, whose result's property
depends on an argument's value, works today. Two things are missing even
here:

- **The index isn't in the type.** `newlang types` prints `rep : Nat ->
  a -> List a` and lists the contract separately. There is no `Vec n a`,
  no `(n : Nat) ->` binder, and no data type indexed by a value, such as a
  tree whose depth is in its type or `Fin n`.
- **A failed proof can't be finished by hand.** The prover is automatic
  and bounded (spec 9.4: "exhausted proof search rejects the claim").
  When it gives up, a programmer can only restate the claim or change the
  code. Running the true laws in `probe/L_*.surface` shows where that
  happens:

| Law (true) | `newlang check` |
|---|---|
| `length (reverse xs) == length xs` | `ok` |
| `length (take n xs) <= n` | `ok` |
| `length (map f xs) == length xs` | `cannot prove: the postcondition of @L_mapLen.@law.mapLen must hold` |
| `sum (append xs ys) == sum xs + sum ys` | `cannot prove: ... @law.sumApp must hold` |
| `append (append xs ys) zs === append xs (append ys zs)` | can't be stated: `an equation needs one abstract interface parameter` |
| `reverse (reverse xs) === xs` | can't be stated (the same message) |
| `reverse (append xs ys) === append (reverse ys) (reverse xs)` | can't be stated (the same message) |

`bend/` proves the first three that newlang refuses, about the same
definitions written again in Bend (`Prelude.bend`): `map_length`,
`sum_append` and `append_assoc`. Each proof is a total recursive function,
so its recursion is the induction (about 60 lines in all). `bend
PROOF.bend --verdict` prints `ALL PROOFS CHECK` with newlang's own
`proof-tools` (Bend 2.0.39 and its BendTT kernel), and each of three wrong
versions of the laws (`sum xs + sum xs`, `1 + length xs`, `ys` and `zs`
swapped) gives `SOME PROOFS FAIL`. Writing a proof when automation stops
is the main thing dependent types add.

## Beside Bend and Agda

The same things, asked of Bend 2.0.39 (`bend/`) and Agda 2.8.0.2
(`agda/`, no library, `--safe`). Two checks of the root flake run them:
`dependent-proofs` (Bend) and `dependent-agda` (Agda).

- **Vec with the index in the type.** `bend/Vec.bend` writes
  `Vec(A, n)` as a type computed from n (n pairs ending in `Unit`): a
  type is a term in Bend, and its guide shows no inductive families.
  `agda/Laws.agda` writes it as an inductive family `Vec A n`. Both
  accept `rep`, `vhead`, `zipSame` and `firstOf n x = vhead (rep (n +
  1) x)`, and both refuse the two wrong uses of `Bad.surface` and
  `Bad2.surface` (the checks build them by appending to a copy).
  In Agda, `zipLen` holds by `refl`: the length is in the type.
- **The three laws.** `agda/Laws.agda` proves `map-length`,
  `sum-append` (sum a left fold from 0, with the same two lemmas as
  Bend's, `go-append` and `go-shift`) and `append-assoc`, and refuses a
  wrong `sum xs + sum xs`.
- **What each checker refuses** (`probe/`, `bend/probe/`,
  `agda/probe/`):

| probe | newlang | Bend | Agda |
|---|---|---|---|
| a loop that never shrinks (`Loop`, `NonTerm`) | refused | refused | refused |
| mutual recursion (`Mutual`) | | refused | accepted |
| `Type : Type`, `Set : Set` (`TypeInType`) | | accepted | refused |
| a non-positive type (`Positivity`) | | accepted | refused |
| an erased argument used at run time (`Erased`) | | refused | refused (`--erasure`) |
| a value used twice (`Twice`, `Affine`, `Linear`) | accepted | refused | accepted: `@1` is an unknown attribute, ignored |

Bend's `Type : Type` and missing positivity check are by design: its
guide says live code and dead code (types, erased arguments,
equations) are checked apart, and BendTT's kernel, which `--verdict`
runs, has a proof in Lean that no accepted def has type `Empty`.

## Four ways to go further, smallest first

**A. Proofs as total functions, in the surface language** (refinement
reflection, as Liquid Haskell does it). Let a law take a body: a recursive
function whose cases are checked by the existing prover, with the
recursive call's postcondition, which is the induction hypothesis,
assumed.

```haskell
law sumApp xs ys = sum (append xs ys) == sum xs + sum ys
proof sumApp [] ys = ()
proof sumApp (x:xs) ys = sumApp xs ys    -- the hypothesis, used at the tail
```

- **What exists:** the termination checker already proves that such a
  function's recursion goes down, which makes it a valid induction
  (structural and measured descent, spec 11.2–11.3). The symbolic prover
  already checks each case with assumptions in scope. Erasure removes the
  proof before Core, so no cost program changes.
- **Cost:** syntax, a rule for using a lemma's postcondition at a call
  site (already done for `ensures`), and the same in the self-hosted
  compiler.
- **Recommended first.**

**B. Indices in signatures, as sugar over contracts.** Let a signature
name its index and say it with a refinement alias:

```haskell
type Vec n a = { xs : List a | length xs == n }
rep :: (n : Nat) -> a -> Vec n a
zipSame :: Vec n a -> Vec n b -> Vec n (a, b)
```

- **How it works:** it elaborates to the `requires`/`ensures` that
  `probe/Vec.surface` writes by hand, which newlang already proves. `n`
  ranges over values the prover can reason about (`Nat` and the measures
  it knows), not over types.
- **Cost:** the parser, the elaborator, and keeping the index when
  inferring a call's type (today the type is `List a` and the fact lives
  beside it).

**C. Full dependent types** (types as terms, Π and Σ, an equality type,
universes, computation in types). newlang is total, so evaluating types
terminates, and it erases all types before Core, so Core, the cost model
and the backends would not change. The price is the surface type checker:

- **Inference:** HM is replaced by bidirectional checking. Signatures
  become required wherever a type depends on a value, which goes against
  newlang's inferred style.
- **Interplay with existing machinery:** specialization (spec 10),
  interfaces with laws (9.10–9.16) and the refinement prover would need to
  work with it.
- **Self-hosting:** `self-host/` would have to implement all of it too.
  newlang's own AGENTS.md asks to count that complexity.
- **Not recommended now:** most of what it would buy is covered by A
  and B.

**D. Bend as the proof language** (what `bend/` here does by hand).
newlang already pins Bend 2.0.39 and checks 17 laws about a Bend model of
its core (`proofs/bend/`). `newlang export-bend` could write a module's
specialized, first-order definitions and its unproved laws as Bend, for a
programmer to prove there; a proof that checks would then be accepted
back. That gives dependent types' proofs without changing newlang's type
system. The price is a second language for proofs, and a translation
that would have to be trusted, or at least tested the way `nl`
(`../bend/`, newlang's core in Bend) is tested against newlang: 40 of
40 parity runs at 6f9d830, not a proof.

## Where cost comes in

newlang's own goal is bounds, and that is where a type index would pay
most:

- **The bound could live in the type:**
  `sumList :: (xs : List Nat) -> Nat ! time <= 5 * length xs + 3`. Today
  a build with `--all-inputs` proves a ceiling of that form for a whole
  step (counter: `time <= 57+17D+30L+6LD`). For gcd and sumlist it is
  inconclusive (`unbounded loop in cost program, loop body may grow
  magnitude multiplicatively`).
- **Per-function ceilings:** with B, those ceilings could be stated per
  function and checked by the same certifier, and a programmer could
  supply the missing fact the way A supplies a missing induction.

## Commands

    # newlang 6f9d830: nix build github:sfultong/newlang/6f9d830
    for f in probe/*.surface; do newlang check $f; done
    # newlang's proof tools: nix build .#proof-tools (from the repository root)
    cd bend && bend PROOF.bend --verdict    # ALL PROOFS CHECK
    cd agda && agda Laws.agda               # Agda 2.8.0.2
    nix build .#checks.x86_64-linux.dependent-proofs .#checks.x86_64-linux.dependent-agda
