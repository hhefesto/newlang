# Three laws about newlang's prelude that newlang 6f9d830 does not accept
# (probe/: `newlang check` on L_mapLen, L_sumApp and L_appAssoc). Here
# they are stated about the same definitions (Prelude.bend) and proved by
# hand in PROOF.bend: the proof is a total recursive function, so its
# recursion is the induction. That is what dependent types would let a
# newlang programmer write when the automatic prover gives up.

import Base
import ./Prelude.bend as P

# newlang: "cannot prove: the postcondition of @L_mapLen.@law.mapLen must hold"
law map_length:
  for ~f: Nat -> Nat
  for xs: List<Nat>
  {P.len(~Nat, P.map(~Nat, ~Nat, ~f, xs)) == P.len(~Nat, xs) : Nat}

# newlang: "cannot prove: the postcondition of @L_sumApp.@law.sumApp must hold"
law sum_append:
  for +xs: List<&2, Nat>
  for +ys: List<&2, Nat>
  {P.sum(P.append(Nat, xs, ys)) == Nat.add(P.sum(xs), P.sum(ys)) : Nat}

# newlang cannot state it: "an equation needs one abstract interface
# parameter" (=== compares lists only through an interface)
law append_assoc:
  for xs: List<&2, Nat>
  for +ys: List<&2, Nat>
  for +zs: List<&2, Nat>
  {P.append(Nat, P.append(Nat, xs, ys), zs) == P.append(Nat, xs, P.append(Nat, ys, zs)) : List<&2, Nat>}
