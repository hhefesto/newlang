# The proofs of LAWS.bend, by induction. Nothing here is trusted: `bend
# PROOF.bend` checks every def, and `--verdict` again with BendTT's kernel.

import Base
import ./Prelude.bend as P
import ./LAWS.bend as Laws

def Laws.map_length(f, xs):
  match xs:
    case Nil{}:
      {==}
    case h <> t:
      ih = Laws.map_length(~f, t)
      Equal.cong(Nat, Nat, n => 1n+n, P.len(~Nat, P.map(~Nat, ~Nat, ~f, t)), P.len(~Nat, t), ih)

def Laws.append_assoc(xs, ys, zs):
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      %Laws.append_assoc(t, ys, zs) : {h <> P.append(Nat, P.append(Nat, t, ys), zs) == h <> _ : List<&2, Nat>}
      {==}

# a + 0 = a (Nat.add counts down its first argument)
def add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, add_zero(p))

def add_assoc(+x: Nat, +y: Nat, +z: Nat) -> {Nat.add(Nat.add(x, y), z) == Nat.add(x, Nat.add(y, z)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, y), z), Nat.add(p, Nat.add(y, z)), add_assoc(p, y, z))

# folding over xs ++ ys is folding over xs, then over ys
def go_append(xs: List<&2, Nat>, +a: Nat, +ys: List<&2, Nat>) -> {P.sum.go(P.append(Nat, xs, ys), a) == P.sum.go(ys, P.sum.go(xs, a)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case +h <> +t:
      go_append(t, Nat.add(a, h), ys)

# the accumulator comes out of the fold
def go_shift(ys: List<&2, Nat>, +a: Nat) -> {P.sum.go(ys, a) == Nat.add(a, P.sum.go(ys, 0n)) : Nat}:
  match ys:
    case Nil{}:
      Equal.sym(Nat, Nat.add(a, 0n), a, add_zero(a))
    case +h <> +t:
      Equal.trans(Nat, P.sum.go(t, Nat.add(a, h)), Nat.add(Nat.add(a, h), P.sum.go(t, 0n)), Nat.add(a, P.sum.go(t, h)),
        go_shift(t, Nat.add(a, h)),
        Equal.trans(Nat, Nat.add(Nat.add(a, h), P.sum.go(t, 0n)), Nat.add(a, Nat.add(h, P.sum.go(t, 0n))), Nat.add(a, P.sum.go(t, h)),
          add_assoc(a, h, P.sum.go(t, 0n)),
          Equal.cong(Nat, Nat, n => Nat.add(a, n), Nat.add(h, P.sum.go(t, 0n)), P.sum.go(t, h),
            Equal.sym(Nat, P.sum.go(t, h), Nat.add(h, P.sum.go(t, 0n)), go_shift(t, h)))))

def Laws.sum_append(xs, ys):
  Equal.trans(Nat, P.sum.go(P.append(Nat, xs, ys), 0n), P.sum.go(ys, P.sum.go(xs, 0n)), Nat.add(P.sum(xs), P.sum(ys)),
    go_append(xs, 0n, ys),
    go_shift(ys, P.sum.go(xs, 0n)))
