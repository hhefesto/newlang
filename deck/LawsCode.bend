# The laws the deck shows, level by level, as they are written in
# bend-functor's examples/newtel/LAWS.bend (the flake's check `lawtext`
# finds every line of these in that file).

import Base

def order() -> String:
  "law new.le.sym:\n  for +p: N.Term\n  for +q: N.Term\n  for le: O.Le(~N.Term, ~V.V, ~V.V, ~X.mN, p, q)\n  O.Le(~N.Term, ~V.V, ~V.V, ~X.mN, q, p)\n\nlaw tel.le.sym:\n  for +p: T.F\n  for +q: T.F\n  for le: O.Le(~T.F, ~V.V, ~V.V, ~X.mT, p, q)\n  O.Le(~T.F, ~V.V, ~V.V, ~X.mT, q, p)"

def hom() -> String:
  "law new.id:\n  Fu.MId(~N.Term, ~V.V, ~X.mN, ~N.Id{})\n\nlaw new.then:\n  Fu.MComp(~N.Term, ~V.V, ~X.mN, ~(g => f => N.Then{f, g}))\n\nlaw tel.same:\n  Fu.MId(~T.F, ~V.V, ~X.mT, ~T.Same{})\n\nlaw tel.then:\n  Fu.MComp(~T.F, ~V.V, ~X.mT, ~(g => f => T.Then{f, g}))"

def functor() -> String:
  "law G.id:\n  Fu.KId(~T.F, ~N.Term, ~X.G, ~T.Same{}, ~N.Id{})\n\nlaw G.then:\n  Fu.KComp(~T.F, ~N.Term, ~X.G, ~(g => f => T.Then{f, g}), ~(g => f => N.Then{f, g}))\n\nlaw F.id:\n  for +w: Nat\n  {X.F(w, N.Id{}) == T.Same{} : T.F}\n\nlaw F.then:\n  for +w: Nat\n  for +f: N.Term\n  for +g: N.Term\n  {X.F(w, N.Then{f, g}) == T.Then{X.F(w, f), X.F(w, g)} : T.F}\n\nlaw G.mono:\n  for +p: T.F\n  for +q: T.F\n  for le: O.Le(~T.F, ~V.V, ~V.V, ~X.mT, p, q)\n  O.Le(~N.Term, ~V.V, ~V.V, ~X.mN, X.G(p), X.G(q))\n\nlaw G.refl:\n  for +p: T.F\n  for +q: T.F\n  for le: O.Le(~N.Term, ~V.V, ~V.V, ~X.mN, X.G(p), X.G(q))\n  O.Le(~T.F, ~V.V, ~V.V, ~X.mT, p, q)\n\nlaw G.twice:\n  for +p: T.F\n  {X.G(T.Twice{p}) == N.Then{X.G(p), X.G(p)} : N.Term}\n\nlaw G.same.text:\n  {X.G(T.Twice{T.Same{}}) == X.G(T.Then{T.Same{}, T.Same{}}) : N.Term}"

def squares() -> String:
  "law sq.G:\n  for +f: T.F\n  Q.Sq.at(~T.F, ~V.V, ~V.V, ~X.mT, ~N.Term, ~V.V, ~V.V, ~X.mN, ~X.G, ~V.idv, ~V.idv, f)\n\nlaw sq.G.cut:\n  for +w: Nat\n  for +f: T.F\n  for +x: V.V\n  {C.evalC(w, X.G(f), x) == T.mean(f, x) : V.V}\n\nlaw sq.F:\n  for +w: Nat\n  for +t: N.Term\n  for +x: V.V\n  {T.mean(X.F(w, t), x) == C.evalC(w, t, x) : V.V}\n\ndef SubSq(w: Nat) -> Type:\n  Q.Sq.at(~C.Fuelled, ~V.V, ~V.V, ~C.mU, ~T.F, ~V.V, ~V.V, ~X.mT, ~C.FF, ~V.idv, ~V.idv, C.At{w, L.sub()})\n\nlaw F.not.sq:\n  for +w: Nat\n  for s1: SubSq(w)\n  for s2: SubSq(w)\n  Empty"

def back() -> String:
  "law back.not.nose:\n  for +w: Nat\n  for e: {X.F(w, X.G(T.Twice{T.Same{}})) == T.Twice{T.Same{}} : T.F}\n  Empty\n\nlaw back.T:\n  for +w: Nat\n  for +f: T.F\n  O.Same(~T.F, ~V.V, ~V.V, ~X.mT, X.F(w, X.G(f)), f)\n\nlaw back.N:\n  for +w: Nat\n  for +t: N.Term\n  O.Same(~C.Fuelled, ~V.V, ~V.V, ~C.mF, C.At{w, X.G(X.F(w, t))}, C.At{w, t})"

def adj() -> String:
  "law adj.FG.l:\n  K.HomL(~C.Fuelled, ~T.F, ~(p => q => O.Le(~C.Fuelled, ~V.V, ~V.V, ~C.mF, p, q)), ~(p => q => O.Le(~T.F, ~V.V, ~V.V, ~X.mT, p, q)), ~C.FF, ~C.G0)\n\nlaw adj.FG.r:\n  K.HomR(~C.Fuelled, ~T.F, ~(p => q => O.Le(~C.Fuelled, ~V.V, ~V.V, ~C.mF, p, q)), ~(p => q => O.Le(~T.F, ~V.V, ~V.V, ~X.mT, p, q)), ~C.FF, ~C.G0)\n\nlaw adj.GF.l:\n  K.HomL(~T.F, ~C.Fuelled, ~(p => q => O.Le(~T.F, ~V.V, ~V.V, ~X.mT, p, q)), ~(p => q => O.Le(~C.Fuelled, ~V.V, ~V.V, ~C.mF, p, q)), ~C.G0, ~C.FF)\n\nlaw adj.GF.r:\n  K.HomR(~T.F, ~C.Fuelled, ~(p => q => O.Le(~T.F, ~V.V, ~V.V, ~X.mT, p, q)), ~(p => q => O.Le(~C.Fuelled, ~V.V, ~V.V, ~C.mF, p, q)), ~C.G0, ~C.FF)\n\nlaw unit.inv:\n  for +h: C.Fuelled\n  O.Le(~C.Fuelled, ~V.V, ~V.V, ~C.mF, C.G0(C.FF(h)), h)\n\nlaw counit.inv:\n  for +b: T.F\n  O.Le(~T.F, ~V.V, ~V.V, ~X.mT, b, C.FF(C.G0(b)))\n\ndef SubUnit(f: T.F) -> Type:\n  O.Le(~N.Term, ~V.V, ~V.V, ~X.mN, L.sub(), X.G(f))\n\ndef SubCounit(f: T.F) -> Type:\n  O.Le(~N.Term, ~V.V, ~V.V, ~X.mN, X.G(f), L.sub())\n\nlaw no.unit:\n  for +f: T.F\n  for u1: SubUnit(f)\n  for u2: SubUnit(f)\n  Empty\n\nlaw no.counit:\n  for +f: T.F\n  for c1: SubCounit(f)\n  for c2: SubCounit(f)\n  Empty"

def all() -> String:
  order() ++ "\n" ++ hom() ++ "\n" ++ functor() ++ "\n" ++ squares() ++ "\n" ++ back() ++ "\n" ++ adj() ++ "\n"
