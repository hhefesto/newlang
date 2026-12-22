# The deck's animations, computed. Nothing a rewrite shows is written by
# hand: a frame is a step of the translation it shows (G: floor to newlang;
# F(w): newlang to the floor), taken on bend-squares' own copies of the two
# languages (bend-functor/examples/newtel), or a state of a program run by
# their own meanings (N.eval, T.mean). LAWS.bend says, for each animation,
# that its last frame is what the translation or the meaning answers.
# One rewrite is not computed: m.proof, at the end, shows a proof's lines
# as dependent/bend/PROOF.bend has them, with the goals its checker prints
# for each, copied.

import Base
import ./bend-deck/Doc.bend as D
import ./bend-functor/examples/newtel/Val.bend as V
import ./bend-functor/examples/newtel/New.bend as N
import ./bend-functor/examples/newtel/Tel.bend as T
import ./bend-functor/examples/newtel/Trans.bend as X
import ./bend-functor/examples/newtel/Cut.bend as C
import ./bend-functor/examples/newtel/Local.bend as L

# A text in parts
# ---------------

# A word; a form with one, two or three parts between its opening and its
# closing; what a step wrote; what the next step takes.
type Tx is Data:
  TWord{+s: String}
  TOne{+open: String, +a: Tx, +close: String}
  TTwo{+open: String, +a: Tx, +b: Tx, +close: String}
  TThree{+open: String, +a: Tx, +b: Tx, +c: Tx, +close: String}
  TNew{+t: Tx}
  TNext{+t: Tx}

# On one line, with no marks.
def tx.flat(t: Tx) -> String:
  match t:
    case TWord{s}:
      s
    case TOne{o, a, c}:
      o ++ tx.flat(a) ++ c
    case TTwo{o, a, b, c}:
      o ++ tx.flat(a) ++ ", " ++ tx.flat(b) ++ c
    case TThree{o, a, b, c, z}:
      o ++ tx.flat(a) ++ ", " ++ tx.flat(b) ++ ", " ++ tx.flat(c) ++ z
    case TNew{a}:
      tx.flat(a)
    case TNext{a}:
      tx.flat(a)

def mark(on: Bool, +m: String, +s: String) -> String:
  Bool.pick(String, on, m ++ s ++ m, s)

# A piece of text with bend-deck's marks: backticks around what a step
# wrote, ^ (inside them) around what the next takes.
def piece(+s: String, nw: Bool, nx: Bool) -> String:
  mark(nw, "`", mark(nx, "^", s))

# On one line, with its marks.
def tx.line(t: Tx, +nw: Bool, +nx: Bool) -> String:
  match t:
    case TWord{s}:
      piece(s, nw, nx)
    case TOne{o, a, c}:
      piece(o, nw, nx) ++ tx.line(a, nw, nx) ++ piece(c, nw, nx)
    case TTwo{o, a, b, c}:
      piece(o, nw, nx) ++ tx.line(a, nw, nx) ++ piece(", ", nw, nx) ++ tx.line(b, nw, nx) ++ piece(c, nw, nx)
    case TThree{o, a, b, c, z}:
      piece(o, nw, nx) ++ tx.line(a, nw, nx) ++ piece(", ", nw, nx) ++ tx.line(b, nw, nx) ++ piece(", ", nw, nx) ++ tx.line(c, nw, nx) ++ piece(z, nw, nx)
    case TNew{a}:
      tx.line(a, True{}, nx)
    case TNext{a}:
      tx.line(a, nw, True{})

def pad(n: Nat) -> String:
  match n:
    case 0n:
      ""
    case 1n+m:
      " " ++ pad(m)

# In lines of at most w characters, from column ind: a form that fits goes
# on one line; one that does not opens a line, has each part on lines of
# its own two columns in, and closes after its last part. suf follows it.
def tx.fits(t: Tx, +ind: Nat, suf: String, +w: Nat) -> Bool:
  Nat.is_le(Nat.add(ind, Nat.add(String.length(tx.flat(t)), String.length(D.mo.plain(suf)))), w)

def tx.lay(+t: Tx, +ind: Nat, +suf: String, +nw: Bool, +nx: Bool, +w: Nat) -> List<&2, String>:
  match t:
    case TWord{s}:
      [pad(ind) ++ piece(s, nw, nx) ++ suf]
    case TOne{o, a, c}:
      Bool.pick(List<&2, String>, tx.fits(t, ind, suf, w),
        [pad(ind) ++ tx.line(t, nw, nx) ++ suf],
        (pad(ind) ++ piece(o, nw, nx)) <> tx.lay(a, 2n+ind, piece(c, nw, nx) ++ suf, nw, nx, w))
    case TTwo{o, a, b, c}:
      Bool.pick(List<&2, String>, tx.fits(t, ind, suf, w),
        [pad(ind) ++ tx.line(t, nw, nx) ++ suf],
        (pad(ind) ++ piece(o, nw, nx)) <> List.append(&2, String,
          tx.lay(a, 2n+ind, piece(",", nw, nx), nw, nx, w),
          tx.lay(b, 2n+ind, piece(c, nw, nx) ++ suf, nw, nx, w)))
    case TThree{o, a, b, c, z}:
      Bool.pick(List<&2, String>, tx.fits(t, ind, suf, w),
        [pad(ind) ++ tx.line(t, nw, nx) ++ suf],
        (pad(ind) ++ piece(o, nw, nx)) <> List.append(&2, String,
          tx.lay(a, 2n+ind, piece(",", nw, nx), nw, nx, w),
          List.append(&2, String,
            tx.lay(b, 2n+ind, piece(",", nw, nx), nw, nx, w),
            tx.lay(c, 2n+ind, piece(z, nw, nx) ++ suf, nw, nx, w))))
    case TNew{a}:
      tx.lay(a, ind, suf, True{}, nx, w)
    case TNext{a}:
      tx.lay(a, ind, suf, nw, True{}, w)

# The width the deck's rewrites are laid out in, in characters.
def width() -> Nat:
  58n

def lay(t: Tx) -> List<&2, String>:
  tx.lay(t, 0n, "", False{}, False{}, width())

# The two languages' programs, as text
# ------------------------------------

def t.tx(f: T.F) -> Tx:
  match f:
    case T.Same{}:
      TWord{"Same"}
    case T.Drop{}:
      TWord{"Drop"}
    case T.Both{p, q}:
      TTwo{"Both{", t.tx(p), t.tx(q), "}"}
    case T.Left{}:
      TWord{"Left"}
    case T.Right{}:
      TWord{"Right"}
    case T.Then{p, q}:
      TTwo{"Then{", t.tx(p), t.tx(q), "}"}
    case T.If{t, p, q}:
      TThree{"If{", t.tx(t), t.tx(p), t.tx(q), "}"}
    case T.Twice{p}:
      TOne{"Twice{", t.tx(p), "}"}

def n.tx(t: N.Term) -> Tx:
  match t:
    case N.Id{}:
      TWord{"Id"}
    case N.Drop{}:
      TWord{"Drop"}
    case N.Fst{}:
      TWord{"Fst"}
    case N.Snd{}:
      TWord{"Snd"}
    case N.Both{f, g}:
      TTwo{"Both{", n.tx(f), n.tx(g), "}"}
    case N.Then{f, g}:
      TTwo{"Then{", n.tx(f), n.tx(g), "}"}
    case N.Iter{f}:
      TOne{"Iter{", n.tx(f), "}"}

def t.show(f: T.F) -> String:
  tx.flat(t.tx(f))

def n.show(t: N.Term) -> String:
  tx.flat(n.tx(t))

# How many forms a program's text has.
def t.size(f: T.F) -> Nat:
  match f:
    case T.Same{}:
      1n
    case T.Drop{}:
      1n
    case T.Both{p, q}:
      1n+Nat.add(t.size(p), t.size(q))
    case T.Left{}:
      1n
    case T.Right{}:
      1n
    case T.Then{p, q}:
      1n+Nat.add(t.size(p), t.size(q))
    case T.If{t, p, q}:
      1n+Nat.add(t.size(t), Nat.add(t.size(p), t.size(q)))
    case T.Twice{p}:
      1n+t.size(p)

def n.size(t: N.Term) -> Nat:
  match t:
    case N.Id{}:
      1n
    case N.Drop{}:
      1n
    case N.Fst{}:
      1n
    case N.Snd{}:
      1n
    case N.Both{f, g}:
      1n+Nat.add(n.size(f), n.size(g))
    case N.Then{f, g}:
      1n+Nat.add(n.size(f), n.size(g))
    case N.Iter{f}:
      1n+n.size(f)

# What a step says
# ----------------

def strs.put(has: Bool, +x: String, rest: List<&2, String>) -> List<&2, String>:
  match has:
    case True{}:
      rest
    case False{}:
      x <> rest

# Each sentence once, in the order they first come.
def strs.once(xs: List<&2, String>, +seen: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      strs.put(D.strs.has(x, seen), x, strs.once(rest, x <> seen))

def says(xs: List<&2, String>) -> String:
  String.join(strs.once(xs, []), " ")

# G, a layer at a time
# --------------------

# A floor program on its way through G: newlang's forms, with G(f) where a
# floor program f is still to be translated, cond where newlang's derived
# branch is still to be unfolded, and what the last step wrote, with the
# step's sentence.
type GM is Data:
  GId{}
  GDrop{}
  GFst{}
  GSnd{}
  GBoth{+a: GM, +b: GM}
  GThen{+a: GM, +b: GM}
  GIter{+a: GM}
  GTodo{+f: T.F}
  GCond{+t: GM, +a: GM, +b: GM}
  GFresh{+why: String, +m: GM}

def say.g.leaf() -> String:
  "The forms the two languages share go to themselves, under newlang's names: `Same` is `Id`, `Left` is `Fst`, `Right` is `Snd`."

def say.g.keep() -> String:
  "`Both` and `Then` are in both languages: G keeps them and goes inside."

def say.g.branch() -> String:
  "newlang has no `If`. G writes `cond`, a branch newlang derives, with the arms swapped: `cond` takes its first arm on the atom, `If` on a pair."

def say.g.cond() -> String:
  "`cond` is not a form either. It unfolds into three `Iter`s: a test that is idle after one turn, and two arms that turn once or not at all."

def say.g.twice() -> String:
  "newlang has no `Twice`. G writes the body twice, under a `Then`: every `Twice` doubles the text."

# One layer of G (Trans.bend's G, its calls on the parts left as G(...)).
def gm.out(f: T.F) -> GM:
  match f:
    case T.Same{}:
      GFresh{say.g.leaf(), GId{}}
    case T.Drop{}:
      GFresh{say.g.leaf(), GDrop{}}
    case T.Both{p, q}:
      GFresh{say.g.keep(), GBoth{GTodo{p}, GTodo{q}}}
    case T.Left{}:
      GFresh{say.g.leaf(), GFst{}}
    case T.Right{}:
      GFresh{say.g.leaf(), GSnd{}}
    case T.Then{p, q}:
      GFresh{say.g.keep(), GThen{GTodo{p}, GTodo{q}}}
    case T.If{t, p, q}:
      GFresh{say.g.branch(), GCond{GTodo{t}, GTodo{q}, GTodo{p}}}
    case T.Twice{+p}:
      GFresh{say.g.twice(), GThen{GTodo{p}, GTodo{p}}}

# New.bend's cond, on programs still on their way.
def gm.one() -> GM:
  GBoth{GDrop{}, GDrop{}}

def gm.test(p: GM) -> GM:
  GThen{GBoth{p, gm.one()}, GIter{GDrop{}}}

def gm.arms(a: GM, b: GM) -> GM:
  GThen{GIter{GBoth{GDrop{}, GThen{GSnd{}, a}}}, GIter{b}}

def gm.cond(p: GM, a: GM, b: GM) -> GM:
  GThen{GBoth{gm.test(p), GBoth{gm.one(), GId{}}}, gm.arms(a, b)}

# A step: every G(...) gives its layer and every cond unfolds, all at once
# (what a step writes waits for the next).
def gm.step(m: GM) -> GM:
  match m:
    case GId{}:
      GId{}
    case GDrop{}:
      GDrop{}
    case GFst{}:
      GFst{}
    case GSnd{}:
      GSnd{}
    case GBoth{a, b}:
      GBoth{gm.step(a), gm.step(b)}
    case GThen{a, b}:
      GThen{gm.step(a), gm.step(b)}
    case GIter{a}:
      GIter{gm.step(a)}
    case GTodo{f}:
      gm.out(f)
    case GCond{t, a, b}:
      GFresh{say.g.cond(), gm.cond(t, a, b)}
    case GFresh{w, a}:
      gm.step(a)

# The step's marks taken off.
def gm.strip(m: GM) -> GM:
  match m:
    case GId{}:
      GId{}
    case GDrop{}:
      GDrop{}
    case GFst{}:
      GFst{}
    case GSnd{}:
      GSnd{}
    case GBoth{a, b}:
      GBoth{gm.strip(a), gm.strip(b)}
    case GThen{a, b}:
      GThen{gm.strip(a), gm.strip(b)}
    case GIter{a}:
      GIter{gm.strip(a)}
    case GTodo{f}:
      GTodo{f}
    case GCond{t, a, b}:
      GCond{gm.strip(t), gm.strip(a), gm.strip(b)}
    case GFresh{w, a}:
      gm.strip(a)

# How much is still to be done: the G(...)s and the conds.
def gm.rest(m: GM) -> Nat:
  match m:
    case GId{}:
      0n
    case GDrop{}:
      0n
    case GFst{}:
      0n
    case GSnd{}:
      0n
    case GBoth{a, b}:
      Nat.add(gm.rest(a), gm.rest(b))
    case GThen{a, b}:
      Nat.add(gm.rest(a), gm.rest(b))
    case GIter{a}:
      gm.rest(a)
    case GTodo{f}:
      1n
    case GCond{t, a, b}:
      1n+Nat.add(gm.rest(t), Nat.add(gm.rest(a), gm.rest(b)))
    case GFresh{w, a}:
      gm.rest(a)

# The newlang program it stands for: every G(f) is Trans.bend's G of f,
# every cond New.bend's.
def gm.fin(m: GM) -> N.Term:
  match m:
    case GId{}:
      N.Id{}
    case GDrop{}:
      N.Drop{}
    case GFst{}:
      N.Fst{}
    case GSnd{}:
      N.Snd{}
    case GBoth{a, b}:
      N.Both{gm.fin(a), gm.fin(b)}
    case GThen{a, b}:
      N.Then{gm.fin(a), gm.fin(b)}
    case GIter{a}:
      N.Iter{gm.fin(a)}
    case GTodo{f}:
      X.G(f)
    case GCond{t, a, b}:
      N.cond(gm.fin(t), gm.fin(a), gm.fin(b))
    case GFresh{w, a}:
      gm.fin(a)

def gm.tx(m: GM) -> Tx:
  match m:
    case GId{}:
      TWord{"Id"}
    case GDrop{}:
      TWord{"Drop"}
    case GFst{}:
      TWord{"Fst"}
    case GSnd{}:
      TWord{"Snd"}
    case GBoth{a, b}:
      TTwo{"Both{", gm.tx(a), gm.tx(b), "}"}
    case GThen{a, b}:
      TTwo{"Then{", gm.tx(a), gm.tx(b), "}"}
    case GIter{a}:
      TOne{"Iter{", gm.tx(a), "}"}
    case GTodo{f}:
      TNext{TOne{"G(", t.tx(f), ")"}}
    case GCond{t, a, b}:
      TNext{TThree{"cond(", gm.tx(t), gm.tx(a), gm.tx(b), ")"}}
    case GFresh{w, a}:
      TNew{gm.tx(a)}

def gm.whys(m: GM) -> List<&2, String>:
  match m:
    case GId{}:
      []
    case GDrop{}:
      []
    case GFst{}:
      []
    case GSnd{}:
      []
    case GBoth{a, b}:
      List.append(&2, String, gm.whys(a), gm.whys(b))
    case GThen{a, b}:
      List.append(&2, String, gm.whys(a), gm.whys(b))
    case GIter{a}:
      gm.whys(a)
    case GTodo{f}:
      []
    case GCond{t, a, b}:
      List.append(&2, String, gm.whys(t), List.append(&2, String, gm.whys(a), gm.whys(b)))
    case GFresh{w, a}:
      w <> gm.whys(a)

# The sentence of a frame: its steps' sentences, and `done` when nothing
# is left to do.
def end.say(rest: Nat, +s: String, +done: String) -> String:
  match rest:
    case 0n:
      s ++ " " ++ done
    case 1n+r:
      s

def gm.turn(+m: GM, +done: String) -> D.Turn:
  D.Turn{lay(gm.tx(m)), end.say(gm.rest(m), says(gm.whys(m)), done)}

# The frames after the first: a step each, until nothing is left (at most
# k).
def gm.turns(k: Nat, +m: GM, +done: String) -> List<&2, D.Turn>:
  match k:
    case 0n:
      []
    case 1n+j:
      Bool.pick(List<&2, D.Turn>, Nat.is_le(gm.rest(m), 0n),
        [],
        gm.turn(gm.step(m), done) <> gm.turns(j, gm.strip(gm.step(m)), done))

# Where k steps leave it (a step with nothing left to do changes nothing).
def gm.end(k: Nat, +m: GM) -> GM:
  match k:
    case 0n:
      m
    case 1n+j:
      gm.end(j, gm.strip(gm.step(m)))

def g.done() -> String:
  "No `G(...)` is left: this is G's answer, and it means in newlang what the program meant in the floor (`sq.G`)."

# G on f, as an animation's turns: f under G, then a step a turn.
def g.turns(+f: T.F, +first: String, +done: String) -> List<&2, D.Turn>:
  D.Turn{lay(gm.tx(GTodo{f})), first} <> gm.turns(12n, GTodo{f}, done)

def g.end(f: T.F) -> GM:
  gm.end(12n, GTodo{f})

# F(w), a layer at a time
# -----------------------

# A newlang program on its way through F: the floor's forms, with F(w, t)
# where a newlang program t is still to be translated, and Trans.bend's
# step and tower where they are still to be unfolded.
type FM is Data:
  FSame{}
  FDrop{}
  FLeft{}
  FRight{}
  FBoth{+a: FM, +b: FM}
  FThen{+a: FM, +b: FM}
  FIf{+t: FM, +a: FM, +b: FM}
  FTwice{+a: FM}
  FTodo{+w: Nat, +t: N.Term}
  FStep{+b: FM}
  FTower{+n: Nat, +p: FM}
  FFresh{+why: String, +m: FM}

def say.f.leaf() -> String:
  "The forms the two languages share go to themselves, under the floor's names: `Id` is `Same`, `Fst` is `Left`, `Snd` is `Right`."

def say.f.keep() -> String:
  "`Both` and `Then` are in both languages: F keeps them and goes inside."

def say.f.iter() -> String:
  "The floor has no `Iter`. F(w) writes a loop: make the state (counter, s), run a tower of w `Twice`s over one guarded step, answer s."

def say.f.tower() -> String:
  "`tower(w, p)` is p under w `Twice`s: p runs 2^w times, a number the text fixes."

def say.f.step() -> String:
  "The guarded step: while the counter is a pair, take one off it and run the body on s; once it is the atom, do nothing."

# One layer of F (Trans.bend's F and loop).
def fm.out(+w: Nat, t: N.Term) -> FM:
  match t:
    case N.Id{}:
      FFresh{say.f.leaf(), FSame{}}
    case N.Drop{}:
      FFresh{say.f.leaf(), FDrop{}}
    case N.Fst{}:
      FFresh{say.f.leaf(), FLeft{}}
    case N.Snd{}:
      FFresh{say.f.leaf(), FRight{}}
    case N.Both{f, g}:
      FFresh{say.f.keep(), FBoth{FTodo{w, f}, FTodo{w, g}}}
    case N.Then{f, g}:
      FFresh{say.f.keep(), FThen{FTodo{w, f}, FTodo{w, g}}}
    case N.Iter{f}:
      FFresh{say.f.iter(), FThen{FBoth{FLeft{}, FRight{}}, FThen{FTower{w, FStep{FTodo{w, f}}}, FRight{}}}}

def fm.tower(n: Nat, p: FM) -> FM:
  match n:
    case 0n:
      p
    case 1n+m:
      FTwice{fm.tower(m, p)}

def fm.guard(b: FM) -> FM:
  FIf{FLeft{}, FBoth{FThen{FLeft{}, FRight{}}, FThen{FRight{}, b}}, FSame{}}

def fm.step(m: FM) -> FM:
  match m:
    case FSame{}:
      FSame{}
    case FDrop{}:
      FDrop{}
    case FLeft{}:
      FLeft{}
    case FRight{}:
      FRight{}
    case FBoth{a, b}:
      FBoth{fm.step(a), fm.step(b)}
    case FThen{a, b}:
      FThen{fm.step(a), fm.step(b)}
    case FIf{t, a, b}:
      FIf{fm.step(t), fm.step(a), fm.step(b)}
    case FTwice{a}:
      FTwice{fm.step(a)}
    case FTodo{w, t}:
      fm.out(w, t)
    case FStep{b}:
      FFresh{say.f.step(), fm.guard(b)}
    case FTower{n, p}:
      FFresh{say.f.tower(), fm.tower(n, p)}
    case FFresh{w, a}:
      fm.step(a)

def fm.strip(m: FM) -> FM:
  match m:
    case FSame{}:
      FSame{}
    case FDrop{}:
      FDrop{}
    case FLeft{}:
      FLeft{}
    case FRight{}:
      FRight{}
    case FBoth{a, b}:
      FBoth{fm.strip(a), fm.strip(b)}
    case FThen{a, b}:
      FThen{fm.strip(a), fm.strip(b)}
    case FIf{t, a, b}:
      FIf{fm.strip(t), fm.strip(a), fm.strip(b)}
    case FTwice{a}:
      FTwice{fm.strip(a)}
    case FTodo{w, t}:
      FTodo{w, t}
    case FStep{b}:
      FStep{fm.strip(b)}
    case FTower{n, p}:
      FTower{n, fm.strip(p)}
    case FFresh{w, a}:
      fm.strip(a)

def fm.rest(m: FM) -> Nat:
  match m:
    case FSame{}:
      0n
    case FDrop{}:
      0n
    case FLeft{}:
      0n
    case FRight{}:
      0n
    case FBoth{a, b}:
      Nat.add(fm.rest(a), fm.rest(b))
    case FThen{a, b}:
      Nat.add(fm.rest(a), fm.rest(b))
    case FIf{t, a, b}:
      Nat.add(fm.rest(t), Nat.add(fm.rest(a), fm.rest(b)))
    case FTwice{a}:
      fm.rest(a)
    case FTodo{w, t}:
      1n
    case FStep{b}:
      1n+fm.rest(b)
    case FTower{n, p}:
      1n+fm.rest(p)
    case FFresh{w, a}:
      fm.rest(a)

# The floor program it stands for: every F(w, t) is Trans.bend's F, every
# step and tower Trans.bend's.
def fm.fin(m: FM) -> T.F:
  match m:
    case FSame{}:
      T.Same{}
    case FDrop{}:
      T.Drop{}
    case FLeft{}:
      T.Left{}
    case FRight{}:
      T.Right{}
    case FBoth{a, b}:
      T.Both{fm.fin(a), fm.fin(b)}
    case FThen{a, b}:
      T.Then{fm.fin(a), fm.fin(b)}
    case FIf{t, a, b}:
      T.If{fm.fin(t), fm.fin(a), fm.fin(b)}
    case FTwice{a}:
      T.Twice{fm.fin(a)}
    case FTodo{w, t}:
      X.F(w, t)
    case FStep{b}:
      X.step(fm.fin(b))
    case FTower{n, p}:
      X.tower(n, fm.fin(p))
    case FFresh{w, a}:
      fm.fin(a)

def fm.tx(m: FM) -> Tx:
  match m:
    case FSame{}:
      TWord{"Same"}
    case FDrop{}:
      TWord{"Drop"}
    case FLeft{}:
      TWord{"Left"}
    case FRight{}:
      TWord{"Right"}
    case FBoth{a, b}:
      TTwo{"Both{", fm.tx(a), fm.tx(b), "}"}
    case FThen{a, b}:
      TTwo{"Then{", fm.tx(a), fm.tx(b), "}"}
    case FIf{t, a, b}:
      TThree{"If{", fm.tx(t), fm.tx(a), fm.tx(b), "}"}
    case FTwice{a}:
      TOne{"Twice{", fm.tx(a), "}"}
    case FTodo{w, t}:
      TNext{TOne{"F(" ++ Nat.show(w) ++ ", ", n.tx(t), ")"}}
    case FStep{b}:
      TNext{TOne{"step(", fm.tx(b), ")"}}
    case FTower{n, p}:
      TNext{TOne{"tower(" ++ Nat.show(n) ++ ", ", fm.tx(p), ")"}}
    case FFresh{w, a}:
      TNew{fm.tx(a)}

def fm.whys(m: FM) -> List<&2, String>:
  match m:
    case FSame{}:
      []
    case FDrop{}:
      []
    case FLeft{}:
      []
    case FRight{}:
      []
    case FBoth{a, b}:
      List.append(&2, String, fm.whys(a), fm.whys(b))
    case FThen{a, b}:
      List.append(&2, String, fm.whys(a), fm.whys(b))
    case FIf{t, a, b}:
      List.append(&2, String, fm.whys(t), List.append(&2, String, fm.whys(a), fm.whys(b)))
    case FTwice{a}:
      fm.whys(a)
    case FTodo{w, t}:
      []
    case FStep{b}:
      fm.whys(b)
    case FTower{n, p}:
      fm.whys(p)
    case FFresh{w, a}:
      w <> fm.whys(a)

def fm.turn(+m: FM, +done: String) -> D.Turn:
  D.Turn{lay(fm.tx(m)), end.say(fm.rest(m), says(fm.whys(m)), done)}

def fm.turns(k: Nat, +m: FM, +done: String) -> List<&2, D.Turn>:
  match k:
    case 0n:
      []
    case 1n+j:
      Bool.pick(List<&2, D.Turn>, Nat.is_le(fm.rest(m), 0n),
        [],
        fm.turn(fm.step(m), done) <> fm.turns(j, fm.strip(fm.step(m)), done))

def fm.end(k: Nat, +m: FM) -> FM:
  match k:
    case 0n:
      m
    case 1n+j:
      fm.end(j, fm.strip(fm.step(m)))

def f.done() -> String:
  "No `F(...)` is left: this is F(w)'s answer. It means what the newlang program means with every `Iter` stopped after 2^w turns (`sq.F`)."

# F(w) on t, as an animation's turns.
def f.turns(+w: Nat, +t: N.Term, +first: String, +done: String) -> List<&2, D.Turn>:
  D.Turn{lay(fm.tx(FTodo{w, t})), first} <> fm.turns(12n, FTodo{w, t}, done)

def f.end(w: Nat, t: N.Term) -> FM:
  fm.end(12n, FTodo{w, t})

# Values, as text
# ---------------

def num.next(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{n}:
      Some{1n+n}

# The unary number a value is (Local.bend's sp: the atom is 0, (atom, n) is
# n + 1), when it is one.
def v.num(v: V.V) -> Maybe<&2, Nat>:
  match v:
    case V.Atom{}:
      Some{0n}
    case V.Pair{a, b}:
      match a:
        case V.Atom{}:
          num.next(v.num(b))
        case V.Pair{c, d}:
          None{}

def v.pair(+a: String, +b: String) -> String:
  "(" ++ a ++ ", " ++ b ++ ")"

def v.show.or(m: Maybe<&2, Nat>, +other: String) -> String:
  match m:
    case None{}:
      other
    case Some{n}:
      Nat.show(n)

# A value: a number when it is one, or else a pair of values.
def v.show(+v: V.V) -> String:
  match v:
    case V.Atom{}:
      "0"
    case V.Pair{+a, +b}:
      v.show.or(v.num(V.Pair{a, b}), v.pair(v.show(a), v.show(b)))

# A state (counter, s), written as a pair.
def v.state(v: V.V) -> String:
  match v:
    case V.Atom{}:
      "0"
    case V.Pair{a, b}:
      v.pair(v.show(a), v.show(b))


# A state as a pair (counter, s), or a value as it is.
def v.as(pair: Bool, +v: V.V) -> String:
  Bool.pick(String, pair, v.state(v), v.show(v))

def v.kind(v: V.V) -> String:
  match v:
    case V.Atom{}:
      "the atom"
    case V.Pair{a, b}:
      "a pair"

# A run, line by line
# -------------------

# A line a step adds, and the step in a sentence.
type Row is Data:
  Row{+line: String, +says: String}

# A turn a row: the lines so far, and the new one as what the step wrote.
def grow(rows: List<&2, Row>, +seen: List<&2, String>) -> List<&2, D.Turn>:
  match rows:
    case Nil{}:
      []
    case Con{Row{+l, s}, rest}:
      D.Turn{List.append(&2, String, seen, ["`" ++ l ++ "`"]), s} <> grow(rest, List.append(&2, String, seen, [l]))

def grown(rows: List<&2, Row>) -> List<&2, D.Turn>:
  grow(rows, [])

# newlang's Iter{f} on a state (counter, s): New.bend's run, a turn at a
# time: while the counter is a pair (a, b), go on from (b, f(s)). The
# states it goes through (at most k turns).
def it.states(k: Nat, +f: N.Term, +x: V.V) -> List<&2, V.V>:
  match k:
    case 0n:
      [x]
    case 1n+j:
      match x:
        case V.Atom{}:
          [V.Atom{}]
        case V.Pair{c, +s}:
          match c:
            case V.Atom{}:
              [V.Pair{V.Atom{}, s}]
            case V.Pair{a, +b}:
              V.Pair{V.Pair{a, b}, s} <> it.states(j, f, V.Pair{b, N.eval(f, s)})

def it.end(k: Nat, +f: N.Term, +x: V.V) -> V.V:
  match k:
    case 0n:
      x
    case 1n+j:
      match x:
        case V.Atom{}:
          V.Atom{}
        case V.Pair{c, +s}:
          match c:
            case V.Atom{}:
              V.Pair{V.Atom{}, s}
            case V.Pair{a, +b}:
              it.end(j, f, V.Pair{b, N.eval(f, s)})

# A floor program p run again and again on d: d, p d, p (p d), ..., k runs
# (Cut.bend's stepsT, every state kept).
def tw.states(k: Nat, +p: T.F, +d: V.V) -> List<&2, V.V>:
  match k:
    case 0n:
      [d]
    case 1n+j:
      d <> tw.states(j, p, T.mean(p, d))

# A line a state after the first, numbered from i.
def rows.go(vs: List<&2, V.V>, +i: Nat, +n: String, +what: String, +say: String, +pair: Bool) -> List<&2, Row>:
  match vs:
    case Nil{}:
      []
    case Con{v, rest}:
      Row{"  -> " ++ v.as(pair, v) ++ "      " ++ what ++ " " ++ Nat.show(i) ++ n, say} <> rows.go(rest, 1n+i, n, what, say, pair)

def rows.of(vs: List<&2, V.V>, +first: String, +n: String, +what: String, +say: String, +pair: Bool) -> List<&2, Row>:
  match vs:
    case Nil{}:
      []
    case Con{v, rest}:
      Row{"  on " ++ v.as(pair, v), first} <> rows.go(rest, 1n, n, what, say, pair)

# The programs the deck runs and translates
# -----------------------------------------

# s to (atom, s): one more.
def n.succ() -> N.Term:
  N.Both{N.Drop{}, N.Id{}}

def t.succ() -> T.F:
  T.Both{T.Drop{}, T.Same{}}

# newlang's addition of unary numbers: one more, once for each pair down
# the counter.
def n.add() -> N.Term:
  N.Iter{n.succ()}

# The floor's "four more": one more, under two Twices.
def t.four() -> T.F:
  T.Twice{T.Twice{t.succ()}}

def at.three() -> V.V:
  V.Pair{L.sp(3n), L.sp(2n)}

def at.one() -> V.V:
  V.Pair{L.sp(1n), L.sp(2n)}

# A floor branch: where the input's a is a pair, its b; or else the atom.
def t.branch() -> T.F:
  T.If{T.Left{}, T.Right{}, T.Drop{}}

def t.thrice() -> T.F:
  T.Twice{T.Twice{T.Twice{T.Left{}}}}

def t.once() -> T.F:
  T.Twice{T.Left{}}

# The animations
# --------------

# Where the turns come from: newlang's Iter, on (3, 2).
def m.iter() -> List<&2, D.Turn>:
  grown(Row{n.show(n.add()), "newlang's only repetition is `Iter{f}`. It reads its input as a state (counter, s). Here f is `Both{Drop, Id}`: one more."}
    <> List.append(&2, Row,
      rows.of(it.states(8n, n.succ(), at.three()), "The input: the counter is 3 and s is 2.", "", "turn", "The counter is a pair: take one off it, and run f on s.", True{}),
      [Row{"  answers " ++ v.show(V.right(it.end(8n, n.succ(), at.three()))), "The counter is the atom: answer s. It took 3 turns because the input said 3; the text says nothing about how many."}]))

# Where the turns come from: the floor's Twice, on 2.
def m.twice() -> List<&2, D.Turn>:
  grown(Row{t.show(t.four()), "The floor's only repetition is `Twice{p}`: p, then p again. Two of them, one in the other, are 4 runs of p. Here p is `Both{Drop, Same}`: one more."}
    <> List.append(&2, Row,
      rows.of(tw.states(4n, t.succ(), L.sp(2n)), "The input: 2. No part of it is a counter.", " of 4", "run", "One more run of p. How many there are was fixed when the text was written.", False{}),
      [Row{"  answers " ++ v.show(T.mean(t.four(), L.sp(2n))), "4 runs because the text has 2 `Twice`s, whatever the input. To stop early, the body has to branch: `If`."}]))

# G on a branch.
def m.g.if() -> List<&2, D.Turn>:
  g.turns(t.branch(), "A floor program: where the input's a is a pair, its b; or else the atom. It goes through G, floor to newlang.", g.done())

# G on three Twices.
def m.g.twice() -> List<&2, D.Turn>:
  g.turns(t.thrice(), "A floor program: `Left`, 8 times, written with 3 `Twice`s. It goes through G, floor to newlang.",
    "No `G(...)` is left. 3 `Twice`s have become 8 copies of the body: n of them become 2^n.")

# F(2) on newlang's subtraction.
def m.f.iter() -> List<&2, D.Turn>:
  f.turns(2n, L.sub(), "newlang's subtraction of unary numbers, `Iter{Snd}`: take one off s for each pair down the counter. It goes through F(2), newlang to the floor at fuel 2.", f.done())

# What F(1)'s loop answers: two guarded steps, whatever the counter says.
def f1.add() -> T.F:
  X.F(1n, n.add())

def f1.step() -> T.F:
  X.step(X.F(1n, n.succ()))

def cut.rows(+x: V.V, +tail: String) -> List<&2, Row>:
  Row{"F(1, " ++ n.show(n.add()) ++ ")", "F(1) of newlang's addition: a guarded step under 1 `Twice`. That is 2 guarded steps, whatever the input."}
    <> List.append(&2, Row,
      rows.of(tw.states(2n, f1.step(), x), "The input, as the state (counter, s).", " of 2", "step", "A guarded step: one off the counter and one more on s while the counter is a pair, nothing once it is the atom.", True{}),
      [Row{"  answers " ++ v.show(T.mean(f1.add(), x)) ++ "      newlang answers " ++ v.show(N.eval(n.add(), x)), tail}])

def m.cut() -> List<&2, D.Turn>:
  List.append(&2, D.Turn,
    grown(cut.rows(at.one(), "The counter ran out first: the floor's answer is newlang's.")),
    grown(cut.rows(at.three(), "The steps ran out first: the floor stops 2 turns in, where newlang goes on. F(1)'s answer is newlang's cut at 2 turns (`sq.F`), not newlang's (`F.not.sq`).")))

# The way back: a Twice out through G and back through F(1).
def m.back() -> List<&2, D.Turn>:
  List.append(&2, D.Turn,
    g.turns(t.once(), "A floor program with a `Twice`. First out, through G.", "This is G's answer, a newlang program."),
    f.turns(1n, X.G(t.once()), "Now back, through F(1), newlang to the floor.",
      "A `Twice` went out and a `Then` came back: the same meaning (`back.T`), another text (`back.not.nose`)."))

# What the deck's tables compute
# ------------------------------

# How long G's answer is on `Left` under n Twices: a row for each n up to k.
def size.rows(k: Nat, +n: Nat) -> List<&2, List<&2, String>>:
  match k:
    case 0n:
      []
    case 1n+j:
      [Nat.show(n), Nat.show(t.size(X.tower(n, T.Left{}))), Nat.show(n.size(X.G(X.tower(n, T.Left{}))))] <> size.rows(j, 1n+n)

# A floor program against newlang's subtraction, at the two inputs its own
# text picks: r = need(f, 1), (r, r) and (r, r + 1).
def reach.row(+name: String, +f: T.F) -> List<&2, String>:
  [name, Nat.show(L.need(f, 1n)),
   v.kind(N.eval(L.sub(), L.A(L.need(f, 1n)))), v.kind(N.eval(L.sub(), L.B(L.need(f, 1n)))),
   v.kind(T.mean(f, L.A(L.need(f, 1n)))), v.kind(T.mean(f, L.B(L.need(f, 1n))))]

def reach.rows() -> List<&2, List<&2, String>>:
  [reach.row("`Right`", T.Right{}),
   reach.row("`F(0, Iter{Snd})`", X.F(0n, L.sub())),
   reach.row("`F(1, Iter{Snd})`", X.F(1n, L.sub())),
   reach.row("`F(2, Iter{Snd})`", X.F(2n, L.sub()))]

# What newlang's subtraction and F(w)'s answer for it say at (j, j), for
# each w up to 2: a row for each j from n, k of them.
def sub.at(+j: Nat) -> V.V:
  V.Pair{L.sp(j), L.sp(j)}

def cut.table(k: Nat, +j: Nat) -> List<&2, List<&2, String>>:
  match k:
    case 0n:
      []
    case 1n+i:
      ["(" ++ Nat.show(j) ++ ", " ++ Nat.show(j) ++ ")",
       v.show(N.eval(L.sub(), sub.at(j))),
       v.show(T.mean(X.F(0n, L.sub()), sub.at(j))),
       v.show(T.mean(X.F(1n, L.sub()), sub.at(j))),
       v.show(T.mean(X.F(2n, L.sub()), sub.at(j)))] <> cut.table(i, 1n+j)

# A proof, line by line
# ---------------------

# dependent/bend/PROOF.bend's `Laws.map_length`, a line at a time. The
# lines are that file's; what each step says is what the checker prints
# there for the goal (`?name` put in the line's place, bend 2.0.39, with
# `P.len(Nat, ...)` written len(...) and `Laws.map_length~f` written f):
# copied, not computed here.
def m.proof() -> List<&2, D.Turn>:
  grown([
    Row{"law map_length:  for ~f, for xs: {len(map(f, xs)) == len(xs) : Nat}", "The law, in LAWS.bend. newlang states the same law (`law mapLen f xs = length (map f xs) == length xs`) and its prover gives up on it: cannot prove."},
    Row{"def Laws.map_length(f, xs):", "In Bend a proof is a def of the law's name, and the law is its type. The checker's goal: {len(map(f, xs)) == len(xs) : Nat}, for any xs."},
    Row{"  match xs:", "Matching on xs splits the goal into one for each way a list is made."},
    Row{"    case Nil{}:", "Goal: {0n == 0n : Nat}. Both sides compute to 0."},
    Row{"      {==}", "Reflexivity: both sides are the same term."},
    Row{"    case h <> t:", "Goal: {1n+len(map(f, t)) == 1n+len(t) : Nat}. The head is gone; the tail is left."},
    Row{"      ih = Laws.map_length(~f, t)", "The call on the tail is the induction hypothesis, ih : {len(map(f, t)) == len(t) : Nat}. The checker allows it because t is smaller than xs: the recursion ends, so the induction is sound."},
    Row{"      Equal.cong(Nat, Nat, n => 1n+n, len(map(f, t)), len(t), ih)", "One more on both sides of ih is the goal. ALL PROOFS CHECK, and again with `--verdict`, BendTT's kernel, whose soundness is proved in Lean."}])

# newlang's examples/surface/ListLaws.surface on the branch ouro, a line
# at a time: the lemma mapLength and a law that cites it. newlang's
# checker prints no goals; what each step says is the rule it applies
# (its spec, 12.2, rules 4 and 6), written by hand. `newlang check`
# answers ok for this file at 6f9d830 and at ouro alike.
def m.lemma() -> List<&2, D.Turn>:
  grown([
    Row{"mapLength f xs ensures \\_ -> length (map f xs) == length xs", "A lemma is a function whose contract is the statement. The contract holds of the result `_`, which is not used: the lemma's value is True, and its code is never run."},
    Row{"mapLength _ [] = True", "The empty case: length (map f []) and length [] both unfold to 0, so the contract holds."},
    Row{"mapLength f (_:xs) = mapLength f xs", "The other case: length (map f (x:xs)) is 1 + length (map f xs). The recursive call is on the tail, which the termination check already accepts, so its contract may be assumed: length (map f xs) == length xs. Then both sides are 1 + length xs. This is the induction."},
    Row{"law mapLen f xs = let _ = mapLength f xs in length (map f xs) == length xs", "The law as written alone, `length (map f xs) == length xs`, is refused: the checker does not find the induction by itself. Citing the lemma gives the law its contract as a fact, even with the result thrown away. The law's postcondition is then that fact: ok. Change == length xs to == length xs + 1 and it is refused again."}])

# The proof of add_loop in proofs/bend/artifact/PROOF.bend on the branch
# ouro, a line at a time. The goals are what `bend --check-only` prints
# with `?name` put in the line's place (bend 2.0.39), with the compiler's
# loop body written t20 and Pair{Zero{}, Zero{}} written one: copied, not
# computed here.
def m.artifact() -> List<&2, D.Turn>:
  grown([
    Row{"law add_loop: for n, p: {run(Iter{t20}, n, (n, (one, p))) == (one, shift(n, p))}", "The law, about t20, the loop body of `add` as the compiler wrote it in Counter.bend. shift(n, p) puts one zero on p for each node on n's right spine: n trips of the loop."},
    Row{"def L.add_loop(n, p):", "A proof is a def of the law's name. The goal is the law, for any trees n and p."},
    Row{"  match n:", "Split on the fuel n: a leaf, or a pair."},
    Row{"    case S.Zero{}:", "Goal: {(one, p) == (one, p)}. With no fuel the loop returns its state."},
    Row{"      {==}", "Both sides are the same term."},
    Row{"    case S.Pair{a, b}:", "Goal: {run(Iter{t20}, b, (b, (one, (0, p)))) == (one, shift(b, (0, p)))}. The checker ran one trip of the compiled body itself: it put a zero on p."},
    Row{"      L.add_loop(b, S.Pair{S.Zero{}, p})", "That goal is the law again, for the smaller fuel b and the state (0, p): the recursive call is the induction hypothesis. ALL PROOFS CHECK, and again with `--verdict`, BendTT's kernel."}])
