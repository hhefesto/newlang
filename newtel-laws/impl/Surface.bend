import Base
import ../Spec.bend as S
import ./Bound.bend as B
import ./Law.bend as W

# The surface language: a text is read into forms, and the forms into a
# step and laws. impl/GUIDE.md is its guide.

# Reading
# -------

type Tok is Data:
  TL{sq: Bool}
  TR{}
  TN{n: Nat}
  TS{s: String}

# A form: a name, a number, a row of forms in ( ), or a list of them in [ ].
type SX is Data:
  XSym{s: String}
  XNum{n: Nat}
  XEnd{}
  XCon{h: SX, t: SX}
  XRow{h: SX, t: SX}

type K is Data:
  KO{}
  KP{}
  KB{}
  KC{}
  KS{}
  KM{}
  KN{}

def pk(b: Bool, x: K, y: K) -> K:
  match b:
    case True{}:
      x
    case False{}:
      y

def kindu(+x: U32) -> K:
  pk(U32.is_eq(x, 40), KP{}, pk(U32.is_eq(x, 91), KB{}, pk(Bool.or(U32.is_eq(x, 41), U32.is_eq(x, 93)), KC{}, pk(Bool.or(Bool.or(U32.is_eq(x, 32), U32.is_eq(x, 44)), Bool.or(U32.is_eq(x, 9), U32.is_eq(x, 13))), KS{}, pk(U32.is_eq(x, 59), KM{}, pk(U32.is_eq(x, 10), KN{}, KO{}))))))

def kind(c: Char) -> K:
  kindu(Char.to_u32(c))

def wordk(r: Maybe<&2, Nat>, w: String) -> Tok:
  match r:
    case None{}:
      TS{w}
    case Some{n}:
      TN{n}

def word(+w: String) -> Tok:
  wordk(Nat.read(w), w)

def flush(acc: String, rest: List<&2, Tok>) -> List<&2, Tok>:
  match acc:
    case SNil{}:
      rest
    case SCon{c, t}:
      Con{word(String.reverse(SCon{c, t})), rest}

def nacc(cm: Bool, k: K, c: Char, acc: String) -> String:
  match cm:
    case True{}:
      ""
    case False{}:
      match k:
        case KO{}:
          SCon{c, acc}
        case _:
          ""

def ncm(k: K, cm: Bool) -> Bool:
  match k:
    case KN{}:
      False{}
    case KM{}:
      True{}
    case _:
      cm

def emit(cm: Bool, k: K, acc: String, rest: List<&2, Tok>) -> List<&2, Tok>:
  match cm:
    case True{}:
      rest
    case False{}:
      match k:
        case KO{}:
          rest
        case KP{}:
          flush(acc, Con{TL{False{}}, rest})
        case KB{}:
          flush(acc, Con{TL{True{}}, rest})
        case KC{}:
          flush(acc, Con{TR{}, rest})
        case _:
          flush(acc, rest)

# The words of a text. A comma is a space, and ; starts a comment.
def lex(s: String, +acc: String, +cm: Bool) -> List<&2, Tok>:
  match s:
    case SNil{}:
      flush(acc, [])
    case SCon{+c, t}:
      emit(cm, kind(c), acc, lex(t, nacc(cm, kind(c), c, acc), ncm(kind(c), cm)))

def rev(x: SX, acc: SX) -> SX:
  match x:
    case XCon{h, t}:
      rev(t, XCon{h, acc})
    case _:
      acc

type Fr is Data:
  Fr{sq: Bool, saved: SX}

def revr(x: SX, acc: SX) -> SX:
  match x:
    case XCon{h, t}:
      revr(t, XRow{h, acc})
    case _:
      acc

def close(sq: Bool, cur: SX) -> SX:
  match sq:
    case True{}:
      revr(cur, XEnd{})
    case False{}:
      rev(cur, XEnd{})

# The forms of a row of words.
def read(toks: List<&2, Tok>, cur: SX, stack: List<&2, Fr>) -> Result<&2, &2, String, SX>:
  match toks:
    case Nil{}:
      match stack:
        case Nil{}:
          Done{rev(cur, XEnd{})}
        case Con{fr, st}:
          Fail{"a ( or [ is not closed"}
    case Con{tk, t}:
      match tk:
        case TL{sq}:
          read(t, XEnd{}, Con{Fr{sq, cur}, stack})
        case TR{}:
          match stack:
            case Nil{}:
              Fail{"a ) or ] closes nothing"}
            case Con{fr, st}:
              match fr:
                case Fr{sq, saved}:
                  read(t, XCon{close(sq, cur), saved}, st)
        case TN{n}:
          read(t, XCon{XNum{n}, cur}, stack)
        case TS{s}:
          read(t, XCon{XSym{s}, cur}, stack)

def forms(text: String) -> Result<&2, &2, String, SX>:
  read(lex(text, "", False{}), XEnd{}, [])

# Names
# -----

# A name, and how its value is got from the datum the expression runs on.
type Bind is Data:
  Bind{name: String, path: S.T}

type CR is Data:
  Ok{t: S.T}
  Err{msg: String}

def issame(t: S.T) -> Bool:
  match t:
    case S.Same{}:
      True{}
    case _:
      False{}

def sq1(sa: Bool, sb: Bool, a: S.T, b: S.T) -> S.T:
  match sa:
    case True{}:
      b
    case False{}:
      match sb:
        case True{}:
          a
        case False{}:
          S.Then{a, b}

# a, then b.
def sq(+a: S.T, +b: S.T) -> S.T:
  sq1(issame(a), issame(b), a, b)

def lk(same: Bool, p: S.T, rest: CR) -> CR:
  match same:
    case True{}:
      Ok{p}
    case False{}:
      rest

def unkk(digit: Bool, x: String) -> CR:
  match digit:
    case True{}:
      Err{"the number " ++ x ++ " is past 2^48 - 1"}
    case False{}:
      Err{"unknown name " ++ x}

def unk(x: String) -> CR:
  match x:
    case SNil{}:
      Err{"unknown name"}
    case SCon{+c, t}:
      unkk(Char.is_digit(c), SCon{c, t})

def lookup(ctx: List<&2, Bind>, +x: String) -> CR:
  match ctx:
    case Nil{}:
      unk(x)
    case Con{b, rest}:
      match b:
        case Bind{n, p}:
          lk(String.eq(n, x), p, lookup(rest, x))

# The names of a pattern: a name, or (p q) for a pair; (p q r) is
# (p (q r)), and so on. A number in a pattern names nothing.
def binds(pat: SX, +path: S.T, ctx: List<&2, Bind>) -> List<&2, Bind>:
  match pat:
    case XSym{x}:
      Con{Bind{x, path}, ctx}
    case XNum{n}:
      ctx
    case XEnd{}:
      ctx
    case XRow{rh, rt}:
      ctx
    case XCon{a, +r}:
      match r:
        case XEnd{}:
          binds(a, path, ctx)
        case XCon{b, r2}:
          binds(a, sq(path, S.Left{}), binds(r, sq(path, S.Right{}), ctx))
        case XSym{x}:
          binds(a, path, ctx)
        case XNum{n}:
          binds(a, path, ctx)
        case XRow{rh, rt}:
          binds(a, path, ctx)

# The names, where their datum has become the half of a pair that dir
# takes.
def shift(ctx: List<&2, Bind>, +dir: S.T) -> List<&2, Bind>:
  match ctx:
    case Nil{}:
      []
    case Con{b, rest}:
      match b:
        case Bind{n, p}:
          Con{Bind{n, sq(dir, p)}, shift(rest, dir)}

# Expressions
# -----------

type Op is Data:
  OAdd{}
  OSub{}
  OMul{}
  ODiv{}
  OMod{}
  OLt{}
  OEq{}
  OBits{}
  ONodes{}
  OCells{}
  OPair{}
  OLeft{}
  ORight{}
  OIf{}
  OLet{}
  OSum{}
  OLen{}
  OMap{}
  OLoop{}
  ONone{}

def opi(same: Bool, x: Op, y: Op) -> Op:
  match same:
    case True{}:
      x
    case False{}:
      y

def opk(+op: String) -> Op:
  opi(String.eq(op, "+"), OAdd{}, opi(String.eq(op, "-"), OSub{}, opi(String.eq(op, "*"), OMul{}, opi(String.eq(op, "/"), ODiv{}, opi(String.eq(op, "%"), OMod{}, opi(String.eq(op, "<"), OLt{}, opi(String.eq(op, "="), OEq{}, opi(String.eq(op, "bits"), OBits{}, opi(String.eq(op, "nodes"), ONodes{}, opi(String.eq(op, "cells"), OCells{}, opi(String.eq(op, "pair"), OPair{}, opi(String.eq(op, "left"), OLeft{}, opi(String.eq(op, "right"), ORight{}, opi(String.eq(op, "if"), OIf{}, opi(String.eq(op, "let"), OLet{}, opi(String.eq(op, "sum"), OSum{}, opi(String.eq(op, "length"), OLen{}, opi(String.eq(op, "map"), OMap{}, opi(String.eq(op, "loop"), OLoop{}, ONone{})))))))))))))))))))

def fin1t(o: Op, +t: S.T) -> CR:
  match o:
    case OLeft{}:
      Ok{sq(t, S.Left{})}
    case ORight{}:
      Ok{sq(t, S.Right{})}
    case OBits{}:
      Ok{S.Then{t, S.Prim{S.Bits{}}}}
    case ONodes{}:
      Ok{S.Then{t, S.Prim{S.Nodes{}}}}
    case OCells{}:
      Ok{S.Then{t, S.Prim{S.Cells{}}}}
    case OSum{}:
      Ok{S.Then{t, W.sumt()}}
    case OLen{}:
      Ok{B.on(S.Add{}, t, S.Drop{})}
    case _:
      Err{"no such form of one part"}

def fin1(o: Op, a: CR) -> CR:
  match a:
    case Err{m}:
      Err{m}
    case Ok{t}:
      fin1t(o, t)

def fin2t(o: Op, a: S.T, b: S.T) -> CR:
  match o:
    case OAdd{}:
      Ok{B.on(S.Add{}, a, b)}
    case OSub{}:
      Ok{B.on(S.Sub{}, a, b)}
    case OMul{}:
      Ok{B.on(S.Mul{}, a, b)}
    case ODiv{}:
      Ok{S.Then{B.on(S.Div{}, a, b), S.Left{}}}
    case OMod{}:
      Ok{S.Then{B.on(S.Div{}, a, b), S.Right{}}}
    case OLt{}:
      Ok{B.on(S.Lt{}, a, b)}
    case OEq{}:
      Ok{B.on(S.Eq{}, a, b)}
    case OPair{}:
      Ok{S.Both{a, b}}
    case _:
      Err{"no such form of two parts"}

def fin2(o: Op, a: CR, b: CR) -> CR:
  match a:
    case Err{m}:
      Err{m}
    case Ok{t}:
      match b:
        case Err{m}:
          Err{m}
        case Ok{u}:
          fin2t(o, t, u)

def if3(c: CR, a: CR, b: CR) -> CR:
  match c:
    case Err{m}:
      Err{m}
    case Ok{tc}:
      match a:
        case Err{m}:
          Err{m}
        case Ok{ta}:
          match b:
            case Err{m}:
              Err{m}
            case Ok{tb}:
              Ok{S.If{tc, ta, tb}}

def let2(e: CR, body: CR) -> CR:
  match e:
    case Err{m}:
      Err{m}
    case Ok{te}:
      match body:
        case Err{m}:
          Err{m}
        case Ok{tb}:
          Ok{S.Then{S.Both{te, S.Same{}}, tb}}

def map2(l: CR, f: CR) -> CR:
  match l:
    case Err{m}:
      Err{m}
    case Ok{tl}:
      match f:
        case Err{m}:
          Err{m}
        case Ok{tf}:
          Ok{S.Then{tl, W.mapt(tf)}}

def fin3(o: Op, a: CR, b: CR, c: CR) -> CR:
  match o:
    case OIf{}:
      if3(a, b, c)
    case OLet{}:
      let2(b, c)
    case OMap{}:
      map2(a, c)
    case _:
      Err{"no such form of three parts"}

# A loop whose body names what is outside it: its state is (what is
# outside, the loop's own), and each turn hands the first half on.
def openloop(tf: S.T, ti: S.T, tb: S.T) -> S.T:
  S.Then{S.Both{tf, S.Both{S.Same{}, ti}}, S.Then{S.Iter{S.Then{S.Both{S.Left{}, tb}, S.Both{S.Then{S.Right{}, S.Left{}}, S.Both{S.Left{}, S.Then{S.Right{}, S.Right{}}}}}}, S.Right{}}}

# shut: the body, where it names its own state only; open: where it also
# names what is outside the loop.
def loop3(fuel: CR, init: CR, shut: CR, open: CR) -> CR:
  match fuel:
    case Err{m}:
      Err{m}
    case Ok{tf}:
      match init:
        case Err{m}:
          Err{m}
        case Ok{ti}:
          match shut:
            case Ok{tb}:
              Ok{S.Then{S.Both{tf, ti}, S.Iter{tb}}}
            case Err{m}:
              match open:
                case Err{m2}:
                  Err{m2}
                case Ok{tb}:
                  Ok{openloop(tf, ti, tb)}

def fin4(o: Op, a: CR, b: CR, d: CR, e: CR) -> CR:
  match o:
    case OLoop{}:
      loop3(a, b, d, e)
    case _:
      Err{"no such form of four parts"}

# What went wrong, and in which form.
def at(op: String, r: CR) -> CR:
  match r:
    case Ok{t}:
      Ok{t}
    case Err{m}:
      Err{op ++ ": " ++ m}

# The names the last part of a form of three sees.
def bc3(o: Op, ctx: List<&2, Bind>, a1: SX, a2: SX) -> List<&2, Bind>:
  match o:
    case OLet{}:
      binds(a1, S.Left{}, shift(ctx, S.Right{}))
    case OMap{}:
      binds(a2, S.Same{}, [])
    case _:
      ctx

# The term of an expression: from the datum its names are read off, to
# what it answers. (aslist: the form is a row, and makes a list.)
def cx(sx: SX, +ctx: List<&2, Bind>) -> CR:
  match sx:
    case XSym{x}:
      lookup(ctx, x)
    case XNum{n}:
      Ok{S.Lit{n}}
    case XEnd{}:
      Ok{S.Drop{}}
    case XRow{rh, rt}:
      fin2(OPair{}, cx(rh, ctx), cx(rt, ctx))
    case XCon{h, args}:
      match h:
        case XNum{n}:
          Err{"a form starts with a name"}
        case XEnd{}:
          Err{"a form starts with a name"}
        case XCon{hh, ht}:
          Err{"a form starts with a name"}
        case XRow{rh, rt}:
          Err{"a form starts with a name"}
        case XSym{+op}:
          match args:
            case XSym{x}:
              Err{"a form with no parts"}
            case XNum{n}:
              Err{"a form with no parts"}
            case XEnd{}:
              Err{"a form with no parts"}
            case XRow{rh, rt}:
              Err{"a form with no parts"}
            case XCon{+a1, r1}:
              match r1:
                case XSym{x}:
                  Err{"a form ends badly"}
                case XNum{n}:
                  Err{"a form ends badly"}
                case XRow{rh, rt}:
                  Err{"a form ends badly"}
                case XEnd{}:
                  at(op, fin1(opk(op), cx(a1, ctx)))
                case XCon{+a2, r2}:
                  match r2:
                    case XSym{x}:
                      Err{"a form ends badly"}
                    case XNum{n}:
                      Err{"a form ends badly"}
                    case XRow{rh, rt}:
                      Err{"a form ends badly"}
                    case XEnd{}:
                      at(op, fin2(opk(op), cx(a1, ctx), cx(a2, ctx)))
                    case XCon{+a3, r3}:
                      match r3:
                        case XSym{x}:
                          Err{"a form ends badly"}
                        case XNum{n}:
                          Err{"a form ends badly"}
                        case XRow{rh, rt}:
                          Err{"a form ends badly"}
                        case XEnd{}:
                          at(op, fin3(opk(op), cx(a1, ctx), cx(a2, ctx), cx(a3, bc3(opk(op), ctx, a1, a2))))
                        case XCon{+a4, r4}:
                          match r4:
                            case XEnd{}:
                              at(op, fin4(opk(op), cx(a1, ctx), cx(a2, ctx), cx(a4, binds(a3, S.Same{}, [])), cx(a4, binds(a3, S.Right{}, shift(ctx, S.Left{})))))
                            case _:
                              Err{op ++ ": no such form of more than four parts"}

# Laws
# ----

type LR is Data:
  LOk{e: W.LE}
  LErr{msg: String}

def idxk(same: Bool, i: Nat, rest: LR) -> LR:
  match same:
    case True{}:
      LOk{W.EVar{i}}
    case False{}:
      rest

def idx(vars: List<&2, String>, +x: String, +i: Nat) -> LR:
  match vars:
    case Nil{}:
      LErr{"unknown name " ++ x}
    case Con{v, rest}:
      idxk(String.eq(v, x), i, idx(rest, x, 1n+i))

def lcons(a: LR, b: LR) -> LR:
  match a:
    case LErr{m}:
      LErr{m}
    case LOk{x}:
      match b:
        case LErr{m}:
          LErr{m}
        case LOk{y}:
          LOk{W.ECons{x, y}}

def lfin1b(a: LR, o: Op) -> LR:
  match a:
    case LErr{m}:
      LErr{m}
    case LOk{x}:
      match o:
        case OSum{}:
          LOk{W.ESum{x}}
        case OLen{}:
          LOk{W.ELen{x}}
        case _:
          LErr{"not a form a law may use"}

def lfin2b(a: LR, b: LR, o: Op) -> LR:
  match a:
    case LErr{m}:
      LErr{m}
    case LOk{x}:
      match b:
        case LErr{m}:
          LErr{m}
        case LOk{y}:
          match o:
            case OAdd{}:
              LOk{W.EAdd{x, y}}
            case OSub{}:
              LOk{W.ESub{x, y}}
            case _:
              LErr{"not a form a law may use"}

def lfin1(o: Op, a: LR) -> LR:
  lfin1b(a, o)

def lfin2(o: Op, a: LR, b: LR) -> LR:
  lfin2b(a, b, o)

def lfin3(o: Op, l: LR, f: CR) -> LR:
  match o:
    case OMap{}:
      match l:
        case LErr{m}:
          LErr{m}
        case LOk{x}:
          match f:
            case Err{m}:
              LErr{m}
            case Ok{t}:
              LOk{W.EMap{t, x}}
    case _:
      LErr{"not a form a law may use"}

def lat(op: String, r: LR) -> LR:
  match r:
    case LOk{e}:
      LOk{e}
    case LErr{m}:
      LErr{op ++ ": " ++ m}

# The expression of a law's side.
def le(sx: SX, +vars: List<&2, String>) -> LR:
  match sx:
    case XSym{x}:
      idx(vars, x, 0n)
    case XNum{n}:
      LOk{W.ENum{n}}
    case XEnd{}:
      LOk{W.ENil{}}
    case XRow{rh, rt}:
      lcons(le(rh, vars), le(rt, vars))
    case XCon{h, args}:
      match h:
        case XNum{n}:
          LErr{"a form starts with a name"}
        case XEnd{}:
          LErr{"a form starts with a name"}
        case XCon{hh, ht}:
          LErr{"a form starts with a name"}
        case XRow{rh, rt}:
          LErr{"a form starts with a name"}
        case XSym{+op}:
          match args:
            case XSym{x}:
              LErr{"a form with no parts"}
            case XNum{n}:
              LErr{"a form with no parts"}
            case XEnd{}:
              LErr{"a form with no parts"}
            case XRow{rh, rt}:
              LErr{"a form with no parts"}
            case XCon{a1, r1}:
              match r1:
                case XSym{x}:
                  LErr{"a form ends badly"}
                case XNum{n}:
                  LErr{"a form ends badly"}
                case XRow{rh, rt}:
                  LErr{"a form ends badly"}
                case XEnd{}:
                  lat(op, lfin1(opk(op), le(a1, vars)))
                case XCon{a2, r2}:
                  match r2:
                    case XSym{x}:
                      LErr{"a form ends badly"}
                    case XNum{n}:
                      LErr{"a form ends badly"}
                    case XRow{rh, rt}:
                      LErr{"a form ends badly"}
                    case XEnd{}:
                      lat(op, lfin2(opk(op), le(a1, vars), le(a2, vars)))
                    case XCon{a3, r3}:
                      match r3:
                        case XEnd{}:
                          lat(op, lfin3(opk(op), le(a1, vars), cx(a3, binds(a2, S.Same{}, []))))
                        case _:
                          LErr{op ++ ": not a form a law may use"}

# A text
# ------

type TP is Data:
  TP{step: Maybe<&2, S.T>, claims: List<&2, W.Claim>}

def names(vars: SX) -> List<&2, String>:
  match vars:
    case XCon{h, t}:
      match h:
        case XSym{x}:
          Con{x, names(t)}
        case _:
          names(t)
    case _:
      []

def stepk(c: CR, tp: TP) -> Result<&2, &2, String, TP>:
  match c:
    case Err{m}:
      Fail{"step: " ++ m}
    case Ok{t}:
      match tp:
        case TP{s, cs}:
          match s:
            case None{}:
              Done{TP{Some{t}, cs}}
            case Some{t2}:
              Fail{"step: a text has one step"}

def addstep(args: SX, tp: TP) -> Result<&2, &2, String, TP>:
  match args:
    case XCon{pat, r}:
      match r:
        case XCon{body, r2}:
          match r2:
            case XEnd{}:
              stepk(cx(body, binds(pat, S.Same{}, [])), tp)
            case _:
              Fail{"step: write (step PATTERN BODY)"}
        case _:
          Fail{"step: write (step PATTERN BODY)"}
    case _:
      Fail{"step: write (step PATTERN BODY)"}

def lawk(+name: String, a: LR, b: LR, tp: TP) -> Result<&2, &2, String, TP>:
  match a:
    case LErr{m}:
      Fail{"law " ++ name ++ ": " ++ m}
    case LOk{l}:
      match b:
        case LErr{m}:
          Fail{"law " ++ name ++ ": " ++ m}
        case LOk{r}:
          match tp:
            case TP{s, cs}:
              Done{TP{s, Con{W.Claim{name, l, r}, cs}}}

def addeq2(iseq: Bool, +name: String, +vars: SX, eargs: SX, tp: TP) -> Result<&2, &2, String, TP>:
  match iseq:
    case False{}:
      Fail{"law " ++ name ++ ": write (= LEFT RIGHT)"}
    case True{}:
      match eargs:
        case XCon{l, er}:
          match er:
            case XCon{r, er2}:
              match er2:
                case XEnd{}:
                  lawk(name, le(l, names(vars)), le(r, names(vars)), tp)
                case _:
                  Fail{"law " ++ name ++ ": write (= LEFT RIGHT)"}
            case _:
              Fail{"law " ++ name ++ ": write (= LEFT RIGHT)"}
        case _:
          Fail{"law " ++ name ++ ": write (= LEFT RIGHT)"}

def addeq(name: String, vars: SX, eq: SX, tp: TP) -> Result<&2, &2, String, TP>:
  match eq:
    case XCon{eh, eargs}:
      match eh:
        case XSym{h}:
          addeq2(String.eq(h, "="), name, vars, eargs, tp)
        case _:
          Fail{"law " ++ name ++ ": write (= LEFT RIGHT)"}
    case _:
      Fail{"law " ++ name ++ ": write (= LEFT RIGHT)"}

def addlaw(args: SX, tp: TP) -> Result<&2, &2, String, TP>:
  match args:
    case XCon{nm, r}:
      match nm:
        case XSym{name}:
          match r:
            case XCon{vars, r2}:
              match r2:
                case XCon{eq, r3}:
                  addeq(name, vars, eq, tp)
                case _:
                  Fail{"law " ++ name ++ ": write (law NAME (NAMES) (= LEFT RIGHT))"}
            case _:
              Fail{"law " ++ name ++ ": write (law NAME (NAMES) (= LEFT RIGHT))"}
        case _:
          Fail{"law: write (law NAME (NAMES) (= LEFT RIGHT))"}
    case _:
      Fail{"law: write (law NAME (NAMES) (= LEFT RIGHT))"}

def addk(isstep: Bool, islaw: Bool, args: SX, tp: TP) -> Result<&2, &2, String, TP>:
  match isstep:
    case True{}:
      addstep(args, tp)
    case False{}:
      match islaw:
        case True{}:
          addlaw(args, tp)
        case False{}:
          Fail{"a form is (step ...) or (law ...)"}

def addf(f: SX, acc: Result<&2, &2, String, TP>) -> Result<&2, &2, String, TP>:
  match f:
    case XCon{h, args}:
      match h:
        case XSym{+nm}:
          match acc:
            case Fail{e}:
              Fail{e}
            case Done{tp}:
              addk(String.eq(nm, "step"), String.eq(nm, "law"), args, tp)
        case _:
          Fail{"a form is (step ...) or (law ...)"}
    case _:
      Fail{"a form is (step ...) or (law ...)"}

def tops(fs: SX) -> Result<&2, &2, String, TP>:
  match fs:
    case XCon{f, rest}:
      addf(f, tops(rest))
    case _:
      Done{TP{None{}, []}}

# A text with no step has the step that answers its input and keeps its
# state.
def stepof(s: Maybe<&2, S.T>) -> S.T:
  match s:
    case None{}:
      S.Same{}
    case Some{t}:
      t

def fink(r: Result<&2, &2, String, TP>) -> Result<&2, &2, String, W.Prog>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{tp}:
      match tp:
        case TP{s, cs}:
          Done{W.Prog{stepof(s), cs}}

def readk(r: Result<&2, &2, String, SX>) -> Result<&2, &2, String, W.Prog>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{fs}:
      fink(tops(fs))

def parse(text: String) -> Result<&2, &2, String, W.Prog>:
  readk(forms(text))
