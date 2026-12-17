import Base
import ./Core.bend as C

# newlang's text formats, in Bend: core files (src/Core/Text.hs's
# parseTerm), the host notation for values (Value.hs's parseVal and
# showVal) and the header of a cost file (Report.hs).
#
# Both parsers read their tokens one at a time into a stack of open
# brackets, so each is a fold over the text: no fuel, and nothing is
# read twice.

# Core files
# ----------
#
# -- comment
# name = term     (abbreviations, defined before use; the last one is
#                  the term the file denotes)
# term ::= id | zero | fst | snd | <t, t> | iter(t) | t ; t | (t) | name

type SymK is Data:
  SOpen{}
  SClose{}
  SLt{}
  SGt{}
  SComma{}
  SSemi{}
  SEq{}

type Tok is Data:
  TId{+w: String}
  TSym{k: SymK}
  TBad{}
  TEnd{}

# what a character is to the lexer
type CK is Data:
  KAlpha{}
  KDigit{}
  KSpace{}
  KNl{}
  KDash{}
  KSym{k: SymK}
  KOther{}

def ck.sym(+c: U32) -> CK:
  Bool.pick(CK, U32.is_eq(c, 40), KSym{SOpen{}},
  Bool.pick(CK, U32.is_eq(c, 41), KSym{SClose{}},
  Bool.pick(CK, U32.is_eq(c, 60), KSym{SLt{}},
  Bool.pick(CK, U32.is_eq(c, 62), KSym{SGt{}},
  Bool.pick(CK, U32.is_eq(c, 44), KSym{SComma{}},
  Bool.pick(CK, U32.is_eq(c, 59), KSym{SSemi{}},
  Bool.pick(CK, U32.is_eq(c, 61), KSym{SEq{}}, KOther{})))))))

def ck(+c: U32) -> CK:
  Bool.pick(CK, Bool.or(Char.is_alpha(Chr{c}), U32.is_eq(c, 95)), KAlpha{},
  Bool.pick(CK, Bool.or(Char.is_digit(Chr{c}), U32.is_eq(c, 39)), KDigit{},
  Bool.pick(CK, U32.is_eq(c, 10), KNl{},
  Bool.pick(CK, U32.is_le(c, 32), KSpace{},
  Bool.pick(CK, U32.is_eq(c, 45), KDash{}, ck.sym(c))))))

# L0: in the text; L1: after one '-'; L2: in a comment
type LS is Data:
  L0{}
  L1{}
  L2{}

def flush(w: String) -> List<&2, Tok>:
  match w:
    case SNil{}:
      []
    case SCon{h, t}:
      [TId{String.reverse(SCon{h, t})}]

def word_or_bad(w: String) -> List<&2, Tok>:
  match w:
    case SNil{}:
      [TBad{}]
    case SCon{h, t}:
      []

def emit(st: LS, w: String, k: CK) -> List<&2, Tok>:
  match st k:
    case L2{} k:
      []
    case L1{} KDash{}:
      []
    case L1{} k:
      [TBad{}]
    case L0{} KAlpha{}:
      []
    case L0{} KDigit{}:
      word_or_bad(w)
    case L0{} KSym{s}:
      List.append(&2, Tok, flush(w), [TSym{s}])
    case L0{} KOther{}:
      List.append(&2, Tok, flush(w), [TBad{}])
    case L0{} k:
      flush(w)

def grow(w: String, c: U32) -> String:
  match w:
    case SNil{}:
      SNil{}
    case SCon{h, t}:
      SCon{Chr{c}, SCon{h, t}}

# the word being read, its last character first
def word(st: LS, w: String, c: U32, k: CK) -> String:
  match st k:
    case L0{} KAlpha{}:
      SCon{Chr{c}, w}
    case L0{} KDigit{}:
      grow(w, c)
    case st k:
      SNil{}

def state(st: LS, k: CK) -> LS:
  match st k:
    case L2{} KNl{}:
      L0{}
    case L2{} k:
      L2{}
    case L1{} KDash{}:
      L2{}
    case L1{} k:
      L0{}
    case L0{} KDash{}:
      L1{}
    case L0{} k:
      L0{}

def lex(s: String, +st: LS, +w: String) -> List<&2, Tok>:
  match s:
    case SNil{}:
      flush(w)
    case SCon{Chr{+c}, t}:
      List.append(&2, Tok, emit(st, w, ck(c)), lex(t, state(st, ck(c)), word(st, w, c, ck(c))))

# an open bracket, with the composition read before it (up)
type Frame is Data:
  FParen{+up: C.Ch}
  FIter{+up: C.Ch}
  FLeft{+up: C.Ch}
  FRight{+up: C.Ch, +a: C.Ch}

# st: the open brackets, innermost first; cur: the composition read so
# far inside the innermost; want: a term must come next; skip: the next
# token is already read (the '=' of a definition, the '(' of iter);
# env: the definitions so far; name: the one being read, if on
type PS is Data:
  PS{+st: List<&2, Frame>, +cur: C.Ch, +want: Bool, +skip: Bool, +env: Map<&2, C.Ch>, +name: String, +on: Bool, +err: String}

def fail(msg: String) -> PS:
  PS{[], C.Id{}, False{}, False{}, Map.new(&2, C.Ch), "", False{}, msg}

def commit(on: Bool, env: Map<&2, C.Ch>, name: String, cur: C.Ch) -> Map<&2, C.Ch>:
  match on:
    case False{}:
      env
    case True{}:
      Map.set(&2, C.Ch, env, name, cur)

def kw(+w: String) -> Maybe<&2, C.Ch>:
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "id"), Some{C.Id{}},
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "zero"), Some{C.zero()},
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "fst"), Some{C.fst()},
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "snd"), Some{C.snd()}, None{}))))

def lib(+w: String) -> Maybe<&2, C.Ch>:
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "add"), Some{C.addT()},
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "monus"), Some{C.monusT()},
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "mul"), Some{C.mulT()},
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "lt"), Some{C.ltT()},
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "eq"), Some{C.eqT()},
  Bool.pick(Maybe<&2, C.Ch>, String.eq(w, "divmod"), Some{C.divmodT()}, None{}))))))

def had(r: Map<&2, C.Ch> & Bool) -> Bool:
  (m, b) = r
  b

def got(r: Map<&2, C.Ch> & C.Ch) -> C.Ch:
  (m, v) = r
  v

def opt(b: Bool, v: C.Ch) -> Maybe<&2, C.Ch>:
  match b:
    case True{}:
      Some{v}
    case False{}:
      None{}

def defined(+env: Map<&2, C.Ch>, +w: String) -> Maybe<&2, C.Ch>:
  opt(had(Map.has(&2, C.Ch, env, w)), got(Map.get(C.Ch, C.Id{}, env, w)))

# a name: a keyword, then a definition of the file, then the library
def resolve(+env: Map<&2, C.Ch>, +w: String) -> Maybe<&2, C.Ch>:
  Maybe.or(&2, C.Ch, kw(w), Maybe.or(&2, C.Ch, defined(env, w), lib(w)))

def named(t: Maybe<&2, C.Ch>, w: String, st: List<&2, Frame>, cur: C.Ch, env: Map<&2, C.Ch>, name: String, on: Bool) -> PS:
  match t:
    case None{}:
      fail("core: undefined name " ++ w)
    case Some{x}:
      PS{st, C.cat(cur, x), False{}, False{}, env, name, on, ""}

def atom(isiter: Bool, +w: String, st: List<&2, Frame>, cur: C.Ch, +env: Map<&2, C.Ch>, name: String, on: Bool) -> PS:
  match isiter:
    case True{}:
      PS{FIter{cur} <> st, C.Id{}, True{}, True{}, env, name, on, ""}
    case False{}:
      named(resolve(env, w), w, st, cur, env, name, on)

def is_top(st: List<&2, Frame>) -> Bool:
  match st:
    case Nil{}:
      True{}
    case Con{h, t}:
      False{}

def is_eq(t: Tok) -> Bool:
  match t:
    case TSym{SEq{}}:
      True{}
    case t:
      False{}

def is_open(t: Tok) -> Bool:
  match t:
    case TSym{SOpen{}}:
      True{}
    case t:
      False{}

def on_id(want: Bool, top: Bool, nxeq: Bool, nxopen: Bool, +w: String, st: List<&2, Frame>, cur: C.Ch, env: Map<&2, C.Ch>, name: String, on: Bool) -> PS:
  match want top nxeq:
    case False{} True{} True{}:
      PS{[], C.Id{}, True{}, True{}, commit(on, env, name, cur), w, True{}, ""}
    case False{} top nxeq:
      fail("core: unexpected name " ++ w)
    case True{} top nxeq:
      atom(Bool.and(String.eq(w, "iter"), nxopen), w, st, cur, env, name, on)

def on_sym(k: SymK, want: Bool, st: List<&2, Frame>, cur: C.Ch, env: Map<&2, C.Ch>, name: String, on: Bool) -> PS:
  match k want st:
    case SOpen{} True{} st:
      PS{FParen{cur} <> st, C.Id{}, True{}, False{}, env, name, on, ""}
    case SLt{} True{} st:
      PS{FLeft{cur} <> st, C.Id{}, True{}, False{}, env, name, on, ""}
    case SComma{} False{} Con{FLeft{up}, more}:
      PS{FRight{up, cur} <> more, C.Id{}, True{}, False{}, env, name, on, ""}
    case SGt{} False{} Con{FRight{up, a}, more}:
      PS{more, C.cat(up, C.pair(a, cur)), False{}, False{}, env, name, on, ""}
    case SClose{} False{} Con{FParen{up}, more}:
      PS{more, C.cat(up, cur), False{}, False{}, env, name, on, ""}
    case SClose{} False{} Con{FIter{up}, more}:
      PS{more, C.cat(up, C.iter(cur)), False{}, False{}, env, name, on, ""}
    case SSemi{} False{} st:
      PS{st, cur, True{}, False{}, env, name, on, ""}
    case k want st:
      fail("core: unexpected symbol")

def step.go(ok: Bool, skip: Bool, tok: Tok, +nx: Tok, +st: List<&2, Frame>, cur: C.Ch, want: Bool, env: Map<&2, C.Ch>, name: String, on: Bool, err: String) -> PS:
  match ok skip tok:
    case False{} skip tok:
      PS{st, cur, want, skip, env, name, on, err}
    case True{} True{} tok:
      PS{st, cur, want, False{}, env, name, on, err}
    case True{} False{} TId{w}:
      on_id(want, is_top(st), is_eq(nx), is_open(nx), w, st, cur, env, name, on)
    case True{} False{} TSym{k}:
      on_sym(k, want, st, cur, env, name, on)
    case True{} False{} TBad{}:
      fail("core: unexpected character")
    case True{} False{} TEnd{}:
      PS{st, cur, want, skip, env, name, on, err}

def step(tok: Tok, nx: Tok, ps: PS) -> PS:
  match ps:
    case PS{st, cur, want, skip, env, name, on, err}:
      step.go(String.is_empty(err), skip, tok, nx, st, cur, want, env, name, on, err)

def peek(ts: List<&2, Tok>) -> Tok:
  match ts:
    case Nil{}:
      TEnd{}
    case Con{h, t}:
      h

def fold(ts: List<&2, Tok>, ps: PS) -> PS:
  match ts:
    case Nil{}:
      ps
    case Con{t, +r}:
      fold(r, step(t, peek(r), ps))

type Parsed is Data:
  Bad{msg: String}
  Good{+t: C.Ch}

def finish(ps: PS) -> Parsed:
  match ps:
    case PS{Nil{}, cur, False{}, False{}, env, name, True{}, SNil{}}:
      Good{cur}
    case PS{st, cur, want, skip, env, name, on, SNil{}}:
      Bad{"core: the file ends inside a term, or has no definitions"}
    case PS{st, cur, want, skip, env, name, on, err}:
      Bad{err}

# the last definition of a core file
def term(src: String) -> Parsed:
  finish(fold(lex(src, L0{}, ""), PS{[], C.Id{}, False{}, False{}, Map.new(&2, C.Ch), "", False{}, ""}))

# Values
# ------
#
# numerals, (a, b) (nested to the right for more), [a, b, c] lists and
# "text", a list of code points

type VTok is Data:
  VNum{n: Nat}
  VStr{+v: C.Val}
  VOpen{}
  VClose{}
  VLOpen{}
  VLClose{}
  VComma{}
  VBad{}

type VK is Data:
  VDigit{}
  VQuote{}
  VBack{}
  VSpace{}
  VSy{t: VTok}
  VOther{}

def vk(+c: U32) -> VK:
  Bool.pick(VK, Char.is_digit(Chr{c}), VDigit{},
  Bool.pick(VK, U32.is_eq(c, 34), VQuote{},
  Bool.pick(VK, U32.is_eq(c, 92), VBack{},
  Bool.pick(VK, Char.is_space(Chr{c}), VSpace{},
  Bool.pick(VK, U32.is_eq(c, 40), VSy{VOpen{}},
  Bool.pick(VK, U32.is_eq(c, 41), VSy{VClose{}},
  Bool.pick(VK, U32.is_eq(c, 91), VSy{VLOpen{}},
  Bool.pick(VK, U32.is_eq(c, 93), VSy{VLClose{}},
  Bool.pick(VK, U32.is_eq(c, 44), VSy{VComma{}}, VOther{})))))))))

# V0: between tokens; VN: in a numeral; VQ: in a text, its code points
# last first; VE: after a backslash
type VS is Data:
  V0{}
  VN{acc: Nat}
  VQ{+acc: List<&2, C.Val>}
  VE{+acc: List<&2, C.Val>}

def digit(c: U32) -> Nat:
  U32.to_nat(U32.sub(c, 48))

def text(acc: List<&2, C.Val>, out: C.Val) -> C.Val:
  match acc:
    case Nil{}:
      out
    case Con{h, t}:
      text(t, C.pairV(h, out))

def vemit0(k: VK) -> List<&2, VTok>:
  match k:
    case VSy{t}:
      [t]
    case VOther{}:
      [VBad{}]
    case VBack{}:
      [VBad{}]
    case k:
      []

def vemit(st: VS, k: VK) -> List<&2, VTok>:
  match st k:
    case V0{} k:
      vemit0(k)
    case VN{acc} VDigit{}:
      []
    case VN{acc} k:
      VNum{acc} <> vemit0(k)
    case VQ{acc} VQuote{}:
      [VStr{text(acc, C.N{0n})}]
    case VQ{acc} k:
      []
    case VE{acc} k:
      []

def vnext0(k: VK, c: U32) -> VS:
  match k:
    case VDigit{}:
      VN{digit(c)}
    case VQuote{}:
      VQ{[]}
    case k:
      V0{}

def vnext(st: VS, k: VK, +c: U32) -> VS:
  match st k:
    case V0{} k:
      vnext0(k, c)
    case VN{acc} VDigit{}:
      VN{Nat.add(Nat.mul(acc, 10n), digit(c))}
    case VN{acc} k:
      vnext0(k, c)
    case VQ{acc} VQuote{}:
      V0{}
    case VQ{acc} VBack{}:
      VE{acc}
    case VQ{acc} k:
      VQ{C.N{U32.to_nat(c)} <> acc}
    case VE{acc} k:
      VQ{C.N{Bool.pick(Nat, U32.is_eq(c, 110), 10n, U32.to_nat(c))} <> acc}

def vend(st: VS) -> List<&2, VTok>:
  match st:
    case V0{}:
      []
    case VN{acc}:
      [VNum{acc}]
    case VQ{acc}:
      [VBad{}]
    case VE{acc}:
      [VBad{}]

def vlex(s: String, +st: VS) -> List<&2, VTok>:
  match s:
    case SNil{}:
      vend(st)
    case SCon{Chr{+c}, t}:
      List.append(&2, VTok, vemit(st, vk(c)), vlex(t, vnext(st, vk(c), c)))

# an open bracket and its items, last first
type VFrame is Data:
  VF{list: Bool, +items: List<&2, C.Val>}

type VP is Data:
  VP{+st: List<&2, VFrame>, +have: Maybe<&2, C.Val>, err: Bool}

def tuple(items: List<&2, C.Val>) -> C.Val:
  match items:
    case Nil{}:
      C.N{0n}
    case Con{last, more}:
      text(more, last)

def close(list: Bool, items: List<&2, C.Val>) -> C.Val:
  match list:
    case True{}:
      text(items, C.N{0n})
    case False{}:
      tuple(items)

def with(have: Maybe<&2, C.Val>, items: List<&2, C.Val>) -> List<&2, C.Val>:
  match have:
    case None{}:
      items
    case Some{v}:
      v <> items

def same(a: Bool, b: Bool) -> Bool:
  Bool.not(Bool.xor(a, b))

def vclose(ok: Bool, list: Bool, items: List<&2, C.Val>, more: List<&2, VFrame>, have: Maybe<&2, C.Val>) -> VP:
  match ok:
    case False{}:
      VP{[], None{}, True{}}
    case True{}:
      VP{more, Some{close(list, with(have, items))}, False{}}

def vstep.go(tok: VTok, st: List<&2, VFrame>, have: Maybe<&2, C.Val>) -> VP:
  match tok st have:
    case VNum{n} st None{}:
      VP{st, Some{C.N{n}}, False{}}
    case VStr{v} st None{}:
      VP{st, Some{v}, False{}}
    case VOpen{} st None{}:
      VP{VF{False{}, []} <> st, None{}, False{}}
    case VLOpen{} st None{}:
      VP{VF{True{}, []} <> st, None{}, False{}}
    case VComma{} Con{VF{list, items}, more} Some{v}:
      VP{VF{list, v <> items} <> more, None{}, False{}}
    case VClose{} Con{VF{list, items}, more} have:
      vclose(same(list, False{}), False{}, items, more, have)
    case VLClose{} Con{VF{list, items}, more} have:
      vclose(same(list, True{}), True{}, items, more, have)
    case tok st have:
      VP{[], None{}, True{}}

def vstep(tok: VTok, vp: VP) -> VP:
  match vp:
    case VP{st, have, True{}}:
      VP{st, have, True{}}
    case VP{st, have, False{}}:
      vstep.go(tok, st, have)

def vfold(ts: List<&2, VTok>, vp: VP) -> VP:
  match ts:
    case Nil{}:
      vp
    case Con{t, r}:
      vfold(r, vstep(t, vp))

def vfinish(vp: VP) -> Maybe<&2, C.Val>:
  match vp:
    case VP{Nil{}, Some{v}, False{}}:
      Some{v}
    case vp:
      None{}

def value(s: String) -> Maybe<&2, C.Val>:
  vfinish(vfold(vlex(s, V0{}), VP{[], None{}, False{}}))

def ends_zero(v: C.Val) -> Bool:
  match v:
    case C.N{0n}:
      True{}
    case C.N{1n+p}:
      False{}
    case C.P{a, b}:
      ends_zero(b)

# a list of two items or more is shown as a list
def is_list(v: C.Val) -> Bool:
  match v:
    case C.P{a, C.P{c, d}}:
      ends_zero(d)
    case v:
      False{}

type Show is Data:
  Top{}
  ListTail{}
  TupTail{}

# show.go(v, Top{}, is_list(v)) is showVal v
def show.go(v: C.Val, m: Show, list: Bool) -> String:
  match v m list:
    case C.N{n} Top{} list:
      Nat.show(n)
    case C.P{+a, +b} Top{} True{}:
      "[" ++ show.go(a, Top{}, is_list(a)) ++ show.go(b, ListTail{}, False{})
    case C.P{+a, +b} Top{} False{}:
      "(" ++ show.go(a, Top{}, is_list(a)) ++ show.go(b, TupTail{}, False{})
    case C.N{n} ListTail{} list:
      "]"
    case C.P{+a, +b} ListTail{} list:
      ", " ++ show.go(a, Top{}, is_list(a)) ++ show.go(b, ListTail{}, False{})
    case C.N{n} TupTail{} list:
      ", " ++ Nat.show(n) ++ ")"
    case C.P{+a, +b} TupTail{} list:
      ", " ++ show.go(a, Top{}, is_list(a)) ++ show.go(b, TupTail{}, False{})

def show(+v: C.Val) -> String:
  show.go(v, Top{}, is_list(v))
