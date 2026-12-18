import Base
import ../Spec.bend as S
import ./Bound.bend as B

# The laws a text states, and how they are proved.
#
# A law says two expressions are the same number, whatever its arguments
# are. It is proved by rewriting: each side is brought to a simpler form
# by a few rules, every one of which keeps what the side answers on every
# datum (PROOF.bend proves that of each rule), and the law is accepted
# where the two forms are then the same text. Nothing is tried on
# examples; a law the rules cannot bring together is refused, true or not.

# An expression of a law. Its arguments are one datum, the list of them:
# EVar{i} is the i-th. A number is read off any datum (its length), and a
# list is the atom or (first, rest).
type LE is Data:
  EVar{i: Nat}
  ENum{k: Nat}
  EAdd{a: LE, b: LE}
  ESub{a: LE, b: LE}
  ENil{}
  ECons{a: LE, l: LE}
  ESum{l: LE}
  ELen{l: LE}
  EMap{f: S.T, l: LE}

# The i-th of a list.
def vart(i: Nat) -> S.T:
  match i:
    case 0n:
      S.Left{}
    case 1n+p:
      S.Then{S.Right{}, vart(p)}

# A loop over a list: its fuel is the list, its state (what is left of
# the list, what is made so far), and g makes the next state.
def over(g: S.T) -> S.T:
  S.Then{S.Both{S.Same{}, S.Both{S.Same{}, S.Drop{}}}, S.Then{S.Iter{S.Both{S.Lit{1n}, g}}, S.Right{}}}

# list -> f of each of its members, last first.
def revt(f: S.T) -> S.T:
  over(S.Both{S.Then{S.Left{}, S.Right{}}, S.Both{S.Then{S.Then{S.Left{}, S.Left{}}, f}, S.Right{}}})

# list -> the sum of its numbers.
def sumt() -> S.T:
  over(S.Both{S.Then{S.Left{}, S.Right{}}, B.on(S.Add{}, S.Then{S.Left{}, S.Left{}}, S.Right{})})

# list -> f of each of its members, in order.
def mapt(f: S.T) -> S.T:
  S.Then{revt(f), revt(S.Same{})}

# The term of an expression.
def lc(e: LE) -> S.T:
  match e:
    case EVar{i}:
      vart(i)
    case ENum{k}:
      S.Lit{k}
    case EAdd{a, b}:
      B.on(S.Add{}, lc(a), lc(b))
    case ESub{a, b}:
      B.on(S.Sub{}, lc(a), lc(b))
    case ENil{}:
      S.Drop{}
    case ECons{a, l}:
      S.Both{lc(a), lc(l)}
    case ESum{l}:
      S.Then{lc(l), sumt()}
    case ELen{l}:
      B.on(S.Add{}, lc(l), S.Drop{})
    case EMap{f, l}:
      S.Then{lc(l), mapt(f)}

# Are two expressions the same text? (Never, where one maps a list.)
def eeq(a: LE, b: LE) -> Bool:
  match a:
    case EVar{i}:
      match b:
        case EVar{j}:
          Nat.is_eq(i, j)
        case _:
          False{}
    case ENum{i}:
      match b:
        case ENum{j}:
          Nat.is_eq(i, j)
        case _:
          False{}
    case EAdd{a1, a2}:
      match b:
        case EAdd{b1, b2}:
          Bool.and(eeq(a1, b1), eeq(a2, b2))
        case _:
          False{}
    case ESub{a1, a2}:
      match b:
        case ESub{b1, b2}:
          Bool.and(eeq(a1, b1), eeq(a2, b2))
        case _:
          False{}
    case ENil{}:
      match b:
        case ENil{}:
          True{}
        case _:
          False{}
    case ECons{a1, a2}:
      match b:
        case ECons{b1, b2}:
          Bool.and(eeq(a1, b1), eeq(a2, b2))
        case _:
          False{}
    case ESum{a1}:
      match b:
        case ESum{b1}:
          eeq(a1, b1)
        case _:
          False{}
    case ELen{a1}:
      match b:
        case ELen{b1}:
          eeq(a1, b1)
        case _:
          False{}
    case EMap{f, a1}:
      False{}

# The rules.

# x + 0 is x.
def saddk(z: Bool, x: LE, k: Nat) -> LE:
  match z:
    case True{}:
      x
    case False{}:
      EAdd{x, ENum{k}}

def sadd(x: LE, y: LE) -> LE:
  match y:
    case ENum{+k}:
      saddk(B.isz(k), x, k)
    case EVar{i}:
      EAdd{x, EVar{i}}
    case EAdd{a, b}:
      EAdd{x, EAdd{a, b}}
    case ESub{a, b}:
      EAdd{x, ESub{a, b}}
    case ENil{}:
      EAdd{x, ENil{}}
    case ECons{a, l}:
      EAdd{x, ECons{a, l}}
    case ESum{l}:
      EAdd{x, ESum{l}}
    case ELen{l}:
      EAdd{x, ELen{l}}
    case EMap{f, l}:
      EAdd{x, EMap{f, l}}

# (a + b) - b is a.
def ssubk(same: Bool, a: LE, b: LE, y: LE) -> LE:
  match same:
    case True{}:
      a
    case False{}:
      ESub{EAdd{a, b}, y}

def ssub(x: LE, +y: LE) -> LE:
  match x:
    case EAdd{a, +b}:
      ssubk(eeq(b, y), a, b, y)
    case EVar{i}:
      ESub{EVar{i}, y}
    case ENum{k}:
      ESub{ENum{k}, y}
    case ESub{a, b}:
      ESub{ESub{a, b}, y}
    case ENil{}:
      ESub{ENil{}, y}
    case ECons{a, l}:
      ESub{ECons{a, l}, y}
    case ESum{l}:
      ESub{ESum{l}, y}
    case ELen{l}:
      ESub{ELen{l}, y}
    case EMap{f, l}:
      ESub{EMap{f, l}, y}

# The sum of [] is 0, and of (a, r) is a + the sum of r.
def ssum(l: LE) -> LE:
  match l:
    case ENil{}:
      ENum{0n}
    case ECons{a, r}:
      sadd(a, ssum(r))
    case EVar{i}:
      ESum{EVar{i}}
    case ENum{k}:
      ESum{ENum{k}}
    case EAdd{a, b}:
      ESum{EAdd{a, b}}
    case ESub{a, b}:
      ESum{ESub{a, b}}
    case ESum{x}:
      ESum{ESum{x}}
    case ELen{x}:
      ESum{ELen{x}}
    case EMap{f, x}:
      ESum{EMap{f, x}}

# The length of [] is 0, and of a list mapped is the length of the list.
def slen(l: LE) -> LE:
  match l:
    case ENil{}:
      ENum{0n}
    case EMap{f, x}:
      slen(x)
    case EVar{i}:
      ELen{EVar{i}}
    case ENum{k}:
      ELen{ENum{k}}
    case EAdd{a, b}:
      ELen{EAdd{a, b}}
    case ESub{a, b}:
      ELen{ESub{a, b}}
    case ECons{a, r}:
      ELen{ECons{a, r}}
    case ESum{x}:
      ELen{ESum{x}}
    case ELen{x}:
      ELen{ELen{x}}

# An expression made simpler. Where num is true the expression is read as
# a number; where it is false, as a list of numbers.
def norm(e: LE, num: Bool) -> LE:
  match e:
    case EVar{i}:
      EVar{i}
    case ENum{k}:
      ENum{k}
    case EAdd{a, b}:
      match num:
        case True{}:
          sadd(norm(a, True{}), norm(b, True{}))
        case False{}:
          EAdd{a, b}
    case ESub{a, b}:
      match num:
        case True{}:
          ssub(norm(a, True{}), norm(b, True{}))
        case False{}:
          ESub{a, b}
    case ENil{}:
      ENil{}
    case ECons{a, l}:
      match num:
        case True{}:
          ECons{a, l}
        case False{}:
          ECons{norm(a, True{}), norm(l, False{})}
    case ESum{l}:
      match num:
        case True{}:
          ssum(norm(l, False{}))
        case False{}:
          ESum{l}
    case ELen{l}:
      match num:
        case True{}:
          slen(l)
        case False{}:
          ELen{l}
    case EMap{f, l}:
      EMap{f, l}

# Is l = r proved?
def prove(l: LE, r: LE) -> Bool:
  eeq(norm(l, True{}), norm(r, True{}))

# The term of the law l = r: its arguments -> true or false.
def lawt(l: LE, r: LE) -> S.T:
  B.on(S.Eq{}, lc(l), lc(r))

# A law a text states.
type Claim is Data:
  Claim{name: String, l: LE, r: LE}

def okall(cs: List<&2, Claim>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      match c:
        case Claim{nm, +l, +r}:
          Bool.and(prove(l, r), okall(rest))

def terms(cs: List<&2, Claim>) -> List<&2, S.T>:
  match cs:
    case Nil{}:
      []
    case Con{c, rest}:
      match c:
        case Claim{nm, l, r}:
          Con{lawt(l, r), terms(rest)}

# The name of the first law that is not proved.
def badk(ok: Bool, nm: String, rest: String) -> String:
  match ok:
    case True{}:
      rest
    case False{}:
      nm

def bad(cs: List<&2, Claim>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{c, rest}:
      match c:
        case Claim{nm, l, r}:
          badk(prove(l, r), nm, bad(rest))

# What a text says, read: its step and its laws.
type Prog is Data:
  Prog{step: S.T, claims: List<&2, Claim>}

# A text that is read is accepted where every law it states is proved and
# its step has a bound.
def seal2(ok: Bool, bd: Maybe<&2, S.T>, st: S.T, +cs: List<&2, Claim>) -> Result<&2, &2, String, S.Built>:
  match ok:
    case False{}:
      Fail{"law " ++ bad(cs) ++ ": not proved"}
    case True{}:
      match bd:
        case None{}:
          Fail{"step: no bound"}
        case Some{c}:
          Done{S.Built{st, terms(cs)}}

def seal(res: Result<&2, &2, String, Prog>) -> Result<&2, &2, String, S.Built>:
  match res:
    case Fail{e}:
      Fail{e}
    case Done{p}:
      match p:
        case Prog{+st, +cs}:
          seal2(okall(cs), B.bound(st), st, cs)
