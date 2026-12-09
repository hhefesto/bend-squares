import Base

# Level 0: a language is what its programs mean, and its programs are
# ordered by that meaning.
#
# A language is three types and a function: a syntax S, inputs X, answers
# Y, and its meaning m : S -> X -> Maybe<Y>, what program p answers at
# input x (None: no answer, whatever the reason: an error, a failure value,
# a run that does not end within its fuel). The library never looks inside
# S, X, Y or m: each def takes them as templates (~), so it is stated and
# proved once, for every language, and an instance is the library applied
# to its own S, X, Y and m.
#
# Programs are ordered by definedness ("p is implemented by q"): p <= q
# when q answers what p answers wherever p answers (Le). So a language is a
# preorder, a category with at most one arrow between two programs: its
# identity is le.refl, its composition le.trans. Two programs that answer
# the same at every input (Same) are below each other (le.same). Bend has
# no function extensionality, so "the same meaning" is said pointwise,
# always: at every input, the same answer.

# r's value through f; None stays None
def mapM(~A: Data, ~B: Data, ~f: A -> B, r: Maybe<&2, A>) -> Maybe<&2, B>:
  match r:
    case None{}:
      None{}
    case Some{v}:
      Some{f(v)}

# p <= q: q answers what p answers, wherever p answers
def Le(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S) -> Type:
  @+x: X -> @+v: Y -> {m(p, x) == Some{v} : Maybe<&2, Y>} -> {m(q, x) == Some{v} : Maybe<&2, Y>}

# p and q mean the same: at every input, the same answer
def Same(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S) -> Type:
  @+x: X -> {m(p, x) == m(q, x) : Maybe<&2, Y>}

# the identity arrow
def le.refl(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S) -> Le(~S, ~X, ~Y, ~m, p, p):
  +x => +v => e => e

# composition
def le.trans(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, -r: S, f: Le(~S, ~X, ~Y, ~m, p, q), g: Le(~S, ~X, ~Y, ~m, q, r)) -> Le(~S, ~X, ~Y, ~m, p, r):
  +x => +v => e => g(x, v, f(x, v, e))

# the same meaning is below
def le.same(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, s: Same(~S, ~X, ~Y, ~m, p, q)) -> Le(~S, ~X, ~Y, ~m, p, q):
  +x => +v => e => Equal.trans(Maybe<&2, Y>, m(q, x), m(p, x), Some{v}, Equal.sym(Maybe<&2, Y>, m(p, x), m(q, x), s(x)), e)

def same.refl(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S) -> Same(~S, ~X, ~Y, ~m, p, p):
  +x => {==}

def same.sym(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, s: Same(~S, ~X, ~Y, ~m, p, q)) -> Same(~S, ~X, ~Y, ~m, q, p):
  +x => Equal.sym(Maybe<&2, Y>, m(p, x), m(q, x), s(x))

def same.trans(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, -r: S, s: Same(~S, ~X, ~Y, ~m, p, q), t: Same(~S, ~X, ~Y, ~m, q, r)) -> Same(~S, ~X, ~Y, ~m, p, r):
  +x => Equal.trans(Maybe<&2, Y>, m(p, x), m(q, x), m(r, x), s(x), t(x))

# Answers ---------------------------------------------------------------------

# None is no answer
def none.at(~A: Data, r: Maybe<&2, A>) -> Type:
  match r:
    case None{}:
      Unit
    case Some{v}:
      Empty

def none.some(~A: Data, -v: A, e: {None{} == Some{v} : Maybe<&2, A>}) -> Empty:
  %e : none.at(~A, _)
  Unit{}

# Some is one to one
def some.at(~A: Data, -a: A, r: Maybe<&2, A>) -> Type:
  match r:
    case None{}:
      Unit
    case Some{v}:
      {a == v : A}

def some.inj(~A: Data, -a: A, -b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  %e : some.at(~A, a, _)
  {==}

# a program that answers nowhere is below every program: the bottom
def le.bot(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, no: @+x: X -> {m(p, x) == None{} : Maybe<&2, Y>}) -> Le(~S, ~X, ~Y, ~m, p, q):
  +x => +v => e => Empty.absurd({m(q, x) == Some{v} : Maybe<&2, Y>}, none.some(~Y, v, Equal.trans(Maybe<&2, Y>, None{}, m(p, x), Some{v}, Equal.sym(Maybe<&2, Y>, m(p, x), None{}, no(x)), e)))

# a value through f, where f has a left inverse d, is found again: if r's
# value through f is w, r is w's d
def mapM.inv(~A: Data, ~B: Data, ~f: A -> B, ~d: B -> A, dl: @+v: A -> {d(f(v)) == v : A}, r: Maybe<&2, A>, -w: B, e: {mapM(~A, ~B, ~f, r) == Some{w} : Maybe<&2, B>}) -> {r == Some{d(w)} : Maybe<&2, A>}:
  match r:
    case None{}:
      Empty.absurd({None{} == Some{d(w)} : Maybe<&2, A>}, none.some(~B, w, e))
    case Some{+u}:
      %some.inj(~B, f(u), w, e) : {Some{u} == Some{d(_)} : Maybe<&2, A>}
      %dl(u) : {Some{_} == Some{d(f(u))} : Maybe<&2, A>}
      {==}

def mapM.id(~A: Data, r: Maybe<&2, A>) -> {mapM(~A, ~A, ~(v => v), r) == r : Maybe<&2, A>}:
  match r:
    case None{}:
      {==}
    case Some{v}:
      {==}

def mapM.comp(~A: Data, ~B: Data, ~C: Data, ~f: A -> B, ~g: B -> C, r: Maybe<&2, A>) -> {mapM(~B, ~C, ~g, mapM(~A, ~B, ~f, r)) == mapM(~A, ~C, ~(v => g(f(v))), r) : Maybe<&2, C>}:
  match r:
    case None{}:
      {==}
    case Some{v}:
      {==}

# through f and back through its left inverse d is the identity
def mapM.back(~A: Data, ~B: Data, ~f: A -> B, ~d: B -> A, dl: @+v: A -> {d(f(v)) == v : A}, r: Maybe<&2, A>) -> {mapM(~B, ~A, ~d, mapM(~A, ~B, ~f, r)) == r : Maybe<&2, A>}:
  match r:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(A, d(f(v)), v, dl(v)) : {Some{_} == Some{v} : Maybe<&2, A>}
      {==}

# a bind, through f, is the bind of the value through f, when the
# continuations agree through f (each one's answer at v through f is the
# other's at v through a)
def bind.sq(~A: Data, ~B: Data, ~C: Data, ~D: Data, ~a: A -> C, ~f: B -> D, r: Maybe<&2, A>, -k1: A -> Maybe<&2, B>, -k2: C -> Maybe<&2, D>, ih: @+v: A -> {mapM(~B, ~D, ~f, k1(v)) == k2(a(v)) : Maybe<&2, D>}) -> {mapM(~B, ~D, ~f, Maybe.bind(&2, A, B, r, k1)) == Maybe.bind(&2, C, D, mapM(~A, ~C, ~a, r), k2) : Maybe<&2, D>}:
  match r:
    case None{}:
      {==}
    case Some{+v}:
      ih(v)

# through a map that leaves every value as it is, an answer is itself
def mapM.ret(~A: Data, ~f: A -> A, fi: @+v: A -> {f(v) == v : A}, r: Maybe<&2, A>) -> {mapM(~A, ~A, ~f, r) == r : Maybe<&2, A>}:
  match r:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(A, f(v), v, fi(v)) : {Some{_} == Some{v} : Maybe<&2, A>}
      {==}
