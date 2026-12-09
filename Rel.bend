import Base
import ./Order.bend as O
import ./Functor.bend as N

# Level 0, relational: a program means the pairs it can end with.
#
# A relational language is three types and a family of relations: a
# syntax S, inputs X, answers Y and its meaning r : S -> X -> Y -> Type,
# r(p, x, y) the proofs that p, run at x, can end with y. A program that
# never stops at x has no pair at x (NoPair): no default value, no failure
# value, no answer at all. A partial operation (Natural's -, div and mod:
# RNat.bend) is a relation with no pair where it is undefined. A function
# is the single-valued (Single) total (Total) case: its graph (Graph); a
# function-level meaning m : S -> X -> Maybe<Y> (Order.bend) is the
# single-valued case, p meaning m's partial graph (PGraph), None no pair.
#
# The order is inclusion: p <= q when every pair of p is one of q (RLe),
# a preorder (rle.refl, rle.trans). At a function-level language's graph
# it is Order.bend's Le, by conversion (le.of, of.le: the same type), so
# Order.bend is the special case; Same gives RSame (same.of).
#
# Relations on values (R : X -> Y -> Type, passed erased) have their own
# algebra: inclusion (Incl), composition (Comp, R then S), converse (Conv)
# and identity (Id): a category whose arrows are relations, composition
# associative and unital up to inclusion both ways (comp.assoc,
# comp.id.*), monotone (comp.mono), with converse an involution that
# reverses composition (conv.*). Functions' graphs compose as the
# functions do (graph.comp, graph.id). A language whose programs are
# arrows means its identity program as Id and a composite as the
# composite relation (RMId, RMComp); at a function-level meaning that
# keeps them (Functor.bend's MId, MComp) its graph does (mid.of,
# mcomp.of). Bend has no function extensionality and no quotients, so
# "the same relation" is inclusion both ways, pointwise (Eqv).

# Relations on values ----------------------------------------------------------

# R is below Q: every pair of R is one of Q
def Incl(~X: Data, ~Y: Data, -R: X -> Y -> Type, -Q: X -> Y -> Type) -> Type:
  @+x: X -> @+y: Y -> R(x, y) -> Q(x, y)

# R and Q have the same pairs
def Eqv(~X: Data, ~Y: Data, -R: X -> Y -> Type, -Q: X -> Y -> Type) -> Type:
  Incl(~X, ~Y, R, Q) & Incl(~X, ~Y, Q, R)

# R then S: x is related to z through some y
def Comp(~X: Data, ~Y: Data, ~Z: Data, -R: X -> Y -> Type, -S: Y -> Z -> Type, -x: X, -z: Z) -> Type:
  &y: Y -> (R(x, y) & S(y, z))

# R's converse
def Conv(~X: Data, ~Y: Data, R: X -> Y -> Type, y: Y, x: X) -> Type:
  R(x, y)

# the identity relation
def Id(~X: Data, -x: X, -y: X) -> Type:
  {x == y : X}

# a function's graph
def Graph(~X: Data, ~Y: Data, ~f: X -> Y, -x: X, -y: Y) -> Type:
  {f(x) == y : Y}

# at most one answer at each input
def Single(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Type:
  @+x: X -> @+y: Y -> @+z: Y -> R(x, y) -> R(x, z) -> {y == z : Y}

# an answer at every input
def Total(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Type:
  @+x: X -> &y: Y -> R(x, y)

# inclusion is a preorder
def incl.refl(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Incl(~X, ~Y, R, R):
  +x => +y => e => e

def incl.trans(~X: Data, ~Y: Data, -R: X -> Y -> Type, -Q: X -> Y -> Type, -P: X -> Y -> Type, f: Incl(~X, ~Y, R, Q), g: Incl(~X, ~Y, Q, P)) -> Incl(~X, ~Y, R, P):
  +x => +y => e => g(x, y, f(x, y, e))

# composition is associative, both ways
def comp.assoc.at(~W: Data, ~X: Data, ~Y: Data, ~Z: Data, -R: W -> X -> Type, -S: X -> Y -> Type, -T: Y -> Z -> Type, -w: W, -z: Z, e: Comp(~W, ~Y, ~Z, a => b => Comp(~W, ~X, ~Y, R, S, a, b), T, w, z)) -> Comp(~W, ~X, ~Z, R, a => b => Comp(~X, ~Y, ~Z, S, T, a, b), w, z):
  match e:
    case Tuple{y, rt}:
      match rt:
        case Tuple{rs, t}:
          match rs:
            case Tuple{x, ab}:
              match ab:
                case Tuple{r, s}:
                  (x, (r, (y, (s, t))))

def comp.assoc(~W: Data, ~X: Data, ~Y: Data, ~Z: Data, -R: W -> X -> Type, -S: X -> Y -> Type, -T: Y -> Z -> Type) -> Incl(~W, ~Z, w => z => Comp(~W, ~Y, ~Z, a => b => Comp(~W, ~X, ~Y, R, S, a, b), T, w, z), w => z => Comp(~W, ~X, ~Z, R, a => b => Comp(~X, ~Y, ~Z, S, T, a, b), w, z)):
  +w => +z => e => comp.assoc.at(~W, ~X, ~Y, ~Z, R, S, T, w, z, e)

def comp.assoc.r.at(~W: Data, ~X: Data, ~Y: Data, ~Z: Data, -R: W -> X -> Type, -S: X -> Y -> Type, -T: Y -> Z -> Type, -w: W, -z: Z, e: Comp(~W, ~X, ~Z, R, a => b => Comp(~X, ~Y, ~Z, S, T, a, b), w, z)) -> Comp(~W, ~Y, ~Z, a => b => Comp(~W, ~X, ~Y, R, S, a, b), T, w, z):
  match e:
    case Tuple{x, rst}:
      match rst:
        case Tuple{r, st}:
          match st:
            case Tuple{y, ab}:
              match ab:
                case Tuple{s, t}:
                  (y, ((x, (r, s)), t))

def comp.assoc.r(~W: Data, ~X: Data, ~Y: Data, ~Z: Data, -R: W -> X -> Type, -S: X -> Y -> Type, -T: Y -> Z -> Type) -> Incl(~W, ~Z, w => z => Comp(~W, ~X, ~Z, R, a => b => Comp(~X, ~Y, ~Z, S, T, a, b), w, z), w => z => Comp(~W, ~Y, ~Z, a => b => Comp(~W, ~X, ~Y, R, S, a, b), T, w, z)):
  +w => +z => e => comp.assoc.r.at(~W, ~X, ~Y, ~Z, R, S, T, w, z, e)

# the identity is a unit on each side, both ways
def comp.id.l.at(~X: Data, ~Y: Data, -R: X -> Y -> Type, -x: X, -y: Y, e: Comp(~X, ~X, ~Y, a => b => Id(~X, a, b), R, x, y)) -> R(x, y):
  match e:
    case Tuple{x2, ab}:
      match ab:
        case Tuple{i, r}:
          %Equal.sym(X, x, x2, i) : R(_, y)
          r

def comp.id.l(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Incl(~X, ~Y, x => y => Comp(~X, ~X, ~Y, a => b => Id(~X, a, b), R, x, y), R):
  +x => +y => e => comp.id.l.at(~X, ~Y, R, x, y, e)

def comp.id.l.r(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Incl(~X, ~Y, R, x => y => Comp(~X, ~X, ~Y, a => b => Id(~X, a, b), R, x, y)):
  +x => +y => e => (x, ({==}, e))

def comp.id.r.at(~X: Data, ~Y: Data, -R: X -> Y -> Type, -x: X, -y: Y, e: Comp(~X, ~Y, ~Y, R, a => b => Id(~Y, a, b), x, y)) -> R(x, y):
  match e:
    case Tuple{y2, ab}:
      match ab:
        case Tuple{r, i}:
          %i : R(x, _)
          r

def comp.id.r(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Incl(~X, ~Y, x => y => Comp(~X, ~Y, ~Y, R, a => b => Id(~Y, a, b), x, y), R):
  +x => +y => e => comp.id.r.at(~X, ~Y, R, x, y, e)

def comp.id.r.r(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Incl(~X, ~Y, R, x => y => Comp(~X, ~Y, ~Y, R, a => b => Id(~Y, a, b), x, y)):
  +x => +y => e => (y, (e, {==}))

# composition is monotone in both relations
def comp.mono.at(~X: Data, ~Y: Data, ~Z: Data, -R: X -> Y -> Type, -R2: X -> Y -> Type, -S: Y -> Z -> Type, -S2: Y -> Z -> Type, f: Incl(~X, ~Y, R, R2), g: Incl(~Y, ~Z, S, S2), +x: X, +z: Z, e: Comp(~X, ~Y, ~Z, R, S, x, z)) -> Comp(~X, ~Y, ~Z, R2, S2, x, z):
  match e:
    case Tuple{+y, ab}:
      match ab:
        case Tuple{r, s}:
          (y, (f(x, y, r), g(y, z, s)))

def comp.mono(~X: Data, ~Y: Data, ~Z: Data, -R: X -> Y -> Type, -R2: X -> Y -> Type, -S: Y -> Z -> Type, -S2: Y -> Z -> Type, f: Incl(~X, ~Y, R, R2), g: Incl(~Y, ~Z, S, S2)) -> Incl(~X, ~Z, x => z => Comp(~X, ~Y, ~Z, R, S, x, z), x => z => Comp(~X, ~Y, ~Z, R2, S2, x, z)):
  +x => +z => e => comp.mono.at(~X, ~Y, ~Z, R, R2, S, S2, f, g, x, z, e)

# the converse is an involution ...
def conv.inv(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Incl(~X, ~Y, x => y => Conv(~Y, ~X, a => b => Conv(~X, ~Y, R, a, b), x, y), R):
  +x => +y => e => e

def conv.inv.r(~X: Data, ~Y: Data, -R: X -> Y -> Type) -> Incl(~X, ~Y, R, x => y => Conv(~Y, ~X, a => b => Conv(~X, ~Y, R, a, b), x, y)):
  +x => +y => e => e

# ... monotone ...
def conv.mono(~X: Data, ~Y: Data, -R: X -> Y -> Type, -Q: X -> Y -> Type, f: Incl(~X, ~Y, R, Q)) -> Incl(~Y, ~X, y => x => Conv(~X, ~Y, R, y, x), y => x => Conv(~X, ~Y, Q, y, x)):
  +y => +x => e => f(x, y, e)

# ... that reverses composition: (R then S)'s converse is S's converse
# then R's, both ways
def conv.comp.at(~X: Data, ~Y: Data, ~Z: Data, -R: X -> Y -> Type, -S: Y -> Z -> Type, -z: Z, -x: X, e: Comp(~X, ~Y, ~Z, R, S, x, z)) -> Comp(~Z, ~Y, ~X, a => b => Conv(~Y, ~Z, S, a, b), a => b => Conv(~X, ~Y, R, a, b), z, x):
  match e:
    case Tuple{y, ab}:
      match ab:
        case Tuple{r, s}:
          (y, (s, r))

def conv.comp(~X: Data, ~Y: Data, ~Z: Data, -R: X -> Y -> Type, -S: Y -> Z -> Type) -> Incl(~Z, ~X, z => x => Conv(~X, ~Z, a => b => Comp(~X, ~Y, ~Z, R, S, a, b), z, x), z => x => Comp(~Z, ~Y, ~X, a => b => Conv(~Y, ~Z, S, a, b), a => b => Conv(~X, ~Y, R, a, b), z, x)):
  +z => +x => e => conv.comp.at(~X, ~Y, ~Z, R, S, z, x, e)

def conv.comp.r.at(~X: Data, ~Y: Data, ~Z: Data, -R: X -> Y -> Type, -S: Y -> Z -> Type, -z: Z, -x: X, e: Comp(~Z, ~Y, ~X, a => b => Conv(~Y, ~Z, S, a, b), a => b => Conv(~X, ~Y, R, a, b), z, x)) -> Comp(~X, ~Y, ~Z, R, S, x, z):
  match e:
    case Tuple{y, ab}:
      match ab:
        case Tuple{s, r}:
          (y, (r, s))

def conv.comp.r(~X: Data, ~Y: Data, ~Z: Data, -R: X -> Y -> Type, -S: Y -> Z -> Type) -> Incl(~Z, ~X, z => x => Comp(~Z, ~Y, ~X, a => b => Conv(~Y, ~Z, S, a, b), a => b => Conv(~X, ~Y, R, a, b), z, x), z => x => Conv(~X, ~Z, a => b => Comp(~X, ~Y, ~Z, R, S, a, b), z, x)):
  +z => +x => e => conv.comp.r.at(~X, ~Y, ~Z, R, S, z, x, e)

# the identity is its own converse
def conv.id(~X: Data) -> Incl(~X, ~X, y => x => Conv(~X, ~X, a => b => Id(~X, a, b), y, x), y => x => Id(~X, y, x)):
  +y => +x => e => Equal.sym(X, x, y, e)

# Functions -----------------------------------------------------------------------

# a function's graph is single-valued and total
def graph.single(~X: Data, ~Y: Data, ~f: X -> Y) -> Single(~X, ~Y, x => y => Graph(~X, ~Y, ~f, x, y)):
  +x => +y => +z => e1 => e2 => Equal.trans(Y, y, f(x), z, Equal.sym(Y, f(x), y, e1), e2)

def graph.total(~X: Data, ~Y: Data, ~f: X -> Y) -> Total(~X, ~Y, x => y => Graph(~X, ~Y, ~f, x, y)):
  +x => (f(x), {==})

# and a single-valued relation that holds a function's graph is that
# graph: the functions are the single-valued total relations
def single.graph(~X: Data, ~Y: Data, ~f: X -> Y, -R: X -> Y -> Type, s: Single(~X, ~Y, R), g: Incl(~X, ~Y, x => y => Graph(~X, ~Y, ~f, x, y), R)) -> Incl(~X, ~Y, R, x => y => Graph(~X, ~Y, ~f, x, y)):
  +x => +y => e => s(x, f(x), y, g(x, f(x), {==}), e)

# the identity function's graph is the identity relation
def graph.id(~X: Data) -> Incl(~X, ~X, x => y => Graph(~X, ~X, ~(v => v), x, y), x => y => Id(~X, x, y)):
  +x => +y => e => e

def graph.id.r(~X: Data) -> Incl(~X, ~X, x => y => Id(~X, x, y), x => y => Graph(~X, ~X, ~(v => v), x, y)):
  +x => +y => e => e

# graphs compose as their functions do, both ways
def graph.comp.at(~X: Data, ~Y: Data, ~Z: Data, ~f: X -> Y, ~g: Y -> Z, -x: X, -z: Z, e: Comp(~X, ~Y, ~Z, a => b => Graph(~X, ~Y, ~f, a, b), a => b => Graph(~Y, ~Z, ~g, a, b), x, z)) -> Graph(~X, ~Z, ~(v => g(f(v))), x, z):
  match e:
    case Tuple{y, ab}:
      match ab:
        case Tuple{ef, eg}:
          %Equal.sym(Y, f(x), y, ef) : {g(_) == z : Z}
          eg

def graph.comp(~X: Data, ~Y: Data, ~Z: Data, ~f: X -> Y, ~g: Y -> Z) -> Incl(~X, ~Z, x => z => Comp(~X, ~Y, ~Z, a => b => Graph(~X, ~Y, ~f, a, b), a => b => Graph(~Y, ~Z, ~g, a, b), x, z), x => z => Graph(~X, ~Z, ~(v => g(f(v))), x, z)):
  +x => +z => e => graph.comp.at(~X, ~Y, ~Z, ~f, ~g, x, z, e)

def graph.comp.r(~X: Data, ~Y: Data, ~Z: Data, ~f: X -> Y, ~g: Y -> Z) -> Incl(~X, ~Z, x => z => Graph(~X, ~Z, ~(v => g(f(v))), x, z), x => z => Comp(~X, ~Y, ~Z, a => b => Graph(~X, ~Y, ~f, a, b), a => b => Graph(~Y, ~Z, ~g, a, b), x, z)):
  +x => +z => e => (f(x), ({==}, e))

# Relational languages ------------------------------------------------------------

# p <= q: every pair of p is one of q
def RLe(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S, -q: S) -> Type:
  @+x: X -> @+y: Y -> r(p, x, y) -> r(q, x, y)

# p and q have the same pairs
def RSame(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S, -q: S) -> Type:
  RLe(~S, ~X, ~Y, ~r, p, q) & RLe(~S, ~X, ~Y, ~r, q, p)

# p has no pair at x: it never ends there with an answer
def NoPair(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S, -x: X) -> Type:
  @+y: Y -> r(p, x, y) -> Empty

def rle.refl(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S) -> RLe(~S, ~X, ~Y, ~r, p, p):
  +x => +y => e => e

def rle.trans(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S, -q: S, -s: S, f: RLe(~S, ~X, ~Y, ~r, p, q), g: RLe(~S, ~X, ~Y, ~r, q, s)) -> RLe(~S, ~X, ~Y, ~r, p, s):
  +x => +y => e => g(x, y, f(x, y, e))

# the order is inclusion of the programs' relations
def rle.incl(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S, -q: S, le: RLe(~S, ~X, ~Y, ~r, p, q)) -> Incl(~X, ~Y, x => y => r(p, x, y), x => y => r(q, x, y)):
  le

# a program with no pair anywhere (one that never stops) is below every
# program: the bottom
def rle.bot(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S, -q: S, no: @+x: X -> NoPair(~S, ~X, ~Y, ~r, p, x)) -> RLe(~S, ~X, ~Y, ~r, p, q):
  +x => +y => e => Empty.absurd(r(q, x, y), no(x, y, e))

# Function-level languages are the single-valued case ---------------------------

# a function-level meaning's partial graph: p ends with y at x when m
# answers Some{y}; None is no pair
def PGraph(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -x: X, -y: Y) -> Type:
  {m(p, x) == Some{y} : Maybe<&2, Y>}

# Order.bend's Le is RLe at the graph: the same type, by conversion
def le.of(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, le: O.Le(~S, ~X, ~Y, ~m, p, q)) -> RLe(~S, ~X, ~Y, ~(p => x => y => PGraph(~S, ~X, ~Y, ~m, p, x, y)), p, q):
  le

def of.le(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, le: RLe(~S, ~X, ~Y, ~(p => x => y => PGraph(~S, ~X, ~Y, ~m, p, x, y)), p, q)) -> O.Le(~S, ~X, ~Y, ~m, p, q):
  le

# the same answers are the same pairs
def same.of(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, s: O.Same(~S, ~X, ~Y, ~m, p, q), s2: O.Same(~S, ~X, ~Y, ~m, q, p)) -> RSame(~S, ~X, ~Y, ~(p => x => y => PGraph(~S, ~X, ~Y, ~m, p, x, y)), p, q):
  (O.le.same(~S, ~X, ~Y, ~m, p, q, s), O.le.same(~S, ~X, ~Y, ~m, q, p, s2))

# a program of a function-level language is single-valued
def pgraph.single(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S) -> Single(~X, ~Y, x => y => PGraph(~S, ~X, ~Y, ~m, p, x, y)):
  +x => +y => +z => e1 => e2 => O.some.inj(~Y, y, z, Equal.trans(Maybe<&2, Y>, Some{y}, m(p, x), Some{z}, Equal.sym(Maybe<&2, Y>, m(p, x), Some{y}, e1), e2))

# where m answers None, p has no pair
def none.nopair(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -x: X, e: {m(p, x) == None{} : Maybe<&2, Y>}) -> NoPair(~S, ~X, ~Y, ~(p => x => y => PGraph(~S, ~X, ~Y, ~m, p, x, y)), p, x):
  +y => ey => O.none.some(~Y, y, Equal.trans(Maybe<&2, Y>, None{}, m(p, x), Some{y}, Equal.sym(Maybe<&2, Y>, m(p, x), None{}, e), ey))

# a bind's pairs are its parts' pairs composed, both ways
def bind.comp(~A: Data, ~B: Data, r: Maybe<&2, A>, -k: A -> Maybe<&2, B>, -z: B, e: {Maybe.bind(&2, A, B, r, k) == Some{z} : Maybe<&2, B>}) -> &y: A -> ({r == Some{y} : Maybe<&2, A>} & {k(y) == Some{z} : Maybe<&2, B>}):
  match r:
    case None{}:
      Empty.absurd(&y: A -> ({None{} == Some{y} : Maybe<&2, A>} & {k(y) == Some{z} : Maybe<&2, B>}), O.none.some(~B, z, e))
    case Some{+y}:
      (y, ({==}, e))

def comp.bind(~A: Data, ~B: Data, -r: Maybe<&2, A>, -k: A -> Maybe<&2, B>, -y: A, -z: B, e1: {r == Some{y} : Maybe<&2, A>}, e2: {k(y) == Some{z} : Maybe<&2, B>}) -> {Maybe.bind(&2, A, B, r, k) == Some{z} : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, A>, r, Some{y}, e1) : {Maybe.bind(&2, A, B, _, k) == Some{z} : Maybe<&2, B>}
  e2

# Programs as arrows: the identity program means Id, a composite the
# composite of its parts' relations (g after f)
def RMId(~S: Data, ~X: Data, ~r: S -> X -> X -> Type, ~idS: S) -> Type:
  Eqv(~X, ~X, x => y => r(idS, x, y), x => y => Id(~X, x, y))

def RMComp(~S: Data, ~X: Data, ~r: S -> X -> X -> Type, ~compS: S -> S -> S) -> Type:
  @-g: S -> @+f: S -> Eqv(~X, ~X, x => z => r(compS(g, f), x, z), x => z => Comp(~X, ~X, ~X, a => b => r(f, a, b), a => b => r(g, a, b), x, z))

# at a function-level meaning that keeps them (MId, MComp), its graph
# keeps them: Functor.bend's level is the special case
def mid.of(~S: Data, ~X: Data, ~m: S -> X -> Maybe<&2, X>, ~idS: S, mi: N.MId(~S, ~X, ~m, ~idS), mi2: N.MId(~S, ~X, ~m, ~idS)) -> RMId(~S, ~X, ~(p => x => y => PGraph(~S, ~X, ~X, ~m, p, x, y)), ~idS):
  (+x => +y => e => O.some.inj(~X, x, y, Equal.trans(Maybe<&2, X>, Some{x}, m(idS, x), Some{y}, Equal.sym(Maybe<&2, X>, m(idS, x), Some{x}, mi(x)), e)),
   +x => +y => e => Equal.trans(Maybe<&2, X>, m(idS, x), Some{x}, Some{y}, mi2(x), Equal.cong(X, Maybe<&2, X>, v => Some{v}, x, y, e)))

def mcomp.of.l(~S: Data, ~X: Data, ~m: S -> X -> Maybe<&2, X>, ~compS: S -> S -> S, -g: S, +f: S, +x: X, -z: X, mc: {m(compS(g, f), x) == Maybe.bind(&2, X, X, m(f, x), y => m(g, y)) : Maybe<&2, X>}, e: {m(compS(g, f), x) == Some{z} : Maybe<&2, X>}) -> Comp(~X, ~X, ~X, a => b => PGraph(~S, ~X, ~X, ~m, f, a, b), a => b => PGraph(~S, ~X, ~X, ~m, g, a, b), x, z):
  bind.comp(~X, ~X, m(f, x), y => m(g, y), z, Equal.trans(Maybe<&2, X>, Maybe.bind(&2, X, X, m(f, x), y => m(g, y)), m(compS(g, f), x), Some{z}, Equal.sym(Maybe<&2, X>, m(compS(g, f), x), Maybe.bind(&2, X, X, m(f, x), y => m(g, y)), mc), e))

def mcomp.of.r.at(~S: Data, ~X: Data, ~m: S -> X -> Maybe<&2, X>, ~compS: S -> S -> S, -g: S, +f: S, +x: X, -z: X, mc: {m(compS(g, f), x) == Maybe.bind(&2, X, X, m(f, x), y => m(g, y)) : Maybe<&2, X>}, e: Comp(~X, ~X, ~X, a => b => PGraph(~S, ~X, ~X, ~m, f, a, b), a => b => PGraph(~S, ~X, ~X, ~m, g, a, b), x, z)) -> {m(compS(g, f), x) == Some{z} : Maybe<&2, X>}:
  match e:
    case Tuple{y, ab}:
      match ab:
        case Tuple{e1, e2}:
          Equal.trans(Maybe<&2, X>, m(compS(g, f), x), Maybe.bind(&2, X, X, m(f, x), v => m(g, v)), Some{z}, mc, comp.bind(~X, ~X, m(f, x), v => m(g, v), y, z, e1, e2))

def mcomp.of(~S: Data, ~X: Data, ~m: S -> X -> Maybe<&2, X>, ~compS: S -> S -> S, mc: N.MComp(~S, ~X, ~m, ~compS), mc2: N.MComp(~S, ~X, ~m, ~compS)) -> RMComp(~S, ~X, ~(p => x => y => PGraph(~S, ~X, ~X, ~m, p, x, y)), ~compS):
  g => f => (+x => +z => e => mcomp.of.l(~S, ~X, ~m, ~compS, g, f, x, z, mc(g, f, x), e),
             +x => +z => e => mcomp.of.r.at(~S, ~X, ~m, ~compS, g, f, x, z, mc2(g, f, x), e))
