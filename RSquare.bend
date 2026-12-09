import Base
import ./Order.bend as O
import ./Square.bend as Q
import ./Rel.bend as R

# Levels 2 and 3, relational: a translation means a square of relations.
#
# Language 1 (S1, X1, Y1, r1) and language 2 (S2, X2, Y2, r2), relational
# (Rel.bend), and T from 1 to 2 with a (inputs) and b (answers). T at p
# means the square of relations
#
#     p's pairs, through a and b   =   T(p)'s pairs at a's inputs
#
# (RSq.at). Its two inclusions are the halves the adjunction needs, as in
# Square.bend: RRef.at (every pair of p, through a and b, is one of T(p):
# T refines) and RImg.at (every pair of T(p) at a(x) comes from one of p
# through b). Where values come back (a2, b2), RBack.at says T(p) has only
# p's pairs (rsq.back). A translation that keeps a pair where its source
# has none (a total Nat.sub for Natural's partial -, a fuelled def's
# default where its fuel runs out) has RRef.at and not RBack.at.
#
# The identity translation and composites (rref.id, rref.comp, rback.id,
# rback.comp) are the identity and the pasting of squares; a translation
# with both halves keeps and reflects the order (rfun.mono, rfun.refl).
# At function-level languages, through their graphs (Rel.PGraph),
# Square.bend's Ref.at and Back.at are these halves by conversion
# (ref.of, back.of), and Sq.at gives RSq.at (sq.of): Square.bend and
# Functor.bend's fun.mono and fun.refl are the single-valued case.

# T refines at p: p's pairs, through a and b, are T(p)'s
def RRef.at(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, -p: S1) -> Type:
  @+x: X1 -> @+v: Y1 -> r1(p, x, v) -> r2(T(p), a(x), b(v))

# T(p)'s pairs at a(x) are p's, through b
def RImg.at(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, -p: S1) -> Type:
  @+x: X1 -> @+w: Y2 -> r2(T(p), a(x), w) -> &v: Y1 -> (r1(p, x, v) & {b(v) == w : Y2})

# the square at p: both
def RSq.at(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, -p: S1) -> Type:
  RRef.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a, ~b, p) & RImg.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a, ~b, p)

# T(p) has only p's pairs (a', b': the way back on values)
def RBack.at(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~a: X2 -> X1, ~b: Y2 -> Y1, -p: S1) -> Type:
  @+y: X2 -> @+w: Y2 -> r2(T(p), y, w) -> r1(p, a(y), b(w))

# A square refines ...
def rsq.ref(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, -p: S1, sq: RSq.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a, ~b, p)) -> RRef.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a, ~b, p):
  match sq:
    case Tuple{rf, im}:
      rf

# ... and has only p's pairs, where a2 is a right inverse of a and b2 a
# left inverse of b
def rsq.back.at(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~Y2: Data, ~b: Y1 -> Y2, ~b2: Y2 -> Y1, -p: S1, -x: X1, -w: Y2, bl: @+v: Y1 -> {b2(b(v)) == v : Y1}, e: &v: Y1 -> (r1(p, x, v) & {b(v) == w : Y2})) -> r1(p, x, b2(w)):
  match e:
    case Tuple{+v, re}:
      match re:
        case Tuple{r, eb}:
          %eb : r1(p, x, b2(_))
          %Equal.sym(Y1, b2(b(v)), v, bl(v)) : r1(p, x, _)
          r

# T(p)'s pair at y is one at a(a2(y))
def rsq.back.in(~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, -q: S2, -y2: X2, -y: X2, -w: Y2, ey: {y2 == y : X2}, e: r2(q, y, w)) -> r2(q, y2, w):
  %Equal.sym(X2, y2, y, ey) : r2(q, _, w)
  e

def rsq.back(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~a2: X2 -> X1, ~b2: Y2 -> Y1, -p: S1, sq: RSq.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a, ~b, p), as: @+y: X2 -> {a(a2(y)) == y : X2}, bl: @+v: Y1 -> {b2(b(v)) == v : Y1}) -> RBack.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a2, ~b2, p):
  match sq:
    case Tuple{rf, im}:
      +y => +w => e =>
        rsq.back.at(~S1, ~X1, ~Y1, ~r1, ~Y2, ~b, ~b2, p, a2(y), w, bl, im(a2(y), w, rsq.back.in(~S2, ~X2, ~Y2, ~r2, T(p), a(a2(y)), y, w, as(y), e)))

# The identity translation and composites: the halves compose
def rref.id(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S) -> RRef.at(~S, ~X, ~Y, ~r, ~S, ~X, ~Y, ~r, ~(q => q), ~(x => x), ~(v => v), p):
  +x => +v => e => e

def rref.comp(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~S3: Data, ~X3: Data, ~Y3: Data, ~r3: S3 -> X3 -> Y3 -> Type, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~U: S2 -> S3, ~c: X2 -> X3, ~d: Y2 -> Y3, -p: S1, f1: RRef.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a, ~b, p), f2: RRef.at(~S2, ~X2, ~Y2, ~r2, ~S3, ~X3, ~Y3, ~r3, ~U, ~c, ~d, T(p))) -> RRef.at(~S1, ~X1, ~Y1, ~r1, ~S3, ~X3, ~Y3, ~r3, ~(q => U(T(q))), ~(x => c(a(x))), ~(v => d(b(v))), p):
  +x => +v => e => f2(a(x), b(v), f1(x, v, e))

def rback.id(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S) -> RBack.at(~S, ~X, ~Y, ~r, ~S, ~X, ~Y, ~r, ~(q => q), ~(x => x), ~(v => v), p):
  +y => +w => e => e

def rback.comp(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~S3: Data, ~X3: Data, ~Y3: Data, ~r3: S3 -> X3 -> Y3 -> Type, ~T: S1 -> S2, ~a2: X2 -> X1, ~b2: Y2 -> Y1, ~U: S2 -> S3, ~c2: X3 -> X2, ~d2: Y3 -> Y2, -p: S1, k1: RBack.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a2, ~b2, p), k2: RBack.at(~S2, ~X2, ~Y2, ~r2, ~S3, ~X3, ~Y3, ~r3, ~U, ~c2, ~d2, T(p))) -> RBack.at(~S1, ~X1, ~Y1, ~r1, ~S3, ~X3, ~Y3, ~r3, ~(q => U(T(q))), ~(y => a2(c2(y))), ~(w => b2(d2(w))), p):
  +y => +w => e => k1(c2(y), d2(w), k2(y, w, e))

# A translation with both halves keeps the order ...
def rfun.mono(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~a2: X2 -> X1, ~b2: Y2 -> Y1, -p: S1, -q: S1, kp: RBack.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a2, ~b2, p), rq: RRef.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a, ~b, q), as: @+y: X2 -> {a(a2(y)) == y : X2}, bs: @+w: Y2 -> {b(b2(w)) == w : Y2}, le: R.RLe(~S1, ~X1, ~Y1, ~r1, p, q)) -> R.RLe(~S2, ~X2, ~Y2, ~r2, T(p), T(q)):
  +y => +w => e =>
    %as(y) : r2(T(q), _, w)
    %bs(w) : r2(T(q), a(a2(y)), _)
    rq(a2(y), b2(w), le(a2(y), b2(w), kp(y, w, e)))

# ... and reflects it
def rfun.refl(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~a2: X2 -> X1, ~b2: Y2 -> Y1, -p: S1, -q: S1, rp: RRef.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a, ~b, p), kq: RBack.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~T, ~a2, ~b2, q), ar: @+x: X1 -> {a2(a(x)) == x : X1}, br: @+v: Y1 -> {b2(b(v)) == v : Y1}, le: R.RLe(~S2, ~X2, ~Y2, ~r2, T(p), T(q))) -> R.RLe(~S1, ~X1, ~Y1, ~r1, p, q):
  +x => +v => e =>
    %ar(x) : r1(q, _, v)
    %br(v) : r1(q, a2(a(x)), _)
    kq(a(x), b(v), le(a(x), b(v), rp(x, v, e)))

# Function-level squares are the single-valued case ----------------------------

# Square.bend's halves are these at the graphs, by conversion
def ref.of(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, -p: S1, rf: Q.Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p)) -> RRef.at(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), ~T, ~a, ~b, p):
  rf

def back.of(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X2 -> X1, ~b: Y2 -> Y1, -p: S1, kf: Q.Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p)) -> RBack.at(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), ~T, ~a, ~b, p):
  kf

# where p's answer through b is T(p)'s, T(p)'s answer w comes from p's
def img.at(~Y1: Data, ~Y2: Data, ~b: Y1 -> Y2, r: Maybe<&2, Y1>, -s: Maybe<&2, Y2>, -w: Y2, sq: {O.mapM(~Y1, ~Y2, ~b, r) == s : Maybe<&2, Y2>}, e: {s == Some{w} : Maybe<&2, Y2>}) -> &v: Y1 -> ({r == Some{v} : Maybe<&2, Y1>} & {b(v) == w : Y2}):
  match r:
    case None{}:
      Empty.absurd(&v: Y1 -> ({None{} == Some{v} : Maybe<&2, Y1>} & {b(v) == w : Y2}), O.none.some(~Y2, w, Equal.trans(Maybe<&2, Y2>, None{}, s, Some{w}, sq, e)))
    case Some{+u}:
      (u, ({==}, O.some.inj(~Y2, b(u), w, Equal.trans(Maybe<&2, Y2>, Some{b(u)}, s, Some{w}, sq, e))))

# and Square.bend's square gives the relational one
def sq.of(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, +p: S1, sq: Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p), sq2: Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p)) -> RSq.at(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), ~T, ~a, ~b, p):
  (Q.sq.ref(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p, sq),
   +x => +w => e => img.at(~Y1, ~Y2, ~b, m1(p, x), m2(T(p), a(x)), w, sq2(x), e))
