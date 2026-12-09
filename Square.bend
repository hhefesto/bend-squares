import Base
import ./Order.bend as O

# Level 3: the squares. A translation T from language 1 to language 2,
# with what it does to inputs (a) and to answers (b), means a commuting
# square of meanings:
#
#          m1(p, .)
#     X1 ------------> Maybe<Y1>
#      |                  |
#    a |                  | mapM(b)
#      v                  v
#     X2 ------------> Maybe<Y2>
#          m2(T(p), .)
#
# Sq.at(p): at every input, p's answer through b is T(p)'s answer at the
# input through a (Elliott's type class morphism: the meaning of the
# translated program is the translated meaning). Two halves of it, each
# useful alone where the square does not hold exactly:
#
#   Ref.at(p)   T(p) answers what p answers (through a and b), wherever p
#               answers: T refines. A translation that makes a partial
#               program total (Bend's total Nat.sub for Haskell's partial
#               one, a fuelled def's default where the fuel runs out) has
#               this half and not the other.
#   Back.at(p)  T(p) answers only what p answers: where T(p) answers w at
#               y, p answers w's b' at y's a' (a', b': the way back on
#               values).
#
# The library's own operation on translations is composition, and its
# meaning is the composite of the squares: the square of U after T is T's
# square pasted to U's (sq.comp; ref.comp, back.comp the halves), and the
# identity translation has the identity square (sq.id). That is the
# requirement of denotational design on the library itself: the meaning of
# a composed translation is the composed meaning.

# the square at p
def Sq.at(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, -p: S1) -> Type:
  @+x: X1 -> {O.mapM(~Y1, ~Y2, ~b, m1(p, x)) == m2(T(p), a(x)) : Maybe<&2, Y2>}

# T refines at p
def Ref.at(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, -p: S1) -> Type:
  @+x: X1 -> @+v: Y1 -> {m1(p, x) == Some{v} : Maybe<&2, Y1>} -> {m2(T(p), a(x)) == Some{b(v)} : Maybe<&2, Y2>}

# T answers only what p answers, at p (a', b': values back)
def Back.at(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X2 -> X1, ~b: Y2 -> Y1, -p: S1) -> Type:
  @+y: X2 -> @+w: Y2 -> {m2(T(p), y) == Some{w} : Maybe<&2, Y2>} -> {m1(p, a(y)) == Some{b(w)} : Maybe<&2, Y1>}

# A square refines
def sq.ref(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, -p: S1, sq: Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p)) -> Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p):
  +x => +v => e =>
    %sq(x) : {_ == Some{b(v)} : Maybe<&2, Y2>}
    %Equal.sym(Maybe<&2, Y1>, m1(p, x), Some{v}, e) : {O.mapM(~Y1, ~Y2, ~b, _) == Some{b(v)} : Maybe<&2, Y2>}
    {==}

# A square answers only what p answers, where the way back on inputs (a')
# is a right inverse of a (a(a'(y)) is y) and on answers (b') a left
# inverse of b (b'(b(v)) is v)
def sq.back(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~a2: X2 -> X1, ~b2: Y2 -> Y1, +p: S1, sq: Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p), as: @+y: X2 -> {a(a2(y)) == y : X2}, bl: @+v: Y1 -> {b2(b(v)) == v : Y1}) -> Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a2, ~b2, p):
  +y => +w => e =>
    O.mapM.inv(~Y1, ~Y2, ~b, ~b2, bl, m1(p, a2(y)), w,
      Equal.trans(Maybe<&2, Y2>, O.mapM(~Y1, ~Y2, ~b, m1(p, a2(y))), m2(T(p), a(a2(y))), Some{w}, sq(a2(y)),
        Equal.trans(Maybe<&2, Y2>, m2(T(p), a(a2(y))), m2(T(p), y), Some{w},
          Equal.cong(X2, Maybe<&2, Y2>, z => m2(T(p), z), a(a2(y)), y, as(y)), e)))

# The identity translation has the identity square
def sq.id(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, +p: S) -> Sq.at(~S, ~X, ~Y, ~m, ~S, ~X, ~Y, ~m, ~(q => q), ~(x => x), ~(v => v), p):
  +x => O.mapM.id(~Y, m(p, x))

# The composite translation's square is the two squares pasted: U after T
# means U's meaning after T's
def sq.comp(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~S3: Data, ~X3: Data, ~Y3: Data, ~m3: S3 -> X3 -> Maybe<&2, Y3>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~U: S2 -> S3, ~c: X2 -> X3, ~d: Y2 -> Y3, +p: S1, s1: Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p), s2: Sq.at(~S2, ~X2, ~Y2, ~m2, ~S3, ~X3, ~Y3, ~m3, ~U, ~c, ~d, T(p))) -> Sq.at(~S1, ~X1, ~Y1, ~m1, ~S3, ~X3, ~Y3, ~m3, ~(q => U(T(q))), ~(x => c(a(x))), ~(v => d(b(v))), p):
  +x => Equal.trans(Maybe<&2, Y3>, O.mapM(~Y1, ~Y3, ~(v => d(b(v))), m1(p, x)), O.mapM(~Y2, ~Y3, ~d, O.mapM(~Y1, ~Y2, ~b, m1(p, x))), m3(U(T(p)), c(a(x))),
    Equal.sym(Maybe<&2, Y3>, O.mapM(~Y2, ~Y3, ~d, O.mapM(~Y1, ~Y2, ~b, m1(p, x))), O.mapM(~Y1, ~Y3, ~(v => d(b(v))), m1(p, x)), O.mapM.comp(~Y1, ~Y2, ~Y3, ~b, ~d, m1(p, x))),
    Equal.trans(Maybe<&2, Y3>, O.mapM(~Y2, ~Y3, ~d, O.mapM(~Y1, ~Y2, ~b, m1(p, x))), O.mapM(~Y2, ~Y3, ~d, m2(T(p), a(x))), m3(U(T(p)), c(a(x))),
      Equal.cong(Maybe<&2, Y2>, Maybe<&2, Y3>, r => O.mapM(~Y2, ~Y3, ~d, r), O.mapM(~Y1, ~Y2, ~b, m1(p, x)), m2(T(p), a(x)), s1(x)),
      s2(a(x))))

# The halves compose too
def ref.id(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S) -> Ref.at(~S, ~X, ~Y, ~m, ~S, ~X, ~Y, ~m, ~(q => q), ~(x => x), ~(v => v), p):
  +x => +v => e => e

def ref.comp(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~S3: Data, ~X3: Data, ~Y3: Data, ~m3: S3 -> X3 -> Maybe<&2, Y3>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~U: S2 -> S3, ~c: X2 -> X3, ~d: Y2 -> Y3, -p: S1, r1: Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p), r2: Ref.at(~S2, ~X2, ~Y2, ~m2, ~S3, ~X3, ~Y3, ~m3, ~U, ~c, ~d, T(p))) -> Ref.at(~S1, ~X1, ~Y1, ~m1, ~S3, ~X3, ~Y3, ~m3, ~(q => U(T(q))), ~(x => c(a(x))), ~(v => d(b(v))), p):
  +x => +v => e => r2(a(x), b(v), r1(x, v, e))

def back.id(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S) -> Back.at(~S, ~X, ~Y, ~m, ~S, ~X, ~Y, ~m, ~(q => q), ~(x => x), ~(v => v), p):
  +y => +w => e => e

# T's way back after U's: c2, d2 take language 3's values to language 2's,
# a2, b2 language 2's to language 1's
def back.comp(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~S3: Data, ~X3: Data, ~Y3: Data, ~m3: S3 -> X3 -> Maybe<&2, Y3>, ~T: S1 -> S2, ~a2: X2 -> X1, ~b2: Y2 -> Y1, ~U: S2 -> S3, ~c2: X3 -> X2, ~d2: Y3 -> Y2, -p: S1, k1: Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a2, ~b2, p), k2: Back.at(~S2, ~X2, ~Y2, ~m2, ~S3, ~X3, ~Y3, ~m3, ~U, ~c2, ~d2, T(p))) -> Back.at(~S1, ~X1, ~Y1, ~m1, ~S3, ~X3, ~Y3, ~m3, ~(q => U(T(q))), ~(y => a2(c2(y))), ~(w => b2(d2(w))), p):
  +y => +w => e => k1(c2(y), d2(w), k2(y, w, e))
