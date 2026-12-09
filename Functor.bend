import Base
import ./Order.bend as O
import ./Square.bend as Q

# Level 2: functors. Two readings, both cata's.
#
# 1. Each language is a preorder of programs (Order.bend), so a functor
#    between them is a translation that keeps the order: if q implements
#    p, T(q) implements T(p) (fun.mono). It follows from the two halves of
#    T's square, given a way back on values that a undoes (a(a2(y)) is y,
#    b(b2(w)) is w). With ways back that undo a and b the other way
#    (a2(a(x)) is x, b2(b(v)) is v), T also reflects the order (fun.refl):
#    T(p) <= T(q) only when p <= q.
#
# 2. A language whose programs are arrows (one value type X for inputs
#    and answers, an identity program and a composition of programs, the
#    point-free fragment cata models) has a meaning that is itself a
#    functor into partial functions: the identity means Some, a composite
#    means the bind of its parts (MId, MComp: the meaning's homomorphism
#    laws, which an instance proves by its definition). A translation that
#    keeps identities and composition (KId, KComp) then has a square at a
#    composite as soon as it has one at the parts (sq.at.comp; sq.at.id):
#    its checks compose, so they can be cached part by part (cata's view
#    1). And a composite of translations that keep them keeps them
#    (keep.comp.id, keep.comp).

# T keeps the order: T(p) <= T(q) whenever p <= q
def fun.mono(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~a2: X2 -> X1, ~b2: Y2 -> Y1, -p: S1, -q: S1, kp: Q.Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a2, ~b2, p), rq: Q.Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, q), as: @+y: X2 -> {a(a2(y)) == y : X2}, bs: @+w: Y2 -> {b(b2(w)) == w : Y2}, le: O.Le(~S1, ~X1, ~Y1, ~m1, p, q)) -> O.Le(~S2, ~X2, ~Y2, ~m2, T(p), T(q)):
  +y => +w => e =>
    %as(y) : {m2(T(q), _) == Some{w} : Maybe<&2, Y2>}
    %bs(w) : {m2(T(q), a(a2(y))) == Some{_} : Maybe<&2, Y2>}
    rq(a2(y), b2(w), le(a2(y), b2(w), kp(y, w, e)))

# T reflects the order: p <= q whenever T(p) <= T(q)
def fun.refl(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~T: S1 -> S2, ~a: X1 -> X2, ~b: Y1 -> Y2, ~a2: X2 -> X1, ~b2: Y2 -> Y1, -p: S1, -q: S1, rp: Q.Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a, ~b, p), kq: Q.Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~T, ~a2, ~b2, q), ar: @+x: X1 -> {a2(a(x)) == x : X1}, br: @+v: Y1 -> {b2(b(v)) == v : Y1}, le: O.Le(~S2, ~X2, ~Y2, ~m2, T(p), T(q))) -> O.Le(~S1, ~X1, ~Y1, ~m1, p, q):
  +x => +v => e =>
    %ar(x) : {m1(q, _) == Some{v} : Maybe<&2, Y1>}
    %br(v) : {m1(q, a2(a(x))) == Some{_} : Maybe<&2, Y1>}
    kq(a(x), b(v), le(a(x), b(v), rp(x, v, e)))

# Programs as arrows ----------------------------------------------------------

# the meaning's homomorphism laws: the identity program means Some ...
def MId(~S: Data, ~X: Data, ~m: S -> X -> Maybe<&2, X>, ~idS: S) -> Type:
  @+x: X -> {m(idS, x) == Some{x} : Maybe<&2, X>}

# ... and a composite the bind of its parts
def MComp(~S: Data, ~X: Data, ~m: S -> X -> Maybe<&2, X>, ~compS: S -> S -> S) -> Type:
  @-g: S -> @-f: S -> @+x: X -> {m(compS(g, f), x) == Maybe.bind(&2, X, X, m(f, x), y => m(g, y)) : Maybe<&2, X>}

# T keeps identities and composition (on the nose, on the syntax)
def KId(~S1: Data, ~S2: Data, ~T: S1 -> S2, ~id1: S1, ~id2: S2) -> Type:
  {T(id1) == id2 : S2}

def KComp(~S1: Data, ~S2: Data, ~T: S1 -> S2, ~comp1: S1 -> S1 -> S1, ~comp2: S2 -> S2 -> S2) -> Type:
  @-g: S1 -> @-f: S1 -> {T(comp1(g, f)) == comp2(T(g), T(f)) : S2}

# the square at the identity program
def sq.at.id(~S1: Data, ~X1: Data, ~m1: S1 -> X1 -> Maybe<&2, X1>, ~S2: Data, ~X2: Data, ~m2: S2 -> X2 -> Maybe<&2, X2>, ~T: S1 -> S2, ~a: X1 -> X2, ~id1: S1, ~id2: S2, ki: KId(~S1, ~S2, ~T, ~id1, ~id2), mi1: MId(~S1, ~X1, ~m1, ~id1), mi2: MId(~S2, ~X2, ~m2, ~id2)) -> Q.Sq.at(~S1, ~X1, ~X1, ~m1, ~S2, ~X2, ~X2, ~m2, ~T, ~a, ~a, id1):
  +x =>
    %Equal.sym(S2, T(id1), id2, ki) : {O.mapM(~X1, ~X2, ~a, m1(id1, x)) == m2(_, a(x)) : Maybe<&2, X2>}
    %Equal.sym(Maybe<&2, X2>, m2(id2, a(x)), Some{a(x)}, mi2(a(x))) : {O.mapM(~X1, ~X2, ~a, m1(id1, x)) == _ : Maybe<&2, X2>}
    %Equal.sym(Maybe<&2, X1>, m1(id1, x), Some{x}, mi1(x)) : {O.mapM(~X1, ~X2, ~a, _) == Some{a(x)} : Maybe<&2, X2>}
    {==}

# the square at a composite, from the squares at its parts
def sq.at.comp(~S1: Data, ~X1: Data, ~m1: S1 -> X1 -> Maybe<&2, X1>, ~S2: Data, ~X2: Data, ~m2: S2 -> X2 -> Maybe<&2, X2>, ~T: S1 -> S2, ~a: X1 -> X2, ~comp1: S1 -> S1 -> S1, ~comp2: S2 -> S2 -> S2, -g: S1, +f: S1, kc: KComp(~S1, ~S2, ~T, ~comp1, ~comp2), mc1: MComp(~S1, ~X1, ~m1, ~comp1), mc2: MComp(~S2, ~X2, ~m2, ~comp2), sg: Q.Sq.at(~S1, ~X1, ~X1, ~m1, ~S2, ~X2, ~X2, ~m2, ~T, ~a, ~a, g), sf: Q.Sq.at(~S1, ~X1, ~X1, ~m1, ~S2, ~X2, ~X2, ~m2, ~T, ~a, ~a, f)) -> Q.Sq.at(~S1, ~X1, ~X1, ~m1, ~S2, ~X2, ~X2, ~m2, ~T, ~a, ~a, comp1(g, f)):
  +x =>
    %Equal.sym(S2, T(comp1(g, f)), comp2(T(g), T(f)), kc(g, f)) : {O.mapM(~X1, ~X2, ~a, m1(comp1(g, f), x)) == m2(_, a(x)) : Maybe<&2, X2>}
    %Equal.sym(Maybe<&2, X2>, m2(comp2(T(g), T(f)), a(x)), Maybe.bind(&2, X2, X2, m2(T(f), a(x)), z => m2(T(g), z)), mc2(T(g), T(f), a(x))) : {O.mapM(~X1, ~X2, ~a, m1(comp1(g, f), x)) == _ : Maybe<&2, X2>}
    %Equal.sym(Maybe<&2, X1>, m1(comp1(g, f), x), Maybe.bind(&2, X1, X1, m1(f, x), y => m1(g, y)), mc1(g, f, x)) : {O.mapM(~X1, ~X2, ~a, _) == Maybe.bind(&2, X2, X2, m2(T(f), a(x)), z => m2(T(g), z)) : Maybe<&2, X2>}
    %sf(x) : {O.mapM(~X1, ~X2, ~a, Maybe.bind(&2, X1, X1, m1(f, x), y => m1(g, y))) == Maybe.bind(&2, X2, X2, _, z => m2(T(g), z)) : Maybe<&2, X2>}
    O.bind.sq(~X1, ~X1, ~X2, ~X2, ~a, ~a, m1(f, x), y => m1(g, y), z => m2(T(g), z), sg)

# a composite of translations that keep identities keeps them
def keep.comp.id(~S1: Data, ~S2: Data, ~S3: Data, ~T: S1 -> S2, ~U: S2 -> S3, ~id1: S1, ~id2: S2, ~id3: S3, k1: KId(~S1, ~S2, ~T, ~id1, ~id2), k2: KId(~S2, ~S3, ~U, ~id2, ~id3)) -> KId(~S1, ~S3, ~(p => U(T(p))), ~id1, ~id3):
  Equal.trans(S3, U(T(id1)), U(id2), id3, Equal.cong(S2, S3, s => U(s), T(id1), id2, k1), k2)

# a composite of translations that keep composition keeps it
def keep.comp(~S1: Data, ~S2: Data, ~S3: Data, ~T: S1 -> S2, ~U: S2 -> S3, ~comp1: S1 -> S1 -> S1, ~comp2: S2 -> S2 -> S2, ~comp3: S3 -> S3 -> S3, k1: KComp(~S1, ~S2, ~T, ~comp1, ~comp2), k2: KComp(~S2, ~S3, ~U, ~comp2, ~comp3)) -> KComp(~S1, ~S3, ~(p => U(T(p))), ~comp1, ~comp3):
  g => f => Equal.trans(S3, U(T(comp1(g, f))), U(comp2(T(g), T(f))), comp3(U(T(g)), U(T(f))), Equal.cong(S2, S3, s => U(s), T(comp1(g, f)), comp2(T(g), T(f)), k1(g, f)), k2(T(g), T(f)))
