import Base
import ./Order.bend as O
import ./Square.bend as Q
import ./Galois.bend as K
import ./Rel.bend as R
import ./RSquare.bend as RQ

# Level 5, relational: F -| G is a Galois connection between relation
# preorders.
#
# Language 1 (S1, X1, Y1, r1) and language 2 (S2, X2, Y2, r2), each a
# preorder by inclusion (Rel.RLe), F from 1 to 2 and G from 2 to 1, the
# values each way (e, e2 from 1 to 2; d, d2 back). F -| G is the hom-set
# bijection of those preorders (Galois.bend's HomL, HomR at RLe):
#
#     F(h) <= b   in language 2   ~   h <= G(b)   in language 1
#
# Each half needs half of the squares (RSquare.bend) and half of the
# round trips on values, as at function level: radj.l from F and G
# refining (RRef.at) and d . e, d2 . e2 the identity; radj.r from both
# having only their source's pairs (RBack.at) and e . d, e2 . d2 the
# identity. A program that never stops has no pair, so it sits at the
# bottom of its preorder and the adjunction holds there as anywhere; a
# translation that gives it a default value (a pair it lacks) loses
# radj.r (examples/cata/rec/). The unit and counit (radj.unit,
# radj.counit), the halves for every h and b (radj.homL, radj.homR, so
# Galois.bend's lemmas apply as they are), and refutations (rle.not,
# radj.not.l, radj.not.r) are as in Adj.bend.
#
# Adj.bend is the single-valued case: at function-level languages'
# graphs (Rel.PGraph) its adj.l and adj.r are radj.l and radj.r
# (adj.l.of, adj.r.of: the same statements, proved through the relational
# lemmas), and its bijection is this one, by conversion (homL.of, homR.of,
# and back: of.homL, of.homR).

# F(h) <= b gives h <= G(b)
def radj.l(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, -b: S2, rf: RQ.RRef.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~e, ~e2, h), rg: RQ.RRef.at(~S2, ~X2, ~Y2, ~r2, ~S1, ~X1, ~Y1, ~r1, ~G, ~d, ~d2, b), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}, le: R.RLe(~S2, ~X2, ~Y2, ~r2, F(h), b)) -> R.RLe(~S1, ~X1, ~Y1, ~r1, h, G(b)):
  +x => +v => ex =>
    %de(x) : r1(G(b), _, v)
    %de2(v) : r1(G(b), d(e(x)), _)
    rg(e(x), e2(v), le(e(x), e2(v), rf(x, v, ex)))

# h <= G(b) gives F(h) <= b
def radj.r(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, -b: S2, kf: RQ.RBack.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~d, ~d2, h), kg: RQ.RBack.at(~S2, ~X2, ~Y2, ~r2, ~S1, ~X1, ~Y1, ~r1, ~G, ~e, ~e2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}, le: R.RLe(~S1, ~X1, ~Y1, ~r1, h, G(b))) -> R.RLe(~S2, ~X2, ~Y2, ~r2, F(h), b):
  +y => +w => ey =>
    %ed(y) : r2(b, _, w)
    %ed2(w) : r2(b, e(d(y)), _)
    kg(d(y), d2(w), le(d(y), d2(w), kf(y, w, ey)))

# the unit, h <= G(F(h))
def radj.unit(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, rf: RQ.RRef.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~e, ~e2, h), rg: RQ.RRef.at(~S2, ~X2, ~Y2, ~r2, ~S1, ~X1, ~Y1, ~r1, ~G, ~d, ~d2, F(h)), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}) -> R.RLe(~S1, ~X1, ~Y1, ~r1, h, G(F(h))):
  radj.l(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, F(h), rf, rg, de, de2, R.rle.refl(~S2, ~X2, ~Y2, ~r2, F(h)))

# the counit, F(G(b)) <= b
def radj.counit(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -b: S2, kf: RQ.RBack.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~d, ~d2, G(b)), kg: RQ.RBack.at(~S2, ~X2, ~Y2, ~r2, ~S1, ~X1, ~Y1, ~r1, ~G, ~e, ~e2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}) -> R.RLe(~S2, ~X2, ~Y2, ~r2, F(G(b)), b):
  radj.r(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~G, ~e, ~d, ~e2, ~d2, G(b), b, kf, kg, ed, ed2, R.rle.refl(~S1, ~X1, ~Y1, ~r1, G(b)))

# The halves for every h and b: Galois.bend's bijection at the relation
# preorders
def radj.homL(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, rf: @+h: S1 -> RQ.RRef.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~e, ~e2, h), rg: @+b: S2 -> RQ.RRef.at(~S2, ~X2, ~Y2, ~r2, ~S1, ~X1, ~Y1, ~r1, ~G, ~d, ~d2, b), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}) -> K.HomL(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~r1, p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~r2, p, q)), ~F, ~G):
  +h => +b => le => radj.l(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, b, rf(h), rg(b), de, de2, le)

def radj.homR(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, kf: @+h: S1 -> RQ.RBack.at(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~d, ~d2, h), kg: @+b: S2 -> RQ.RBack.at(~S2, ~X2, ~Y2, ~r2, ~S1, ~X1, ~Y1, ~r1, ~G, ~e, ~e2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}) -> K.HomR(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~r1, p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~r2, p, q)), ~F, ~G):
  +h => +b => le => radj.r(~S1, ~X1, ~Y1, ~r1, ~S2, ~X2, ~Y2, ~r2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, b, kf(h), kg(b), ed, ed2, le)

# Refutations -------------------------------------------------------------------

# p <= q is refuted by one pair of p that q lacks
def rle.not(~S: Data, ~X: Data, ~Y: Data, ~r: S -> X -> Y -> Type, -p: S, -q: S, +x: X, +v: Y, ep: r(p, x, v), nq: r(q, x, v) -> Empty, le: R.RLe(~S, ~X, ~Y, ~r, p, q)) -> Empty:
  nq(le(x, v, ep))

# F -| G's right half is refuted by one h and b with h <= G(b) and not
# F(h) <= b
def radj.not.r(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, +h: S1, +b: S2, below: R.RLe(~S1, ~X1, ~Y1, ~r1, h, G(b)), not: R.RLe(~S2, ~X2, ~Y2, ~r2, F(h), b) -> Empty, hr: K.HomR(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~r1, p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~r2, p, q)), ~F, ~G)) -> Empty:
  not(hr(h, b, below))

# and its left half by one h with not h <= G(F(h))
def radj.not.l(~S1: Data, ~X1: Data, ~Y1: Data, ~r1: S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~r2: S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, +h: S1, not: R.RLe(~S1, ~X1, ~Y1, ~r1, h, G(F(h))) -> Empty, hl: K.HomL(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~r1, p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~r2, p, q)), ~F, ~G)) -> Empty:
  not(hl(h, F(h), R.rle.refl(~S2, ~X2, ~Y2, ~r2, F(h))))

# Adj.bend is the single-valued case --------------------------------------------

# Adj.bend's adj.l, proved by radj.l at the graphs
def adj.l.of(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, -b: S2, rf: Q.Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), rg: Q.Ref.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}, le: O.Le(~S2, ~X2, ~Y2, ~m2, F(h), b)) -> O.Le(~S1, ~X1, ~Y1, ~m1, h, G(b)):
  radj.l(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), ~F, ~G, ~e, ~d, ~e2, ~d2, h, b, rf, rg, de, de2, le)

# and adj.r by radj.r
def adj.r.of(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, -b: S2, kf: Q.Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~d, ~d2, h), kg: Q.Back.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~e, ~e2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}, le: O.Le(~S1, ~X1, ~Y1, ~m1, h, G(b))) -> O.Le(~S2, ~X2, ~Y2, ~m2, F(h), b):
  radj.r(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), ~F, ~G, ~e, ~d, ~e2, ~d2, h, b, kf, kg, ed, ed2, le)

# Adj.bend's bijection (at Order.bend's Le) is this one at the graphs,
# both ways, by conversion
def homL.of(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, hl: K.HomL(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G)) -> K.HomL(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), p, q)), ~F, ~G):
  hl

def of.homL(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, hl: K.HomL(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), p, q)), ~F, ~G)) -> K.HomL(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G):
  hl

def homR.of(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, hr: K.HomR(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G)) -> K.HomR(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), p, q)), ~F, ~G):
  hr

def of.homR(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, hr: K.HomR(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~(p => x => y => R.PGraph(~S1, ~X1, ~Y1, ~m1, p, x, y)), p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~(p => x => y => R.PGraph(~S2, ~X2, ~Y2, ~m2, p, x, y)), p, q)), ~F, ~G)) -> K.HomR(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G):
  hr
