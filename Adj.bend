import Base
import ./Order.bend as O
import ./Square.bend as Q
import ./Galois.bend as K

# Level 5 at languages: "b correctly implements h", on either side.
#
# Language 1 (S1, X1, Y1, m1) and language 2 (S2, X2, Y2, m2), F from 1
# to 2 and G from 2 to 1, and the values each way: e (inputs) and e2
# (answers) from 1 to 2, d and d2 from 2 to 1. F -| G is the bijection
#
#     F(h) <= b   in language 2   ~   h <= G(b)   in language 1
#
# so "b implements h" can be checked on whichever side is easier (cata:
# Haskell with GHC, Bend with BendTT). Each half needs only half of the
# squares and half of the round trips on values (adj.l, adj.r):
#
#   adj.l   F(h) <= b gives h <= G(b), when F and G refine (Q.Ref.at, at h
#           and at b) and the values come back (d(e(x)) is x, d2(e2(v))
#           is v);
#   adj.r   h <= G(b) gives F(h) <= b, when F and G answer only what their
#           programs answer (Q.Back.at) and the values come back the other
#           way (e(d(y)) is y, e2(d2(w)) is w).
#
# A translation that is more defined than its source (a total Nat.sub for
# a partial one, a fuelled def's default) has adj.l and may lose adj.r:
# cata's F.tot and its fuel (examples/cata/). G -| F is the same two
# lemmas with the languages swapped. adj.homL and adj.homR are the
# bijection's halves for every h and b, in Galois.bend's terms, so its
# lemmas (unit, counit, triangles, composition, uniqueness, equivalence)
# apply to languages as they are. adj.not.l and adj.not.r say how an
# adjunction is refuted: by one h (and b) where the half fails.

# F(h) <= b gives h <= G(b)
def adj.l(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, -b: S2, rf: Q.Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), rg: Q.Ref.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}, le: O.Le(~S2, ~X2, ~Y2, ~m2, F(h), b)) -> O.Le(~S1, ~X1, ~Y1, ~m1, h, G(b)):
  +x => +v => ex =>
    %de(x) : {m1(G(b), _) == Some{v} : Maybe<&2, Y1>}
    %de2(v) : {m1(G(b), d(e(x))) == Some{_} : Maybe<&2, Y1>}
    rg(e(x), e2(v), le(e(x), e2(v), rf(x, v, ex)))

# h <= G(b) gives F(h) <= b
def adj.r(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, -b: S2, kf: Q.Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~d, ~d2, h), kg: Q.Back.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~e, ~e2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}, le: O.Le(~S1, ~X1, ~Y1, ~m1, h, G(b))) -> O.Le(~S2, ~X2, ~Y2, ~m2, F(h), b):
  +y => +w => ey =>
    %ed(y) : {m2(b, _) == Some{w} : Maybe<&2, Y2>}
    %ed2(w) : {m2(b, e(d(y))) == Some{_} : Maybe<&2, Y2>}
    kg(d(y), d2(w), le(d(y), d2(w), kf(y, w, ey)))

# the unit, h <= G(F(h))
def adj.unit(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, rf: Q.Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), rg: Q.Ref.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, F(h)), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}) -> O.Le(~S1, ~X1, ~Y1, ~m1, h, G(F(h))):
  adj.l(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, F(h), rf, rg, de, de2, O.le.refl(~S2, ~X2, ~Y2, ~m2, F(h)))

# the counit, F(G(b)) <= b
def adj.counit(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -b: S2, kf: Q.Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~d, ~d2, G(b)), kg: Q.Back.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~e, ~e2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}) -> O.Le(~S2, ~X2, ~Y2, ~m2, F(G(b)), b):
  adj.r(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2, G(b), b, kf, kg, ed, ed2, O.le.refl(~S1, ~X1, ~Y1, ~m1, G(b)))

# The halves for every h and b, as Galois.bend's hom-set maps between the
# two languages' orders
def adj.homL(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, rf: @+h: S1 -> Q.Ref.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), rg: @+b: S2 -> Q.Ref.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}) -> K.HomL(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G):
  +h => +b => le => adj.l(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, b, rf(h), rg(b), de, de2, le)

def adj.homR(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, kf: @+h: S1 -> Q.Back.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~d, ~d2, h), kg: @+b: S2 -> Q.Back.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~e, ~e2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}) -> K.HomR(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G):
  +h => +b => le => adj.r(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, b, kf(h), kg(b), ed, ed2, le)

# The halves from exact squares. adj.l needs the round trips d . e and
# d2 . e2; adj.r all four (two for the squares' way back, and e . d and
# e2 . d2 once more for the half itself: each hypothesis is used once,
# Bend's closures being affine, so a fact needed twice is asked twice).
def sq.adj.l(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, -h: S1, -b: S2, sf: Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), sg: Q.Sq.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}, le: O.Le(~S2, ~X2, ~Y2, ~m2, F(h), b)) -> O.Le(~S1, ~X1, ~Y1, ~m1, h, G(b)):
  adj.l(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, b,
    Q.sq.ref(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h, sf),
    Q.sq.ref(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b, sg), de, de2, le)

def sq.adj.r(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, +h: S1, +b: S2, sf: Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), sg: Q.Sq.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}, de: @+x: X1 -> {d(e(x)) == x : X1}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}, edb: @+y: X2 -> {e(d(y)) == y : X2}, ed2b: @+w: Y2 -> {e2(d2(w)) == w : Y2}, le: O.Le(~S1, ~X1, ~Y1, ~m1, h, G(b))) -> O.Le(~S2, ~X2, ~Y2, ~m2, F(h), b):
  adj.r(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, b,
    Q.sq.back(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, ~d, ~d2, h, sf, ed, de2),
    Q.sq.back(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, ~e, ~e2, b, sg, de, ed2), edb, ed2b, le)

# Refutations -------------------------------------------------------------------

# p <= q is refuted by one input where p answers v and q does not
def le.not(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -q: S, +x: X, +v: Y, ep: {m(p, x) == Some{v} : Maybe<&2, Y>}, nq: {m(q, x) == Some{v} : Maybe<&2, Y>} -> Empty, le: O.Le(~S, ~X, ~Y, ~m, p, q)) -> Empty:
  nq(le(x, v, ep))

# F -| G's right half is refuted by one h and b with h <= G(b) and not
# F(h) <= b: F is then no left adjoint of G
def adj.not.r(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, +h: S1, +b: S2, below: O.Le(~S1, ~X1, ~Y1, ~m1, h, G(b)), not: O.Le(~S2, ~X2, ~Y2, ~m2, F(h), b) -> Empty, hr: K.HomR(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G)) -> Empty:
  not(hr(h, b, below))

# and its left half, so its unit, by one h with not h <= G(F(h))
def adj.not.l(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, +h: S1, not: O.Le(~S1, ~X1, ~Y1, ~m1, h, G(F(h))) -> Empty, hl: K.HomL(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G)) -> Empty:
  not(hl(h, F(h), O.le.refl(~S2, ~X2, ~Y2, ~m2, F(h))))
