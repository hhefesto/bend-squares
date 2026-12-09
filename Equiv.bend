import Base
import ./Order.bend as O
import ./Square.bend as Q
import ./Galois.bend as K
import ./Adj.bend as A
import ./Back.bend as B

# Level 6: an equivalence. Where F's and G's squares hold exactly, at
# every program, and the values go both ways and come back (d undoes e and
# e undoes d, on inputs; d2 and e2 on answers), F -| G and G -| F: each
# translation is a left and a right adjoint of the other, the unit and the
# counit are invertible (unit.inv, counit.inv), and the two languages'
# orders are equivalent. This is cata's fragment at Natural (adj/PROOF.bend
# section 3) and bendbis's Bend and Bendbis (impl/adj/Adj.bend), stated
# once.
#
# Every hypothesis is a global fact an instance proves once (sf, sg: the
# squares at every program; the round trips at every value) and passes
# by name; a lemma that uses a fact twice asks for it twice.

# F -| G, one way ...
def eq.FG.l(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, sf: @+h: S1 -> Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), sg: @+b: S2 -> Q.Sq.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}) -> K.HomL(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G):
  A.adj.homL(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2,
    +h => Q.sq.ref(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h, sf(h)),
    +b => Q.sq.ref(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b, sg(b)), de, de2)

# ... and the other
def eq.FG.r(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, sf: @+h: S1 -> Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), sg: @+b: S2 -> Q.Sq.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}, de: @+x: X1 -> {d(e(x)) == x : X1}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}, edb: @+y: X2 -> {e(d(y)) == y : X2}, ed2b: @+w: Y2 -> {e2(d2(w)) == w : Y2}) -> K.HomR(~S1, ~S2, ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~F, ~G):
  A.adj.homR(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2,
    +h => Q.sq.back(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, ~d, ~d2, h, sf(h), ed, de2),
    +b => Q.sq.back(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, ~e, ~e2, b, sg(b), de, ed2), edb, ed2b)

# G -| F: the same lemmas, the languages swapped
def eq.GF.l(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, sf: @+h: S1 -> Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), sg: @+b: S2 -> Q.Sq.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}) -> K.HomL(~S2, ~S1, ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~G, ~F):
  eq.FG.l(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~F, ~d, ~e, ~d2, ~e2, sg, sf, ed, ed2)

def eq.GF.r(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, sf: @+h: S1 -> Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), sg: @+b: S2 -> Q.Sq.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), de: @+x: X1 -> {d(e(x)) == x : X1}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}, ed: @+y: X2 -> {e(d(y)) == y : X2}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}, deb: @+x: X1 -> {d(e(x)) == x : X1}, de2b: @+v: Y1 -> {d2(e2(v)) == v : Y1}) -> K.HomR(~S2, ~S1, ~(p => q => O.Le(~S2, ~X2, ~Y2, ~m2, p, q)), ~(p => q => O.Le(~S1, ~X1, ~Y1, ~m1, p, q)), ~G, ~F):
  eq.FG.r(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~F, ~d, ~e, ~d2, ~e2, sg, sf, de, ed2, ed, de2, deb, de2b)

# the unit is invertible: G(F(h)) <= h
def unit.inv(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, +h: S1, sf: Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, h), sg: Q.Sq.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, F(h)), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}) -> O.Le(~S1, ~X1, ~Y1, ~m1, G(F(h)), h):
  O.le.same(~S1, ~X1, ~Y1, ~m1, G(F(h)), h, B.back.same(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~G, ~e, ~d, ~e2, ~d2, h, sf, sg, de, de2))

# the counit is invertible: b <= F(G(b))
def counit.inv(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~X2: Data, ~Y2: Data, ~m2: S2 -> X2 -> Maybe<&2, Y2>, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, +b: S2, sg: Q.Sq.at(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~d, ~d2, b), sf: Q.Sq.at(~S1, ~X1, ~Y1, ~m1, ~S2, ~X2, ~Y2, ~m2, ~F, ~e, ~e2, G(b)), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}) -> O.Le(~S2, ~X2, ~Y2, ~m2, b, F(G(b))):
  O.le.same(~S2, ~X2, ~Y2, ~m2, b, F(G(b)), O.same.sym(~S2, ~X2, ~Y2, ~m2, F(G(b)), b, B.back.same(~S2, ~X2, ~Y2, ~m2, ~S1, ~X1, ~Y1, ~m1, ~G, ~F, ~d, ~e, ~d2, ~e2, b, sg, sf, ed, ed2)))
