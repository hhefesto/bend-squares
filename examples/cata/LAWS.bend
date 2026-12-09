# cata's fragment (examples/cata/Core.bend, a copy of cata's adj/Core.bend)
# through the library, level by level: Haskell's point-free programs and
# Bend's, F (hs2bend) and G (bend2hs) between them (Lang.bend names the
# languages). cata proved these in adj/PROOF.bend one by one; here each
# is the library's generic lemma at this instance, given cata's own facts
# (Facts.bend: the values' round trips and the two squares, by induction
# on the program). PROOF.bend proves every law: `bend PROOF.bend
# --verdict`.
#
# The refuted laws at the end say Empty: a proof of one is a refutation.
# F.tot (F as cata had it, Haskell's partial mod to Bend's total one) is
# no left adjoint of G; and at Int, F -| G fails, off by -1: the identity
# answers -1 at -1, where G's Haskell, at Natural, errs (cata's INT/HSINT
# counterexample). mutants.zsh holds the claims those refute (F -| G at
# Int, F.tot -| G) and checks that the checker refuses them.

import Base
import ../../Order.bend as O
import ../../Square.bend as Q
import ../../Functor.bend as N
import ../../Galois.bend as K
import ./Core.bend as C
import ./Lang.bend as L

# 1. Homomorphism: F and G commute with the constructors (two of them as
# the library's KId and KComp; folds, cata's catamorphisms, the same way)

law F.id:
  N.KId(~C.HTm, ~C.BTm, ~C.F, ~C.HId{}, ~C.BId{})

law F.comp:
  N.KComp(~C.HTm, ~C.BTm, ~C.F, ~(g => f => C.HComp{g, f}), ~(g => f => C.BComp{g, f}))

law F.fold:
  for z: C.HTm
  for s: C.HTm
  {C.F(C.HFold{z, s}) == C.BFold{C.F(z), C.F(s)} : C.BTm}

law G.id:
  N.KId(~C.BTm, ~C.HTm, ~C.G, ~C.BId{}, ~C.HId{})

law G.comp:
  N.KComp(~C.BTm, ~C.HTm, ~C.G, ~(g => f => C.BComp{g, f}), ~(g => f => C.HComp{g, f}))

law G.fold:
  for z: C.BTm
  for s: C.BTm
  {C.G(C.BFold{z, s}) == C.HFold{C.G(z), C.G(s)} : C.HTm}

# 2. Functor: each meaning sends the identity to Some and a composite to
# the bind of its parts; so F's square at a composite is its squares at
# the parts (checks compose); and F keeps and reflects the order

law mh.id:
  N.MId(~C.HTm, ~C.HV, ~L.mh, ~C.HId{})

law mh.comp:
  N.MComp(~C.HTm, ~C.HV, ~L.mh, ~(g => f => C.HComp{g, f}))

law mb.id:
  N.MId(~C.BTm, ~C.BV, ~L.mb, ~C.BId{})

law mb.comp:
  N.MComp(~C.BTm, ~C.BV, ~L.mb, ~(g => f => C.BComp{g, f}))

law sq.comp:
  for -g: C.HTm
  for +f: C.HTm
  for sg: Q.Sq.at(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, g)
  for sf: Q.Sq.at(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, f)
  Q.Sq.at(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, C.HComp{g, f})

law F.mono:
  for +p: C.HTm
  for +q: C.HTm
  for le: O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)
  O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, C.F(p), C.F(q))

law F.refl:
  for +p: C.HTm
  for +q: C.HTm
  for le: O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, C.F(p), C.F(q))
  O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)

# 3. Squares: F's Bend means what the Haskell means, through enc, at every
# program and input; G's Haskell what the Bend means, through dec; and
# the round trip's square is the two pasted

law sq.F:
  for +h: C.HTm
  Q.Sq.at(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, h)

law sq.G:
  for +b: C.BTm
  Q.Sq.at(~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.G, ~C.dec, ~C.dec, b)

law sq.GF:
  for +h: C.HTm
  Q.Sq.at(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~(q => C.G(C.F(q))), ~(x => C.dec(C.enc(x))), ~(v => C.dec(C.enc(v))), h)

# 4. The way back: G(F(h)) means what h means, F(G(b)) what b means

law back.GF:
  for +h: C.HTm
  O.Same(~C.HTm, ~C.HV, ~C.HV, ~L.mh, C.G(C.F(h)), h)

law back.FG:
  for +b: C.BTm
  O.Same(~C.BTm, ~C.BV, ~C.BV, ~L.mb, C.F(C.G(b)), b)

# 5. The adjunction F -| G: F(h) <= b exactly when h <= G(b); its unit
# and counit

law adj.FG.l:
  K.HomL(~C.HTm, ~C.BTm, ~(p => q => O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)), ~(p => q => O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p, q)), ~C.F, ~C.G)

law adj.FG.r:
  K.HomR(~C.HTm, ~C.BTm, ~(p => q => O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)), ~(p => q => O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p, q)), ~C.F, ~C.G)

law unit:
  for +h: C.HTm
  O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, h, C.G(C.F(h)))

law counit:
  for +b: C.BTm
  O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, C.F(C.G(b)), b)

# 6. An equivalence: G -| F too, the unit and the counit invertible

law adj.GF.l:
  K.HomL(~C.BTm, ~C.HTm, ~(p => q => O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p, q)), ~(p => q => O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)), ~C.G, ~C.F)

law adj.GF.r:
  K.HomR(~C.BTm, ~C.HTm, ~(p => q => O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p, q)), ~(p => q => O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)), ~C.G, ~C.F)

law unit.inv:
  for +h: C.HTm
  O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, C.G(C.F(h)), h)

law counit.inv:
  for +b: C.BTm
  O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, b, C.F(C.G(b)))

# Refuted. F.tot: h0 (x `mod` 0) errs everywhere, so it is below G(b7)
# (b7 the constant 7); F.tot(h0) answers 0 at 0, so it is not below b7;
# so F.tot -| G's right half is false: F.tot is no left adjoint of G.

law tot.below:
  O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, L.h0(), C.G(L.b7()))

law tot.not:
  for le: O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, C.F.tot(L.h0()), L.b7())
  Empty

law tot.not.left:
  for hr: K.HomR(~C.HTm, ~C.BTm, ~(p => q => O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)), ~(p => q => O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p, q)), ~C.F.tot, ~C.G)
  Empty

# At Int: the identity answers -1 at -1; G's Haskell for F's Bend of it,
# used at Int, errs there (fromIntegral underflows): the unit fails, so
# F -| G at Int is false, off by -1.

law int.unit.not:
  for le: O.Le(~L.ZTm, ~C.ZV, ~C.ZV, ~L.mz, L.ZH{C.HId{}}, L.Gz(L.Fz(L.ZH{C.HId{}})))
  Empty

law int.not.left:
  for hl: K.HomL(~L.ZTm, ~C.BTm, ~(p => q => O.Le(~L.ZTm, ~C.ZV, ~C.ZV, ~L.mz, p, q)), ~(p => q => O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p, q)), ~L.Fz, ~L.Gz)
  Empty
