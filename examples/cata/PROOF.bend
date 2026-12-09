# The proofs of examples/cata/LAWS.bend: each the library's lemma at
# cata's fragment, from cata's facts (Facts.bend). `bend PROOF.bend
# --verdict` rechecks them with BendTT's kernel.

import Base
import ../../Order.bend as O
import ../../Square.bend as Q
import ../../Functor.bend as N
import ../../Back.bend as B
import ../../Galois.bend as K
import ../../Adj.bend as A
import ../../Equiv.bend as E
import ./Core.bend as C
import ./Lang.bend as L
import ./Facts.bend as T
import ./LAWS.bend as P

# 1.

def P.F.id():
  {==}

def P.F.comp():
  g => f => {==}

def P.F.fold(z, s):
  {==}

def P.G.id():
  {==}

def P.G.comp():
  g => f => {==}

def P.G.fold(z, s):
  {==}

# 2.

def P.mh.id():
  +x => {==}

def P.mh.comp():
  g => f => +x => {==}

def P.mb.id():
  +y => {==}

def P.mb.comp():
  g => f => +y => {==}

def P.sq.comp(g, f, sg, sf):
  N.sq.at.comp(~C.HTm, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~(g => f => C.HComp{g, f}), ~(g => f => C.BComp{g, f}), g, f, P.F.comp(), P.mh.comp(), P.mb.comp(), sg, sf)

# 3.

def P.sq.F(h):
  +x => Equal.trans(Maybe<&2, C.BV>, O.mapM(~C.HV, ~C.BV, ~C.enc, L.mh(h, x)), C.encM(L.mh(h, x)), L.mb(C.F(h), C.enc(x)),
    Equal.sym(Maybe<&2, C.BV>, C.encM(L.mh(h, x)), O.mapM(~C.HV, ~C.BV, ~C.enc, L.mh(h, x)), L.encM.is(L.mh(h, x))),
    T.sq.F(h, x))

def P.sq.G(b):
  +y => Equal.trans(Maybe<&2, C.HV>, O.mapM(~C.BV, ~C.HV, ~C.dec, L.mb(b, y)), C.decM(L.mb(b, y)), L.mh(C.G(b), C.dec(y)),
    Equal.sym(Maybe<&2, C.HV>, C.decM(L.mb(b, y)), O.mapM(~C.BV, ~C.HV, ~C.dec, L.mb(b, y)), L.decM.is(L.mb(b, y))),
    T.sq.G(b, y))

def P.sq.GF(h):
  Q.sq.comp(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.F, ~C.enc, ~C.enc, ~C.G, ~C.dec, ~C.dec, h, P.sq.F(h), P.sq.G(C.F(h)))

# 2. (the order, from the squares)

def P.F.mono(p, q, le):
  N.fun.mono(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, ~C.dec, ~C.dec, p, q,
    Q.sq.back(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, ~C.dec, ~C.dec, p, P.sq.F(p), +y => T.enc.dec(y), +v => T.dec.enc(v)),
    Q.sq.ref(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, q, P.sq.F(q)),
    +y => T.enc.dec(y), +w => T.enc.dec(w), le)

def P.F.refl(p, q, le):
  N.fun.refl(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, ~C.dec, ~C.dec, p, q,
    Q.sq.ref(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, p, P.sq.F(p)),
    Q.sq.back(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.enc, ~C.enc, ~C.dec, ~C.dec, q, P.sq.F(q), +y => T.enc.dec(y), +v => T.dec.enc(v)),
    +x => T.dec.enc(x), +v => T.dec.enc(v), le)

# 4.

def P.back.GF(h):
  B.back.same(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, h, P.sq.F(h), P.sq.G(C.F(h)), +x => T.dec.enc(x), +v => T.dec.enc(v))

def P.back.FG(b):
  B.back.same(~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.G, ~C.F, ~C.dec, ~C.enc, ~C.dec, ~C.enc, b, P.sq.G(b), P.sq.F(C.G(b)), +y => T.enc.dec(y), +w => T.enc.dec(w))

# 5.

def P.adj.FG.l():
  E.eq.FG.l(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, +h => P.sq.F(h), +b => P.sq.G(b), +x => T.dec.enc(x), +v => T.dec.enc(v))

def P.adj.FG.r():
  E.eq.FG.r(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, +h => P.sq.F(h), +b => P.sq.G(b), +y => T.enc.dec(y), +v => T.dec.enc(v), +x => T.dec.enc(x), +w => T.enc.dec(w), +y => T.enc.dec(y), +w => T.enc.dec(w))

def P.unit(h):
  K.adj.unit(~C.HTm, ~C.BTm, ~(p => q => O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)), ~(p => q => O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p, q)), ~C.F, ~C.G, P.adj.FG.l(), +p => O.le.refl(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p))(h)

def P.counit(b):
  K.adj.counit(~C.HTm, ~C.BTm, ~(p => q => O.Le(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p, q)), ~(p => q => O.Le(~C.BTm, ~C.BV, ~C.BV, ~L.mb, p, q)), ~C.F, ~C.G, P.adj.FG.r(), +p => O.le.refl(~C.HTm, ~C.HV, ~C.HV, ~L.mh, p))(b)

# 6.

def P.adj.GF.l():
  E.eq.GF.l(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, +h => P.sq.F(h), +b => P.sq.G(b), +y => T.enc.dec(y), +w => T.enc.dec(w))

def P.adj.GF.r():
  E.eq.GF.r(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, +h => P.sq.F(h), +b => P.sq.G(b), +x => T.dec.enc(x), +w => T.enc.dec(w), +y => T.enc.dec(y), +v => T.dec.enc(v), +x => T.dec.enc(x), +v => T.dec.enc(v))

def P.unit.inv(h):
  E.unit.inv(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, h, P.sq.F(h), P.sq.G(C.F(h)), +x => T.dec.enc(x), +v => T.dec.enc(v))

def P.counit.inv(b):
  E.counit.inv(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, b, P.sq.G(b), P.sq.F(C.G(b)), +y => T.enc.dec(y), +w => T.enc.dec(w))

# Refuted

def P.tot.below():
  O.le.bot(~C.HTm, ~C.HV, ~C.HV, ~L.mh, L.h0(), C.G(L.b7()), +x => L.h0.none(x))

def P.tot.not(le):
  A.le.not(~C.BTm, ~C.BV, ~C.BV, ~L.mb, C.F.tot(L.h0()), L.b7(), C.BvNat{0n}, C.BvNat{0n}, {==}, e => L.b7.not0(e), le)

def P.tot.not.left(hr):
  A.adj.not.r(~C.HTm, ~C.HV, ~C.HV, ~L.mh, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~C.F.tot, ~C.G, L.h0(), L.b7(), P.tot.below(), le => P.tot.not(le), hr)

def P.int.unit.not(le):
  A.le.not(~L.ZTm, ~C.ZV, ~C.ZV, ~L.mz, L.ZH{C.HId{}}, L.Gz(L.Fz(L.ZH{C.HId{}})), C.ZvNeg{0n}, C.ZvNeg{0n}, {==}, e => O.none.some(~C.ZV, C.ZvNeg{0n}, e), le)

def P.int.not.left(hl):
  A.adj.not.l(~L.ZTm, ~C.ZV, ~C.ZV, ~L.mz, ~C.BTm, ~C.BV, ~C.BV, ~L.mb, ~L.Fz, ~L.Gz, L.ZH{C.HId{}}, le => P.int.unit.not(le), hl)
