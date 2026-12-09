# cata's general recursion (its adj/Core.bend section 7: Haskell's
# `until p s`, cata's fuelled def with its default, G's Haskell for it;
# Loop.bend) through the library's relational layer: each loop means the
# pairs it can end with, the union over n of what its run reaches within
# n steps (Lang.bend; Fuel.bend's Lim). Then F (cata's F on loops, at its
# own fuel 2^32 - 1) is a left adjoint of G for every loop at Natural,
# the ones that never stop included, and an equivalence; the default a
# fuelled def answers where its fuel runs out is not a pair of the
# meaning, and with it as a pair F is no left adjoint (cata's
# adj.FG.loop.not, kept as a refutation). Natural's partial -, div and mod
# in cata's model are RNat.bend's relations; at Int, F -| G stays false.
# PROOF.bend proves every law: `bend PROOF.bend --verdict`.

import Base
import ../../../Order.bend as O
import ../../../Galois.bend as K
import ../../../Rel.bend as R
import ../../../RSquare.bend as RQ
import ../../../Fuel.bend as Fu
import ../../../RNat.bend as RN
import ../Core.bend as C
import ../Lang.bend as CL
import ./Loop.bend as Lp
import ./Lang.bend as L

# 1. Fuel: within n + 1 steps a run keeps every pair it had within n, and
# within n + k steps too: the approximations grow

law ah.step:
  Fu.AStep(~L.HP, ~C.HV, ~C.HV, ~L.ah)

law ab.step:
  Fu.AStep(~Lp.BL, ~C.BV, ~C.BV, ~L.ab)

law ah.mono:
  Fu.AMono(~L.HP, ~C.HV, ~C.HV, ~L.ah)

law ab.mono:
  Fu.AMono(~Lp.BL, ~C.BV, ~C.BV, ~L.ab)

# 2. The deployed defs: cata's fuelled def answers its run at its own
# fuel, the default where that runs out (and so does G's Haskell for it);
# so every pair reached within its fuel is its answer

law bl.fill:
  for +n: Nat
  for +p: C.BTm
  for +s: C.BTm
  for +d: C.BV
  for +y: C.BV
  {L.mbl(Lp.BLoop{n, p, s, d}, y) == L.fillB(d, L.ab.run(n, Lp.BLoop{n, p, s, d}, y)) : Maybe<&2, C.BV>}

law gl.fill:
  for +n: Nat
  for +p: C.HTm
  for +s: C.HTm
  for +d: C.HV
  for +x: C.HV
  {Lp.eval.gl(Lp.GLoop{n, p, s, d}, x) == L.fillH(d, L.ah.run(n, L.HG{Lp.GLoop{n, p, s, d}}, x)) : Maybe<&2, C.HV>}

law def.sound:
  for +n: Nat
  for +p: C.BTm
  for +s: C.BTm
  for +d: C.BV
  for +y: C.BV
  for -w: C.BV
  for e: L.ab(n, Lp.BLoop{n, p, s, d}, y, w)
  {L.mbl(Lp.BLoop{n, p, s, d}, y) == Some{w} : Maybe<&2, C.BV>}

# 3. The squares within each n, exact (no fuel shift): F's def run with n
# steps of fuel is h's run of n steps through enc; G's Haskell's, b's
# through dec

law run.F:
  for n: Nat
  for +hp: L.HP
  for +x: C.HV
  {L.ab.run(n, L.Fh(hp), C.enc(x)) == L.encRun(L.ah.run(n, hp, x)) : L.BRun}

law run.G:
  for n: Nat
  for +b: Lp.BL
  for +y: C.BV
  {L.ah.run(n, L.Gb(b), C.dec(y)) == L.decRun(L.ab.run(n, b, y)) : Lp.Run}

# 4. So the unions' squares: F and G refine, and have only their
# sources' pairs

law ref.F:
  for +hp: L.HP
  RQ.RRef.at(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), ~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), ~L.Fh, ~C.enc, ~C.enc, hp)

law back.F:
  for +hp: L.HP
  RQ.RBack.at(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), ~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), ~L.Fh, ~C.dec, ~C.dec, hp)

law ref.G:
  for +b: Lp.BL
  RQ.RRef.at(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), ~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), ~L.Gb, ~C.dec, ~C.dec, b)

law back.G:
  for +b: Lp.BL
  RQ.RBack.at(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), ~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), ~L.Gb, ~C.enc, ~C.enc, b)

# 5. F -| G between the relation preorders, for every loop, stopping or
# not: F(h) <= b exactly when h <= G(b); its unit and counit; and G -| F
# too (an equivalence)

law adj.FG.l:
  K.HomL(~L.HP, ~Lp.BL, ~(p => q => R.RLe(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), p, q)), ~(p => q => R.RLe(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), p, q)), ~L.Fh, ~L.Gb)

law adj.FG.r:
  K.HomR(~L.HP, ~Lp.BL, ~(p => q => R.RLe(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), p, q)), ~(p => q => R.RLe(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), p, q)), ~L.Fh, ~L.Gb)

law unit:
  for +hp: L.HP
  R.RLe(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), hp, L.Gb(L.Fh(hp)))

law counit:
  for +b: Lp.BL
  R.RLe(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), L.Fh(L.Gb(b)), b)

law adj.GF.l:
  K.HomL(~Lp.BL, ~L.HP, ~(p => q => R.RLe(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), p, q)), ~(p => q => R.RLe(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), p, q)), ~L.Gb, ~L.Fh)

law adj.GF.r:
  K.HomR(~Lp.BL, ~L.HP, ~(p => q => R.RLe(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), p, q)), ~(p => q => R.RLe(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), p, q)), ~L.Gb, ~L.Fh)

# 6. A loop that never stops (hn: until (0 < 0) id) has no pair, and
# neither has F's def of it; but the deployed def answers its default, 0
# at 0, at every fuel: a pair the meaning lacks. With the default as a
# pair (the deployed def's function-level meaning), F is no left adjoint,
# at every fuel (cata's adj.FG.loop.not): the default, not the loop,
# breaks the adjunction.

law hn.nopair:
  for +x: C.HV
  R.NoPair(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), L.HU{L.hn()}, x)

law Fhn.nopair:
  for +y: C.BV
  R.NoPair(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), L.Fh(L.HU{L.hn()}), y)

law hn.default:
  for n: Nat
  {L.mbl(Lp.F.ln(n, L.hn()), C.BvNat{0n}) == Some{C.BvNat{0n}} : Maybe<&2, C.BV>}

law fuel.not.left:
  for n: Nat
  for hr: @+h: Lp.HL -> @+b: Lp.BL -> R.RLe(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), L.HU{h}, L.Gb(b)) -> O.Le(~Lp.BL, ~C.BV, ~C.BV, ~L.mbl, Lp.F.ln(n, h), b)
  Empty

# 7. Natural's partial operations in cata's model (Haskell's (-), div,
# mod: examples/cata/Core.bend's p.at) are RNat.bend's relations: x - y
# answers c exactly where y + c is x, and x `div` 0, x `mod` 0 have no
# pair (no failure value)

law sub.h.l:
  for +a: Nat
  for +b: Nat
  for -c: Nat
  for e: R.PGraph(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, C.HPrim{C.PSub{}}, C.HvPair{C.HvNat{a}, C.HvNat{b}}, C.HvNat{c})
  RN.Sub(a, b, c)

law sub.h.r:
  for -a: Nat
  for +b: Nat
  for +c: Nat
  for e: RN.Sub(a, b, c)
  R.PGraph(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, C.HPrim{C.PSub{}}, C.HvPair{C.HvNat{a}, C.HvNat{b}}, C.HvNat{c})

law div0.h:
  for +a: Nat
  R.NoPair(~C.HTm, ~C.HV, ~C.HV, ~(p => x => y => R.PGraph(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, p, x, y)), C.HPrim{C.PDiv{}}, C.HvPair{C.HvNat{a}, C.HvNat{0n}})

law mod0.h:
  for +a: Nat
  R.NoPair(~C.HTm, ~C.HV, ~C.HV, ~(p => x => y => R.PGraph(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, p, x, y)), C.HPrim{C.PMod{}}, C.HvPair{C.HvNat{a}, C.HvNat{0n}})

# 8. At Int relations do not help: the identity has the pair (-1, -1),
# G's Haskell for F's Bend of it, used at Int, has none there; so F -| G
# at Int is refuted in the relational order too (examples/cata's
# int.not.left, at the graphs)

law int.unit.not.rel:
  for le: R.RLe(~CL.ZTm, ~C.ZV, ~C.ZV, ~(p => x => y => R.PGraph(~CL.ZTm, ~C.ZV, ~C.ZV, ~CL.mz, p, x, y)), CL.ZH{C.HId{}}, CL.Gz(CL.Fz(CL.ZH{C.HId{}})))
  Empty

law int.not.left.rel:
  for hl: K.HomL(~CL.ZTm, ~C.BTm, ~(p => q => R.RLe(~CL.ZTm, ~C.ZV, ~C.ZV, ~(p => x => y => R.PGraph(~CL.ZTm, ~C.ZV, ~C.ZV, ~CL.mz, p, x, y)), p, q)), ~(p => q => R.RLe(~C.BTm, ~C.BV, ~C.BV, ~(p => x => y => R.PGraph(~C.BTm, ~C.BV, ~C.BV, ~CL.mb, p, x, y)), p, q)), ~CL.Fz, ~CL.Gz)
  Empty

# 9. The function-level case: examples/cata's F -| G on the point-free
# fragment at Natural is the relational one at its graphs

law graph.adj.FG.l:
  K.HomL(~C.HTm, ~C.BTm, ~(p => q => R.RLe(~C.HTm, ~C.HV, ~C.HV, ~(p => x => y => R.PGraph(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, p, x, y)), p, q)), ~(p => q => R.RLe(~C.BTm, ~C.BV, ~C.BV, ~(p => x => y => R.PGraph(~C.BTm, ~C.BV, ~C.BV, ~CL.mb, p, x, y)), p, q)), ~C.F, ~C.G)

law graph.adj.FG.r:
  K.HomR(~C.HTm, ~C.BTm, ~(p => q => R.RLe(~C.HTm, ~C.HV, ~C.HV, ~(p => x => y => R.PGraph(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, p, x, y)), p, q)), ~(p => q => R.RLe(~C.BTm, ~C.BV, ~C.BV, ~(p => x => y => R.PGraph(~C.BTm, ~C.BV, ~C.BV, ~CL.mb, p, x, y)), p, q)), ~C.F, ~C.G)
