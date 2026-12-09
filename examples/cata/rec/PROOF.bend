# The proofs of examples/cata/rec/LAWS.bend: the runs' facts by induction
# on the steps (after cata's adj/PROOF.bend section 7), then the
# library's relational lemmas at cata's loops. `bend PROOF.bend --verdict`
# rechecks them with BendTT's kernel.

import Base
import ../../../Order.bend as O
import ../../../Square.bend as Q
import ../../../Galois.bend as K
import ../../../Equiv.bend as E
import ../../../Rel.bend as R
import ../../../RSquare.bend as RQ
import ../../../RAdj.bend as RA
import ../../../Fuel.bend as Fu
import ../../../RNat.bend as RN
import ../Core.bend as C
import ../Lang.bend as CL
import ../Facts.bend as T
import ./Loop.bend as Lp
import ./Lang.bend as L
import ./LAWS.bend as P

# 1. Fuel ------------------------------------------------------------------------

# a run that is out is not done
def H.isout(r: Lp.Run) -> Type:
  match r:
    case Lp.ROut{}:
      Unit
    case Lp.RDone{a}:
      Empty

def H.out.done(-a: Maybe<&2, C.HV>, e: {Lp.ROut{} == Lp.RDone{a} : Lp.Run}) -> Empty:
  %e : H.isout(_)
  Unit{}

def H.bisout(r: L.BRun) -> Type:
  match r:
    case L.BOut{}:
      Unit
    case L.BDone{a}:
      Empty

def H.bout.done(-a: Maybe<&2, C.BV>, e: {L.BOut{} == L.BDone{a} : L.BRun}) -> Empty:
  %e : H.bisout(_)
  Unit{}

# Haskell's run done within k steps is done within k + 1, the same
def H.run.h.step(k: Nat, +p: C.HTm, +s: C.HTm, +x: C.HV, c: Maybe<&2, C.HV>, m: Maybe<&2, C.HV>, -v: C.HV, e: {Lp.run.h(k, p, s, x, c, m) == Lp.RDone{Some{v}} : Lp.Run}) -> {Lp.run.h(1n+k, p, s, x, c, m) == Lp.RDone{Some{v}} : Lp.Run}:
  match k:
    case 0n:
      Empty.absurd({Lp.run.h(1n, p, s, x, c, m) == Lp.RDone{Some{v}} : Lp.Run}, H.out.done(Some{v}, e))
    case 1n+j:
      match c:
        case None{}:
          e
        case Some{u}:
          match u:
            case C.HvBool{b}:
              match b:
                case True{}:
                  e
                case False{}:
                  match m:
                    case None{}:
                      e
                    case Some{+y}:
                      H.run.h.step(j, p, s, y, C.eval.h(p, y), C.eval.h(s, y), v, e)
            case C.HvNat{q}:
              e
            case C.HvUnit{}:
              e
            case C.HvPair{a, a2}:
              e
            case C.HvInl{a}:
              e
            case C.HvInr{a}:
              e
            case C.HvNil{}:
              e
            case C.HvCons{a, a2}:
              e

def H.ah.step(+n: Nat, +hp: L.HP, +x: C.HV, +v: C.HV, e: L.ah(n, hp, x, v)) -> L.ah(1n+n, hp, x, v):
  match hp:
    case L.HU{h}:
      match h:
        case Lp.HUntil{+p, +s}:
          H.run.h.step(n, p, s, x, C.eval.h(p, x), C.eval.h(s, x), v, e)
    case L.HG{g}:
      match g:
        case Lp.GLoop{n0, +p, +s, d}:
          H.run.h.step(n, p, s, x, C.eval.h(p, x), C.eval.h(s, x), v, e)

# and Bend's
def H.run.bo.step(k: Nat, +p: C.BTm, +s: C.BTm, +y: C.BV, c: Maybe<&2, C.BV>, m: Maybe<&2, C.BV>, -w: C.BV, e: {L.run.bo(k, p, s, y, c, m) == L.BDone{Some{w}} : L.BRun}) -> {L.run.bo(1n+k, p, s, y, c, m) == L.BDone{Some{w}} : L.BRun}:
  match k:
    case 0n:
      Empty.absurd({L.run.bo(1n, p, s, y, c, m) == L.BDone{Some{w}} : L.BRun}, H.bout.done(Some{w}, e))
    case 1n+j:
      match c:
        case None{}:
          e
        case Some{u}:
          match u:
            case C.BvBool{b}:
              match b:
                case True{}:
                  e
                case False{}:
                  match m:
                    case None{}:
                      e
                    case Some{+z}:
                      H.run.bo.step(j, p, s, z, C.eval.b(p, z), C.eval.b(s, z), w, e)
            case C.BvNat{q}:
              e
            case C.BvUnit{}:
              e
            case C.BvPair{a, a2}:
              e
            case C.BvInl{a}:
              e
            case C.BvInr{a}:
              e
            case C.BvNil{}:
              e
            case C.BvCons{a, a2}:
              e

def H.ab.step(+n: Nat, +b: Lp.BL, +y: C.BV, +w: C.BV, e: L.ab(n, b, y, w)) -> L.ab(1n+n, b, y, w):
  match b:
    case Lp.BLoop{n0, +p, +s, d}:
      H.run.bo.step(n, p, s, y, C.eval.b(p, y), C.eval.b(s, y), w, e)

def P.ah.step():
  +n => +hp => +x => +v => e => H.ah.step(n, hp, x, v, e)

def P.ab.step():
  +n => +b => +y => +w => e => H.ab.step(n, b, y, w, e)

def P.ah.mono():
  Fu.amono(~L.HP, ~C.HV, ~C.HV, ~L.ah, ~H.ah.step)

def P.ab.mono():
  Fu.amono(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~H.ab.step)

# 2. The deployed defs ------------------------------------------------------------

# Loop.bend's run.b is run.bo with the default where the fuel runs out
def H.run.fill(n: Nat, +p: C.BTm, +s: C.BTm, +d: C.BV, +y: C.BV, c: Maybe<&2, C.BV>, m: Maybe<&2, C.BV>) -> {Lp.run.b(n, p, s, d, y, c, m) == L.fillB(d, L.run.bo(n, p, s, y, c, m)) : Maybe<&2, C.BV>}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match c:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case C.BvBool{b}:
              match b:
                case True{}:
                  {==}
                case False{}:
                  match m:
                    case None{}:
                      {==}
                    case Some{+z}:
                      H.run.fill(j, p, s, d, z, C.eval.b(p, z), C.eval.b(s, z))
            case C.BvNat{q}:
              {==}
            case C.BvUnit{}:
              {==}
            case C.BvPair{a, a2}:
              {==}
            case C.BvInl{a}:
              {==}
            case C.BvInr{a}:
              {==}
            case C.BvNil{}:
              {==}
            case C.BvCons{a, a2}:
              {==}

def P.bl.fill(n, p, s, d, y):
  H.run.fill(n, p, s, d, y, C.eval.b(p, y), C.eval.b(s, y))

# and run.g is run.h with the default where the fuel runs out
def H.run.gfill(n: Nat, +p: C.HTm, +s: C.HTm, +d: C.HV, +x: C.HV, c: Maybe<&2, C.HV>, m: Maybe<&2, C.HV>) -> {Lp.run.g(n, p, s, d, x, c, m) == L.fillH(d, Lp.run.h(n, p, s, x, c, m)) : Maybe<&2, C.HV>}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match c:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case C.HvBool{b}:
              match b:
                case True{}:
                  {==}
                case False{}:
                  match m:
                    case None{}:
                      {==}
                    case Some{+y}:
                      H.run.gfill(j, p, s, d, y, C.eval.h(p, y), C.eval.h(s, y))
            case C.HvNat{q}:
              {==}
            case C.HvUnit{}:
              {==}
            case C.HvPair{a, a2}:
              {==}
            case C.HvInl{a}:
              {==}
            case C.HvInr{a}:
              {==}
            case C.HvNil{}:
              {==}
            case C.HvCons{a, a2}:
              {==}

def P.gl.fill(n, p, s, d, x):
  H.run.gfill(n, p, s, d, x, C.eval.h(p, x), C.eval.h(s, x))

def P.def.sound(n, p, s, d, y, w, e):
  Equal.trans(Maybe<&2, C.BV>, L.mbl(Lp.BLoop{n, p, s, d}, y), L.fillB(d, L.ab.run(n, Lp.BLoop{n, p, s, d}, y)), Some{w}, P.bl.fill(n, p, s, d, y),
    Equal.cong(L.BRun, Maybe<&2, C.BV>, r => L.fillB(d, r), L.ab.run(n, Lp.BLoop{n, p, s, d}, y), L.BDone{Some{w}}, e))

# 3. The squares within each n --------------------------------------------------

# F's def runs as h runs, through enc, by induction on the steps
def H.run.F(n: Nat, +p: C.HTm, +s: C.HTm, +x: C.HV, c: Maybe<&2, C.HV>, m: Maybe<&2, C.HV>) -> {L.run.bo(n, C.F(p), C.F(s), C.enc(x), C.encM(c), C.encM(m)) == L.encRun(Lp.run.h(n, p, s, x, c, m)) : L.BRun}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match c:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case C.HvBool{b}:
              match b:
                case True{}:
                  {==}
                case False{}:
                  match m:
                    case None{}:
                      {==}
                    case Some{+y}:
                      %T.sq.F(p, y) : {L.run.bo(j, C.F(p), C.F(s), C.enc(y), _, C.eval.b(C.F(s), C.enc(y))) == L.encRun(Lp.run.h(j, p, s, y, C.eval.h(p, y), C.eval.h(s, y))) : L.BRun}
                      %T.sq.F(s, y) : {L.run.bo(j, C.F(p), C.F(s), C.enc(y), C.encM(C.eval.h(p, y)), _) == L.encRun(Lp.run.h(j, p, s, y, C.eval.h(p, y), C.eval.h(s, y))) : L.BRun}
                      H.run.F(j, p, s, y, C.eval.h(p, y), C.eval.h(s, y))
            case C.HvNat{q}:
              {==}
            case C.HvUnit{}:
              {==}
            case C.HvPair{a, a2}:
              {==}
            case C.HvInl{a}:
              {==}
            case C.HvInr{a}:
              {==}
            case C.HvNil{}:
              {==}
            case C.HvCons{a, a2}:
              {==}

def P.run.F(n, hp, x):
  match hp:
    case L.HU{h}:
      match h:
        case Lp.HUntil{+p, +s}:
          %T.sq.F(p, x) : {L.run.bo(n, C.F(p), C.F(s), C.enc(x), _, C.eval.b(C.F(s), C.enc(x))) == L.encRun(Lp.run.h(n, p, s, x, C.eval.h(p, x), C.eval.h(s, x))) : L.BRun}
          %T.sq.F(s, x) : {L.run.bo(n, C.F(p), C.F(s), C.enc(x), C.encM(C.eval.h(p, x)), _) == L.encRun(Lp.run.h(n, p, s, x, C.eval.h(p, x), C.eval.h(s, x))) : L.BRun}
          H.run.F(n, p, s, x, C.eval.h(p, x), C.eval.h(s, x))
    case L.HG{g}:
      match g:
        case Lp.GLoop{n0, +p, +s, d}:
          %T.sq.F(p, x) : {L.run.bo(n, C.F(p), C.F(s), C.enc(x), _, C.eval.b(C.F(s), C.enc(x))) == L.encRun(Lp.run.h(n, p, s, x, C.eval.h(p, x), C.eval.h(s, x))) : L.BRun}
          %T.sq.F(s, x) : {L.run.bo(n, C.F(p), C.F(s), C.enc(x), C.encM(C.eval.h(p, x)), _) == L.encRun(Lp.run.h(n, p, s, x, C.eval.h(p, x), C.eval.h(s, x))) : L.BRun}
          H.run.F(n, p, s, x, C.eval.h(p, x), C.eval.h(s, x))

# G's Haskell runs as b runs, through dec
def H.run.G(n: Nat, +p: C.BTm, +s: C.BTm, +y: C.BV, c: Maybe<&2, C.BV>, m: Maybe<&2, C.BV>) -> {Lp.run.h(n, C.G(p), C.G(s), C.dec(y), C.decM(c), C.decM(m)) == L.decRun(L.run.bo(n, p, s, y, c, m)) : Lp.Run}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match c:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case C.BvBool{b}:
              match b:
                case True{}:
                  {==}
                case False{}:
                  match m:
                    case None{}:
                      {==}
                    case Some{+z}:
                      %T.sq.G(p, z) : {Lp.run.h(j, C.G(p), C.G(s), C.dec(z), _, C.eval.h(C.G(s), C.dec(z))) == L.decRun(L.run.bo(j, p, s, z, C.eval.b(p, z), C.eval.b(s, z))) : Lp.Run}
                      %T.sq.G(s, z) : {Lp.run.h(j, C.G(p), C.G(s), C.dec(z), C.decM(C.eval.b(p, z)), _) == L.decRun(L.run.bo(j, p, s, z, C.eval.b(p, z), C.eval.b(s, z))) : Lp.Run}
                      H.run.G(j, p, s, z, C.eval.b(p, z), C.eval.b(s, z))
            case C.BvNat{q}:
              {==}
            case C.BvUnit{}:
              {==}
            case C.BvPair{a, a2}:
              {==}
            case C.BvInl{a}:
              {==}
            case C.BvInr{a}:
              {==}
            case C.BvNil{}:
              {==}
            case C.BvCons{a, a2}:
              {==}

def P.run.G(n, b, y):
  match b:
    case Lp.BLoop{n0, +p, +s, d}:
      %T.sq.G(p, y) : {Lp.run.h(n, C.G(p), C.G(s), C.dec(y), _, C.eval.h(C.G(s), C.dec(y))) == L.decRun(L.run.bo(n, p, s, y, C.eval.b(p, y), C.eval.b(s, y))) : Lp.Run}
      %T.sq.G(s, y) : {Lp.run.h(n, C.G(p), C.G(s), C.dec(y), C.decM(C.eval.b(p, y)), _) == L.decRun(L.run.bo(n, p, s, y, C.eval.b(p, y), C.eval.b(s, y))) : Lp.Run}
      H.run.G(n, p, s, y, C.eval.b(p, y), C.eval.b(s, y))

# runs come back through enc and dec
def H.dec.enc.run(r: Lp.Run) -> {L.decRun(L.encRun(r)) == r : Lp.Run}:
  match r:
    case Lp.ROut{}:
      {==}
    case Lp.RDone{a}:
      match a:
        case None{}:
          {==}
        case Some{+u}:
          %Equal.sym(C.HV, C.dec(C.enc(u)), u, T.dec.enc(u)) : {Lp.RDone{Some{_}} == Lp.RDone{Some{u}} : Lp.Run}
          {==}

def H.enc.dec.run(r: L.BRun) -> {L.encRun(L.decRun(r)) == r : L.BRun}:
  match r:
    case L.BOut{}:
      {==}
    case L.BDone{a}:
      match a:
        case None{}:
          {==}
        case Some{+u}:
          %Equal.sym(C.BV, C.enc(C.dec(u)), u, T.enc.dec(u)) : {L.BDone{Some{_}} == L.BDone{Some{u}} : L.BRun}
          {==}

# the halves within each n: F and G refine ...
def H.refF(+hp: L.HP, +n: Nat, +x: C.HV, +v: C.HV, e: L.ah(n, hp, x, v)) -> L.ab(n, L.Fh(hp), C.enc(x), C.enc(v)):
  Equal.trans(L.BRun, L.ab.run(n, L.Fh(hp), C.enc(x)), L.encRun(L.ah.run(n, hp, x)), L.BDone{Some{C.enc(v)}}, P.run.F(n, hp, x),
    Equal.cong(Lp.Run, L.BRun, r => L.encRun(r), L.ah.run(n, hp, x), Lp.RDone{Some{v}}, e))

def H.refG(+b: Lp.BL, +n: Nat, +y: C.BV, +w: C.BV, e: L.ab(n, b, y, w)) -> L.ah(n, L.Gb(b), C.dec(y), C.dec(w)):
  Equal.trans(Lp.Run, L.ah.run(n, L.Gb(b), C.dec(y)), L.decRun(L.ab.run(n, b, y)), Lp.RDone{Some{C.dec(w)}}, P.run.G(n, b, y),
    Equal.cong(L.BRun, Lp.Run, r => L.decRun(r), L.ab.run(n, b, y), L.BDone{Some{w}}, e))

# ... and have only their sources' pairs
def H.backF(+hp: L.HP, +n: Nat, +y: C.BV, +w: C.BV, e: L.ab(n, L.Fh(hp), y, w)) -> L.ah(n, hp, C.dec(y), C.dec(w)):
  Equal.trans(Lp.Run, L.ah.run(n, hp, C.dec(y)), L.decRun(L.encRun(L.ah.run(n, hp, C.dec(y)))), Lp.RDone{Some{C.dec(w)}},
    Equal.sym(Lp.Run, L.decRun(L.encRun(L.ah.run(n, hp, C.dec(y)))), L.ah.run(n, hp, C.dec(y)), H.dec.enc.run(L.ah.run(n, hp, C.dec(y)))),
    Equal.cong(L.BRun, Lp.Run, r => L.decRun(r), L.encRun(L.ah.run(n, hp, C.dec(y))), L.BDone{Some{w}},
      Equal.trans(L.BRun, L.encRun(L.ah.run(n, hp, C.dec(y))), L.ab.run(n, L.Fh(hp), y), L.BDone{Some{w}},
        Equal.trans(L.BRun, L.encRun(L.ah.run(n, hp, C.dec(y))), L.ab.run(n, L.Fh(hp), C.enc(C.dec(y))), L.ab.run(n, L.Fh(hp), y),
          Equal.sym(L.BRun, L.ab.run(n, L.Fh(hp), C.enc(C.dec(y))), L.encRun(L.ah.run(n, hp, C.dec(y))), P.run.F(n, hp, C.dec(y))),
          Equal.cong(C.BV, L.BRun, z => L.ab.run(n, L.Fh(hp), z), C.enc(C.dec(y)), y, T.enc.dec(y))),
        e)))

def H.backG(+b: Lp.BL, +n: Nat, +x: C.HV, +v: C.HV, e: L.ah(n, L.Gb(b), x, v)) -> L.ab(n, b, C.enc(x), C.enc(v)):
  Equal.trans(L.BRun, L.ab.run(n, b, C.enc(x)), L.encRun(L.decRun(L.ab.run(n, b, C.enc(x)))), L.BDone{Some{C.enc(v)}},
    Equal.sym(L.BRun, L.encRun(L.decRun(L.ab.run(n, b, C.enc(x)))), L.ab.run(n, b, C.enc(x)), H.enc.dec.run(L.ab.run(n, b, C.enc(x)))),
    Equal.cong(Lp.Run, L.BRun, r => L.encRun(r), L.decRun(L.ab.run(n, b, C.enc(x))), Lp.RDone{Some{v}},
      Equal.trans(Lp.Run, L.decRun(L.ab.run(n, b, C.enc(x))), L.ah.run(n, L.Gb(b), x), Lp.RDone{Some{v}},
        Equal.trans(Lp.Run, L.decRun(L.ab.run(n, b, C.enc(x))), L.ah.run(n, L.Gb(b), C.dec(C.enc(x))), L.ah.run(n, L.Gb(b), x),
          Equal.sym(Lp.Run, L.ah.run(n, L.Gb(b), C.dec(C.enc(x))), L.decRun(L.ab.run(n, b, C.enc(x))), P.run.G(n, b, C.enc(x))),
          Equal.cong(C.HV, Lp.Run, z => L.ah.run(n, L.Gb(b), z), C.dec(C.enc(x)), x, T.dec.enc(x))),
        e)))

# 4. The unions' squares ------------------------------------------------------------

def P.ref.F(hp):
  Fu.lim.ref(~L.HP, ~C.HV, ~C.HV, ~L.ah, ~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~L.Fh, ~C.enc, ~C.enc, ~(n => n), hp, +n => +x => +v => e => H.refF(hp, n, x, v, e))

def P.back.F(hp):
  Fu.lim.back(~L.HP, ~C.HV, ~C.HV, ~L.ah, ~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~L.Fh, ~C.dec, ~C.dec, ~(n => n), hp, +n => +y => +w => e => H.backF(hp, n, y, w, e))

def P.ref.G(b):
  Fu.lim.ref(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~L.HP, ~C.HV, ~C.HV, ~L.ah, ~L.Gb, ~C.dec, ~C.dec, ~(n => n), b, +n => +y => +w => e => H.refG(b, n, y, w, e))

def P.back.G(b):
  Fu.lim.back(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~L.HP, ~C.HV, ~C.HV, ~L.ah, ~L.Gb, ~C.enc, ~C.enc, ~(n => n), b, +n => +x => +v => e => H.backG(b, n, x, v, e))

# 5. F -| G and G -| F --------------------------------------------------------------

def P.adj.FG.l():
  Fu.lim.homL(~L.HP, ~C.HV, ~C.HV, ~L.ah, ~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~L.Fh, ~L.Gb, ~C.enc, ~C.dec, ~C.enc, ~C.dec, ~(n => n), ~(n => n),
    +h => +n => +x => +v => e => H.refF(h, n, x, v, e),
    +b => +n => +y => +w => e => H.refG(b, n, y, w, e),
    +x => T.dec.enc(x), +v => T.dec.enc(v))

def P.adj.FG.r():
  Fu.lim.homR(~L.HP, ~C.HV, ~C.HV, ~L.ah, ~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~L.Fh, ~L.Gb, ~C.enc, ~C.dec, ~C.enc, ~C.dec, ~(n => n), ~(n => n),
    +h => +n => +y => +w => e => H.backF(h, n, y, w, e),
    +b => +n => +x => +v => e => H.backG(b, n, x, v, e),
    +y => T.enc.dec(y), +w => T.enc.dec(w))

def P.unit(hp):
  K.adj.unit(~L.HP, ~Lp.BL, ~(p => q => R.RLe(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), p, q)), ~(p => q => R.RLe(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), p, q)), ~L.Fh, ~L.Gb, P.adj.FG.l(), +p => R.rle.refl(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), p))(hp)

def P.counit(b):
  K.adj.counit(~L.HP, ~Lp.BL, ~(p => q => R.RLe(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), p, q)), ~(p => q => R.RLe(~Lp.BL, ~C.BV, ~C.BV, ~(p => x => y => Fu.Lim(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, p, x, y)), p, q)), ~L.Fh, ~L.Gb, P.adj.FG.r(), +p => R.rle.refl(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), p))(b)

def P.adj.GF.l():
  Fu.lim.homL(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~L.HP, ~C.HV, ~C.HV, ~L.ah, ~L.Gb, ~L.Fh, ~C.dec, ~C.enc, ~C.dec, ~C.enc, ~(n => n), ~(n => n),
    +b => +n => +y => +w => e => H.refG(b, n, y, w, e),
    +h => +n => +x => +v => e => H.refF(h, n, x, v, e),
    +y => T.enc.dec(y), +w => T.enc.dec(w))

def P.adj.GF.r():
  Fu.lim.homR(~Lp.BL, ~C.BV, ~C.BV, ~L.ab, ~L.HP, ~C.HV, ~C.HV, ~L.ah, ~L.Gb, ~L.Fh, ~C.dec, ~C.enc, ~C.dec, ~C.enc, ~(n => n), ~(n => n),
    +b => +n => +x => +v => e => H.backG(b, n, x, v, e),
    +h => +n => +y => +w => e => H.backF(h, n, y, w, e),
    +x => T.dec.enc(x), +v => T.dec.enc(v))

# 6. A loop that never stops ---------------------------------------------------------

# hn's test, 0 < 0, is False at every x, and its step is the identity
def H.never(k: Nat, +x: C.HV) -> {Lp.run.h(k, L.p0(), C.HId{}, x, Some{C.HvBool{False{}}}, Some{x}) == Lp.ROut{} : Lp.Run}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      H.never(j, x)

def H.hn.at(+x: C.HV, -v: C.HV, l: Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, L.HU{L.hn()}, x, v)) -> Empty:
  match l:
    case Tuple{+k, e}:
      H.out.done(Some{v}, Equal.trans(Lp.Run, Lp.ROut{}, L.ah.run(k, L.HU{L.hn()}, x), Lp.RDone{Some{v}}, Equal.sym(Lp.Run, L.ah.run(k, L.HU{L.hn()}, x), Lp.ROut{}, H.never(k, x)), e))

def P.hn.nopair(x):
  +v => l => H.hn.at(x, v, l)

# F's def of it has only its pairs: none
def P.Fhn.nopair(y):
  +w => l => P.hn.nopair(C.dec(y))(C.dec(w), P.back.F(L.HU{L.hn()})(y, w, l))

# the deployed def answers its default, 0, at 0: its fuel runs out
def H.default(n: Nat) -> {Lp.run.b(n, C.F(L.p0()), C.BId{}, C.BvNat{0n}, C.BvNat{0n}, Some{C.BvBool{False{}}}, Some{C.BvNat{0n}}) == Some{C.BvNat{0n}} : Maybe<&2, C.BV>}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      H.default(j)

def P.hn.default(n):
  H.default(n)

# hn is below G(bn7) (it has no pair), F's def of it answers 0 at 0 and
# bn7 answers 7
def P.fuel.not.left(n, hr):
  %hr(L.hn(), L.bn7(), R.rle.bot(~L.HP, ~C.HV, ~C.HV, ~(p => x => y => Fu.Lim(~L.HP, ~C.HV, ~C.HV, ~L.ah, p, x, y)), L.HU{L.hn()}, L.Gb(L.bn7()), +x => P.hn.nopair(x)), C.BvNat{0n}, C.BvNat{0n}, P.hn.default(n)) : L.is7(_)
  Unit{}

# 7. Natural's partial operations -------------------------------------------------

# (b + c) < b is false
def H.lt.add(b: Nat, +c: Nat) -> {Nat.is_lt(Nat.add(b, c), b) == False{} : Bool}:
  match b:
    case 0n:
      match c:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+p:
      H.lt.add(p, c)

# where a < b is false, b + (a - b) is a
def H.add.sub(a: Nat, b: Nat, e: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.add(b, Nat.sub(a, b)) == a : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({Nat.add(1n+q, Nat.sub(0n, 1n+q)) == 0n : Nat}, RN.false.true(Equal.sym(Bool, True{}, False{}, e)))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(q, Nat.sub(p, q)), p, H.add.sub(p, q, e))

def H.hv.nat(v: C.HV) -> Nat:
  match v:
    case C.HvNat{n}:
      n
    case _:
      0n

def H.sub.at(lt: Bool, +a: Nat, +b: Nat, -c: Nat, el: {Nat.is_lt(a, b) == lt : Bool}, e: {C.h.pv(C.p.of(C.p.lt.at(lt, a, b))) == Some{C.HvNat{c}} : Maybe<&2, C.HV>}) -> RN.Sub(a, b, c):
  match lt:
    case True{}:
      Empty.absurd(RN.Sub(a, b, c), O.none.some(~C.HV, C.HvNat{c}, e))
    case False{}:
      %Equal.cong(C.HV, Nat, v => H.hv.nat(v), C.HvNat{Nat.sub(a, b)}, C.HvNat{c}, O.some.inj(~C.HV, C.HvNat{Nat.sub(a, b)}, C.HvNat{c}, e)) : {Nat.add(b, _) == a : Nat}
      H.add.sub(a, b, el)

def P.sub.h.l(a, b, c, e):
  H.sub.at(Nat.is_lt(a, b), a, b, c, {==}, e)

def P.sub.h.r(a, b, c, e):
  %e : {CL.mh(C.HPrim{C.PSub{}}, C.HvPair{C.HvNat{_}, C.HvNat{b}}) == Some{C.HvNat{c}} : Maybe<&2, C.HV>}
  %Equal.sym(Bool, Nat.is_lt(Nat.add(b, c), b), False{}, H.lt.add(b, c)) : {C.h.pv(C.p.of(C.p.lt.at(_, Nat.add(b, c), b))) == Some{C.HvNat{c}} : Maybe<&2, C.HV>}
  %Equal.sym(Nat, Nat.sub(Nat.add(b, c), b), c, RN.sub.add(b, c)) : {Some{C.HvNat{_}} == Some{C.HvNat{c}} : Maybe<&2, C.HV>}
  {==}

def P.div0.h(a):
  R.none.nopair(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, C.HPrim{C.PDiv{}}, C.HvPair{C.HvNat{a}, C.HvNat{0n}}, {==})

def P.mod0.h(a):
  R.none.nopair(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, C.HPrim{C.PMod{}}, C.HvPair{C.HvNat{a}, C.HvNat{0n}}, {==})

# 8. Int ---------------------------------------------------------------------------

def P.int.unit.not.rel(le):
  RA.rle.not(~CL.ZTm, ~C.ZV, ~C.ZV, ~(p => x => y => R.PGraph(~CL.ZTm, ~C.ZV, ~C.ZV, ~CL.mz, p, x, y)), CL.ZH{C.HId{}}, CL.Gz(CL.Fz(CL.ZH{C.HId{}})), C.ZvNeg{0n}, C.ZvNeg{0n}, {==}, e => O.none.some(~C.ZV, C.ZvNeg{0n}, e), le)

def P.int.not.left.rel(hl):
  RA.radj.not.l(~CL.ZTm, ~C.ZV, ~C.ZV, ~(p => x => y => R.PGraph(~CL.ZTm, ~C.ZV, ~C.ZV, ~CL.mz, p, x, y)), ~C.BTm, ~C.BV, ~C.BV, ~(p => x => y => R.PGraph(~C.BTm, ~C.BV, ~C.BV, ~CL.mb, p, x, y)), ~CL.Fz, ~CL.Gz, CL.ZH{C.HId{}}, le => P.int.unit.not.rel(le), hl)

# 9. The function-level case -------------------------------------------------------

# examples/cata's squares (its PROOF.bend's sq.F and sq.G)
def H.sq.F(+h: C.HTm) -> Q.Sq.at(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, ~C.BTm, ~C.BV, ~C.BV, ~CL.mb, ~C.F, ~C.enc, ~C.enc, h):
  +x => Equal.trans(Maybe<&2, C.BV>, O.mapM(~C.HV, ~C.BV, ~C.enc, CL.mh(h, x)), C.encM(CL.mh(h, x)), CL.mb(C.F(h), C.enc(x)),
    Equal.sym(Maybe<&2, C.BV>, C.encM(CL.mh(h, x)), O.mapM(~C.HV, ~C.BV, ~C.enc, CL.mh(h, x)), CL.encM.is(CL.mh(h, x))),
    T.sq.F(h, x))

def H.sq.G(+b: C.BTm) -> Q.Sq.at(~C.BTm, ~C.BV, ~C.BV, ~CL.mb, ~C.HTm, ~C.HV, ~C.HV, ~CL.mh, ~C.G, ~C.dec, ~C.dec, b):
  +y => Equal.trans(Maybe<&2, C.HV>, O.mapM(~C.BV, ~C.HV, ~C.dec, CL.mb(b, y)), C.decM(CL.mb(b, y)), CL.mh(C.G(b), C.dec(y)),
    Equal.sym(Maybe<&2, C.HV>, C.decM(CL.mb(b, y)), O.mapM(~C.BV, ~C.HV, ~C.dec, CL.mb(b, y)), CL.decM.is(CL.mb(b, y))),
    T.sq.G(b, y))

def P.graph.adj.FG.l():
  RA.homL.of(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, ~C.BTm, ~C.BV, ~C.BV, ~CL.mb, ~C.F, ~C.G,
    E.eq.FG.l(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, ~C.BTm, ~C.BV, ~C.BV, ~CL.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, +h => H.sq.F(h), +b => H.sq.G(b), +x => T.dec.enc(x), +v => T.dec.enc(v)))

def P.graph.adj.FG.r():
  RA.homR.of(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, ~C.BTm, ~C.BV, ~C.BV, ~CL.mb, ~C.F, ~C.G,
    E.eq.FG.r(~C.HTm, ~C.HV, ~C.HV, ~CL.mh, ~C.BTm, ~C.BV, ~C.BV, ~CL.mb, ~C.F, ~C.G, ~C.enc, ~C.dec, ~C.enc, ~C.dec, +h => H.sq.F(h), +b => H.sq.G(b), +y => T.enc.dec(y), +v => T.dec.enc(v), +x => T.dec.enc(x), +w => T.enc.dec(w), +y => T.enc.dec(y), +w => T.enc.dec(w)))
