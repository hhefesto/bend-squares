import Base
import ../Core.bend as C
import ./Loop.bend as Lp

# cata's loops as the library's relational languages (Rel.bend), each
# meaning the union of its runs' approximations (Fuel.bend).
#
#   Haskell   programs HP: Haskell's `until p s` (HU) and G's Haskell for
#             a fuelled def (HG); values C.HV. Within n steps, hp's run
#             at x (ah.run: Loop.bend's eval.hl, or G's Haskell run with
#             fuel n) ends with v: ah(n, hp, x, v). A run that is not done
#             within n steps (ROut) has no pair at n.
#   Bend      programs Lp.BL: cata's fuelled def BLoop{n, p, s, d}; values
#             C.BV. Within n steps of fuel, its run (ab.run, by run.bo:
#             Loop.bend's run.b with BOut where the fuel runs out, instead
#             of the default) ends with w: ab(n, b, y, w).
#
# So a fuelled def's own fuel and default are not in its relational
# meaning: its fuel is the approximation's index, and the default is
# what the deployed def answers where the approximation at its own fuel
# has no answer (fillB: Loop.bend's eval.bl is fillB of the run, PROOF's
# bl.fill). A program that never stops has no pair at all.
#
# F is cata's: on a loop F.l (cata's fuel, 2^32 - 1, the default 0), on
# G's Haskell its parts by C.F and its default by C.enc; G is cata's G.l.

# Bend's run of a fuelled def, the fuel counted: BOut where it runs out
type BRun is Data:
  BOut{}
  BDone{r: Maybe<&2, C.BV>}

# Loop.bend's run.b, BOut instead of the default
def run.bo(k: Nat, +p: C.BTm, +s: C.BTm, +y: C.BV, c: Maybe<&2, C.BV>, m: Maybe<&2, C.BV>) -> BRun:
  match k:
    case 0n:
      BOut{}
    case 1n+j:
      match c:
        case Some{C.BvBool{True{}}}:
          BDone{Some{y}}
        case Some{C.BvBool{False{}}}:
          match m:
            case Some{+z}:
              run.bo(j, p, s, z, C.eval.b(p, z), C.eval.b(s, z))
            case None{}:
              BDone{None{}}
        case _:
          BDone{None{}}

# Haskell's loops
type HP is Data:
  HU{h: Lp.HL}
  HG{g: Lp.GL}

# hp's run at x within k steps
def ah.run(k: Nat, hp: HP, +x: C.HV) -> Lp.Run:
  match hp:
    case HU{h}:
      Lp.eval.hl(k, h, x)
    case HG{g}:
      match g:
        case Lp.GLoop{n, +p, +s, d}:
          Lp.run.h(k, p, s, x, C.eval.h(p, x), C.eval.h(s, x))

# within n steps, hp ends with v at x
def ah(n: Nat, hp: HP, x: C.HV, v: C.HV) -> Type:
  {ah.run(n, hp, x) == Lp.RDone{Some{v}} : Lp.Run}

# b's run at y with k steps of fuel
def ab.run(k: Nat, b: Lp.BL, +y: C.BV) -> BRun:
  match b:
    case Lp.BLoop{n, +p, +s, d}:
      run.bo(k, p, s, y, C.eval.b(p, y), C.eval.b(s, y))

# within n steps, b ends with w at y
def ab(n: Nat, b: Lp.BL, y: C.BV, w: C.BV) -> Type:
  {ab.run(n, b, y) == BDone{Some{w}} : BRun}

# F: cata's on a loop; on G's Haskell, its parts' F and its default's enc
def Fh(hp: HP) -> Lp.BL:
  match hp:
    case HU{h}:
      Lp.F.l(h)
    case HG{g}:
      match g:
        case Lp.GLoop{n, p, s, d}:
          Lp.BLoop{n, C.F(p), C.F(s), C.enc(d)}

# G: cata's
def Gb(b: Lp.BL) -> HP:
  HG{Lp.G.l(b)}

# runs through enc and dec
def encRun(r: Lp.Run) -> BRun:
  match r:
    case Lp.ROut{}:
      BOut{}
    case Lp.RDone{a}:
      BDone{C.encM(a)}

def decRun(r: BRun) -> Lp.Run:
  match r:
    case BOut{}:
      Lp.ROut{}
    case BDone{a}:
      Lp.RDone{C.decM(a)}

# the deployed def's answer: its run's, the default where the fuel runs
# out
def fillB(d: C.BV, r: BRun) -> Maybe<&2, C.BV>:
  match r:
    case BOut{}:
      Some{d}
    case BDone{a}:
      a

def fillH(d: C.HV, r: Lp.Run) -> Maybe<&2, C.HV>:
  match r:
    case Lp.ROut{}:
      Some{d}
    case Lp.RDone{a}:
      a

# the deployed defs' function-level meanings, as the library's
def mbl(b: Lp.BL, y: C.BV) -> Maybe<&2, C.BV>:
  Lp.eval.bl(b, y)

# a loop that never stops: until (0 < 0) id, at any input (cata's hn)
def p0() -> C.HTm:
  C.HComp{C.HPrim{C.PLt{}}, C.HPr{C.HLit{0n}, C.HLit{0n}}}

def hn() -> Lp.HL:
  Lp.HUntil{p0(), C.HId{}}

# a fuelled def with no fuel and the default 7 (cata's bn7)
def bn7() -> Lp.BL:
  Lp.BLoop{0n, C.BId{}, C.BId{}, C.BvNat{7n}}

# an answer of 7 is not one of 0
def is7(m: Maybe<&2, C.BV>) -> Type:
  match m:
    case Some{C.BvNat{7n}}:
      Unit
    case _:
      Empty
