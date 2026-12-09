import Base
import ../../Order.bend as O
import ./Core.bend as C

# cata's fragment as the library's languages.
#
#   Haskell   programs C.HTm, values C.HV, meaning mh (cata's eval.h)
#   Bend      programs C.BTm, values C.BV, meaning mb (cata's eval.b)
#   Haskell at Int   programs ZTm, values C.ZV (negative numbers too),
#             meaning mz: a Haskell program at Int with Int's own
#             arithmetic (ZH, cata's eval.z), or G's Haskell, which is at
#             Natural, used at Int (ZG: fromIntegral in front, an error at
#             a negative number, toInteger behind; cata's gz)
#
# F is C.F, G is C.G, the values' maps C.enc and C.dec; at Int, Fz takes
# either kind of program to F of its Haskell, and Gz writes G's Haskell
# used at Int. The meanings are wrappers only so that their parameters
# have the quantities the library's templates name.

def mh(t: C.HTm, x: C.HV) -> Maybe<&2, C.HV>:
  C.eval.h(t, x)

def mb(t: C.BTm, y: C.BV) -> Maybe<&2, C.BV>:
  C.eval.b(t, y)

type ZTm is Data:
  ZH{t: C.HTm}
  ZG{t: C.HTm}

def mz(p: ZTm, z: C.ZV) -> Maybe<&2, C.ZV>:
  match p:
    case ZH{t}:
      C.eval.z(t, z)
    case ZG{t}:
      Maybe.bind(&2, C.HV, C.ZV, C.down(z), x => C.upM(C.eval.h(t, x)))

def Fz(p: ZTm) -> C.BTm:
  match p:
    case ZH{t}:
      C.F(t)
    case ZG{t}:
      C.F(t)

def Gz(b: C.BTm) -> ZTm:
  ZG{C.G(b)}

# cata's encM and decM are the library's mapM at enc and dec
def encM.is(r: Maybe<&2, C.HV>) -> {C.encM(r) == O.mapM(~C.HV, ~C.BV, ~C.enc, r) : Maybe<&2, C.BV>}:
  match r:
    case None{}:
      {==}
    case Some{v}:
      {==}

def decM.is(r: Maybe<&2, C.BV>) -> {C.decM(r) == O.mapM(~C.BV, ~C.HV, ~C.dec, r) : Maybe<&2, C.HV>}:
  match r:
    case None{}:
      {==}
    case Some{v}:
      {==}

# x `mod` 0: an error at every value (cata's h0), and the constant 7 (b7)
def h0() -> C.HTm:
  C.HComp{C.HPrim{C.PMod{}}, C.HPr{C.HId{}, C.HLit{0n}}}

def b7() -> C.BTm:
  C.BLit{7n}

def h0.none(x: C.HV) -> {mh(h0(), x) == None{} : Maybe<&2, C.HV>}:
  match x:
    case C.HvNat{n}:
      {==}
    case C.HvBool{b}:
      {==}
    case C.HvUnit{}:
      {==}
    case C.HvPair{a, b}:
      {==}
    case C.HvInl{a}:
      {==}
    case C.HvInr{b}:
      {==}
    case C.HvNil{}:
      {==}
    case C.HvCons{h, t}:
      {==}

# an answer of 7 is not one of 0
def is7(m: Maybe<&2, C.BV>) -> Type:
  match m:
    case Some{C.BvNat{7n}}:
      Unit
    case _:
      Empty

def b7.not0(e: {mb(b7(), C.BvNat{0n}) == Some{C.BvNat{0n}} : Maybe<&2, C.BV>}) -> Empty:
  %e : is7(_)
  Unit{}
