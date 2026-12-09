# examples/cata/rec/Loop.bend: a copy of cata's adj/Core.bend section 7,
# "General recursion: fuel" (~/src/cata master b5f292d, adj/Core.bend
# lines 1308-1434, the same in ~/src/cata-ct): Haskell's `until p s` and
# its run of k steps (Run: ROut when k runs out first), cata's fuelled def
# (BLoop: fuel n, the default d where it runs out) and G's Haskell for it
# (GLoop), F on a loop at cata's fuel (F.l) or any (F.ln), G (G.l). The
# names of Core.bend's first part (examples/cata/Core.bend) are qualified
# with C.; nothing else is changed. cata's own text follows.

import Base
import ../Core.bend as C

# General recursion: fuel ------------------------------------------------------
#
# Haskell recurses as it likes, and a recursion may never stop; Bend's
# checker takes only recursion it sees end, so cata writes a general
# recursion with fuel (README, "Recursion Bend refuses: fuel"): an extra
# argument, 2^32 - 1 at the start, one less at each call, and the type's
# default (Fold.bend's fd.dv) when it runs out.  The user, 11-23: keep the
# default; the theorem covers the programs that stop.  The model's general
# recursion is Haskell's `until p s` (until p s x = if p x then x else
# until p s (s x)), p and s the fragment's programs: any loop is one.

# a Haskell run of k steps at most: ROut when k runs out first (Haskell's
# own program may never stop: ROut at every k), else its answer
type Run is Data:
  ROut{}
  RDone{r: Maybe<&2, C.HV>}

# Haskell's `until p s`
type HL is Data:
  HUntil{p: C.HTm, s: C.HTm}

# its run at x, k steps at most: c is p's answer at x, n is s's
def run.h(k: Nat, +p: C.HTm, +s: C.HTm, +x: C.HV, c: Maybe<&2, C.HV>, n: Maybe<&2, C.HV>) -> Run:
  match k:
    case 0n:
      ROut{}
    case 1n+j:
      match c:
        case Some{C.HvBool{True{}}}:
          RDone{Some{x}}
        case Some{C.HvBool{False{}}}:
          match n:
            case Some{+y}:
              run.h(j, p, s, y, C.eval.h(p, y), C.eval.h(s, y))
            case None{}:
              RDone{None{}}
        case _:
          RDone{None{}}

def eval.hl(k: Nat, h: HL, +x: C.HV) -> Run:
  match h:
    case HUntil{+p, +s}:
      run.h(k, p, s, x, C.eval.h(p, x), C.eval.h(s, x))

# Bend's fuelled def: n the fuel, d the default it answers when the fuel
# runs out
type BL is Data:
  BLoop{n: Nat, p: C.BTm, s: C.BTm, d: C.BV}

def run.b(n: Nat, +p: C.BTm, +s: C.BTm, +d: C.BV, +y: C.BV, c: Maybe<&2, C.BV>, m: Maybe<&2, C.BV>) -> Maybe<&2, C.BV>:
  match n:
    case 0n:
      Some{d}
    case 1n+j:
      match c:
        case Some{C.BvBool{True{}}}:
          Some{y}
        case Some{C.BvBool{False{}}}:
          match m:
            case Some{+z}:
              run.b(j, p, s, d, z, C.eval.b(p, z), C.eval.b(s, z))
            case None{}:
              None{}
        case _:
          None{}

def eval.bl(b: BL, +y: C.BV) -> Maybe<&2, C.BV>:
  match b:
    case BLoop{n, +p, +s, +d}:
      run.b(n, p, s, d, y, C.eval.b(p, y), C.eval.b(s, y))

# G's Haskell for a fuelled def: the fuel and the default kept, as
# Back.bend writes a def's fuel (a Haskell argument counting down)
type GL is Data:
  GLoop{n: Nat, p: C.HTm, s: C.HTm, d: C.HV}

def run.g(n: Nat, +p: C.HTm, +s: C.HTm, +d: C.HV, +x: C.HV, c: Maybe<&2, C.HV>, m: Maybe<&2, C.HV>) -> Maybe<&2, C.HV>:
  match n:
    case 0n:
      Some{d}
    case 1n+j:
      match c:
        case Some{C.HvBool{True{}}}:
          Some{x}
        case Some{C.HvBool{False{}}}:
          match m:
            case Some{+y}:
              run.g(j, p, s, d, y, C.eval.h(p, y), C.eval.h(s, y))
            case None{}:
              None{}
        case _:
          None{}

def eval.gl(g: GL, +x: C.HV) -> Maybe<&2, C.HV>:
  match g:
    case GLoop{n, +p, +s, +d}:
      run.g(n, p, s, d, x, C.eval.h(p, x), C.eval.h(s, x))

# cata's fuel, Desugar.bend's fuel(): 2^32 - 1
def fuel() -> Nat:
  4294967295n

# F with fuel n: the loop's parts by F, the default Nat's (fd.dv: 0)
def F.ln(n: Nat, h: HL) -> BL:
  match h:
    case HUntil{p, s}:
      BLoop{n, C.F(p), C.F(s), C.BvNat{0n}}

# F on a loop: cata's fuel
def F.l(h: HL) -> BL:
  F.ln(fuel(), h)

def G.l(b: BL) -> GL:
  match b:
    case BLoop{n, p, s, d}:
      GLoop{n, C.G(p), C.G(s), C.dec(d)}

# a <= b
def le(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n _:
      True{}
    case 1n+i 0n:
      False{}
    case 1n+i 1n+j:
      le(i, j)

