# examples/cata/Facts.bend: cata's own facts about its fragment, the ones
# the library takes as an instance's hypotheses: the values' round trips
# (dec.enc, enc.dec) and the squares of F and G at every program (sq.F,
# sq.G), by induction on the program. A copy of cata's adj/PROOF.bend
# section 2 (~/src/cata, master 2026-12-08), the law-and-proof
# pairs written as typed defs; nothing else changed.

import Base
import ./Core.bend as C

def dec.enc(x: C.HV) -> {C.dec(C.enc(x)) == x : C.HV}:
  match x:
    case C.HvNat{n}:
      {==}
    case C.HvBool{b}:
      {==}
    case C.HvUnit{}:
      {==}
    case C.HvPair{a, b}:
      %dec.enc(a) : {C.HvPair{C.dec(C.enc(a)), C.dec(C.enc(b))} == C.HvPair{_, b} : C.HV}
      %dec.enc(b) : {C.HvPair{C.dec(C.enc(a)), C.dec(C.enc(b))} == C.HvPair{C.dec(C.enc(a)), _} : C.HV}
      {==}
    case C.HvInl{a}:
      %dec.enc(a) : {C.HvInl{C.dec(C.enc(a))} == C.HvInl{_} : C.HV}
      {==}
    case C.HvInr{b}:
      %dec.enc(b) : {C.HvInr{C.dec(C.enc(b))} == C.HvInr{_} : C.HV}
      {==}
    case C.HvNil{}:
      {==}
    case C.HvCons{h, t}:
      %dec.enc(h) : {C.HvCons{C.dec(C.enc(h)), C.dec(C.enc(t))} == C.HvCons{_, t} : C.HV}
      %dec.enc(t) : {C.HvCons{C.dec(C.enc(h)), C.dec(C.enc(t))} == C.HvCons{C.dec(C.enc(h)), _} : C.HV}
      {==}


def enc.dec(y: C.BV) -> {C.enc(C.dec(y)) == y : C.BV}:
  match y:
    case C.BvNat{n}:
      {==}
    case C.BvBool{b}:
      {==}
    case C.BvUnit{}:
      {==}
    case C.BvPair{a, b}:
      %enc.dec(a) : {C.BvPair{C.enc(C.dec(a)), C.enc(C.dec(b))} == C.BvPair{_, b} : C.BV}
      %enc.dec(b) : {C.BvPair{C.enc(C.dec(a)), C.enc(C.dec(b))} == C.BvPair{C.enc(C.dec(a)), _} : C.BV}
      {==}
    case C.BvInl{a}:
      %enc.dec(a) : {C.BvInl{C.enc(C.dec(a))} == C.BvInl{_} : C.BV}
      {==}
    case C.BvInr{b}:
      %enc.dec(b) : {C.BvInr{C.enc(C.dec(b))} == C.BvInr{_} : C.BV}
      {==}
    case C.BvNil{}:
      {==}
    case C.BvCons{h, t}:
      %enc.dec(h) : {C.BvCons{C.enc(C.dec(h)), C.enc(C.dec(t))} == C.BvCons{_, t} : C.BV}
      %enc.dec(t) : {C.BvCons{C.enc(C.dec(h)), C.enc(C.dec(t))} == C.BvCons{C.enc(C.dec(h)), _} : C.BV}
      {==}

# 2. the squares, a lemma for each construct

# a pair of numbers is one through enc and dec
def L.nn.F(x: C.HV) -> {C.h.nn(x) == C.b.nn(C.enc(x)) : C.NN}:
  match x:
    case C.HvNat{n}:
      {==}
    case C.HvBool{b}:
      {==}
    case C.HvUnit{}:
      {==}
    case C.HvInl{a}:
      {==}
    case C.HvInr{b}:
      {==}
    case C.HvNil{}:
      {==}
    case C.HvCons{h, t}:
      {==}
    case C.HvPair{p, q}:
      match p:
        case C.HvBool{b}:
          {==}
        case C.HvUnit{}:
          {==}
        case C.HvPair{c, d}:
          {==}
        case C.HvInl{a}:
          {==}
        case C.HvInr{b}:
          {==}
        case C.HvNil{}:
          {==}
        case C.HvCons{h, t}:
          {==}
        case C.HvNat{a}:
          match q:
            case C.HvNat{b}:
              {==}
            case C.HvBool{b}:
              {==}
            case C.HvUnit{}:
              {==}
            case C.HvPair{c, d}:
              {==}
            case C.HvInl{c}:
              {==}
            case C.HvInr{c}:
              {==}
            case C.HvNil{}:
              {==}
            case C.HvCons{h, t}:
              {==}

def L.nn.G(y: C.BV) -> {C.b.nn(y) == C.h.nn(C.dec(y)) : C.NN}:
  match y:
    case C.BvNat{n}:
      {==}
    case C.BvBool{b}:
      {==}
    case C.BvUnit{}:
      {==}
    case C.BvInl{a}:
      {==}
    case C.BvInr{b}:
      {==}
    case C.BvNil{}:
      {==}
    case C.BvCons{h, t}:
      {==}
    case C.BvPair{p, q}:
      match p:
        case C.BvBool{b}:
          {==}
        case C.BvUnit{}:
          {==}
        case C.BvPair{c, d}:
          {==}
        case C.BvInl{a}:
          {==}
        case C.BvInr{b}:
          {==}
        case C.BvNil{}:
          {==}
        case C.BvCons{h, t}:
          {==}
        case C.BvNat{a}:
          match q:
            case C.BvNat{b}:
              {==}
            case C.BvBool{b}:
              {==}
            case C.BvUnit{}:
              {==}
            case C.BvPair{c, d}:
              {==}
            case C.BvInl{c}:
              {==}
            case C.BvInr{c}:
              {==}
            case C.BvNil{}:
              {==}
            case C.BvCons{h, t}:
              {==}

# a primitive's answer
def L.pv.F(v: C.PV) -> {C.encM(C.h.pv(v)) == C.b.pv(v) : Maybe<&2, C.BV>}:
  match v:
    case C.PvNat{n}:
      {==}
    case C.PvBool{b}:
      {==}
    case C.PvNo{}:
      {==}

def L.pv.G(v: C.PV) -> {C.decM(C.b.pv(v)) == C.h.pv(v) : Maybe<&2, C.HV>}:
  match v:
    case C.PvNat{n}:
      {==}
    case C.PvBool{b}:
      {==}
    case C.PvNo{}:
      {==}

# a primitive: Haskell's and Bend's at the same pair of numbers
def L.prim.F(+p: C.Prim, +x: C.HV) -> {C.encM(C.h.prim(p, x)) == C.b.prim(p, C.enc(x)) : Maybe<&2, C.BV>}:
  %L.nn.F(x) : {C.encM(C.h.pv(C.p.nn(p, C.h.nn(x)))) == C.b.pv(C.p.nn(p, _)) : Maybe<&2, C.BV>}
  L.pv.F(C.p.nn(p, C.h.nn(x)))

def L.fst.F(x: C.HV) -> {C.encM(C.h.fst(x)) == C.b.fst(C.enc(x)) : Maybe<&2, C.BV>}:
  match x:
    case C.HvPair{a, b}:
      {==}
    case C.HvNat{n}:
      {==}
    case C.HvBool{b}:
      {==}
    case C.HvUnit{}:
      {==}
    case C.HvInl{a}:
      {==}
    case C.HvInr{b}:
      {==}
    case C.HvNil{}:
      {==}
    case C.HvCons{h, t}:
      {==}

def L.snd.F(x: C.HV) -> {C.encM(C.h.snd(x)) == C.b.snd(C.enc(x)) : Maybe<&2, C.BV>}:
  match x:
    case C.HvPair{a, b}:
      {==}
    case C.HvNat{n}:
      {==}
    case C.HvBool{b}:
      {==}
    case C.HvUnit{}:
      {==}
    case C.HvInl{a}:
      {==}
    case C.HvInr{b}:
      {==}
    case C.HvNil{}:
      {==}
    case C.HvCons{h, t}:
      {==}

def L.pair.F(r: Maybe<&2, C.HV>, s: Maybe<&2, C.HV>) -> {C.encM(C.h.pair(r, s)) == C.b.pair(C.encM(r), C.encM(s)) : Maybe<&2, C.BV>}:
  match r s:
    case Some{u} Some{v}:
      {==}
    case Some{u} None{}:
      {==}
    case None{} Some{v}:
      {==}
    case None{} None{}:
      {==}

def L.if.F(c: Maybe<&2, C.HV>, a: Maybe<&2, C.HV>, e: Maybe<&2, C.HV>) -> {C.encM(C.h.if(c, a, e)) == C.b.if(C.encM(c), C.encM(a), C.encM(e)) : Maybe<&2, C.BV>}:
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
              {==}
        case C.HvNat{n}:
          {==}
        case C.HvUnit{}:
          {==}
        case C.HvPair{p, q}:
          {==}
        case C.HvInl{p}:
          {==}
        case C.HvInr{p}:
          {==}
        case C.HvNil{}:
          {==}
        case C.HvCons{h, t}:
          {==}

def L.cons.F(r: Maybe<&2, C.HV>, s: Maybe<&2, C.HV>) -> {C.encM(C.h.cons(r, s)) == C.b.cons(C.encM(r), C.encM(s)) : Maybe<&2, C.BV>}:
  match r s:
    case Some{u} Some{v}:
      {==}
    case Some{u} None{}:
      {==}
    case None{} Some{v}:
      {==}
    case None{} None{}:
      {==}

def L.dist.F(x: C.HV) -> {C.encM(C.h.dist(x)) == C.b.dist(C.enc(x)) : Maybe<&2, C.BV>}:
  match x:
    case C.HvPair{e, q}:
      match q:
        case C.HvInl{a}:
          {==}
        case C.HvInr{b}:
          {==}
        case C.HvNat{n}:
          {==}
        case C.HvBool{b}:
          {==}
        case C.HvUnit{}:
          {==}
        case C.HvPair{a, b}:
          {==}
        case C.HvNil{}:
          {==}
        case C.HvCons{h, t}:
          {==}
    case C.HvNat{n}:
      {==}
    case C.HvBool{b}:
      {==}
    case C.HvUnit{}:
      {==}
    case C.HvInl{a}:
      {==}
    case C.HvInr{b}:
      {==}
    case C.HvNil{}:
      {==}
    case C.HvCons{h, t}:
      {==}

# a bind: F's continuation means Haskell's at every value
def L.bind.F(r: Maybe<&2, C.HV>, -kh: C.HV -> Maybe<&2, C.HV>, -kb: C.BV -> Maybe<&2, C.BV>, ih: @v: C.HV -> {C.encM(kh(v)) == kb(C.enc(v)) : Maybe<&2, C.BV>}) -> {C.encM(Maybe.bind(&2, C.HV, C.HV, r, kh)) == Maybe.bind(&2, C.BV, C.BV, C.encM(r), kb) : Maybe<&2, C.BV>}:
  match r:
    case None{}:
      {==}
    case Some{v}:
      ih(v)

# the square for F, by induction on the program (and, at a fold, on the
# list)
def sq.F(+t: C.HTm, +x: C.HV) -> {C.encM(C.eval.h(t, x)) == C.eval.b(C.F(t), C.enc(x)) : Maybe<&2, C.BV>}:
  match t:
    case C.HId{}:
      {==}
    case C.HComp{g, f}:
      %sq.F(f, x) : {C.encM(Maybe.bind(&2, C.HV, C.HV, C.eval.h(f, x), y => C.eval.h(g, y))) == Maybe.bind(&2, C.BV, C.BV, _, z => C.eval.b(C.F(g), z)) : Maybe<&2, C.BV>}
      L.bind.F(C.eval.h(f, x), y => C.eval.h(g, y), z => C.eval.b(C.F(g), z), v => sq.F(g, v))
    case C.HFst{}:
      L.fst.F(x)
    case C.HSnd{}:
      L.snd.F(x)
    case C.HPr{f, g}:
      %sq.F(f, x) : {C.encM(C.h.pair(C.eval.h(f, x), C.eval.h(g, x))) == C.b.pair(_, C.eval.b(C.F(g), C.enc(x))) : Maybe<&2, C.BV>}
      %sq.F(g, x) : {C.encM(C.h.pair(C.eval.h(f, x), C.eval.h(g, x))) == C.b.pair(C.encM(C.eval.h(f, x)), _) : Maybe<&2, C.BV>}
      L.pair.F(C.eval.h(f, x), C.eval.h(g, x))
    case C.HInl{}:
      {==}
    case C.HInr{}:
      {==}
    case C.HCase{f, g}:
      match x:
        case C.HvInl{a}:
          sq.F(f, a)
        case C.HvInr{b}:
          sq.F(g, b)
        case C.HvNat{n}:
          {==}
        case C.HvBool{b}:
          {==}
        case C.HvUnit{}:
          {==}
        case C.HvPair{a, b}:
          {==}
        case C.HvNil{}:
          {==}
        case C.HvCons{h, tl}:
          {==}
    case C.HLit{n}:
      {==}
    case C.HPrim{p}:
      L.prim.F(p, x)
    case C.HIf{c, a, e}:
      %sq.F(c, x) : {C.encM(C.h.if(C.eval.h(c, x), C.eval.h(a, x), C.eval.h(e, x))) == C.b.if(_, C.eval.b(C.F(a), C.enc(x)), C.eval.b(C.F(e), C.enc(x))) : Maybe<&2, C.BV>}
      %sq.F(a, x) : {C.encM(C.h.if(C.eval.h(c, x), C.eval.h(a, x), C.eval.h(e, x))) == C.b.if(C.encM(C.eval.h(c, x)), _, C.eval.b(C.F(e), C.enc(x))) : Maybe<&2, C.BV>}
      %sq.F(e, x) : {C.encM(C.h.if(C.eval.h(c, x), C.eval.h(a, x), C.eval.h(e, x))) == C.b.if(C.encM(C.eval.h(c, x)), C.encM(C.eval.h(a, x)), _) : Maybe<&2, C.BV>}
      L.if.F(C.eval.h(c, x), C.eval.h(a, x), C.eval.h(e, x))
    case C.HFold{z, s}:
      match x:
        case C.HvNil{}:
          sq.F(z, C.HvUnit{})
        case C.HvCons{hd, tl}:
          %sq.F(t, tl) : {C.encM(Maybe.bind(&2, C.HV, C.HV, C.eval.h(t, tl), r => C.eval.h(s, C.HvPair{hd, r}))) == Maybe.bind(&2, C.BV, C.BV, _, r => C.eval.b(C.F(s), C.BvPair{C.enc(hd), r})) : Maybe<&2, C.BV>}
          L.bind.F(C.eval.h(t, tl), r => C.eval.h(s, C.HvPair{hd, r}), r => C.eval.b(C.F(s), C.BvPair{C.enc(hd), r}), v => sq.F(s, C.HvPair{hd, v}))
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
    case C.HUnit{}:
      {==}
    case C.HNil{}:
      {==}
    case C.HCons{a, b}:
      %sq.F(a, x) : {C.encM(C.h.cons(C.eval.h(a, x), C.eval.h(b, x))) == C.b.cons(_, C.eval.b(C.F(b), C.enc(x))) : Maybe<&2, C.BV>}
      %sq.F(b, x) : {C.encM(C.h.cons(C.eval.h(a, x), C.eval.h(b, x))) == C.b.cons(C.encM(C.eval.h(a, x)), _) : Maybe<&2, C.BV>}
      L.cons.F(C.eval.h(a, x), C.eval.h(b, x))
    case C.HDist{}:
      L.dist.F(x)
    case C.HFoldE{z, s}:
      match x:
        case C.HvPair{+e, l}:
          match l:
            case C.HvNil{}:
              sq.F(z, e)
            case C.HvCons{hd, tl}:
              %sq.F(t, C.HvPair{e, tl}) : {C.encM(Maybe.bind(&2, C.HV, C.HV, C.eval.h(t, C.HvPair{e, tl}), r => C.eval.h(s, C.HvPair{e, C.HvPair{hd, r}}))) == Maybe.bind(&2, C.BV, C.BV, _, r => C.eval.b(C.F(s), C.BvPair{C.enc(e), C.BvPair{C.enc(hd), r}})) : Maybe<&2, C.BV>}
              L.bind.F(C.eval.h(t, C.HvPair{e, tl}), r => C.eval.h(s, C.HvPair{e, C.HvPair{hd, r}}), r => C.eval.b(C.F(s), C.BvPair{C.enc(e), C.BvPair{C.enc(hd), r}}), v => sq.F(s, C.HvPair{e, C.HvPair{hd, v}}))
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
        case C.HvCons{hd, tl}:
          {==}
        case C.HvNat{n}:
          {==}
        case C.HvBool{b}:
          {==}
        case C.HvUnit{}:
          {==}
        case C.HvInl{a}:
          {==}
        case C.HvInr{b}:
          {==}
    case C.HErr{}:
      {==}
    case C.HCata{s}:
      match x:
        case C.HvPair{sh, ks}:
          %sq.F(t, ks) : {C.encM(Maybe.bind(&2, C.HV, C.HV, C.eval.h(t, ks), rs => C.eval.h(s, C.HvPair{sh, rs}))) == Maybe.bind(&2, C.BV, C.BV, _, rs => C.eval.b(C.F(s), C.BvPair{C.enc(sh), rs})) : Maybe<&2, C.BV>}
          L.bind.F(C.eval.h(t, ks), rs => C.eval.h(s, C.HvPair{sh, rs}), rs => C.eval.b(C.F(s), C.BvPair{C.enc(sh), rs}), v => sq.F(s, C.HvPair{sh, v}))
        case C.HvNil{}:
          {==}
        case C.HvCons{k, ks}:
          %sq.F(t, k) : {C.encM(C.h.cons(C.eval.h(t, k), C.eval.h(t, ks))) == C.b.cons(_, C.eval.b(C.F(t), C.enc(ks))) : Maybe<&2, C.BV>}
          %sq.F(t, ks) : {C.encM(C.h.cons(C.eval.h(t, k), C.eval.h(t, ks))) == C.b.cons(C.encM(C.eval.h(t, k)), _) : Maybe<&2, C.BV>}
          L.cons.F(C.eval.h(t, k), C.eval.h(t, ks))
        case C.HvNat{n}:
          {==}
        case C.HvBool{b}:
          {==}
        case C.HvUnit{}:
          {==}
        case C.HvInl{a}:
          {==}
        case C.HvInr{b}:
          {==}

# G's lemmas, the same constructs the other way

def L.prim.G(+p: C.Prim, +y: C.BV) -> {C.decM(C.b.prim(p, y)) == C.h.prim(p, C.dec(y)) : Maybe<&2, C.HV>}:
  %L.nn.G(y) : {C.decM(C.b.pv(C.p.nn(p, C.b.nn(y)))) == C.h.pv(C.p.nn(p, _)) : Maybe<&2, C.HV>}
  L.pv.G(C.p.nn(p, C.b.nn(y)))

def L.fst.G(y: C.BV) -> {C.decM(C.b.fst(y)) == C.h.fst(C.dec(y)) : Maybe<&2, C.HV>}:
  match y:
    case C.BvPair{a, b}:
      {==}
    case C.BvNat{n}:
      {==}
    case C.BvBool{b}:
      {==}
    case C.BvUnit{}:
      {==}
    case C.BvInl{a}:
      {==}
    case C.BvInr{b}:
      {==}
    case C.BvNil{}:
      {==}
    case C.BvCons{h, t}:
      {==}

def L.snd.G(y: C.BV) -> {C.decM(C.b.snd(y)) == C.h.snd(C.dec(y)) : Maybe<&2, C.HV>}:
  match y:
    case C.BvPair{a, b}:
      {==}
    case C.BvNat{n}:
      {==}
    case C.BvBool{b}:
      {==}
    case C.BvUnit{}:
      {==}
    case C.BvInl{a}:
      {==}
    case C.BvInr{b}:
      {==}
    case C.BvNil{}:
      {==}
    case C.BvCons{h, t}:
      {==}

def L.pair.G(r: Maybe<&2, C.BV>, s: Maybe<&2, C.BV>) -> {C.decM(C.b.pair(r, s)) == C.h.pair(C.decM(r), C.decM(s)) : Maybe<&2, C.HV>}:
  match r s:
    case Some{u} Some{v}:
      {==}
    case Some{u} None{}:
      {==}
    case None{} Some{v}:
      {==}
    case None{} None{}:
      {==}

def L.if.G(c: Maybe<&2, C.BV>, a: Maybe<&2, C.BV>, e: Maybe<&2, C.BV>) -> {C.decM(C.b.if(c, a, e)) == C.h.if(C.decM(c), C.decM(a), C.decM(e)) : Maybe<&2, C.HV>}:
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
              {==}
        case C.BvNat{n}:
          {==}
        case C.BvUnit{}:
          {==}
        case C.BvPair{p, q}:
          {==}
        case C.BvInl{p}:
          {==}
        case C.BvInr{p}:
          {==}
        case C.BvNil{}:
          {==}
        case C.BvCons{h, t}:
          {==}

def L.cons.G(r: Maybe<&2, C.BV>, s: Maybe<&2, C.BV>) -> {C.decM(C.b.cons(r, s)) == C.h.cons(C.decM(r), C.decM(s)) : Maybe<&2, C.HV>}:
  match r s:
    case Some{u} Some{v}:
      {==}
    case Some{u} None{}:
      {==}
    case None{} Some{v}:
      {==}
    case None{} None{}:
      {==}

def L.dist.G(y: C.BV) -> {C.decM(C.b.dist(y)) == C.h.dist(C.dec(y)) : Maybe<&2, C.HV>}:
  match y:
    case C.BvPair{e, q}:
      match q:
        case C.BvInl{a}:
          {==}
        case C.BvInr{b}:
          {==}
        case C.BvNat{n}:
          {==}
        case C.BvBool{b}:
          {==}
        case C.BvUnit{}:
          {==}
        case C.BvPair{a, b}:
          {==}
        case C.BvNil{}:
          {==}
        case C.BvCons{h, t}:
          {==}
    case C.BvNat{n}:
      {==}
    case C.BvBool{b}:
      {==}
    case C.BvUnit{}:
      {==}
    case C.BvInl{a}:
      {==}
    case C.BvInr{b}:
      {==}
    case C.BvNil{}:
      {==}
    case C.BvCons{h, t}:
      {==}

def L.bind.G(r: Maybe<&2, C.BV>, -kb: C.BV -> Maybe<&2, C.BV>, -kh: C.HV -> Maybe<&2, C.HV>, ih: @w: C.BV -> {C.decM(kb(w)) == kh(C.dec(w)) : Maybe<&2, C.HV>}) -> {C.decM(Maybe.bind(&2, C.BV, C.BV, r, kb)) == Maybe.bind(&2, C.HV, C.HV, C.decM(r), kh) : Maybe<&2, C.HV>}:
  match r:
    case None{}:
      {==}
    case Some{w}:
      ih(w)

# the square for G
def sq.G(+t: C.BTm, +y: C.BV) -> {C.decM(C.eval.b(t, y)) == C.eval.h(C.G(t), C.dec(y)) : Maybe<&2, C.HV>}:
  match t:
    case C.BId{}:
      {==}
    case C.BComp{g, f}:
      %sq.G(f, y) : {C.decM(Maybe.bind(&2, C.BV, C.BV, C.eval.b(f, y), z => C.eval.b(g, z))) == Maybe.bind(&2, C.HV, C.HV, _, x => C.eval.h(C.G(g), x)) : Maybe<&2, C.HV>}
      L.bind.G(C.eval.b(f, y), z => C.eval.b(g, z), x => C.eval.h(C.G(g), x), w => sq.G(g, w))
    case C.BFst{}:
      L.fst.G(y)
    case C.BSnd{}:
      L.snd.G(y)
    case C.BPr{f, g}:
      %sq.G(f, y) : {C.decM(C.b.pair(C.eval.b(f, y), C.eval.b(g, y))) == C.h.pair(_, C.eval.h(C.G(g), C.dec(y))) : Maybe<&2, C.HV>}
      %sq.G(g, y) : {C.decM(C.b.pair(C.eval.b(f, y), C.eval.b(g, y))) == C.h.pair(C.decM(C.eval.b(f, y)), _) : Maybe<&2, C.HV>}
      L.pair.G(C.eval.b(f, y), C.eval.b(g, y))
    case C.BInl{}:
      {==}
    case C.BInr{}:
      {==}
    case C.BCase{f, g}:
      match y:
        case C.BvInl{a}:
          sq.G(f, a)
        case C.BvInr{b}:
          sq.G(g, b)
        case C.BvNat{n}:
          {==}
        case C.BvBool{b}:
          {==}
        case C.BvUnit{}:
          {==}
        case C.BvPair{a, b}:
          {==}
        case C.BvNil{}:
          {==}
        case C.BvCons{h, tl}:
          {==}
    case C.BLit{n}:
      {==}
    case C.BPrim{p}:
      L.prim.G(p, y)
    case C.BIf{c, a, e}:
      %sq.G(c, y) : {C.decM(C.b.if(C.eval.b(c, y), C.eval.b(a, y), C.eval.b(e, y))) == C.h.if(_, C.eval.h(C.G(a), C.dec(y)), C.eval.h(C.G(e), C.dec(y))) : Maybe<&2, C.HV>}
      %sq.G(a, y) : {C.decM(C.b.if(C.eval.b(c, y), C.eval.b(a, y), C.eval.b(e, y))) == C.h.if(C.decM(C.eval.b(c, y)), _, C.eval.h(C.G(e), C.dec(y))) : Maybe<&2, C.HV>}
      %sq.G(e, y) : {C.decM(C.b.if(C.eval.b(c, y), C.eval.b(a, y), C.eval.b(e, y))) == C.h.if(C.decM(C.eval.b(c, y)), C.decM(C.eval.b(a, y)), _) : Maybe<&2, C.HV>}
      L.if.G(C.eval.b(c, y), C.eval.b(a, y), C.eval.b(e, y))
    case C.BFold{z, s}:
      match y:
        case C.BvNil{}:
          sq.G(z, C.BvUnit{})
        case C.BvCons{hd, tl}:
          %sq.G(t, tl) : {C.decM(Maybe.bind(&2, C.BV, C.BV, C.eval.b(t, tl), r => C.eval.b(s, C.BvPair{hd, r}))) == Maybe.bind(&2, C.HV, C.HV, _, r => C.eval.h(C.G(s), C.HvPair{C.dec(hd), r})) : Maybe<&2, C.HV>}
          L.bind.G(C.eval.b(t, tl), r => C.eval.b(s, C.BvPair{hd, r}), r => C.eval.h(C.G(s), C.HvPair{C.dec(hd), r}), w => sq.G(s, C.BvPair{hd, w}))
        case C.BvNat{n}:
          {==}
        case C.BvBool{b}:
          {==}
        case C.BvUnit{}:
          {==}
        case C.BvPair{a, b}:
          {==}
        case C.BvInl{a}:
          {==}
        case C.BvInr{b}:
          {==}
    case C.BUnit{}:
      {==}
    case C.BNil{}:
      {==}
    case C.BCons{a, b}:
      %sq.G(a, y) : {C.decM(C.b.cons(C.eval.b(a, y), C.eval.b(b, y))) == C.h.cons(_, C.eval.h(C.G(b), C.dec(y))) : Maybe<&2, C.HV>}
      %sq.G(b, y) : {C.decM(C.b.cons(C.eval.b(a, y), C.eval.b(b, y))) == C.h.cons(C.decM(C.eval.b(a, y)), _) : Maybe<&2, C.HV>}
      L.cons.G(C.eval.b(a, y), C.eval.b(b, y))
    case C.BDist{}:
      L.dist.G(y)
    case C.BFoldE{z, s}:
      match y:
        case C.BvPair{+e, l}:
          match l:
            case C.BvNil{}:
              sq.G(z, e)
            case C.BvCons{hd, tl}:
              %sq.G(t, C.BvPair{e, tl}) : {C.decM(Maybe.bind(&2, C.BV, C.BV, C.eval.b(t, C.BvPair{e, tl}), r => C.eval.b(s, C.BvPair{e, C.BvPair{hd, r}}))) == Maybe.bind(&2, C.HV, C.HV, _, r => C.eval.h(C.G(s), C.HvPair{C.dec(e), C.HvPair{C.dec(hd), r}})) : Maybe<&2, C.HV>}
              L.bind.G(C.eval.b(t, C.BvPair{e, tl}), r => C.eval.b(s, C.BvPair{e, C.BvPair{hd, r}}), r => C.eval.h(C.G(s), C.HvPair{C.dec(e), C.HvPair{C.dec(hd), r}}), w => sq.G(s, C.BvPair{e, C.BvPair{hd, w}}))
            case C.BvNat{n}:
              {==}
            case C.BvBool{b}:
              {==}
            case C.BvUnit{}:
              {==}
            case C.BvPair{a, b}:
              {==}
            case C.BvInl{a}:
              {==}
            case C.BvInr{b}:
              {==}
        case C.BvNil{}:
          {==}
        case C.BvCons{hd, tl}:
          {==}
        case C.BvNat{n}:
          {==}
        case C.BvBool{b}:
          {==}
        case C.BvUnit{}:
          {==}
        case C.BvInl{a}:
          {==}
        case C.BvInr{b}:
          {==}
    case C.BFail{}:
      {==}
    case C.BCata{s}:
      match y:
        case C.BvPair{sh, ks}:
          %sq.G(t, ks) : {C.decM(Maybe.bind(&2, C.BV, C.BV, C.eval.b(t, ks), rs => C.eval.b(s, C.BvPair{sh, rs}))) == Maybe.bind(&2, C.HV, C.HV, _, rs => C.eval.h(C.G(s), C.HvPair{C.dec(sh), rs})) : Maybe<&2, C.HV>}
          L.bind.G(C.eval.b(t, ks), rs => C.eval.b(s, C.BvPair{sh, rs}), rs => C.eval.h(C.G(s), C.HvPair{C.dec(sh), rs}), w => sq.G(s, C.BvPair{sh, w}))
        case C.BvNil{}:
          {==}
        case C.BvCons{k, ks}:
          %sq.G(t, k) : {C.decM(C.b.cons(C.eval.b(t, k), C.eval.b(t, ks))) == C.h.cons(_, C.eval.h(C.G(t), C.dec(ks))) : Maybe<&2, C.HV>}
          %sq.G(t, ks) : {C.decM(C.b.cons(C.eval.b(t, k), C.eval.b(t, ks))) == C.h.cons(C.decM(C.eval.b(t, k)), _) : Maybe<&2, C.HV>}
          L.cons.G(C.eval.b(t, k), C.eval.b(t, ks))
        case C.BvNat{n}:
          {==}
        case C.BvBool{b}:
          {==}
        case C.BvUnit{}:
          {==}
        case C.BvInl{a}:
          {==}
        case C.BvInr{b}:
          {==}

