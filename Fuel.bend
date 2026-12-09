import Base
import ./Galois.bend as K
import ./Rel.bend as R
import ./RSquare.bend as RQ
import ./RAdj.bend as RA

# Fuel as approximation: a relational meaning as the union of what a
# program reaches within n steps.
#
# A fuelled meaning is a family of relations a : Nat -> S -> X -> Y ->
# Type, a(n, p, x, y) the proofs that p, run at x with n steps (or fuel
# n), ends with y. A run that is not done within n steps has no pair at n
# (no default value: the default a fuelled def answers where its fuel
# runs out is not a pair of its meaning, examples/cata/rec/). The
# approximations grow with n (AStep, one more step keeps every pair;
# amono: so does any more), and the meaning is their union (Lim: a pair
# reached within some n). So a program that never stops at x has no pair
# at x at any n, and none in the union.
#
# Each approximation is below the union (lim.in), and the union is the
# least relation above them all (lim.least): Lim is the union, stated in
# Bend (a dependent pair over n). A function-level meaning is the
# constant approximation (lim.const, lim.const.r: its union is its
# graph): Rel.bend's single-valued case.
#
# Laws are stated per n, and a translation may take more fuel than its
# source: a shift sh (n to c*n + k, say; any map of fuel) in each law.
# Per-n laws with a shift give the law of the unions: the order (lim.le),
# T's halves (lim.ref, lim.back), and so F -| G between the unions'
# preorders, a Galois connection (lim.homL, lim.homR, through RAdj.bend).

# the union of the approximations: p ends with y at x within some n
def Lim(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type, -p: S, -x: X, -y: Y) -> Type:
  &n: Nat -> a(n, p, x, y)

# one more step keeps every pair
def AStep(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type) -> Type:
  @+n: Nat -> @+p: S -> @+x: X -> @+y: Y -> a(n, p, x, y) -> a(1n+n, p, x, y)

# k more steps keep every pair
def AMono(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type) -> Type:
  @+k: Nat -> @+n: Nat -> @+p: S -> @+x: X -> @+y: Y -> a(n, p, x, y) -> a(Nat.add(k, n), p, x, y)

# the approximations grow: from one step to any number, by induction on
# the steps added (st a template: it is used at every step)
def amono.go(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type, ~st: AStep(~S, ~X, ~Y, ~a), +k: Nat, +n: Nat, +p: S, +x: X, +y: Y, e: a(n, p, x, y)) -> a(Nat.add(k, n), p, x, y):
  match k:
    case 0n:
      e
    case 1n+j:
      st(Nat.add(j, n), p, x, y, amono.go(~S, ~X, ~Y, ~a, ~st, j, n, p, x, y, e))

def amono(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type, ~st: AStep(~S, ~X, ~Y, ~a)) -> AMono(~S, ~X, ~Y, ~a):
  +k => +n => +p => +x => +y => e => amono.go(~S, ~X, ~Y, ~a, ~st, k, n, p, x, y, e)

# each approximation is below the union ...
def lim.in(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type, +n: Nat, -p: S, -x: X, -y: Y, e: a(n, p, x, y)) -> Lim(~S, ~X, ~Y, ~a, p, x, y):
  (n, e)

# ... and the union is below every relation above them all
def lim.least.at(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type, -Q: X -> Y -> Type, -p: S, +x: X, +y: Y, up: @+n: Nat -> @+x: X -> @+y: Y -> a(n, p, x, y) -> Q(x, y), e: Lim(~S, ~X, ~Y, ~a, p, x, y)) -> Q(x, y):
  match e:
    case Tuple{+n, an}:
      up(n, x, y, an)

def lim.least(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type, -Q: X -> Y -> Type, -p: S, up: @+n: Nat -> @+x: X -> @+y: Y -> a(n, p, x, y) -> Q(x, y)) -> R.Incl(~X, ~Y, x => y => Lim(~S, ~X, ~Y, ~a, p, x, y), Q):
  +x => +y => e => lim.least.at(~S, ~X, ~Y, ~a, Q, p, x, y, up, e)

# A function-level meaning is the constant approximation: its union is
# its graph, both ways
def lim.const.at(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S, -x: X, -y: Y, e: Lim(~S, ~X, ~Y, ~(n => p => x => y => R.PGraph(~S, ~X, ~Y, ~m, p, x, y)), p, x, y)) -> R.PGraph(~S, ~X, ~Y, ~m, p, x, y):
  match e:
    case Tuple{n, g}:
      g

def lim.const(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S) -> R.Incl(~X, ~Y, x => y => Lim(~S, ~X, ~Y, ~(n => p => x => y => R.PGraph(~S, ~X, ~Y, ~m, p, x, y)), p, x, y), x => y => R.PGraph(~S, ~X, ~Y, ~m, p, x, y)):
  +x => +y => e => lim.const.at(~S, ~X, ~Y, ~m, p, x, y, e)

def lim.const.r(~S: Data, ~X: Data, ~Y: Data, ~m: S -> X -> Maybe<&2, Y>, -p: S) -> R.Incl(~X, ~Y, x => y => R.PGraph(~S, ~X, ~Y, ~m, p, x, y), x => y => Lim(~S, ~X, ~Y, ~(n => p => x => y => R.PGraph(~S, ~X, ~Y, ~m, p, x, y)), p, x, y)):
  +x => +y => e => (0n, e)

# Per-n laws with a fuel shift give the unions' laws ------------------------------

# p's pairs within n are q's within sh(n): p <= q in the unions
def lim.le.at(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type, ~sh: Nat -> Nat, -p: S, -q: S, +x: X, +y: Y, le: @+n: Nat -> @+x: X -> @+y: Y -> a(n, p, x, y) -> a(sh(n), q, x, y), e: Lim(~S, ~X, ~Y, ~a, p, x, y)) -> Lim(~S, ~X, ~Y, ~a, q, x, y):
  match e:
    case Tuple{+n, an}:
      (sh(n), le(n, x, y, an))

def lim.le(~S: Data, ~X: Data, ~Y: Data, ~a: Nat -> S -> X -> Y -> Type, ~sh: Nat -> Nat, -p: S, -q: S, le: @+n: Nat -> @+x: X -> @+y: Y -> a(n, p, x, y) -> a(sh(n), q, x, y)) -> R.RLe(~S, ~X, ~Y, ~(p => x => y => Lim(~S, ~X, ~Y, ~a, p, x, y)), p, q):
  +x => +y => e => lim.le.at(~S, ~X, ~Y, ~a, ~sh, p, q, x, y, le, e)

# T refines within each n, taking sh(n) steps: it refines the unions
def lim.ref.at(~S1: Data, ~X1: Data, ~Y1: Data, ~a1: Nat -> S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~a2: Nat -> S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~e: X1 -> X2, ~e2: Y1 -> Y2, ~sh: Nat -> Nat, -p: S1, +x: X1, +v: Y1, rn: @+n: Nat -> @+x: X1 -> @+v: Y1 -> a1(n, p, x, v) -> a2(sh(n), T(p), e(x), e2(v)), l: Lim(~S1, ~X1, ~Y1, ~a1, p, x, v)) -> Lim(~S2, ~X2, ~Y2, ~a2, T(p), e(x), e2(v)):
  match l:
    case Tuple{+n, an}:
      (sh(n), rn(n, x, v, an))

def lim.ref(~S1: Data, ~X1: Data, ~Y1: Data, ~a1: Nat -> S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~a2: Nat -> S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~e: X1 -> X2, ~e2: Y1 -> Y2, ~sh: Nat -> Nat, -p: S1, rn: @+n: Nat -> @+x: X1 -> @+v: Y1 -> a1(n, p, x, v) -> a2(sh(n), T(p), e(x), e2(v))) -> RQ.RRef.at(~S1, ~X1, ~Y1, ~(p => x => y => Lim(~S1, ~X1, ~Y1, ~a1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => Lim(~S2, ~X2, ~Y2, ~a2, p, x, y)), ~T, ~e, ~e2, p):
  +x => +v => l => lim.ref.at(~S1, ~X1, ~Y1, ~a1, ~S2, ~X2, ~Y2, ~a2, ~T, ~e, ~e2, ~sh, p, x, v, rn, l)

# T(p)'s pairs within n are p's within sh(n): it has only p's pairs
def lim.back.at(~S1: Data, ~X1: Data, ~Y1: Data, ~a1: Nat -> S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~a2: Nat -> S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~d: X2 -> X1, ~d2: Y2 -> Y1, ~sh: Nat -> Nat, -p: S1, +y: X2, +w: Y2, kn: @+n: Nat -> @+y: X2 -> @+w: Y2 -> a2(n, T(p), y, w) -> a1(sh(n), p, d(y), d2(w)), l: Lim(~S2, ~X2, ~Y2, ~a2, T(p), y, w)) -> Lim(~S1, ~X1, ~Y1, ~a1, p, d(y), d2(w)):
  match l:
    case Tuple{+n, an}:
      (sh(n), kn(n, y, w, an))

def lim.back(~S1: Data, ~X1: Data, ~Y1: Data, ~a1: Nat -> S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~a2: Nat -> S2 -> X2 -> Y2 -> Type, ~T: S1 -> S2, ~d: X2 -> X1, ~d2: Y2 -> Y1, ~sh: Nat -> Nat, -p: S1, kn: @+n: Nat -> @+y: X2 -> @+w: Y2 -> a2(n, T(p), y, w) -> a1(sh(n), p, d(y), d2(w))) -> RQ.RBack.at(~S1, ~X1, ~Y1, ~(p => x => y => Lim(~S1, ~X1, ~Y1, ~a1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => Lim(~S2, ~X2, ~Y2, ~a2, p, x, y)), ~T, ~d, ~d2, p):
  +y => +w => l => lim.back.at(~S1, ~X1, ~Y1, ~a1, ~S2, ~X2, ~Y2, ~a2, ~T, ~d, ~d2, ~sh, p, y, w, kn, l)

# F -| G between the unions, from per-n halves with shifts: F and G
# refine within each n (shifts sh1, sh2) and the values come back ...
def lim.homL(~S1: Data, ~X1: Data, ~Y1: Data, ~a1: Nat -> S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~a2: Nat -> S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, ~sh1: Nat -> Nat, ~sh2: Nat -> Nat, rf: @+h: S1 -> @+n: Nat -> @+x: X1 -> @+v: Y1 -> a1(n, h, x, v) -> a2(sh1(n), F(h), e(x), e2(v)), rg: @+b: S2 -> @+n: Nat -> @+y: X2 -> @+w: Y2 -> a2(n, b, y, w) -> a1(sh2(n), G(b), d(y), d2(w)), de: @+x: X1 -> {d(e(x)) == x : X1}, de2: @+v: Y1 -> {d2(e2(v)) == v : Y1}) -> K.HomL(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~(p => x => y => Lim(~S1, ~X1, ~Y1, ~a1, p, x, y)), p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~(p => x => y => Lim(~S2, ~X2, ~Y2, ~a2, p, x, y)), p, q)), ~F, ~G):
  RA.radj.homL(~S1, ~X1, ~Y1, ~(p => x => y => Lim(~S1, ~X1, ~Y1, ~a1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => Lim(~S2, ~X2, ~Y2, ~a2, p, x, y)), ~F, ~G, ~e, ~d, ~e2, ~d2,
    +h => lim.ref(~S1, ~X1, ~Y1, ~a1, ~S2, ~X2, ~Y2, ~a2, ~F, ~e, ~e2, ~sh1, h, rf(h)),
    +b => lim.ref(~S2, ~X2, ~Y2, ~a2, ~S1, ~X1, ~Y1, ~a1, ~G, ~d, ~d2, ~sh2, b, rg(b)), de, de2)

# ... and they have only their sources' pairs within each n, with the
# values coming back the other way
def lim.homR(~S1: Data, ~X1: Data, ~Y1: Data, ~a1: Nat -> S1 -> X1 -> Y1 -> Type, ~S2: Data, ~X2: Data, ~Y2: Data, ~a2: Nat -> S2 -> X2 -> Y2 -> Type, ~F: S1 -> S2, ~G: S2 -> S1, ~e: X1 -> X2, ~d: X2 -> X1, ~e2: Y1 -> Y2, ~d2: Y2 -> Y1, ~sh1: Nat -> Nat, ~sh2: Nat -> Nat, kf: @+h: S1 -> @+n: Nat -> @+y: X2 -> @+w: Y2 -> a2(n, F(h), y, w) -> a1(sh1(n), h, d(y), d2(w)), kg: @+b: S2 -> @+n: Nat -> @+x: X1 -> @+v: Y1 -> a1(n, G(b), x, v) -> a2(sh2(n), b, e(x), e2(v)), ed: @+y: X2 -> {e(d(y)) == y : X2}, ed2: @+w: Y2 -> {e2(d2(w)) == w : Y2}) -> K.HomR(~S1, ~S2, ~(p => q => R.RLe(~S1, ~X1, ~Y1, ~(p => x => y => Lim(~S1, ~X1, ~Y1, ~a1, p, x, y)), p, q)), ~(p => q => R.RLe(~S2, ~X2, ~Y2, ~(p => x => y => Lim(~S2, ~X2, ~Y2, ~a2, p, x, y)), p, q)), ~F, ~G):
  RA.radj.homR(~S1, ~X1, ~Y1, ~(p => x => y => Lim(~S1, ~X1, ~Y1, ~a1, p, x, y)), ~S2, ~X2, ~Y2, ~(p => x => y => Lim(~S2, ~X2, ~Y2, ~a2, p, x, y)), ~F, ~G, ~e, ~d, ~e2, ~d2,
    +h => lim.back(~S1, ~X1, ~Y1, ~a1, ~S2, ~X2, ~Y2, ~a2, ~F, ~d, ~d2, ~sh1, h, kf(h)),
    +b => lim.back(~S2, ~X2, ~Y2, ~a2, ~S1, ~X1, ~Y1, ~a1, ~G, ~e, ~e2, ~sh2, b, kg(b)), ed, ed2)

# A model of the proof template (BendTT's kernel wants each instantiated
# once in the file it checks): Nat's order as an approximation, x <= y
# within n when y is x plus at most n
def model.a(n: Nat, p: Nat, x: Nat, y: Nat) -> Type:
  &k: Nat -> ({Nat.add(k, x) == y : Nat} & {Nat.is_le(k, n) == True{} : Bool})

def model.ff.at(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def model.ff(e: {False{} == True{} : Bool}) -> Empty:
  %e : model.ff.at(_)
  Unit{}

def model.le.step(k: Nat, n: Nat, e: {Nat.is_le(k, n) == True{} : Bool}) -> {Nat.is_le(k, 1n+n) == True{} : Bool}:
  match k n:
    case 0n _:
      {==}
    case 1n+i 0n:
      Empty.absurd({Nat.is_le(1n+i, 1n) == True{} : Bool}, model.ff(e))
    case 1n+i 1n+j:
      model.le.step(i, j, e)

def model.step.at(+n: Nat, -p: Nat, -x: Nat, -y: Nat, e: model.a(n, p, x, y)) -> model.a(1n+n, p, x, y):
  match e:
    case Tuple{+k, ab}:
      match ab:
        case Tuple{ea, el}:
          (k, (ea, model.le.step(k, n, el)))

def model.step(+n: Nat, +p: Nat, +x: Nat, +y: Nat, e: model.a(n, p, x, y)) -> model.a(1n+n, p, x, y):
  model.step.at(n, p, x, y, e)

def model.mono() -> AMono(~Nat, ~Nat, ~Nat, ~model.a):
  amono(~Nat, ~Nat, ~Nat, ~model.a, ~model.step)
