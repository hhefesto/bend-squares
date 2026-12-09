import Base

# Natural's partial operations as relations, not failure values.
#
# Haskell's Natural has a - b only where b <= a, and a `div` b, a `mod` b
# only where b > 0; elsewhere it errs. Relationally each is a relation
# with no pair there: no error value, no default. Subtraction is the
# converse of addition (Sub: a - b is c when b + c is a); division and
# remainder are the converse of q * b + r with r < b (Div, Mod). Each is
# single-valued where it has a pair (sub.single), and has none where it
# is undefined (sub.none: b > a; div.zero, mod.zero: b = 0).
#
# Bend's Nat.sub, Nat.div and Nat.mod are total functions (0 below 0, 0
# and a at 0): their graphs hold these relations and more. Nat.sub
# answers c wherever Sub has the pair (sub.total: Bend's refines
# Haskell's), and it has pairs Sub lacks (sub.total.not: 0 - 1 is 0);
# Nat.div and Nat.mod answer at 0, where Div and Mod have no pair
# (div.total.not, mod.total.not). That a total translation of a partial
# operation refines it and has no way back is what makes such a
# translation no left adjoint (examples/cata's F.tot).

# a - b is c
def Sub(-a: Nat, -b: Nat, -c: Nat) -> Type:
  {Nat.add(b, c) == a : Nat}

# a `div` b is q
def Div(-a: Nat, -b: Nat, -q: Nat) -> Type:
  &r: Nat -> ({Nat.add(Nat.mul(q, b), r) == a : Nat} & {Nat.is_lt(r, b) == True{} : Bool})

# a `mod` b is r
def Mod(-a: Nat, -b: Nat, -r: Nat) -> Type:
  &q: Nat -> ({Nat.add(Nat.mul(q, b), r) == a : Nat} & {Nat.is_lt(r, b) == True{} : Bool})

# Facts about Nat ---------------------------------------------------------------

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# 1 + a is 1 + b only when a is b
def succ.inj(-a: Nat, -b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => pred(n), 1n+a, 1n+b, e)

def zero.at(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Empty

# 1 + a is never 0
def succ.zero(-a: Nat, e: {1n+a == 0n : Nat}) -> Empty:
  %Equal.sym(Nat, 1n+a, 0n, e) : zero.at(_)
  Unit{}

def true.at(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def false.true(e: {False{} == True{} : Bool}) -> Empty:
  %e : true.at(_)
  Unit{}

# b + c1 is b + c2 only when c1 is c2
def add.cancel(b: Nat, -c1: Nat, -c2: Nat, e: {Nat.add(b, c1) == Nat.add(b, c2) : Nat}) -> {c1 == c2 : Nat}:
  match b:
    case 0n:
      e
    case 1n+p:
      add.cancel(p, c1, c2, succ.inj(Nat.add(p, c1), Nat.add(p, c2), e))

# (a + 1 + k) + c is never a
def add.above(a: Nat, -k: Nat, -c: Nat, e: {Nat.add(Nat.add(a, 1n+k), c) == a : Nat}) -> Empty:
  match a:
    case 0n:
      succ.zero(Nat.add(k, c), e)
    case 1n+p:
      add.above(p, k, c, succ.inj(Nat.add(Nat.add(p, 1n+k), c), p, e))

# (b + c) - b is c
def sub.add(b: Nat, +c: Nat) -> {Nat.sub(Nat.add(b, c), b) == c : Nat}:
  match b:
    case 0n:
      match c:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+p:
      sub.add(p, c)

# r < 0 is false
def lt.zero(r: Nat, e: {Nat.is_lt(r, 0n) == True{} : Bool}) -> Empty:
  match r:
    case 0n:
      false.true(e)
    case 1n+p:
      false.true(e)

# The relations -----------------------------------------------------------------

# a - b has at most one value
def sub.single(+b: Nat, -a: Nat, -c1: Nat, -c2: Nat, e1: Sub(a, b, c1), e2: Sub(a, b, c2)) -> {c1 == c2 : Nat}:
  add.cancel(b, c1, c2, Equal.trans(Nat, Nat.add(b, c1), a, Nat.add(b, c2), e1, Equal.sym(Nat, Nat.add(b, c2), a, e2)))

# and none where b > a (b is a + 1 + k)
def sub.none(+a: Nat, -k: Nat, -c: Nat, e: Sub(a, Nat.add(a, 1n+k), c)) -> Empty:
  add.above(a, k, c, e)

# a `div` 0 and a `mod` 0 have none
def div.zero.at(-a: Nat, -q: Nat, e: Div(a, 0n, q)) -> Empty:
  match e:
    case Tuple{+r, ab}:
      match ab:
        case Tuple{ea, el}:
          lt.zero(r, el)

def div.zero(-a: Nat, -q: Nat, e: Div(a, 0n, q)) -> Empty:
  div.zero.at(a, q, e)

def mod.zero.at(-a: Nat, r: Nat, e: Mod(a, 0n, r)) -> Empty:
  match e:
    case Tuple{q, ab}:
      match ab:
        case Tuple{ea, el}:
          lt.zero(r, el)

def mod.zero(-a: Nat, r: Nat, e: Mod(a, 0n, r)) -> Empty:
  mod.zero.at(a, r, e)

# Bend's total Nat.sub answers what Sub relates ...
def sub.total(+b: Nat, +c: Nat, -a: Nat, e: Sub(a, b, c)) -> {Nat.sub(a, b) == c : Nat}:
  %e : {Nat.sub(_, b) == c : Nat}
  sub.add(b, c)

# ... and more: Nat.sub(0, 1) is 0, and 0 - 1 has no pair
def sub.total.not(t: @+a: Nat -> @+b: Nat -> @+c: Nat -> {Nat.sub(a, b) == c : Nat} -> Sub(a, b, c)) -> Empty:
  succ.zero(0n, t(0n, 1n, 0n, {==}))

# Nat.div and Nat.mod answer at 0, where Div and Mod have no pair
def div.total.not(t: @+a: Nat -> @+b: Nat -> @+q: Nat -> {Nat.div(a, b) == q : Nat} -> Div(a, b, q)) -> Empty:
  div.zero(0n, 0n, t(0n, 0n, 0n, {==}))

def mod.total.not(t: @+a: Nat -> @+b: Nat -> @+r: Nat -> {Nat.mod(a, b) == r : Nat} -> Mod(a, b, r)) -> Empty:
  mod.zero(0n, 0n, t(0n, 0n, 0n, {==}))

# Away from 0 they agree -------------------------------------------------------
#
# For b = 1 + bp, Div and Mod have exactly Bend's pair. Bend's
# Nat.divmod(a, b) answers the pair (a `div` b, a `mod` b), and Nat.div and
# Nat.mod are its two halves. Nat.divmod.go(n, m, d, r) counts n down, r
# up and m down with r + m = bp throughout, a quotient step where m runs
# out: its answer (d', r') has d' * (1 + bp) + r' = n + (d * (1 + bp) + r)
# and r' < 1 + bp (go.eq, go.lt). So Nat.divmod answers a pair of the
# relation (divmod.sound); the relation has at most one pair (qr.uniq;
# div.single, mod.single); so a pair is Nat.divmod's answer
# (divmod.agree) and its answer is a pair (divmod.agree.r), and the same
# for each half (div.agree, mod.agree and their .r).
#
# Stated with Nat.divmod's halves, not Nat.div and Nat.mod by name: each
# is Nat.divmod's half by its one-line definition in both bends, but they
# take that half differently (Pair.fst and Pair.snd in 2.0.39, Nat.div.go
# and Nat.mod.go upstream at 0e2f38f7), and a proof that unfolds one does
# not check with the other. The halves used here are Base's Pair.fst and
# Pair.snd, the same in both.

# a + 0 is a
def add.zero.r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, add.zero.r(p))

# a + (1 + b) is 1 + (a + b)
def add.succ.r(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add.succ.r(p, b))

# a + b is b + a
def add.comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add.zero.r(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p), add.comm(p, b)), Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add.succ.r(b, p)))

# (a + b) + c is a + (b + c)
def add.assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add.assoc(p, b, c))

# r + m is bp: r < 1 + bp
def lt.of.add(r: Nat, -m: Nat, +bp: Nat, h: {Nat.add(r, m) == bp : Nat}) -> {Nat.is_lt(r, 1n+bp) == True{} : Bool}:
  match r:
    case 0n:
      {==}
    case 1n+q:
      match bp:
        case 0n:
          Empty.absurd({Nat.is_lt(1n+q, 1n) == True{} : Bool}, succ.zero(Nat.add(q, m), h))
        case 1n+bq:
          lt.of.add(q, m, bq, succ.inj(Nat.add(q, m), bq, h))

# b + k < b is false
def lt.add.not(b: Nat, +k: Nat, e: {Nat.is_lt(Nat.add(b, k), b) == True{} : Bool}) -> Empty:
  match b:
    case 0n:
      lt.zero(k, e)
    case 1n+p:
      lt.add.not(p, k, e)

# x = y and x < b: y < b
def lt.move(-x: Nat, -y: Nat, -b: Nat, e: {x == y : Nat}, l: {Nat.is_lt(x, b) == True{} : Bool}) -> {Nat.is_lt(y, b) == True{} : Bool}:
  %e : {Nat.is_lt(_, b) == True{} : Bool}
  l

# the run keeps r + m = bp: the remainder it answers is below 1 + bp
def go.lt(+n: Nat, +m: Nat, -d: Nat, +r: Nat, +bp: Nat, h: {Nat.add(r, m) == bp : Nat}) -> {Nat.is_lt(Pair.snd(Nat, Nat, Nat.divmod.go(n, m, d, r)), 1n+bp) == True{} : Bool}:
  match n:
    case 0n:
      lt.of.add(r, m, bp, h)
    case 1n+np:
      match m:
        case 0n:
          go.lt(np, r, 1n+d, 0n, bp, Equal.trans(Nat, r, Nat.add(r, 0n), bp, Equal.sym(Nat, Nat.add(r, 0n), r, add.zero.r(r)), h))
        case 1n+mp:
          go.lt(np, mp, d, 1n+r, bp, Equal.trans(Nat, 1n+Nat.add(r, mp), Nat.add(r, 1n+mp), bp, Equal.sym(Nat, Nat.add(r, 1n+mp), 1n+Nat.add(r, mp), add.succ.r(r, mp)), h))

# the run's step where m runs out (r + 0 = bp, a quotient step), as a
# chain of Nat's laws: R0 is r + 0 and X is d * (1 + R0)
def step.z(+np: Nat, +R0: Nat, +X: Nat, -r: Nat, -L: Nat, e0: {R0 == r : Nat}, ih: {L == Nat.add(np, Nat.add(Nat.add(1n+R0, X), 0n)) : Nat}) -> {L == 1n+Nat.add(np, Nat.add(X, r)) : Nat}:
  Equal.trans(Nat, L, Nat.add(np, Nat.add(Nat.add(1n+R0, X), 0n)), 1n+Nat.add(np, Nat.add(X, r)), ih,
    Equal.trans(Nat, Nat.add(np, 1n+Nat.add(Nat.add(R0, X), 0n)), 1n+Nat.add(np, Nat.add(Nat.add(R0, X), 0n)), 1n+Nat.add(np, Nat.add(X, r)), add.succ.r(np, Nat.add(Nat.add(R0, X), 0n)),
      Equal.trans(Nat, 1n+Nat.add(np, Nat.add(Nat.add(R0, X), 0n)), 1n+Nat.add(np, Nat.add(R0, X)), 1n+Nat.add(np, Nat.add(X, r)), Equal.cong(Nat, Nat, k => 1n+Nat.add(np, k), Nat.add(Nat.add(R0, X), 0n), Nat.add(R0, X), add.zero.r(Nat.add(R0, X))),
        Equal.trans(Nat, 1n+Nat.add(np, Nat.add(R0, X)), 1n+Nat.add(np, Nat.add(X, R0)), 1n+Nat.add(np, Nat.add(X, r)), Equal.cong(Nat, Nat, k => 1n+Nat.add(np, k), Nat.add(R0, X), Nat.add(X, R0), add.comm(R0, X)),
          Equal.cong(Nat, Nat, k => 1n+Nat.add(np, Nat.add(X, k)), R0, r, e0)))))

# the run's other step (r + (1 + mp) = bp: r goes up, m down)
def step.s(+np: Nat, +X: Nat, -r: Nat, -L: Nat, ih: {L == Nat.add(np, Nat.add(X, 1n+r)) : Nat}) -> {L == 1n+Nat.add(np, Nat.add(X, r)) : Nat}:
  Equal.trans(Nat, L, Nat.add(np, Nat.add(X, 1n+r)), 1n+Nat.add(np, Nat.add(X, r)), ih,
    Equal.trans(Nat, Nat.add(np, Nat.add(X, 1n+r)), Nat.add(np, 1n+Nat.add(X, r)), 1n+Nat.add(np, Nat.add(X, r)), Equal.cong(Nat, Nat, k => Nat.add(np, k), Nat.add(X, 1n+r), 1n+Nat.add(X, r), add.succ.r(X, r)),
      add.succ.r(np, Nat.add(X, r))))

# the run's answer (d', r') has d' * (1 + bp) + r' = n + (d * (1 + bp) + r)
def go.eq(+n: Nat, +m: Nat, +d: Nat, +r: Nat, -bp: Nat, h: {Nat.add(r, m) == bp : Nat}) -> {Nat.add(Nat.mul(Pair.fst(Nat, Nat, Nat.divmod.go(n, m, d, r)), 1n+bp), Pair.snd(Nat, Nat, Nat.divmod.go(n, m, d, r))) == Nat.add(n, Nat.add(Nat.mul(d, 1n+bp), r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      match m:
        case 0n:
          %h : {Nat.add(Nat.mul(Pair.fst(Nat, Nat, Nat.divmod.go(np, r, 1n+d, 0n)), 1n+_), Pair.snd(Nat, Nat, Nat.divmod.go(np, r, 1n+d, 0n))) == Nat.add(1n+np, Nat.add(Nat.mul(d, 1n+_), r)) : Nat}
          step.z(np, Nat.add(r, 0n), Nat.mul(d, 1n+Nat.add(r, 0n)), r, Nat.add(Nat.mul(Pair.fst(Nat, Nat, Nat.divmod.go(np, r, 1n+d, 0n)), 1n+Nat.add(r, 0n)), Pair.snd(Nat, Nat, Nat.divmod.go(np, r, 1n+d, 0n))), add.zero.r(r),
            go.eq(np, r, 1n+d, 0n, Nat.add(r, 0n), Equal.sym(Nat, Nat.add(r, 0n), r, add.zero.r(r))))
        case 1n+mp:
          %h : {Nat.add(Nat.mul(Pair.fst(Nat, Nat, Nat.divmod.go(np, mp, d, 1n+r)), 1n+_), Pair.snd(Nat, Nat, Nat.divmod.go(np, mp, d, 1n+r))) == Nat.add(1n+np, Nat.add(Nat.mul(d, 1n+_), r)) : Nat}
          step.s(np, Nat.mul(d, 1n+Nat.add(r, 1n+mp)), r, Nat.add(Nat.mul(Pair.fst(Nat, Nat, Nat.divmod.go(np, mp, d, 1n+r)), 1n+Nat.add(r, 1n+mp)), Pair.snd(Nat, Nat, Nat.divmod.go(np, mp, d, 1n+r))),
            go.eq(np, mp, d, 1n+r, Nat.add(r, 1n+mp), Equal.sym(Nat, Nat.add(r, 1n+mp), 1n+Nat.add(r, mp), add.succ.r(r, mp))))

def qr.succ(-p1: Nat, -p2: Nat, -r1: Nat, -r2: Nat, u: {p1 == p2 : Nat} & {r1 == r2 : Nat}) -> {1n+p1 == 1n+p2 : Nat} & {r1 == r2 : Nat}:
  match u:
    case Tuple{a, c}:
      (Equal.cong(Nat, Nat, n => 1n+n, p1, p2, a), c)

# q1 * b + r1 = q2 * b + r2 with r1 < b and r2 < b: q1 = q2 and r1 = r2
def qr.uniq(+q1: Nat, +q2: Nat, +b: Nat, +r1: Nat, +r2: Nat, e: {Nat.add(Nat.mul(q1, b), r1) == Nat.add(Nat.mul(q2, b), r2) : Nat}, l1: {Nat.is_lt(r1, b) == True{} : Bool}, l2: {Nat.is_lt(r2, b) == True{} : Bool}) -> {q1 == q2 : Nat} & {r1 == r2 : Nat}:
  match q1 q2:
    case 0n 0n:
      ({==}, e)
    case 0n 1n+p2:
      Empty.absurd({0n == 1n+p2 : Nat} & {r1 == r2 : Nat}, lt.add.not(b, Nat.add(Nat.mul(p2, b), r2), lt.move(r1, Nat.add(b, Nat.add(Nat.mul(p2, b), r2)), b, Equal.trans(Nat, r1, Nat.add(Nat.add(b, Nat.mul(p2, b)), r2), Nat.add(b, Nat.add(Nat.mul(p2, b), r2)), e, add.assoc(b, Nat.mul(p2, b), r2)), l1)))
    case 1n+p1 0n:
      Empty.absurd({1n+p1 == 0n : Nat} & {r1 == r2 : Nat}, lt.add.not(b, Nat.add(Nat.mul(p1, b), r1), lt.move(r2, Nat.add(b, Nat.add(Nat.mul(p1, b), r1)), b, Equal.trans(Nat, r2, Nat.add(Nat.add(b, Nat.mul(p1, b)), r1), Nat.add(b, Nat.add(Nat.mul(p1, b), r1)), Equal.sym(Nat, Nat.add(Nat.add(b, Nat.mul(p1, b)), r1), r2, e), add.assoc(b, Nat.mul(p1, b), r1)), l2)))
    case 1n+p1 1n+p2:
      qr.succ(p1, p2, r1, r2, qr.uniq(p1, p2, b, r1, r2,
        add.cancel(b, Nat.add(Nat.mul(p1, b), r1), Nat.add(Nat.mul(p2, b), r2),
          Equal.trans(Nat, Nat.add(b, Nat.add(Nat.mul(p1, b), r1)), Nat.add(Nat.add(b, Nat.mul(p1, b)), r1), Nat.add(b, Nat.add(Nat.mul(p2, b), r2)),
            Equal.sym(Nat, Nat.add(Nat.add(b, Nat.mul(p1, b)), r1), Nat.add(b, Nat.add(Nat.mul(p1, b), r1)), add.assoc(b, Nat.mul(p1, b), r1)),
            Equal.trans(Nat, Nat.add(Nat.add(b, Nat.mul(p1, b)), r1), Nat.add(Nat.add(b, Nat.mul(p2, b)), r2), Nat.add(b, Nat.add(Nat.mul(p2, b), r2)), e, add.assoc(b, Nat.mul(p2, b), r2)))),
        l1, l2))

# a `div` b and a `mod` b have at most one value
def div.single(+b: Nat, -a: Nat, +q1: Nat, +q2: Nat, e1: Div(a, b, q1), e2: Div(a, b, q2)) -> {q1 == q2 : Nat}:
  match e1:
    case Tuple{+r1, p1}:
      match p1:
        case Tuple{ea1, l1}:
          match e2:
            case Tuple{+r2, p2}:
              match p2:
                case Tuple{ea2, l2}:
                  Pair.fst({q1 == q2 : Nat}, {r1 == r2 : Nat}, qr.uniq(q1, q2, b, r1, r2, Equal.trans(Nat, Nat.add(Nat.mul(q1, b), r1), a, Nat.add(Nat.mul(q2, b), r2), ea1, Equal.sym(Nat, Nat.add(Nat.mul(q2, b), r2), a, ea2)), l1, l2))

def mod.single(+b: Nat, -a: Nat, +r1: Nat, +r2: Nat, e1: Mod(a, b, r1), e2: Mod(a, b, r2)) -> {r1 == r2 : Nat}:
  match e1:
    case Tuple{+q1, p1}:
      match p1:
        case Tuple{ea1, l1}:
          match e2:
            case Tuple{+q2, p2}:
              match p2:
                case Tuple{ea2, l2}:
                  Pair.snd({q1 == q2 : Nat}, {r1 == r2 : Nat}, qr.uniq(q1, q2, b, r1, r2, Equal.trans(Nat, Nat.add(Nat.mul(q1, b), r1), a, Nat.add(Nat.mul(q2, b), r2), ea1, Equal.sym(Nat, Nat.add(Nat.mul(q2, b), r2), a, ea2)), l1, l2))

# a pair is the pair of its projections
def pair.eta(p: Nat & Nat) -> {p == (Pair.fst(Nat, Nat, p), Pair.snd(Nat, Nat, p)) : Nat & Nat}:
  match p:
    case Tuple{x, y}:
      {==}

# a `div` b is q and a `mod` b is r: q * b + r is a and r < b
def DivMod(-a: Nat, -b: Nat, -q: Nat, -r: Nat) -> Type:
  {Nat.add(Nat.mul(q, b), r) == a : Nat} & {Nat.is_lt(r, b) == True{} : Bool}

# Nat.divmod answers such a pair, away from 0 ...
def divmod.sound(+a: Nat, +bp: Nat) -> DivMod(a, 1n+bp, Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)), Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp))):
  (Equal.trans(Nat, Nat.add(Nat.mul(Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)), 1n+bp), Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp))), Nat.add(a, 0n), a, go.eq(a, bp, 0n, 0n, bp, {==}), add.zero.r(a)), go.lt(a, bp, 0n, 0n, bp, {==}))

def divmod.agree.go(+a: Nat, +bp: Nat, -q: Nat, -r: Nat, u: {Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)) == q : Nat} & {Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp)) == r : Nat}) -> {Nat.divmod(a, 1n+bp) == (q, r) : Nat & Nat}:
  match u:
    case Tuple{eq, er}:
      %er : {Nat.divmod(a, 1n+bp) == (q, _) : Nat & Nat}
      %eq : {Nat.divmod(a, 1n+bp) == (_, Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp))) : Nat & Nat}
      pair.eta(Nat.divmod(a, 1n+bp))

# ... and only it: a pair of the relation is Nat.divmod's answer
def divmod.agree(+a: Nat, +bp: Nat, +q: Nat, +r: Nat, e: DivMod(a, 1n+bp, q, r)) -> {Nat.divmod(a, 1n+bp) == (q, r) : Nat & Nat}:
  match e:
    case Tuple{ea, el}:
      divmod.agree.go(a, bp, q, r, qr.uniq(Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)), q, 1n+bp, Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp)), r, Equal.trans(Nat, Nat.add(Nat.mul(Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)), 1n+bp), Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp))), a, Nat.add(Nat.mul(q, 1n+bp), r), Equal.trans(Nat, Nat.add(Nat.mul(Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)), 1n+bp), Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp))), Nat.add(a, 0n), a, go.eq(a, bp, 0n, 0n, bp, {==}), add.zero.r(a)), Equal.sym(Nat, Nat.add(Nat.mul(q, 1n+bp), r), a, ea)), go.lt(a, bp, 0n, 0n, bp, {==}), el))

def divmod.agree.r(+a: Nat, +bp: Nat, -q: Nat, -r: Nat, e: {Nat.divmod(a, 1n+bp) == (q, r) : Nat & Nat}) -> DivMod(a, 1n+bp, q, r):
  %e : DivMod(a, 1n+bp, Pair.fst(Nat, Nat, _), Pair.snd(Nat, Nat, _))
  divmod.sound(a, bp)

# Div and Mod are DivMod's halves: a `div` b is Nat.divmod's first, and
# a `mod` b its second, exactly (Nat.div and Nat.mod are those halves)
def div.agree(+a: Nat, +bp: Nat, +q: Nat, e: Div(a, 1n+bp, q)) -> {Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)) == q : Nat}:
  match e:
    case Tuple{+r, er}:
      Equal.cong(Nat & Nat, Nat, p => Pair.fst(Nat, Nat, p), Nat.divmod(a, 1n+bp), (q, r), divmod.agree(a, bp, q, r, er))

def div.agree.r(+a: Nat, +bp: Nat, -q: Nat, e: {Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)) == q : Nat}) -> Div(a, 1n+bp, q):
  %e : Div(a, 1n+bp, _)
  (Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp)), divmod.sound(a, bp))

def mod.agree(+a: Nat, +bp: Nat, +r: Nat, e: Mod(a, 1n+bp, r)) -> {Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp)) == r : Nat}:
  match e:
    case Tuple{+q, er}:
      Equal.cong(Nat & Nat, Nat, p => Pair.snd(Nat, Nat, p), Nat.divmod(a, 1n+bp), (q, r), divmod.agree(a, bp, q, r, er))

def mod.agree.r(+a: Nat, +bp: Nat, -r: Nat, e: {Pair.snd(Nat, Nat, Nat.divmod(a, 1n+bp)) == r : Nat}) -> Mod(a, 1n+bp, r):
  %e : Mod(a, 1n+bp, _)
  (Pair.fst(Nat, Nat, Nat.divmod(a, 1n+bp)), divmod.sound(a, bp))
