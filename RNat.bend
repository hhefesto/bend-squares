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
