import Base

# The worked example of README.md: a new pair of languages, written from
# nothing. Expressions with one variable, and a stack machine's code.
#
#   Ex     Num n, the variable, a sum; it means a number at the variable's
#          value (me, total: Some).
#   Code   a list of instructions: push a number, load the variable, add
#          the top two; it means, at a state (the variable and a stack),
#          the stack it leaves, None where it finds too few to add (ms).
#   comp   the compiler, Ex -> Code, with an accumulator: comp(e) is
#          compk(e, []), compk(e, k) e's code before k.
#   cf     constant folding, Ex -> Ex: a sum of two numbers is their sum.
#   St0    an input, through the compiler: the variable with an empty
#          stack; one, an answer: the stack holding just it.
#
# Their facts (comp.ok, cf.ev) are proved here by induction on the
# expression; the rest is the library at this instance (LAWS.bend).

type Ex is Data:
  Num{n: Nat}
  Var{}
  Add{a: Ex, b: Ex}

def ev(e: Ex, +x: Nat) -> Nat:
  match e:
    case Num{n}:
      n
    case Var{}:
      x
    case Add{a, b}:
      Nat.add(ev(a, x), ev(b, x))

def me(e: Ex, x: Nat) -> Maybe<&2, Nat>:
  Some{ev(e, x)}

type In is Data:
  Push{n: Nat}
  Load{}
  AddI{}

type St is Data:
  St{x: Nat, s: List<&2, Nat>}

def add.top(s: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match s:
    case b <> a <> t:
      Some{Nat.add(a, b) <> t}
    case _:
      None{}

def step(i: In, +x: Nat, s: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match i:
    case Push{n}:
      Some{n <> s}
    case Load{}:
      Some{x <> s}
    case AddI{}:
      add.top(s)

def exec(p: List<&2, In>, +x: Nat, s: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match p:
    case Nil{}:
      Some{s}
    case i <> t:
      Maybe.bind(&2, List<&2, Nat>, List<&2, Nat>, step(i, x, s), s2 => exec(t, x, s2))

def ms(p: List<&2, In>, st: St) -> Maybe<&2, List<&2, Nat>>:
  match st:
    case St{x, s}:
      exec(p, x, s)

def compk(e: Ex, k: List<&2, In>) -> List<&2, In>:
  match e:
    case Num{n}:
      Push{n} <> k
    case Var{}:
      Load{} <> k
    case Add{a, b}:
      compk(a, compk(b, AddI{} <> k))

def comp(e: Ex) -> List<&2, In>:
  compk(e, Nil{})

def add.c(p: Ex, q: Ex) -> Ex:
  match p q:
    case Num{m} Num{n}:
      Num{Nat.add(m, n)}
    case _ _:
      Add{p, q}

def cf(e: Ex) -> Ex:
  match e:
    case Add{a, b}:
      add.c(cf(a), cf(b))
    case _:
      e

def St0(x: Nat) -> St:
  St{x, Nil{}}

def one(v: Nat) -> List<&2, Nat>:
  [v]

def idn(x: Nat) -> Nat:
  x

def St.x(st: St) -> Nat:
  match st:
    case St{x, s}:
      x

def top(s: List<&2, Nat>) -> Nat:
  match s:
    case Nil{}:
      0n
    case v <> t:
      v

# The compiler is right: e's code before k leaves what k leaves when it
# starts with e's value on the stack
def comp.ok(e: Ex, +k: List<&2, In>, +x: Nat, +s: List<&2, Nat>) -> {exec(compk(e, k), x, s) == exec(k, x, ev(e, x) <> s) : Maybe<&2, List<&2, Nat>>}:
  match e:
    case Num{n}:
      {==}
    case Var{}:
      {==}
    case Add{+a, +b}:
      %Equal.sym(Maybe<&2, List<&2, Nat>>, exec(compk(a, compk(b, AddI{} <> k)), x, s), exec(compk(b, AddI{} <> k), x, ev(a, x) <> s), comp.ok(a, compk(b, AddI{} <> k), x, s)) : {_ == exec(k, x, Nat.add(ev(a, x), ev(b, x)) <> s) : Maybe<&2, List<&2, Nat>>}
      comp.ok(b, AddI{} <> k, x, ev(a, x) <> s)

# constant folding keeps the value
def add.c.ev(p: Ex, q: Ex, +x: Nat) -> {ev(add.c(p, q), x) == Nat.add(ev(p, x), ev(q, x)) : Nat}:
  match p q:
    case Num{m} Num{n}:
      {==}
    case Num{m} Var{}:
      {==}
    case Num{m} Add{c, d}:
      {==}
    case Var{} q:
      {==}
    case Add{c, d} q:
      {==}

def cf.ev(e: Ex, +x: Nat) -> {ev(cf(e), x) == ev(e, x) : Nat}:
  match e:
    case Num{n}:
      {==}
    case Var{}:
      {==}
    case Add{+a, +b}:
      %Equal.sym(Nat, ev(add.c(cf(a), cf(b)), x), Nat.add(ev(cf(a), x), ev(cf(b), x)), add.c.ev(cf(a), cf(b), x)) : {_ == Nat.add(ev(a, x), ev(b, x)) : Nat}
      %Equal.sym(Nat, ev(cf(a), x), ev(a, x), cf.ev(a, x)) : {Nat.add(_, ev(cf(b), x)) == Nat.add(ev(a, x), ev(b, x)) : Nat}
      %Equal.sym(Nat, ev(cf(b), x), ev(b, x), cf.ev(b, x)) : {Nat.add(ev(a, x), _) == Nat.add(ev(a, x), ev(b, x)) : Nat}
      {==}
