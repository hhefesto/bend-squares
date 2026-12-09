import Base
import ./Order.bend as O
import ./Square.bend as Q

# Level 1: the meaning homomorphism, and Free -| U.
#
# Programs that are sequences of ops are the free monoid on the ops: lists
# under append, the empty program its unit. Free -| U (monoids over types)
# says that a map from ops into any monoid M extends to exactly one monoid
# homomorphism from programs into M: ext(f), the fold that puts each op's
# image in front of the rest's (ext.app: it is a homomorphism; ext.one: it
# extends f; ext.uniq, hom.ext: it is the only one; ext.post: a
# homomorphism after it is the extension of the composite). So a
# translation that is a fold over a program is the unique homomorphism
# its ops determine, and nothing else needs checking.
#
# A program's meaning is an action on states: act(step), each op's step
# after the ones before (act.app: running p ++ q is running q after p, a
# homomorphism into functions under composition, said pointwise; act.uniq:
# it is the only one with these equations). Hence ana's design: a compiler
# is a choice of target monoid K, what one op becomes in it (gen), and a
# meaning run of K that is a homomorphism (rop, re) agreeing with each
# op's step (rg); then compiled programs mean what programs mean, for
# every program (compile.ok), with no check of the compiler's fold. With
# K a second language's programs, compile.ok is that translation's square
# (ops.sq), in Square.bend's terms (ops.Sq).
#
# The laws a fold needs at every step of its induction (associativity,
# the hypotheses of uniqueness) are templates, which the fold may use as
# often as it recurses; Bend's kernel then wants each such template
# instantiated once in the file it checks: the models at the end.

# The unique homomorphism from programs into (M, op, e) extending f
def ext(~A: Data, ~M: Data, ~op: M -> M -> M, ~e: M, ~f: A -> M, xs: List<&2, A>) -> M:
  match xs:
    case Nil{}:
      e
    case Con{x, t}:
      op(f(x), ext(~A, ~M, ~op, ~e, ~f, t))

# ext is a homomorphism: the program p ++ q goes to p's image times q's
def ext.app(~A: Data, ~M: Data, ~op: M -> M -> M, ~e: M, ~f: A -> M, ~assoc: @a: M -> @b: M -> @c: M -> {op(op(a, b), c) == op(a, op(b, c)) : M}, ~lu: @a: M -> {op(e, a) == a : M}, +xs: List<&2, A>, +ys: List<&2, A>) -> {ext(~A, ~M, ~op, ~e, ~f, List.append(&2, A, xs, ys)) == op(ext(~A, ~M, ~op, ~e, ~f, xs), ext(~A, ~M, ~op, ~e, ~f, ys)) : M}:
  match xs:
    case Nil{}:
      Equal.sym(M, op(e, ext(~A, ~M, ~op, ~e, ~f, ys)), ext(~A, ~M, ~op, ~e, ~f, ys), lu(ext(~A, ~M, ~op, ~e, ~f, ys)))
    case Con{+x, +t}:
      %Equal.sym(M, ext(~A, ~M, ~op, ~e, ~f, List.append(&2, A, t, ys)), op(ext(~A, ~M, ~op, ~e, ~f, t), ext(~A, ~M, ~op, ~e, ~f, ys)), ext.app(~A, ~M, ~op, ~e, ~f, ~assoc, ~lu, t, ys)) : {op(f(x), _) == op(op(f(x), ext(~A, ~M, ~op, ~e, ~f, t)), ext(~A, ~M, ~op, ~e, ~f, ys)) : M}
      Equal.sym(M, op(op(f(x), ext(~A, ~M, ~op, ~e, ~f, t)), ext(~A, ~M, ~op, ~e, ~f, ys)), op(f(x), op(ext(~A, ~M, ~op, ~e, ~f, t), ext(~A, ~M, ~op, ~e, ~f, ys))), assoc(f(x), ext(~A, ~M, ~op, ~e, ~f, t), ext(~A, ~M, ~op, ~e, ~f, ys)))

# ext extends f: the one-op program goes to the op's image
def ext.one(~A: Data, ~M: Data, ~op: M -> M -> M, ~e: M, ~f: A -> M, ru: @a: M -> {op(a, e) == a : M}, x: A) -> {ext(~A, ~M, ~op, ~e, ~f, [x]) == f(x) : M}:
  ru(f(x))

# and it is the only map with the fold's two equations
def ext.uniq(~A: Data, ~M: Data, ~op: M -> M -> M, ~e: M, ~f: A -> M, ~h: List<&2, A> -> M, ~hn: {h(Nil{}) == e : M}, ~hc: @x: A -> @t: List<&2, A> -> {h(Con{x, t}) == op(f(x), h(t)) : M}, +xs: List<&2, A>) -> {h(xs) == ext(~A, ~M, ~op, ~e, ~f, xs) : M}:
  match xs:
    case Nil{}:
      hn
    case Con{+x, +t}:
      Equal.trans(M, h(Con{x, t}), op(f(x), h(t)), op(f(x), ext(~A, ~M, ~op, ~e, ~f, t)), hc(x, t),
        Equal.cong(M, M, r => op(f(x), r), h(t), ext(~A, ~M, ~op, ~e, ~f, t), ext.uniq(~A, ~M, ~op, ~e, ~f, ~h, ~hn, ~hc, t)))

# the only homomorphism extending f: a monoid homomorphism h that sends
# each one-op program to its op's image is ext(f)
def hom.ext(~A: Data, ~M: Data, ~op: M -> M -> M, ~e: M, ~f: A -> M, ~h: List<&2, A> -> M, ~hn: {h(Nil{}) == e : M}, ~happ: @xs: List<&2, A> -> @ys: List<&2, A> -> {h(List.append(&2, A, xs, ys)) == op(h(xs), h(ys)) : M}, ~h1: @x: A -> {h([x]) == f(x) : M}, +xs: List<&2, A>) -> {h(xs) == ext(~A, ~M, ~op, ~e, ~f, xs) : M}:
  match xs:
    case Nil{}:
      hn
    case Con{+x, +t}:
      Equal.trans(M, h(Con{x, t}), op(h([x]), h(t)), op(f(x), ext(~A, ~M, ~op, ~e, ~f, t)), happ([x], t),
        Equal.trans(M, op(h([x]), h(t)), op(f(x), h(t)), op(f(x), ext(~A, ~M, ~op, ~e, ~f, t)),
          Equal.cong(M, M, r => op(r, h(t)), h([x]), f(x), h1(x)),
          Equal.cong(M, M, r => op(f(x), r), h(t), ext(~A, ~M, ~op, ~e, ~f, t), hom.ext(~A, ~M, ~op, ~e, ~f, ~h, ~hn, ~happ, ~h1, t))))

# a homomorphism k after ext(f) is ext(k . f)
def ext.post(~A: Data, ~M: Data, ~op: M -> M -> M, ~e: M, ~f: A -> M, ~N: Data, ~opN: N -> N -> N, ~eN: N, ~k: M -> N, ~kop: @a: M -> @b: M -> {k(op(a, b)) == opN(k(a), k(b)) : N}, ~ke: {k(e) == eN : N}, +xs: List<&2, A>) -> {k(ext(~A, ~M, ~op, ~e, ~f, xs)) == ext(~A, ~N, ~opN, ~eN, ~(v => k(f(v))), xs) : N}:
  match xs:
    case Nil{}:
      ke
    case Con{+x, +t}:
      Equal.trans(N, k(op(f(x), ext(~A, ~M, ~op, ~e, ~f, t))), opN(k(f(x)), k(ext(~A, ~M, ~op, ~e, ~f, t))), opN(k(f(x)), ext(~A, ~N, ~opN, ~eN, ~(v => k(f(v))), t)),
        kop(f(x), ext(~A, ~M, ~op, ~e, ~f, t)),
        Equal.cong(N, N, r => opN(k(f(x)), r), k(ext(~A, ~M, ~op, ~e, ~f, t)), ext(~A, ~N, ~opN, ~eN, ~(v => k(f(v))), t), ext.post(~A, ~M, ~op, ~e, ~f, ~N, ~opN, ~eN, ~k, ~kop, ~ke, t)))

# Meanings as actions ------------------------------------------------------------

# a program's meaning: each op's step, after the ones before
def act(~A: Data, ~X: Type, ~step: A -> X -> X, xs: List<&2, A>, s: X) -> X:
  match xs:
    case Nil{}:
      s
    case Con{x, t}:
      act(~A, ~X, ~step, t, step(x, s))

# a homomorphism: p ++ q means q after p
def act.app(~A: Data, ~X: Type, ~step: A -> X -> X, xs: List<&2, A>, ys: List<&2, A>, s: X) -> {act(~A, ~X, ~step, List.append(&2, A, xs, ys), s) == act(~A, ~X, ~step, ys, act(~A, ~X, ~step, xs, s)) : X}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      act.app(~A, ~X, ~step, t, ys, step(x, s))

# and the only map with its two equations
def act.uniq(~A: Data, ~X: Data, ~step: A -> X -> X, ~h: List<&2, A> -> X -> X, ~hn: @s: X -> {h(Nil{}, s) == s : X}, ~hc: @x: A -> @t: List<&2, A> -> @s: X -> {h(Con{x, t}, s) == h(t, step(x, s)) : X}, +xs: List<&2, A>, +s: X) -> {h(xs, s) == act(~A, ~X, ~step, xs, s) : X}:
  match xs:
    case Nil{}:
      hn(s)
    case Con{+x, +t}:
      Equal.trans(X, h(Con{x, t}, s), h(t, step(x, s)), act(~A, ~X, ~step, t, step(x, s)), hc(x, t, s), act.uniq(~A, ~X, ~step, ~h, ~hn, ~hc, t, step(x, s)))

# A compiler is a choice of target monoid --------------------------------------

# K with op opK and unit eK, a meaning run of K on states Z that is a
# homomorphism (rop, re), what one op becomes (gen) and how the source's
# states sit among Z's (enc), each op's image running as the op's step
# (rg): then every compiled program runs as the program does
def compile.ok(~A: Data, ~X: Data, ~step: A -> X -> X, ~K: Data, ~opK: K -> K -> K, ~eK: K, ~gen: A -> K, ~Z: Data, ~run: K -> Z -> Z, ~enc: X -> Z, ~rop: @k: K -> @l: K -> @z: Z -> {run(opK(k, l), z) == run(l, run(k, z)) : Z}, ~re: @z: Z -> {run(eK, z) == z : Z}, ~rg: @x: A -> @s: X -> {run(gen(x), enc(s)) == enc(step(x, s)) : Z}, +xs: List<&2, A>, +s: X) -> {run(ext(~A, ~K, ~opK, ~eK, ~gen, xs), enc(s)) == enc(act(~A, ~X, ~step, xs, s)) : Z}:
  match xs:
    case Nil{}:
      re(enc(s))
    case Con{+x, +t}:
      Equal.trans(Z, run(opK(gen(x), ext(~A, ~K, ~opK, ~eK, ~gen, t)), enc(s)), run(ext(~A, ~K, ~opK, ~eK, ~gen, t), run(gen(x), enc(s))), enc(act(~A, ~X, ~step, t, step(x, s))),
        rop(gen(x), ext(~A, ~K, ~opK, ~eK, ~gen, t), enc(s)),
        Equal.trans(Z, run(ext(~A, ~K, ~opK, ~eK, ~gen, t), run(gen(x), enc(s))), run(ext(~A, ~K, ~opK, ~eK, ~gen, t), enc(step(x, s))), enc(act(~A, ~X, ~step, t, step(x, s))),
          Equal.cong(Z, Z, z => run(ext(~A, ~K, ~opK, ~eK, ~gen, t), z), run(gen(x), enc(s)), enc(step(x, s)), rg(x, s)),
          compile.ok(~A, ~X, ~step, ~K, ~opK, ~eK, ~gen, ~Z, ~run, ~enc, ~rop, ~re, ~rg, t, step(x, s))))

# A translation of op programs into op programs that is a fold (each op to
# a program, t: ext into the target's programs under append) has a square
# for every program as soon as each op has one (sq1): compile.ok with K
# the target's programs, written out (its homomorphism law is act.app)
def ops.sq(~A1: Data, ~X1: Data, ~step1: A1 -> X1 -> X1, ~A2: Data, ~X2: Data, ~step2: A2 -> X2 -> X2, ~t: A1 -> List<&2, A2>, ~enc: X1 -> X2, ~sq1: @x: A1 -> @s: X1 -> {act(~A2, ~X2, ~step2, t(x), enc(s)) == enc(step1(x, s)) : X2}, +p: List<&2, A1>, +s: X1) -> {act(~A2, ~X2, ~step2, ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, p), enc(s)) == enc(act(~A1, ~X1, ~step1, p, s)) : X2}:
  match p:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.trans(X2, act(~A2, ~X2, ~step2, List.append(&2, A2, t(x), ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, r)), enc(s)), act(~A2, ~X2, ~step2, ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, r), act(~A2, ~X2, ~step2, t(x), enc(s))), enc(act(~A1, ~X1, ~step1, r, step1(x, s))),
        act.app(~A2, ~X2, ~step2, t(x), ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, r), enc(s)),
        Equal.trans(X2, act(~A2, ~X2, ~step2, ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, r), act(~A2, ~X2, ~step2, t(x), enc(s))), act(~A2, ~X2, ~step2, ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, r), enc(step1(x, s))), enc(act(~A1, ~X1, ~step1, r, step1(x, s))),
          Equal.cong(X2, X2, z => act(~A2, ~X2, ~step2, ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, r), z), act(~A2, ~X2, ~step2, t(x), enc(s)), enc(step1(x, s)), sq1(x, s)),
          ops.sq(~A1, ~X1, ~step1, ~A2, ~X2, ~step2, ~t, ~enc, ~sq1, r, step1(x, s))))

# a total meaning, as Order.bend's partial one
def total(~A: Data, ~X: Data, ~step: A -> X -> X, p: List<&2, A>, s: X) -> Maybe<&2, X>:
  Some{act(~A, ~X, ~step, p, s)}

# ops.sq as Square.bend's square, for every program
def ops.Sq(~A1: Data, ~X1: Data, ~step1: A1 -> X1 -> X1, ~A2: Data, ~X2: Data, ~step2: A2 -> X2 -> X2, ~t: A1 -> List<&2, A2>, ~enc: X1 -> X2, ~sq1: @x: A1 -> @s: X1 -> {act(~A2, ~X2, ~step2, t(x), enc(s)) == enc(step1(x, s)) : X2}, +p: List<&2, A1>) -> Q.Sq.at(~List<&2, A1>, ~X1, ~X1, ~(q => s => total(~A1, ~X1, ~step1, q, s)), ~List<&2, A2>, ~X2, ~X2, ~(q => s => total(~A2, ~X2, ~step2, q, s)), ~(q => ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, q)), ~enc, ~enc, p):
  +s => Equal.cong(X2, Maybe<&2, X2>, v => Some{v}, enc(act(~A1, ~X1, ~step1, p, s)), act(~A2, ~X2, ~step2, ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, p), enc(s)),
    Equal.sym(X2, act(~A2, ~X2, ~step2, ext(~A1, ~List<&2, A2>, ~(k => l => List.append(&2, A2, k, l)), ~Nil{}, ~t, p), enc(s)), enc(act(~A1, ~X1, ~step1, p, s)), ops.sq(~A1, ~X1, ~step1, ~A2, ~X2, ~step2, ~t, ~enc, ~sq1, p, s)))

# Models -------------------------------------------------------------------------
#
# Each lemma above at one instance, so that the kernel has a model of
# every template; each is also an example. The monoid is (Nat, +, 0), the
# ops are numbers, one op goes to 1 (so ext is the length) or to itself.

def n.add(a: Nat, b: Nat) -> Nat:
  Nat.add(a, b)

def n.assoc(a: Nat, b: Nat, c: Nat) -> {n.add(n.add(a, b), c) == n.add(a, n.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %n.assoc(p, b, c) : {1n+n.add(n.add(p, b), c) == 1n+_ : Nat}
      {==}

def n.lu(a: Nat) -> {n.add(0n, a) == a : Nat}:
  {==}

def n.ru(a: Nat) -> {n.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %n.ru(p) : {1n+n.add(p, 0n) == 1n+_ : Nat}
      {==}

def one(x: Nat) -> Nat:
  1n

def nid(x: Nat) -> Nat:
  x

# the length, as Base defines it
def len(xs: List<&2, Nat>) -> Nat:
  List.length(&2, Nat, xs)

def len.n() -> {len(Nil{}) == 0n : Nat}:
  {==}

def len.c(x: Nat, t: List<&2, Nat>) -> {len(Con{x, t}) == n.add(one(x), len(t)) : Nat}:
  {==}

def len.app(xs: List<&2, Nat>, ys: List<&2, Nat>) -> {len(List.append(&2, Nat, xs, ys)) == n.add(len(xs), len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      %len.app(t, ys) : {1n+len(List.append(&2, Nat, t, ys)) == 1n+_ : Nat}
      {==}

def len.one(x: Nat) -> {len([x]) == one(x) : Nat}:
  {==}

# the length of p ++ q is the sum of the lengths
def model.ext.app(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {ext(~Nat, ~Nat, ~n.add, ~0n, ~one, List.append(&2, Nat, xs, ys)) == n.add(ext(~Nat, ~Nat, ~n.add, ~0n, ~one, xs), ext(~Nat, ~Nat, ~n.add, ~0n, ~one, ys)) : Nat}:
  ext.app(~Nat, ~Nat, ~n.add, ~0n, ~one, ~n.assoc, ~n.lu, xs, ys)

def model.ext.one(x: Nat) -> {ext(~Nat, ~Nat, ~n.add, ~0n, ~one, [x]) == one(x) : Nat}:
  ext.one(~Nat, ~Nat, ~n.add, ~0n, ~one, n.ru, x)

# Base's length is the fold, by its equations, and as a homomorphism
def model.ext.uniq(+xs: List<&2, Nat>) -> {len(xs) == ext(~Nat, ~Nat, ~n.add, ~0n, ~one, xs) : Nat}:
  ext.uniq(~Nat, ~Nat, ~n.add, ~0n, ~one, ~len, ~len.n(), ~len.c, xs)

def model.hom.ext(+xs: List<&2, Nat>) -> {len(xs) == ext(~Nat, ~Nat, ~n.add, ~0n, ~one, xs) : Nat}:
  hom.ext(~Nat, ~Nat, ~n.add, ~0n, ~one, ~len, ~len.n(), ~len.app, ~len.one, xs)

def nid.op(a: Nat, b: Nat) -> {nid(n.add(a, b)) == n.add(nid(a), nid(b)) : Nat}:
  {==}

def model.ext.post(+xs: List<&2, Nat>) -> {nid(ext(~Nat, ~Nat, ~n.add, ~0n, ~one, xs)) == ext(~Nat, ~Nat, ~n.add, ~0n, ~(v => nid(one(v))), xs) : Nat}:
  ext.post(~Nat, ~Nat, ~n.add, ~0n, ~one, ~Nat, ~n.add, ~0n, ~nid, ~nid.op, ~{==}, xs)

# increments: one op adds a number to the state
def inc(x: Nat, s: Nat) -> Nat:
  n.add(s, x)

def model.act.app(xs: List<&2, Nat>, ys: List<&2, Nat>, s: Nat) -> {act(~Nat, ~Nat, ~inc, List.append(&2, Nat, xs, ys), s) == act(~Nat, ~Nat, ~inc, ys, act(~Nat, ~Nat, ~inc, xs, s)) : Nat}:
  act.app(~Nat, ~Nat, ~inc, xs, ys, s)

# the same action, written again
def incs(xs: List<&2, Nat>, s: Nat) -> Nat:
  match xs:
    case Nil{}:
      s
    case Con{x, t}:
      incs(t, inc(x, s))

def incs.n(s: Nat) -> {incs(Nil{}, s) == s : Nat}:
  {==}

def incs.c(x: Nat, t: List<&2, Nat>, s: Nat) -> {incs(Con{x, t}, s) == incs(t, inc(x, s)) : Nat}:
  {==}

def model.act.uniq(+xs: List<&2, Nat>, +s: Nat) -> {incs(xs, s) == act(~Nat, ~Nat, ~inc, xs, s) : Nat}:
  act.uniq(~Nat, ~Nat, ~inc, ~incs, ~incs.n, ~incs.c, xs, s)

# a compiler of increments into one: the target monoid is (Nat, +, 0), an
# op becomes itself, and a number runs by adding it once
def runK(k: Nat, z: Nat) -> Nat:
  n.add(z, k)

def runK.op(k: Nat, l: Nat, z: Nat) -> {runK(n.add(k, l), z) == runK(l, runK(k, z)) : Nat}:
  Equal.sym(Nat, n.add(n.add(z, k), l), n.add(z, n.add(k, l)), n.assoc(z, k, l))

def runK.e(z: Nat) -> {runK(0n, z) == z : Nat}:
  n.ru(z)

def runK.g(x: Nat, s: Nat) -> {runK(nid(x), nid(s)) == nid(inc(x, s)) : Nat}:
  {==}

def model.compile.ok(+xs: List<&2, Nat>, +s: Nat) -> {runK(ext(~Nat, ~Nat, ~n.add, ~0n, ~nid, xs), nid(s)) == nid(act(~Nat, ~Nat, ~inc, xs, s)) : Nat}:
  compile.ok(~Nat, ~Nat, ~inc, ~Nat, ~n.add, ~0n, ~nid, ~Nat, ~runK, ~nid, ~runK.op, ~runK.e, ~runK.g, xs, s)


# a translation of increments into increments, an op to itself alone
def single(x: Nat) -> List<&2, Nat>:
  [x]

def single.sq(x: Nat, s: Nat) -> {act(~Nat, ~Nat, ~inc, single(x), nid(s)) == nid(inc(x, s)) : Nat}:
  {==}

def model.ops.Sq(+p: List<&2, Nat>) -> Q.Sq.at(~List<&2, Nat>, ~Nat, ~Nat, ~(q => s => total(~Nat, ~Nat, ~inc, q, s)), ~List<&2, Nat>, ~Nat, ~Nat, ~(q => s => total(~Nat, ~Nat, ~inc, q, s)), ~(q => ext(~Nat, ~List<&2, Nat>, ~(k => l => List.append(&2, Nat, k, l)), ~Nil{}, ~single, q)), ~nid, ~nid, p):
  ops.Sq(~Nat, ~Nat, ~inc, ~Nat, ~Nat, ~inc, ~single, ~nid, ~single.sq, p)
