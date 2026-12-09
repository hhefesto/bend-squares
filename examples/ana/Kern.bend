import Base
import ../../Free.bend as P

# ana's kernel programs (~/src/ana, bend/Dense/Kern.bend, 2026-11-28; read,
# not imported: ana's tree is the user's), with its op type, an op's
# meaning on the store and its fusion rule as parameters, so that what is
# proved here holds for every op type, every store, every op's meaning and
# every fusion rule:
#
#   O      ana's P.Op (a product, an einsum, a sliced einsum)
#   X      the store (ana's Array<F32>; here any Data type, see below)
#   step   one op's meaning on the store (ana's P.Op.run, Bulk.bend's)
#   fuse   whether an op may join the launch after it (ana's fuse, at a
#          store of len cells)
#
# The definitions are ana's, with those four as templates: a launch (L),
# a kernel program's ops in order (low, G), its meaning (run), pushing an
# op in front of a kernel program (push), the compiler (C, foldr of push)
# and the composition of kernel programs (join). mean is ana's P.run: a
# program's ops, each one's step after the ones before, the library's act.
#
# The store: ana's is an Array<F32>, which Bend takes as Type (one owner,
# never copied). The laws ana proved and the library's act.app hold of a
# Type store; compile.ok, which this example also applies, copies its
# state (+s), so here the store is Data.

type L<-O: Data> is Data:
  LOne{op: O}
  LMap{ops: List<&2, O>}

def L.ops(~O: Data, l: L<O>) -> List<&2, O>:
  match l:
    case LOne{op}:
      [op]
    case LMap{ops}:
      ops

# G: a kernel program's ops, in order
def low(~O: Data, ks: List<&2, L<O>>) -> List<&2, O>:
  match ks:
    case Nil{}:
      Nil{}
    case k <> t:
      List.append(&2, O, L.ops(~O, k), low(~O, t))

# a program's meaning (ana's P.run)
def mean(~O: Data, ~X: Data, ~step: O -> X -> X, p: List<&2, O>, s: X) -> X:
  P.act(~O, ~X, ~step, p, s)

# a kernel program's meaning: its ops' meaning
def run(~O: Data, ~X: Data, ~step: O -> X -> X, ks: List<&2, L<O>>, s: X) -> X:
  P.act(~O, ~X, ~step, low(~O, ks), s)

def push.at(~O: Data, b: Bool, +x: O, +k: L<O>, t: List<&2, L<O>>) -> List<&2, L<O>>:
  match b:
    case True{}:
      LMap{x <> L.ops(~O, k)} <> t
    case False{}:
      LOne{x} <> k <> t

# op x in front of the kernel program ks
def push(~O: Data, ~fuse: O -> L<O> -> Bool, +x: O, ks: List<&2, L<O>>) -> List<&2, L<O>>:
  match ks:
    case Nil{}:
      [LOne{x}]
    case +k <> t:
      push.at(~O, fuse(x, k), x, k, t)

# C: a program as a kernel program
def C(~O: Data, ~fuse: O -> L<O> -> Bool, p: List<&2, O>) -> List<&2, L<O>>:
  match p:
    case Nil{}:
      Nil{}
    case op <> t:
      push(~O, ~fuse, op, C(~O, ~fuse, t))

# two kernel programs, one after the other, fused where they meet
def join(~O: Data, ~fuse: O -> L<O> -> Bool, k: List<&2, L<O>>, l: List<&2, L<O>>) -> List<&2, L<O>>:
  C(~O, ~fuse, List.append(&2, O, low(~O, k), low(~O, l)))

# what one op becomes: a launch of its own
def gen(~O: Data, x: O) -> List<&2, L<O>>:
  [LOne{x}]

# the two languages, for the library: programs and kernel programs, each
# meaning a total function of the store
def mP(~O: Data, ~X: Data, ~step: O -> X -> X, p: List<&2, O>, s: X) -> Maybe<&2, X>:
  Some{mean(~O, ~X, ~step, p, s)}

def mK(~O: Data, ~X: Data, ~step: O -> X -> X, k: List<&2, L<O>>, s: X) -> Maybe<&2, X>:
  Some{run(~O, ~X, ~step, k, s)}

# A toy instance ----------------------------------------------------------------
#
# The laws that go through the library's Free.bend (low.ext, C.ext,
# low.app.free, run.C.free) are stated at this instance: Free.bend's
# uniqueness and compile.ok take the facts a fold uses at every step as
# templates, and BendTT's kernel takes a template whose type applies
# another template only where that one is a def's name, not a lambda
# (README, "What Bend cannot say"); at a generic op type every map here
# would be a lambda. Ops on a store of one number: add n, or double; two
# adds fuse (as ana's pointwise maps do), a double never.

type Op is Data:
  Add{n: Nat}
  Dbl{}

def t.step(o: Op, s: Nat) -> Nat:
  match o:
    case Add{n}:
      Nat.add(s, n)
    case Dbl{}:
      Nat.mul(2n, s)

def t.add.l(k: L<Op>) -> Bool:
  match k:
    case LOne{Add{n}}:
      True{}
    case LOne{Dbl{}}:
      False{}
    case LMap{ops}:
      True{}

def t.fuse(o: Op, k: L<Op>) -> Bool:
  match o:
    case Add{n}:
      t.add.l(k)
    case Dbl{}:
      False{}

def t.ops(l: L<Op>) -> List<&2, Op>:
  L.ops(~Op, l)

def t.app(k: List<&2, Op>, l: List<&2, Op>) -> List<&2, Op>:
  List.append(&2, Op, k, l)

def t.low(ks: List<&2, L<Op>>) -> List<&2, Op>:
  low(~Op, ks)

def t.C(p: List<&2, Op>) -> List<&2, L<Op>>:
  C(~Op, ~t.fuse, p)

def t.join(k: List<&2, L<Op>>, l: List<&2, L<Op>>) -> List<&2, L<Op>>:
  join(~Op, ~t.fuse, k, l)

def t.gen(x: Op) -> List<&2, L<Op>>:
  gen(~Op, x)

def t.run(k: List<&2, L<Op>>, s: Nat) -> Nat:
  run(~Op, ~Nat, ~t.step, k, s)

def t.id(s: Nat) -> Nat:
  s
