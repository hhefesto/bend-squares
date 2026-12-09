# The proofs of examples/ana/LAWS.bend. ana's own (app.assoc, low.app,
# push.low, low.C, C.hom, join.low, run.C) are ana's proofs with the
# templates; the rest are the library's lemmas at this instance.

import Base
import ../../Order.bend as O
import ../../Square.bend as Q
import ../../Galois.bend as G
import ../../Free.bend as F
import ../../Equiv.bend as E
import ./Kern.bend as K
import ./LAWS.bend as P

def P.app.assoc(O, a, b, c):
  match a:
    case Nil{}:
      {==}
    case +x <> +t:
      %P.app.assoc(~O, t, b, c) : {x <> List.append(&2, O, List.append(&2, O, t, b), c) == x <> _ : List<&2, O>}
      {==}

def P.low.app(O, k, l):
  match k:
    case Nil{}:
      {==}
    case +h <> +t:
      %Equal.sym(List<&2, O>, List.append(&2, O, List.append(&2, O, K.L.ops(~O, h), K.low(~O, t)), K.low(~O, l)), List.append(&2, O, K.L.ops(~O, h), List.append(&2, O, K.low(~O, t), K.low(~O, l))), P.app.assoc(~O, K.L.ops(~O, h), K.low(~O, t), K.low(~O, l))) : {List.append(&2, O, K.L.ops(~O, h), K.low(~O, List.append(&2, K.L<O>, t, l))) == _ : List<&2, O>}
      %P.low.app(~O, t, l) : {List.append(&2, O, K.L.ops(~O, h), K.low(~O, List.append(&2, K.L<O>, t, l))) == List.append(&2, O, K.L.ops(~O, h), _) : List<&2, O>}
      {==}

def P.run.app(O, X, step, p, q, s):
  F.act.app(~O, ~X, ~step, p, q, s)

def L.push.at.low(~O: Data, b: Bool, +x: O, +k: K.L<O>, +t: List<&2, K.L<O>>) -> {K.low(~O, K.push.at(~O, b, x, k, t)) == x <> K.low(~O, k <> t) : List<&2, O>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def P.push.low(O, fuse, x, ks):
  match ks:
    case Nil{}:
      {==}
    case +k <> +t:
      L.push.at.low(~O, fuse(x, k), x, k, t)

def P.low.C(O, fuse, p):
  match p:
    case Nil{}:
      {==}
    case +op <> +t:
      %P.low.C(~O, ~fuse, t) : {K.low(~O, K.C(~O, ~fuse, op <> t)) == op <> _ : List<&2, O>}
      P.push.low(~O, ~fuse, op, K.C(~O, ~fuse, t))

def P.C.hom(O, fuse, p, q):
  %P.low.C(~O, ~fuse, q) : {K.C(~O, ~fuse, List.append(&2, O, p, _)) == K.join(~O, ~fuse, K.C(~O, ~fuse, p), K.C(~O, ~fuse, q)) : List<&2, K.L<O>>}
  %P.low.C(~O, ~fuse, p) : {K.C(~O, ~fuse, List.append(&2, O, _, K.low(~O, K.C(~O, ~fuse, q)))) == K.join(~O, ~fuse, K.C(~O, ~fuse, p), K.C(~O, ~fuse, q)) : List<&2, K.L<O>>}
  {==}

def P.join.low(O, fuse, k, l):
  P.low.C(~O, ~fuse, List.append(&2, O, K.low(~O, k), K.low(~O, l)))

def P.run.C(O, X, step, fuse, p, s):
  %Equal.sym(List<&2, O>, K.low(~O, K.C(~O, ~fuse, p)), p, P.low.C(~O, ~fuse, p)) : {F.act(~O, ~X, ~step, _, s) == K.mean(~O, ~X, ~step, p, s) : X}
  {==}

def P.sq.C(O, X, step, fuse, p):
  +s => Equal.cong(X, Maybe<&2, X>, v => Some{v}, K.mean(~O, ~X, ~step, p, s), K.run(~O, ~X, ~step, K.C(~O, ~fuse, p), s),
    Equal.sym(X, K.run(~O, ~X, ~step, K.C(~O, ~fuse, p), s), K.mean(~O, ~X, ~step, p, s), P.run.C(~O, ~X, ~step, ~fuse, p, s)))

def P.sq.low(O, X, step, fuse, k):
  +s => {==}

def P.adj.C.low.l(O, X, step, fuse):
  E.eq.FG.l(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), ~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), ~(p => K.C(~O, ~fuse, p)), ~(k => K.low(~O, k)), ~(s => s), ~(s => s), ~(s => s), ~(s => s), +p => P.sq.C(~O, ~X, ~step, ~fuse, p), +k => P.sq.low(~O, ~X, ~step, ~fuse, k), +x => {==}, +x => {==})

def P.adj.C.low.r(O, X, step, fuse):
  E.eq.FG.r(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), ~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), ~(p => K.C(~O, ~fuse, p)), ~(k => K.low(~O, k)), ~(s => s), ~(s => s), ~(s => s), ~(s => s), +p => P.sq.C(~O, ~X, ~step, ~fuse, p), +k => P.sq.low(~O, ~X, ~step, ~fuse, k), +x => {==}, +x => {==}, +x => {==}, +x => {==}, +x => {==}, +x => {==})

def P.adj.low.C.l(O, X, step, fuse):
  E.eq.GF.l(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), ~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), ~(p => K.C(~O, ~fuse, p)), ~(k => K.low(~O, k)), ~(s => s), ~(s => s), ~(s => s), ~(s => s), +p => P.sq.C(~O, ~X, ~step, ~fuse, p), +k => P.sq.low(~O, ~X, ~step, ~fuse, k), +x => {==}, +x => {==})

def P.adj.low.C.r(O, X, step, fuse):
  E.eq.GF.r(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), ~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), ~(p => K.C(~O, ~fuse, p)), ~(k => K.low(~O, k)), ~(s => s), ~(s => s), ~(s => s), ~(s => s), +p => P.sq.C(~O, ~X, ~step, ~fuse, p), +k => P.sq.low(~O, ~X, ~step, ~fuse, k), +x => {==}, +x => {==}, +x => {==}, +x => {==}, +x => {==}, +x => {==})

# The toy instance: Free.bend's lemmas, each template a def's name

def L.t.low.n() -> {K.t.low(Nil{}) == Nil{} : List<&2, K.Op>}:
  {==}

def L.t.low.c(x: K.L<K.Op>, t: List<&2, K.L<K.Op>>) -> {K.t.low(Con{x, t}) == K.t.app(K.t.ops(x), K.t.low(t)) : List<&2, K.Op>}:
  {==}

def P.t.low.ext(ks):
  F.ext.uniq(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, ~K.t.low, ~L.t.low.n(), ~L.t.low.c, ks)

def L.t.assoc(a: List<&2, K.Op>, b: List<&2, K.Op>, c: List<&2, K.Op>) -> {K.t.app(K.t.app(a, b), c) == K.t.app(a, K.t.app(b, c)) : List<&2, K.Op>}:
  P.app.assoc(~K.Op, a, b, c)

def L.t.lu(a: List<&2, K.Op>) -> {K.t.app(Nil{}, a) == a : List<&2, K.Op>}:
  {==}

def P.t.low.app(k, l):
  %Equal.sym(List<&2, K.Op>, K.t.low(List.append(&2, K.L<K.Op>, k, l)), F.ext(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, List.append(&2, K.L<K.Op>, k, l)), P.t.low.ext(List.append(&2, K.L<K.Op>, k, l))) : {_ == List.append(&2, K.Op, K.t.low(k), K.t.low(l)) : List<&2, K.Op>}
  %Equal.sym(List<&2, K.Op>, K.t.low(k), F.ext(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, k), P.t.low.ext(k)) : {F.ext(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, List.append(&2, K.L<K.Op>, k, l)) == List.append(&2, K.Op, _, K.t.low(l)) : List<&2, K.Op>}
  %Equal.sym(List<&2, K.Op>, K.t.low(l), F.ext(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, l), P.t.low.ext(l)) : {F.ext(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, List.append(&2, K.L<K.Op>, k, l)) == List.append(&2, K.Op, F.ext(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, k), _) : List<&2, K.Op>}
  F.ext.app(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, ~L.t.assoc, ~L.t.lu, k, l)

# C's step as a fold: pushing x is joining its launch, by low.C
def L.t.C.step(x: K.Op, t: List<&2, K.Op>) -> {K.t.C(Con{x, t}) == K.t.join(K.t.gen(x), K.t.C(t)) : List<&2, K.L<K.Op>>}:
  %Equal.sym(List<&2, K.Op>, K.low(~K.Op, K.C(~K.Op, ~K.t.fuse, t)), t, P.low.C(~K.Op, ~K.t.fuse, t)) : {K.push(~K.Op, ~K.t.fuse, x, K.C(~K.Op, ~K.t.fuse, t)) == K.push(~K.Op, ~K.t.fuse, x, K.C(~K.Op, ~K.t.fuse, _)) : List<&2, K.L<K.Op>>}
  {==}

def L.t.C.n() -> {K.t.C(Nil{}) == Nil{} : List<&2, K.L<K.Op>>}:
  {==}

def P.t.C.ext(p):
  F.ext.uniq(~K.Op, ~List<&2, K.L<K.Op>>, ~K.t.join, ~Nil{}, ~K.t.gen, ~K.t.C, ~L.t.C.n(), ~L.t.C.step, p)

# kernel programs' meaning is a homomorphism under join, the empty one
# means the identity, and an op's launch means its step
def L.t.run.join(+k: List<&2, K.L<K.Op>>, +l: List<&2, K.L<K.Op>>, z: Nat) -> {K.t.run(K.t.join(k, l), z) == K.t.run(l, K.t.run(k, z)) : Nat}:
  %Equal.sym(List<&2, K.Op>, K.low(~K.Op, K.C(~K.Op, ~K.t.fuse, List.append(&2, K.Op, K.low(~K.Op, k), K.low(~K.Op, l)))), List.append(&2, K.Op, K.low(~K.Op, k), K.low(~K.Op, l)), P.low.C(~K.Op, ~K.t.fuse, List.append(&2, K.Op, K.low(~K.Op, k), K.low(~K.Op, l)))) : {F.act(~K.Op, ~Nat, ~K.t.step, _, z) == K.t.run(l, K.t.run(k, z)) : Nat}
  F.act.app(~K.Op, ~Nat, ~K.t.step, K.low(~K.Op, k), K.low(~K.Op, l), z)

def L.t.run.join2(k: List<&2, K.L<K.Op>>, l: List<&2, K.L<K.Op>>, z: Nat) -> {K.t.run(K.t.join(k, l), z) == K.t.run(l, K.t.run(k, z)) : Nat}:
  L.t.run.join(k, l, z)

def L.t.run.nil(z: Nat) -> {K.t.run(Nil{}, z) == z : Nat}:
  {==}

def L.t.run.gen(x: K.Op, s: Nat) -> {K.t.run(K.t.gen(x), K.t.id(s)) == K.t.id(K.t.step(x, s)) : Nat}:
  {==}

def P.t.run.C(p, s):
  %Equal.sym(List<&2, K.L<K.Op>>, K.t.C(p), F.ext(~K.Op, ~List<&2, K.L<K.Op>>, ~K.t.join, ~Nil{}, ~K.t.gen, p), P.t.C.ext(p)) : {K.t.run(_, s) == F.act(~K.Op, ~Nat, ~K.t.step, p, s) : Nat}
  F.compile.ok(~K.Op, ~Nat, ~K.t.step, ~List<&2, K.L<K.Op>>, ~K.t.join, ~Nil{}, ~K.t.gen, ~Nat, ~K.t.run, ~K.t.id, ~L.t.run.join2, ~L.t.run.nil, ~L.t.run.gen, p, s)
