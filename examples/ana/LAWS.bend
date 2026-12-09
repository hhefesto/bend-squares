# ana's kernel programs (Kern.bend, after ana's bend/Dense/Kern.bend)
# through the library. Programs are the free monoid on ops (Free -| U):
# G (low) is the unique homomorphism extending a launch's ops, and C, the
# compiler, is the unique fold into (kernel programs, join) of "an op is a
# launch of its own": "a compiler is a choice of target monoid", and
# run . C = mean on every program by the library's compile.ok. With the
# store's identity on both sides, C and low are an adjoint equivalence of
# the two languages' orders.
#
# ana's own laws (low.app, run.app, low.C, C.hom, join.low, run.C) and the
# squares and the equivalence hold for every op type, store, op meaning
# and fusion rule (the four templates); the four that go through
# Free.bend's uniqueness and compile.ok are stated at Kern.bend's toy
# instance (t.*: why, there). PROOF.bend proves each.

import Base
import ../../Order.bend as O
import ../../Square.bend as Q
import ../../Galois.bend as G
import ../../Free.bend as P
import ./Kern.bend as K

law app.assoc:
  for ~O: Data
  for +a: List<&2, O>
  for +b: List<&2, O>
  for +c: List<&2, O>
  {List.append(&2, O, List.append(&2, O, a, b), c) == List.append(&2, O, a, List.append(&2, O, b, c)) : List<&2, O>}

# G is a monoid homomorphism (ana's low.app)
law low.app:
  for ~O: Data
  for +k: List<&2, K.L<O>>
  for +l: List<&2, K.L<O>>
  {K.low(~O, List.append(&2, K.L<O>, k, l)) == List.append(&2, O, K.low(~O, k), K.low(~O, l)) : List<&2, O>}

# the meaning is a homomorphism: p ++ q means q after p (ana's run.app)
law run.app:
  for ~O: Data
  for ~X: Data
  for ~step: O -> X -> X
  for p: List<&2, O>
  for q: List<&2, O>
  for s: X
  {K.mean(~O, ~X, ~step, List.append(&2, O, p, q), s) == K.mean(~O, ~X, ~step, q, K.mean(~O, ~X, ~step, p, s)) : X}

# pushing an op puts it first, fused or not
law push.low:
  for ~O: Data
  for ~fuse: O -> K.L<O> -> Bool
  for +x: O
  for +ks: List<&2, K.L<O>>
  {K.low(~O, K.push(~O, ~fuse, x, ks)) == x <> K.low(~O, ks) : List<&2, O>}

# 4. the way back on the nose: G . C is the identity (ana's low.C)
law low.C:
  for ~O: Data
  for ~fuse: O -> K.L<O> -> Bool
  for +p: List<&2, O>
  {K.low(~O, K.C(~O, ~fuse, p)) == p : List<&2, O>}

# C is a homomorphism into kernel programs under join (ana's C.hom)
law C.hom:
  for ~O: Data
  for ~fuse: O -> K.L<O> -> Bool
  for +p: List<&2, O>
  for +q: List<&2, O>
  {K.C(~O, ~fuse, List.append(&2, O, p, q)) == K.join(~O, ~fuse, K.C(~O, ~fuse, p), K.C(~O, ~fuse, q)) : List<&2, K.L<O>>}

law join.low:
  for ~O: Data
  for ~fuse: O -> K.L<O> -> Bool
  for +k: List<&2, K.L<O>>
  for +l: List<&2, K.L<O>>
  {K.low(~O, K.join(~O, ~fuse, k, l)) == List.append(&2, O, K.low(~O, k), K.low(~O, l)) : List<&2, O>}

# a compiled program means what the program means (ana's run.C), by
# low.C: G . C is the identity
law run.C:
  for ~O: Data
  for ~X: Data
  for ~step: O -> X -> X
  for ~fuse: O -> K.L<O> -> Bool
  for +p: List<&2, O>
  for +s: X
  {K.run(~O, ~X, ~step, K.C(~O, ~fuse, p), s) == K.mean(~O, ~X, ~step, p, s) : X}

# 3. the squares, the store's identity on both sides
law sq.C:
  for ~O: Data
  for ~X: Data
  for ~step: O -> X -> X
  for ~fuse: O -> K.L<O> -> Bool
  for +p: List<&2, O>
  Q.Sq.at(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), ~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), ~(p => K.C(~O, ~fuse, p)), ~(s => s), ~(s => s), p)

law sq.low:
  for ~O: Data
  for ~X: Data
  for ~step: O -> X -> X
  for ~fuse: O -> K.L<O> -> Bool
  for +k: List<&2, K.L<O>>
  Q.Sq.at(~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), ~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), ~(k => K.low(~O, k)), ~(s => s), ~(s => s), k)

# 5., 6. C -| low and low -| C: an adjoint equivalence
law adj.C.low.l:
  for ~O: Data
  for ~X: Data
  for ~step: O -> X -> X
  for ~fuse: O -> K.L<O> -> Bool
  G.HomL(~List<&2, O>, ~List<&2, K.L<O>>, ~(p => q => O.Le(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), p, q)), ~(p => q => O.Le(~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), p, q)), ~(p => K.C(~O, ~fuse, p)), ~(k => K.low(~O, k)))

law adj.C.low.r:
  for ~O: Data
  for ~X: Data
  for ~step: O -> X -> X
  for ~fuse: O -> K.L<O> -> Bool
  G.HomR(~List<&2, O>, ~List<&2, K.L<O>>, ~(p => q => O.Le(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), p, q)), ~(p => q => O.Le(~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), p, q)), ~(p => K.C(~O, ~fuse, p)), ~(k => K.low(~O, k)))

law adj.low.C.l:
  for ~O: Data
  for ~X: Data
  for ~step: O -> X -> X
  for ~fuse: O -> K.L<O> -> Bool
  G.HomL(~List<&2, K.L<O>>, ~List<&2, O>, ~(p => q => O.Le(~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), p, q)), ~(p => q => O.Le(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), p, q)), ~(k => K.low(~O, k)), ~(p => K.C(~O, ~fuse, p)))

law adj.low.C.r:
  for ~O: Data
  for ~X: Data
  for ~step: O -> X -> X
  for ~fuse: O -> K.L<O> -> Bool
  G.HomR(~List<&2, K.L<O>>, ~List<&2, O>, ~(p => q => O.Le(~List<&2, K.L<O>>, ~X, ~X, ~(k => s => K.mK(~O, ~X, ~step, k, s)), p, q)), ~(p => q => O.Le(~List<&2, O>, ~X, ~X, ~(p => s => K.mP(~O, ~X, ~step, p, s)), p, q)), ~(k => K.low(~O, k)), ~(p => K.C(~O, ~fuse, p)))

# At the toy instance (Kern.bend's Op, t.step, t.fuse; see there why):
# 1. G is the unique homomorphism extending a launch's ops, and so a
# monoid homomorphism by the library's ext.app; C is the unique fold into
# (kernel programs, join) of one launch per op, so "a compiler is a choice
# of target monoid": run . C = mean by the library's compile.ok

law t.low.ext:
  for +ks: List<&2, K.L<K.Op>>
  {K.t.low(ks) == P.ext(~K.L<K.Op>, ~List<&2, K.Op>, ~K.t.app, ~Nil{}, ~K.t.ops, ks) : List<&2, K.Op>}

law t.low.app:
  for +k: List<&2, K.L<K.Op>>
  for +l: List<&2, K.L<K.Op>>
  {K.t.low(List.append(&2, K.L<K.Op>, k, l)) == List.append(&2, K.Op, K.t.low(k), K.t.low(l)) : List<&2, K.Op>}

law t.C.ext:
  for +p: List<&2, K.Op>
  {K.t.C(p) == P.ext(~K.Op, ~List<&2, K.L<K.Op>>, ~K.t.join, ~Nil{}, ~K.t.gen, p) : List<&2, K.L<K.Op>>}

law t.run.C:
  for +p: List<&2, K.Op>
  for +s: Nat
  {K.t.run(K.t.C(p), s) == P.act(~K.Op, ~Nat, ~K.t.step, p, s) : Nat}
