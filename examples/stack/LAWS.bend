# The worked example (README.md, "A new pair of languages"): expressions
# and a stack machine (Stack.bend), through the library. Each law is what
# the library gives this pair once Stack.bend has proved its two facts
# (comp.ok, cf.ev); PROOF.bend says how, one line or a few each.
#
# There is no translation back from code to expressions here (not every
# code is an expression's), so no adjunction: the levels this pair has are
# 1 to 3, and the order reflected (comp.refl), not kept: the compiler's
# inputs do not come back (St0 forgets the stack).

import Base
import ../../Order.bend as O
import ../../Square.bend as Q
import ./Stack.bend as S

# 1. The code's meaning is a homomorphism: p ++ q runs q on what p leaves
law exec.app:
  for +p: List<&2, S.In>
  for +q: List<&2, S.In>
  for +x: Nat
  for +s: List<&2, Nat>
  {S.exec(List.append(&2, S.In, p, q), x, s) == Maybe.bind(&2, List<&2, Nat>, List<&2, Nat>, S.exec(p, x, s), s2 => S.exec(q, x, s2)) : Maybe<&2, List<&2, Nat>>}

# 3. The squares: constant folding keeps the meaning; the compiler's code,
# from the variable and an empty stack, leaves the value alone on it; and
# the optimizing compiler, the two pasted (Square.bend's sq.comp)
law sq.cf:
  for +e: S.Ex
  Q.Sq.at(~S.Ex, ~Nat, ~Nat, ~S.me, ~S.Ex, ~Nat, ~Nat, ~S.me, ~S.cf, ~S.idn, ~S.idn, e)

law sq.comp:
  for +e: S.Ex
  Q.Sq.at(~S.Ex, ~Nat, ~Nat, ~S.me, ~List<&2, S.In>, ~S.St, ~List<&2, Nat>, ~S.ms, ~S.comp, ~S.St0, ~S.one, e)

law sq.pipe:
  for +e: S.Ex
  Q.Sq.at(~S.Ex, ~Nat, ~Nat, ~S.me, ~List<&2, S.In>, ~S.St, ~List<&2, Nat>, ~S.ms, ~(q => S.comp(S.cf(q))), ~(x => S.St0(S.idn(x))), ~(v => S.one(S.idn(v))), e)

# the compiler's code answers only what the expression answers
law comp.back:
  for +q: S.Ex
  Q.Back.at(~S.Ex, ~Nat, ~Nat, ~S.me, ~List<&2, S.In>, ~S.St, ~List<&2, Nat>, ~S.ms, ~S.comp, ~S.St.x, ~S.top, q)

# 2. Functors: constant folding keeps the order; the compiler reflects it
law cf.mono:
  for +p: S.Ex
  for +q: S.Ex
  for le: O.Le(~S.Ex, ~Nat, ~Nat, ~S.me, p, q)
  O.Le(~S.Ex, ~Nat, ~Nat, ~S.me, S.cf(p), S.cf(q))

law comp.refl:
  for +p: S.Ex
  for +q: S.Ex
  for le: O.Le(~List<&2, S.In>, ~S.St, ~List<&2, Nat>, ~S.ms, S.comp(p), S.comp(q))
  O.Le(~S.Ex, ~Nat, ~Nat, ~S.me, p, q)
