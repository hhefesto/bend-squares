# The proofs of examples/stack/LAWS.bend.

import Base
import ../../Order.bend as O
import ../../Square.bend as Q
import ../../Functor.bend as N
import ./Stack.bend as S
import ./LAWS.bend as P

# a bind of the rest, given the rest's law at every state
def L.bind.app(r: Maybe<&2, List<&2, Nat>>, -t: List<&2, S.In>, -q: List<&2, S.In>, -x: Nat, ih: @+s2: List<&2, Nat> -> {S.exec(List.append(&2, S.In, t, q), x, s2) == Maybe.bind(&2, List<&2, Nat>, List<&2, Nat>, S.exec(t, x, s2), s3 => S.exec(q, x, s3)) : Maybe<&2, List<&2, Nat>>}) -> {Maybe.bind(&2, List<&2, Nat>, List<&2, Nat>, r, s2 => S.exec(List.append(&2, S.In, t, q), x, s2)) == Maybe.bind(&2, List<&2, Nat>, List<&2, Nat>, Maybe.bind(&2, List<&2, Nat>, List<&2, Nat>, r, s2 => S.exec(t, x, s2)), s3 => S.exec(q, x, s3)) : Maybe<&2, List<&2, Nat>>}:
  match r:
    case None{}:
      {==}
    case Some{+s2}:
      ih(s2)

def P.exec.app(p, q, x, s):
  match p:
    case Nil{}:
      {==}
    case +i <> +t:
      L.bind.app(S.step(i, x, s), t, q, x, +s2 => P.exec.app(t, q, x, s2))

def P.sq.cf(e):
  +x => Equal.cong(Nat, Maybe<&2, Nat>, v => Some{v}, S.ev(e, x), S.ev(S.cf(e), x), Equal.sym(Nat, S.ev(S.cf(e), x), S.ev(e, x), S.cf.ev(e, x)))

def P.sq.comp(e):
  +x => Equal.sym(Maybe<&2, List<&2, Nat>>, S.exec(S.compk(e, Nil{}), x, Nil{}), Some{[S.ev(e, x)]}, S.comp.ok(e, Nil{}, x, Nil{}))

def P.sq.pipe(e):
  Q.sq.comp(~S.Ex, ~Nat, ~Nat, ~S.me, ~S.Ex, ~Nat, ~Nat, ~S.me, ~List<&2, S.In>, ~S.St, ~List<&2, Nat>, ~S.ms, ~S.cf, ~S.idn, ~S.idn, ~S.comp, ~S.St0, ~S.one, e, P.sq.cf(e), P.sq.comp(S.cf(e)))

def L.comp.back(+q: S.Ex, y: S.St, -w: List<&2, Nat>, e: {S.ms(S.comp(q), y) == Some{w} : Maybe<&2, List<&2, Nat>>}) -> {S.me(q, S.St.x(y)) == Some{S.top(w)} : Maybe<&2, Nat>}:
  match y:
    case S.St{+x, +s}:
      %O.some.inj(~List<&2, Nat>, S.ev(q, x) <> s, w, Equal.trans(Maybe<&2, List<&2, Nat>>, Some{S.ev(q, x) <> s}, S.exec(S.compk(q, Nil{}), x, s), Some{w}, Equal.sym(Maybe<&2, List<&2, Nat>>, S.exec(S.compk(q, Nil{}), x, s), Some{S.ev(q, x) <> s}, S.comp.ok(q, Nil{}, x, s)), e)) : {Some{S.ev(q, x)} == Some{S.top(_)} : Maybe<&2, Nat>}
      {==}

def P.comp.back(q):
  +y => +w => e => L.comp.back(q, y, w, e)

def P.cf.mono(p, q, le):
  N.fun.mono(~S.Ex, ~Nat, ~Nat, ~S.me, ~S.Ex, ~Nat, ~Nat, ~S.me, ~S.cf, ~S.idn, ~S.idn, ~S.idn, ~S.idn, p, q,
    Q.sq.back(~S.Ex, ~Nat, ~Nat, ~S.me, ~S.Ex, ~Nat, ~Nat, ~S.me, ~S.cf, ~S.idn, ~S.idn, ~S.idn, ~S.idn, p, P.sq.cf(p), +y => {==}, +v => {==}),
    Q.sq.ref(~S.Ex, ~Nat, ~Nat, ~S.me, ~S.Ex, ~Nat, ~Nat, ~S.me, ~S.cf, ~S.idn, ~S.idn, q, P.sq.cf(q)), +y => {==}, +w => {==}, le)

def P.comp.refl(p, q, le):
  N.fun.refl(~S.Ex, ~Nat, ~Nat, ~S.me, ~List<&2, S.In>, ~S.St, ~List<&2, Nat>, ~S.ms, ~S.comp, ~S.St0, ~S.one, ~S.St.x, ~S.top, p, q,
    Q.sq.ref(~S.Ex, ~Nat, ~Nat, ~S.me, ~List<&2, S.In>, ~S.St, ~List<&2, Nat>, ~S.ms, ~S.comp, ~S.St0, ~S.one, p, P.sq.comp(p)), P.comp.back(q), +x => {==}, +v => {==}, le)
