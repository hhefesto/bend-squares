# The proofs of examples/bendbis/LAWS.bend: Prog.bend's facts of the
# lowering, then the library's lemmas at this instance.

import Base
import ../../Order.bend as O
import ../../Square.bend as Q
import ../../Functor.bend as N
import ../../Back.bend as B
import ../../Galois.bend as K
import ../../Equiv.bend as E
import ../../Free.bend as R
import ./Prog.bend as W
import ./LAWS.bend as P

def L.assoc(a: List<&2, W.Decl>, b: List<&2, W.Decl>, c: List<&2, W.Decl>) -> {W.app(W.app(a, b), c) == W.app(a, W.app(b, c)) : List<&2, W.Decl>}:
  match a:
    case Nil{}:
      {==}
    case +x <> +t:
      %L.assoc(t, b, c) : {x <> W.app(W.app(t, b), c) == x <> _ : List<&2, W.Decl>}
      {==}

def L.lu(a: List<&2, W.Decl>) -> {W.app(Nil{}, a) == a : List<&2, W.Decl>}:
  {==}

def P.fold.app(p, q):
  R.ext.app(~W.Decl, ~List<&2, W.Decl>, ~W.app, ~Nil{}, ~W.decl.low, ~L.assoc, ~L.lu, p, q)

def P.fold.idem(p):
  W.lower.plain(W.lower(p), W.lower.is.plain(p))

def P.fold.plain(p, e):
  W.lower.plain(p, e)

def P.sq.F(u):
  match u:
    case W.Up{+p, +pl}:
      +x =>
        %Equal.sym(List<&2, W.Decl>, W.lower(p), p, W.lower.plain(p, pl)) : {O.mapM(~List<&2, Nat>, ~List<&2, Nat>, ~(v => v), W.book(p)) == W.book(_) : Maybe<&2, List<&2, Nat>>}
        O.mapM.id(~List<&2, Nat>, W.book(p))

def P.sq.G(q):
  +x => O.mapM.id(~List<&2, Nat>, W.book(W.lower(q)))

def P.F.mono(u, w, le):
  N.fun.mono(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~(x => x), ~(v => v), ~(x => x), ~(v => v), u, w,
    Q.sq.back(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~(x => x), ~(v => v), ~(x => x), ~(v => v), u, P.sq.F(u), +x => {==}, +v => {==}),
    Q.sq.ref(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~(x => x), ~(v => v), w, P.sq.F(w)), +x => {==}, +v => {==}, le)

def P.F.refl(u, w, le):
  N.fun.refl(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~(x => x), ~(v => v), ~(x => x), ~(v => v), u, w,
    Q.sq.ref(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~(x => x), ~(v => v), u, P.sq.F(u)),
    Q.sq.back(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~(x => x), ~(v => v), ~(x => x), ~(v => v), w, P.sq.F(w), +x => {==}, +v => {==}), +x => {==}, +v => {==}, le)

def P.back.GF(u):
  match u:
    case W.Up{+p, +pl}:
      W.lower.plain(p, pl)

def P.back.GF.same(u):
  B.back.same(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~W.G, ~(x => x), ~(x => x), ~(v => v), ~(v => v), u, P.sq.F(u), P.sq.G(W.F(u)), +x => {==}, +v => {==})

def P.back.FG(q):
  B.back.same(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~W.G, ~W.F, ~(x => x), ~(x => x), ~(v => v), ~(v => v), q, P.sq.G(q), P.sq.F(W.G(q)), +x => {==}, +v => {==})

# a lowering's first declaration is not the addition
def L.notf(l: List<&2, W.Decl>) -> Type:
  match l:
    case Con{W.DF64{}, t}:
      Empty
    case _:
      Unit

def P.FG.not(e):
  %e : L.notf(_)
  Unit{}

def P.adj.FG.l():
  E.eq.FG.l(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~W.G, ~(x => x), ~(x => x), ~(v => v), ~(v => v), +u => P.sq.F(u), +q => P.sq.G(q), +x => {==}, +v => {==})

def P.adj.FG.r():
  E.eq.FG.r(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~W.G, ~(x => x), ~(x => x), ~(v => v), ~(v => v), +u => P.sq.F(u), +q => P.sq.G(q), +x => {==}, +v => {==}, +x => {==}, +v => {==}, +x => {==}, +v => {==})

def P.unit(u):
  K.adj.unit(~W.Up, ~List<&2, W.Decl>, ~(p => q => O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, p, q)), ~(p => q => O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, p, q)), ~W.F, ~W.G, P.adj.FG.l(), +q => O.le.refl(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, q))(u)

def P.counit(q):
  K.adj.counit(~W.Up, ~List<&2, W.Decl>, ~(p => q => O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, p, q)), ~(p => q => O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, p, q)), ~W.F, ~W.G, P.adj.FG.r(), +u => O.le.refl(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, u))(q)

def P.adj.GF.l():
  E.eq.GF.l(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~W.G, ~(x => x), ~(x => x), ~(v => v), ~(v => v), +u => P.sq.F(u), +q => P.sq.G(q), +x => {==}, +v => {==})

def P.adj.GF.r():
  E.eq.GF.r(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~W.G, ~(x => x), ~(x => x), ~(v => v), ~(v => v), +u => P.sq.F(u), +q => P.sq.G(q), +x => {==}, +v => {==}, +x => {==}, +v => {==}, +x => {==}, +v => {==})

def P.unit.inv(u):
  E.unit.inv(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~W.G, ~(x => x), ~(x => x), ~(v => v), ~(v => v), u, P.sq.F(u), P.sq.G(W.F(u)), +x => {==}, +v => {==})

def P.counit.inv(q):
  E.counit.inv(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~W.G, ~(x => x), ~(x => x), ~(v => v), ~(v => v), q, P.sq.G(q), P.sq.F(W.G(q)), +x => {==}, +v => {==})
