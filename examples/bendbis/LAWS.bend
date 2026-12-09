# Upstream Bend and bendbis (Prog.bend: a toy of ~/src/bendbis-laws's
# impl/adj/ with its shape) through the library. F includes upstream's
# programs among bendbis's, G lowers each addition to its definition, a
# fold over the declarations; a program means its book. The way back is
# on the nose one way (G(F(u)) is u's program) and only in meaning the
# other (F(G(q)) is q's lowering, another program: FG.not); the squares
# hold with the identity on values, so F and G are an adjoint equivalence
# (bendbis's level 4). PROOF.bend proves every law.

import Base
import ../../Order.bend as O
import ../../Square.bend as Q
import ../../Galois.bend as K
import ./Prog.bend as W

# 1. Homomorphism: G is a fold over the declarations, so the lowering of
# two programs one after the other is their lowerings one after the other
# (bendbis's fold.app); lowering twice is lowering once (fold.idem), and a
# plain program is its own lowering (fold.plain)

law fold.app:
  for +p: List<&2, W.Decl>
  for +q: List<&2, W.Decl>
  {W.lower(W.app(p, q)) == W.app(W.lower(p), W.lower(q)) : List<&2, W.Decl>}

law fold.idem:
  for +p: List<&2, W.Decl>
  {W.lower(W.lower(p)) == W.lower(p) : List<&2, W.Decl>}

law fold.plain:
  for +p: List<&2, W.Decl>
  for +e: {W.plain(p) == True{} : Bool}
  {W.lower(p) == p : List<&2, W.Decl>}

# 2. Functor: F keeps and reflects the order

law F.mono:
  for +u: W.Up
  for +w: W.Up
  for le: O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, u, w)
  O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, W.F(u), W.F(w))

law F.refl:
  for +u: W.Up
  for +w: W.Up
  for le: O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, W.F(u), W.F(w))
  O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, u, w)

# 3. Squares, the identity on values: F(u) means what u means; G(q) what
# q means (by how bendbis's meaning is defined)

law sq.F:
  for +u: W.Up
  Q.Sq.at(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.F, ~(x => x), ~(v => v), u)

law sq.G:
  for +q: List<&2, W.Decl>
  Q.Sq.at(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, ~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, ~W.G, ~(x => x), ~(v => v), q)

# 4. The way back: G(F(u)) is u's program, on the nose; F(G(q)) means what
# q means, and is not always q

law back.GF:
  for +u: W.Up
  {W.Up.prog(W.G(W.F(u))) == W.Up.prog(u) : List<&2, W.Decl>}

law back.GF.same:
  for +u: W.Up
  O.Same(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, W.G(W.F(u)), u)

law back.FG:
  for +q: List<&2, W.Decl>
  O.Same(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, W.F(W.G(q)), q)

law FG.not:
  for e: {W.F(W.G([W.DF64{}])) == [W.DF64{}] : List<&2, W.Decl>}
  Empty

# 5. F -| G

law adj.FG.l:
  K.HomL(~W.Up, ~List<&2, W.Decl>, ~(p => q => O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, p, q)), ~(p => q => O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, p, q)), ~W.F, ~W.G)

law adj.FG.r:
  K.HomR(~W.Up, ~List<&2, W.Decl>, ~(p => q => O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, p, q)), ~(p => q => O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, p, q)), ~W.F, ~W.G)

law unit:
  for +u: W.Up
  O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, u, W.G(W.F(u)))

law counit:
  for +q: List<&2, W.Decl>
  O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, W.F(W.G(q)), q)

# 6. G -| F: an equivalence; an addition changes how a program is written,
# not what it means

law adj.GF.l:
  K.HomL(~List<&2, W.Decl>, ~W.Up, ~(p => q => O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, p, q)), ~(p => q => O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, p, q)), ~W.G, ~W.F)

law adj.GF.r:
  K.HomR(~List<&2, W.Decl>, ~W.Up, ~(p => q => O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, p, q)), ~(p => q => O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, p, q)), ~W.G, ~W.F)

law unit.inv:
  for +u: W.Up
  O.Le(~W.Up, ~Unit, ~List<&2, Nat>, ~W.mu, W.G(W.F(u)), u)

law counit.inv:
  for +q: List<&2, W.Decl>
  O.Le(~List<&2, W.Decl>, ~Unit, ~List<&2, Nat>, ~W.mb, q, W.F(W.G(q)))
