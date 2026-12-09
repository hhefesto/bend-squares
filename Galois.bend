import Base

# Level 5 in general: adjunctions between preorders (Galois connections).
#
# A preorder is a type A and a relation le : A -> A -> Type with Refl and
# Trans: a category with at most one arrow between two objects, the
# arrows being le's proofs. A functor between preorders is a monotone map
# (Mono). F -| G means the hom-set bijection
#
#     le2(F(a), b)  ~  le1(a, G(b))
#
# which, with at most one arrow on each side, is a pair of maps (HomL one
# way, HomR the other): naturality and the triangle identities hold
# because any two arrows with the same ends are one. So a Galois
# connection is an adjunction, and these are the forms of it:
#
#   gc.l, gc.r          the bijection from a unit, a counit and monotone
#                       maps (a Galois connection is an adjunction);
#   adj.unit, adj.counit, adj.F.mono, adj.G.mono
#                       and back: each from the bijection;
#   tri.F.*, tri.G.*    the triangles, as F G F = F and G F G = G up to
#                       the order both ways (the equations of arrows hold
#                       trivially in a preorder);
#   adj.comp.l, adj.comp.r   adjunctions compose: F2 . F -| G . G2;
#   adj.uniq            a left adjoint's right adjoints are one, up to the
#                       order both ways;
#   equiv.l, equiv.r    an equivalence: where the unit and the counit are
#                       invertible, G -| F too.
#
# Objects are reusable (+), so that an instance whose arrows are proved
# by induction on the objects (squares on programs) can give them. Each lemma
# uses each hypothesis once, so hypotheses are plain arguments, and an
# instance passes its own proofs, which may be top-level defs.

def Refl(~A: Data, ~le: A -> A -> Type) -> Type:
  @+a: A -> le(a, a)

def Trans(~A: Data, ~le: A -> A -> Type) -> Type:
  @+a: A -> @+b: A -> @+c: A -> le(a, b) -> le(b, c) -> le(a, c)

# F is monotone: a functor between preorders
def Mono(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B) -> Type:
  @+a: A -> @+c: A -> le1(a, c) -> le2(F(a), F(c))

# F -| G: an arrow F(a) -> b gives one a -> G(b) ...
def HomL(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A) -> Type:
  @+a: A -> @+b: B -> le2(F(a), b) -> le1(a, G(b))

# ... and back
def HomR(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A) -> Type:
  @+a: A -> @+b: B -> le1(a, G(b)) -> le2(F(a), b)

# the unit, a -> G(F(a)), and the counit, F(G(b)) -> b
def UnitT(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~F: A -> B, ~G: B -> A) -> Type:
  @+a: A -> le1(a, G(F(a)))

def CounitT(~A: Data, ~B: Data, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A) -> Type:
  @+b: B -> le2(F(G(b)), b)

# A Galois connection is an adjunction: the bijection from the unit, the
# counit and the two monotone maps
def gc.l(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, t1: Trans(~A, ~le1), gm: Mono(~B, ~A, ~le2, ~le1, ~G), u: UnitT(~A, ~B, ~le1, ~F, ~G)) -> HomL(~A, ~B, ~le1, ~le2, ~F, ~G):
  +a => +b => f => t1(a, G(F(a)), G(b), u(a), gm(F(a), b, f))

def gc.r(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, t2: Trans(~B, ~le2), fm: Mono(~A, ~B, ~le1, ~le2, ~F), c: CounitT(~A, ~B, ~le2, ~F, ~G)) -> HomR(~A, ~B, ~le1, ~le2, ~F, ~G):
  +a => +b => g => t2(F(a), F(G(b)), b, fm(a, G(b), g), c(b))

# and back: the unit, the counit and the monotone maps from the bijection
def adj.unit(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, l: HomL(~A, ~B, ~le1, ~le2, ~F, ~G), r2: Refl(~B, ~le2)) -> UnitT(~A, ~B, ~le1, ~F, ~G):
  +a => l(a, F(a), r2(F(a)))

def adj.counit(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, r: HomR(~A, ~B, ~le1, ~le2, ~F, ~G), r1: Refl(~A, ~le1)) -> CounitT(~A, ~B, ~le2, ~F, ~G):
  +b => r(G(b), b, r1(G(b)))

def adj.F.mono(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, r: HomR(~A, ~B, ~le1, ~le2, ~F, ~G), t1: Trans(~A, ~le1), u: UnitT(~A, ~B, ~le1, ~F, ~G)) -> Mono(~A, ~B, ~le1, ~le2, ~F):
  +a => +c => f => r(a, F(c), t1(a, c, G(F(c)), f, u(c)))

def adj.G.mono(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, l: HomL(~A, ~B, ~le1, ~le2, ~F, ~G), t2: Trans(~B, ~le2), c: CounitT(~A, ~B, ~le2, ~F, ~G)) -> Mono(~B, ~A, ~le2, ~le1, ~G):
  +b => +d => g => l(G(b), d, t2(F(G(b)), b, d, c(b), g))

# The triangles: F(G(F(a))) and F(a) are below each other, and so are
# G(F(G(b))) and G(b)
def tri.F.up(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, fm: Mono(~A, ~B, ~le1, ~le2, ~F), u: UnitT(~A, ~B, ~le1, ~F, ~G), +a: A) -> le2(F(a), F(G(F(a)))):
  fm(a, G(F(a)), u(a))

def tri.F.dn(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, c: CounitT(~A, ~B, ~le2, ~F, ~G), +a: A) -> le2(F(G(F(a))), F(a)):
  c(F(a))

def tri.G.up(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, u: UnitT(~A, ~B, ~le1, ~F, ~G), +b: B) -> le1(G(b), G(F(G(b)))):
  u(G(b))

def tri.G.dn(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, gm: Mono(~B, ~A, ~le2, ~le1, ~G), c: CounitT(~A, ~B, ~le2, ~F, ~G), +b: B) -> le1(G(F(G(b))), G(b)):
  gm(F(G(b)), b, c(b))

# Adjunctions compose: F -| G (A to B) and F2 -| G2 (B to C) give
# F2 . F -| G . G2
def adj.comp.l(~A: Data, ~B: Data, ~C: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~le3: C -> C -> Type, ~F: A -> B, ~G: B -> A, ~F2: B -> C, ~G2: C -> B, l1: HomL(~A, ~B, ~le1, ~le2, ~F, ~G), l2: HomL(~B, ~C, ~le2, ~le3, ~F2, ~G2)) -> HomL(~A, ~C, ~le1, ~le3, ~(a => F2(F(a))), ~(c => G(G2(c)))):
  +a => +c => f => l1(a, G2(c), l2(F(a), c, f))

def adj.comp.r(~A: Data, ~B: Data, ~C: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~le3: C -> C -> Type, ~F: A -> B, ~G: B -> A, ~F2: B -> C, ~G2: C -> B, r1: HomR(~A, ~B, ~le1, ~le2, ~F, ~G), r2: HomR(~B, ~C, ~le2, ~le3, ~F2, ~G2)) -> HomR(~A, ~C, ~le1, ~le3, ~(a => F2(F(a))), ~(c => G(G2(c)))):
  +a => +c => g => r2(F(a), c, r1(a, G2(c), g))

# A right adjoint is unique: if F -| G and F -| G2, G(b) is below G2(b)
# (and, the same lemma with G and G2 swapped, G2(b) below G(b))
def adj.uniq(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, ~G2: B -> A, c: CounitT(~A, ~B, ~le2, ~F, ~G), l2: HomL(~A, ~B, ~le1, ~le2, ~F, ~G2), +b: B) -> le1(G(b), G2(b)):
  l2(G(b), b, c(b))

# An equivalence: where the unit and the counit are invertible, G -| F
# too, so each side is a left and a right adjoint of the other
def equiv.l(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, t2: Trans(~B, ~le2), fm: Mono(~A, ~B, ~le1, ~le2, ~F), ci: @+b: B -> le2(b, F(G(b)))) -> HomL(~B, ~A, ~le2, ~le1, ~G, ~F):
  +b => +a => f => t2(b, F(G(b)), F(a), ci(b), fm(G(b), a, f))

def equiv.r(~A: Data, ~B: Data, ~le1: A -> A -> Type, ~le2: B -> B -> Type, ~F: A -> B, ~G: B -> A, t1: Trans(~A, ~le1), gm: Mono(~B, ~A, ~le2, ~le1, ~G), ui: @+a: A -> le1(G(F(a)), a)) -> HomR(~B, ~A, ~le2, ~le1, ~G, ~F):
  +b => +a => g => t1(G(b), G(F(a)), a, gm(b, F(a), g), ui(a))
