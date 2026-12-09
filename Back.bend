import Base
import ./Order.bend as O
import ./Square.bend as Q

# Level 4: the way back. F from language 1 to 2, G from 2 to 1.
#
# On the nose (back.nose, F.inj, G.onto): where G(F(p)) is p itself (the
# syntax comes back: bendbis's lowering of a program with no addition),
# the round trip means what p means, F is one to one and G is onto.
#
# Up to meaning (back.same): where F's and G's squares hold and the values
# come back (a2(a(x)) is x, b2(b(v)) is v), the round trip U(T(q)) means
# what q means, at every input, though it need not be q: cata's G(F(h)) is
# h up to the iso on values; bendbis's F(G(q)) is q's lowering, another
# text. It is one lemma for both round trips, at the two languages either
# way round (it is the composite square of sq.comp, read at a2 . a = id).
# With the order of Order.bend, a round trip that means the same is below
# p and above it: the unit and the counit are then invertible (Equiv.bend).

# G(F(p)) is p: so it means what p means
def back.nose(~S1: Data, ~X1: Data, ~Y1: Data, ~m1: S1 -> X1 -> Maybe<&2, Y1>, ~S2: Data, ~F: S1 -> S2, ~G: S2 -> S1, -p: S1, gf: {G(F(p)) == p : S1}) -> O.Same(~S1, ~X1, ~Y1, ~m1, G(F(p)), p):
  +x => Equal.cong(S1, Maybe<&2, Y1>, s => m1(s, x), G(F(p)), p, gf)

# F is one to one where G undoes it (a fact used at two programs is asked
# at each)
def F.inj(~S1: Data, ~S2: Data, ~F: S1 -> S2, ~G: S2 -> S1, -p: S1, -q: S1, gfp: {G(F(p)) == p : S1}, gfq: {G(F(q)) == q : S1}, e: {F(p) == F(q) : S2}) -> {p == q : S1}:
  Equal.trans(S1, p, G(F(p)), q, Equal.sym(S1, G(F(p)), p, gfp),
    Equal.trans(S1, G(F(p)), G(F(q)), q, Equal.cong(S2, S1, s => G(s), F(p), F(q), e), gfq))

# G is onto: p is G of F(p)
def G.onto(~S1: Data, ~S2: Data, ~F: S1 -> S2, ~G: S2 -> S1, +p: S1, gf: {G(F(p)) == p : S1}) -> &q: S2 -> {G(q) == p : S1}:
  (F(p), gf)

# U(T(q)) means what q means: T's square at q, U's at T(q), and the values
# back (a2 undoes a, b2 undoes b)
def back.same(~SA: Data, ~XA: Data, ~YA: Data, ~mA: SA -> XA -> Maybe<&2, YA>, ~SB: Data, ~XB: Data, ~YB: Data, ~mB: SB -> XB -> Maybe<&2, YB>, ~T: SA -> SB, ~U: SB -> SA, ~a: XA -> XB, ~a2: XB -> XA, ~b: YA -> YB, ~b2: YB -> YA, +q: SA, st: Q.Sq.at(~SA, ~XA, ~YA, ~mA, ~SB, ~XB, ~YB, ~mB, ~T, ~a, ~b, q), su: Q.Sq.at(~SB, ~XB, ~YB, ~mB, ~SA, ~XA, ~YA, ~mA, ~U, ~a2, ~b2, T(q)), ra: @+x: XA -> {a2(a(x)) == x : XA}, rb: @+v: YA -> {b2(b(v)) == v : YA}) -> O.Same(~SA, ~XA, ~YA, ~mA, U(T(q)), q):
  +x =>
    %ra(x) : {mA(U(T(q)), _) == mA(q, x) : Maybe<&2, YA>}
    Equal.trans(Maybe<&2, YA>, mA(U(T(q)), a2(a(x))), O.mapM(~YA, ~YA, ~(v => b2(b(v))), mA(q, x)), mA(q, x),
      Equal.sym(Maybe<&2, YA>, O.mapM(~YA, ~YA, ~(v => b2(b(v))), mA(q, x)), mA(U(T(q)), a2(a(x))),
        Q.sq.comp(~SA, ~XA, ~YA, ~mA, ~SB, ~XB, ~YB, ~mB, ~SA, ~XA, ~YA, ~mA, ~T, ~a, ~b, ~U, ~a2, ~b2, q, st, su)(x)),
      O.mapM.ret(~YA, ~(v => b2(b(v))), rb, mA(q, x)))
