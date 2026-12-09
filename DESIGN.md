# bend-squares: the design, from the meanings

The user, 2026-12-08: "formalize the Functor approach into a bend library.
We've been using the functor approach to get insight on translating back
and forth between two languages, I want that formalized as a library. Use
Conal Elliott's Denotational Design."

Denotational design (Elliott, *Denotational design with type class
morphisms*): say first what each type of the library means; then require
each of the library's operations to be a homomorphism of that meaning
("the instance's meaning is the meaning's instance"); then implement so
that those laws hold, and prove them. This file is the first two steps;
the modules are the third, each with its proofs (`bend FILE --verdict`).

Where this came from: cata (Haskell to Bend; its adj/ proves the levels on
a model of its fragment, and refutes F -| G at Int), bendbis-laws'
impl/adj/ (upstream Bend and bendbis, the levels 0 to 5), and ana's
Dense/Kern.bend (programs as the free monoid on ops; "a compiler is a
choice of target monoid"). Each is re-expressed in examples/.

## What each type means

**A language** is a syntax `S`, inputs `X`, answers `Y` and a meaning
`m : S -> X -> Maybe<Y>`. It *means* its meaning function: program `p`
means the partial function `x |-> m(p, x)`, `None` being no answer (an
error, a failure value, fuel run out). Nothing else about `S` is looked
at: every definition of the library takes `S, X, Y, m` as templates.

**The order** (Order.bend, `Le`): `p <= q` means "q implements p": q
answers what p answers wherever p answers. This is the definedness order
cata needed for partiality and fuel. A language is then a preorder: a
category with at most one arrow between two programs, the arrow a proof
of `Le`. `Same(p, q)`, the same answer at every input, is equality of
meanings, said pointwise (Bend has no function extensionality).

**A translation** `T : S1 -> S2` with value maps `a : X1 -> X2` (inputs)
and `b : Y1 -> Y2` (answers) means a commuting square of meanings
(Square.bend, `Sq.at`):

    mapM(b, m1(p, x)) == m2(T(p), a(x))      for every input x

and, where it does not commute exactly, its two halves: `Ref.at` (T(p)
answers what p answers: T refines, the lax square) and `Back.at` (T(p)
answers only what p answers, given ways back `a2`, `b2` on values). A
translation that makes a partial program total has the first half and not
the second: cata's F.tot, and a fuelled def's default.

**A functor** between two languages' preorders means a translation that
keeps the order (Functor.bend, `fun.mono`) and, stronger, reflects it
(`fun.refl`). For languages whose programs are arrows (cata's point-free
programs: an identity program and composition), the meaning itself is a
functor into partial functions (`MId`, `MComp`: the identity program
means `Some`, a composite the bind of its parts), and a translation that
keeps identities and composition on the syntax (`KId`, `KComp`) has its
square at a composite as soon as at the parts (`sq.at.comp`): its checks
compose and can be cached part by part (cata's flavour 1).

**The way back** (Back.bend): `G . F` and `F . G`. On the nose (`back.nose`:
the syntax comes back; then F is one to one and G onto), or in meaning
only (`back.same`: the round trip means what the program means, at every
input, from the two squares and values that come back).

**An adjunction** `F -| G` means the hom-set bijection

    F(h) <= b  in language 2    ~    h <= G(b)  in language 1

In a preorder a bijection of at most-one-element sets is a pair of maps
(Galois.bend, `HomL` one way, `HomR` the other), and naturality and the
triangle identities hold because two arrows with the same ends are one:
a Galois connection *is* an adjunction of preorders (`gc.l`, `gc.r`; back:
`adj.unit`, `adj.counit`, `adj.F.mono`, `adj.G.mono`; the triangles as
`F G F = F` and `G F G = G` up to the order both ways). At languages
(Adj.bend), each half needs only half of the facts: `adj.l` (F(h) <= b
gives h <= G(b)) needs F and G to refine and the values to come back
(`d(e(x)) = x`, `d2(e2(v)) = v`); `adj.r` needs the other halves and the
other round trips. This is why cata's F.tot keeps one half and loses the
other, and why at Int F -| G fails (the round trip on values fails at -1).

**An equivalence** means unit and counit invertible: F -| G and G -| F
(Equiv.bend, from exact squares at every program and the four round
trips: cata's fragment at Natural, bendbis's Bend and Bendbis, ana's
programs and kernel programs).

**Free -| U** (Free.bend): programs that are sequences of ops are the free
monoid on the ops, and the meaning of a fold over a program is *the*
monoid homomorphism its ops determine: `ext(f)`, with `ext.app` (it is
one), `ext.one` (it extends f), `ext.uniq` and `hom.ext` (it is the only
one). A program's meaning is an action on states (`act`, `act.app`: p ++ q
means q after p). "A compiler is a choice of target monoid": given a
target K, a meaning of K that is a homomorphism and what one op becomes,
every compiled program means what it compiles (`compile.ok`), with no
check of the fold; a translation of op programs that is a fold has a
square for every program once it has one for each op (`ops.sq`,
`ops.Sq`).

## The library's own operations are homomorphisms of these meanings

| operation | its meaning | the law |
|---|---|---|
| the identity translation | the identity square | `Square.sq.id` (and `ref.id`, `back.id`) |
| composing translations U . T | pasting their squares | `Square.sq.comp` (and `ref.comp`, `back.comp`) |
| composing translations that keep id and comp | keeps them | `Functor.keep.comp.id`, `keep.comp` |
| composing programs g . f | the bind of their meanings (the meaning's own functor laws, an instance's) | `Functor.MComp`, `MId`; then `sq.at.comp` |
| composing adjunctions | composing the hom-set bijections | `Galois.adj.comp.l`, `adj.comp.r` |
| a homomorphism after a fold | the fold of the composite | `Free.ext.post` |
| appending programs | composing their actions | `Free.act.app`, `ext.app` |

## Where Bend cannot say it, and what is said instead

- **No function extensionality.** "The same meaning" is pointwise
  (`Same`: at every input, the same answer); a meaning homomorphism into
  functions is stated applied (`act.app` at a state, `MComp` at an input).
- **No quantifying over signatures.** Bend has no datatype of datatypes,
  so "a translation is a fold over the syntax algebra" is generic only
  for the free monoid (lists of ops: Free.bend). For any other syntax
  (cata's point-free terms) the level is a law per constructor, which an
  instance proves by its definition (`{==}`), and its squares by induction
  on its own syntax: the library cannot do that induction for it.
- **Affine closures.** A function argument may be called once, so each
  lemma uses each hypothesis once; where a proof needs a fact twice it
  asks for it twice (Adj.sq.adj.r, Equiv.eq.FG.r: `ed` and `edb`), and an
  instance passes the same top-level def. Where a fact is used at every
  step of an induction (Free.bend: associativity, uniqueness's
  equations), it is a template (`~`), which may be used any number of
  times.
- **Templates.** Everything a lemma is generic in (types, meanings,
  translations, value maps) is a template, so the lemma is checked once
  with them abstract (BendTT's kernel takes them as opaque constants) and
  an instance is the lemma applied to its own defs. The kernel wants a
  model of each template a file uses: data templates it makes itself; a
  proof template needs one instance in the file checked (Free.bend's
  models at the end).
- **What the kernel does not take** (found here; bend's own checker takes
  all of it): a proof template whose type applies another template that is
  a lambda (`~(xs => low(~O, xs))`) is "an application with no known head
  type". So the laws of examples/ana that go through Free.bend's proof
  templates are stated at a toy instance whose maps are defs' names, and
  the others for every op type and fuse. And two template lambdas that
  differ only in a bound name are two different specializations to the
  kernel: the library writes each lambda one way everywhere.
- **Meanings are total Bend functions; relations for the rest.** A
  function-level meaning must end on every program and input, so a
  language whose programs may run forever (Haskell's general recursion,
  cata's REC) is not a function-level language. Its meaning is a relation
  instead (Rel.bend: the pairs a program can end with, ordered by
  inclusion), the union over n of what it reaches within n steps
  (Fuel.bend: fuel is how the meaning is approximated, not part of it).
  The function-level library is the single-valued case (le.of, ref.of,
  adj.l.of, ...). Bend's types of relations are `X -> Y -> Type`; with no
  quotients and no extensionality, "the same relation" is inclusion both
  ways, pointwise.
- **A modelling choice, argued and not proved.** A fuelled def (cata's
  `def` with its fuel and default) is given the relational meaning of its
  run with the fuel as the approximation's index and *without* its own
  fuel and default: where its fuel runs out it has no pair, and the
  default it answers there is not one of its meaning
  (examples/cata/rec/Lang.bend). That this is the right meaning is a
  choice: it is the Haskell program's meaning that the def is meant to
  implement (Haskell's `until` never answers the default), and it is the
  choice under which F -| G holds for every loop. What is proved is what
  follows from it, and the other choice's failure: the deployed def is
  its run at its own fuel with the default filled in (bl.fill,
  def.sound), and with the default as a pair F is no left adjoint at any
  fuel (fuel.not.left). That nothing else should count is argued here,
  not proved.
- **Nat.div and Nat.mod by name.** Away from 0, RNat.bend proves Div and
  Mod agree with Nat.divmod's halves (Pair.fst, Pair.snd). Nat.div and
  Nat.mod are those halves by their one-line definitions, but 2.0.39
  takes them with Pair.fst and Pair.snd and upstream 0e2f38f7 with
  Nat.div.go and Nat.mod.go: a proof that unfolds Nat.div checks under one
  bend and not the other (tried), so the statements name the halves.
