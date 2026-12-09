# bend-squares

Functors, commuting squares, Galois connections and adjunctions between
two programming languages, proved in Bend 2 and designed by Conal
Elliott's Denotational Design.

bend-squares is the functor approach to translating between two
languages, as a Bend 2 library: two languages, each a syntax with a
meaning; translations each way; and the levels, as a ladder of claims
each of which is a type whose inhabitants are proofs: meaning
homomorphism, functor, the squares, the way back, adjunction,
equivalence, and Free -| U. Stated and proved once,
generically (every definition takes the languages as templates), so a new
pair of languages gets every level by instantiating it. Designed from the
meanings first, after Conal Elliott's denotational design: DESIGN.md.

It formalizes what cata (Haskell to Bend), bendbis-laws (upstream Bend
and bendbis) and ana (programs and kernel programs) did one by one; each
is re-expressed in `examples/`, with cata's Int counterexample proved as a
refutation and kept as a mutant the checker refuses.

Source: https://github.com/hhefesto/bend-squares. On the Bend hub as
`hhefesto-squares@1.0.0.0` (see "From the Bend hub" at the end).

## The modules, one line each

| module | level | what it means |
|---|---|---|
| `Order.bend` | 0 | a language means its meaning `S -> X -> Maybe<Y>`; programs ordered by definedness (`Le`: q answers what p answers), a preorder; `Same`: the same answer at every input |
| `Free.bend` | 1 | programs as the free monoid on ops: `ext(f)` is the unique homomorphism extending f; a meaning is an action (`act`); a compiler is a choice of target monoid (`compile.ok`) |
| `Functor.bend` | 2 | a translation keeps (`fun.mono`) and reflects (`fun.refl`) the order; for programs as arrows, the meaning is a functor (`MId`, `MComp`) and squares compose (`sq.at.comp`) |
| `Square.bend` | 3 | a translation means a commuting square of meanings (`Sq.at`), or its halves (`Ref.at`, `Back.at`); identity and composition of translations are the identity and the pasting of squares |
| `Back.bend` | 4 | the way back: on the nose (`back.nose`, `F.inj`, `G.onto`) or in meaning (`back.same`) |
| `Galois.bend` | 5 | adjunctions of preorders: the hom-set bijection (`HomL`, `HomR`) from unit, counit and monotone maps and back; triangles; composition; uniqueness; equivalence |
| `Adj.bend` | 5 | F -| G at languages, each half from half of the squares and half of the round trips (`adj.l`, `adj.r`); unit, counit; how an adjunction is refuted (`adj.not.l`, `adj.not.r`, `le.not`) |
| `Equiv.bend` | 6 | exact squares and values that come back both ways give F -| G and G -| F, unit and counit invertible |
| `Rel.bend` | 0, relations | a program means the pairs (input, answer) it can end with; ordered by inclusion (`RLe`); the algebra of relations (inclusion, composition, converse, identity, graphs of functions); a function-level meaning is the single-valued case (`PGraph`; Order's `Le` is `RLe` there: `le.of`, `of.le`) |
| `RSquare.bend` | 2, 3, relations | a translation means a square of relations (`RSq.at`) or its halves (`RRef.at`: it refines; `RBack.at`: it has only its source's pairs); Square.bend's halves are these at the graphs |
| `RAdj.bend` | 5, relations | F -\| G between relation preorders, each half from half of the squares and round trips (`radj.l`, `radj.r`, `radj.homL`, `radj.homR`); refutations; Adj.bend is the single-valued case |
| `Fuel.bend` | fuel | fuel as approximation: a meaning is the union over n of what a program reaches within n steps (`Lim`, `lim.in`, `lim.least`); per-n laws, with a fuel shift, give the unions' order, halves and F -\| G |
| `RNat.bend` | 0, relations | Natural's partial -, div and mod as relations with no pair where undefined (`Sub`, `Div`, `Mod`); Bend's total Nat.sub, Nat.div, Nat.mod refine them and have pairs they lack; away from 0, Div and Mod agree exactly with Nat.divmod (`divmod.agree`) |
| `examples/cata/rec/` | 0 to 6 | cata's general recursion (Haskell's `until`, cata's fuelled def, G's Haskell for it) through the relations: F -\| G and G -\| F for every loop, stopping or not; the default a fuelled def answers where its fuel runs out breaks the adjunction (refuted, at every fuel); F -\| G at Int refuted again, relationally |
| `examples/cata/` | all | cata's fragment (a copy of cata's adj/Core.bend's first part and its squares' proofs): every level, F.tot no left adjoint, F -| G false at Int |
| `examples/ana/` | 1-6 | ana's Kern.bend with op type, store, op meaning and fuse as templates: ana's laws, C and low an adjoint equivalence, C the unique fold into (kernel programs, join) |
| `examples/bendbis/` | 1-6 | a toy with bendbis-laws impl/adj's shape: G the lowering as a fold over declarations, F the inclusion, an equivalence; F(G(q)) is not q |
| `examples/stack/` | 1-3 | the worked example: expressions and a stack machine, written from nothing (below) |
| `hub/Functor.bend` | | the Bend hub package's entry: imports every module (`hhefesto-squares@1.0.0.0` is published, without the relational layer; this tree's entry says 1.1.0.0, not published) |

## Checking

Every module and every example's proofs, `bend FILE --verdict`, all at
once (each file is independent of the others' runs):

    BEND=/path/to/bend ./check.zsh          # 26 files
    BEND=/path/to/bend ./mutants.zsh        # 312 mutants, each in its own copy
    nix flake check                         # both, with both bends, and the hub package

With the relational layer, measured 2026-12-08 on olimpo (inside
mugen-rw.slice: 3 GB, 2 CPUs, `P=2`):

| run | Bend 2.0.39 | upstream 0e2f38f7 |
|---|---|---|
| `check.zsh` (`--verdict`) | 26 of 26 ALL PROOFS CHECK | 26 of 26 ALL PROOFS CHECK |
| `mutants.zsh` (`--check-only`) | 312 of 312 refused | 312 of 312 refused |
| `nix build .#checks.x86_64-linux.hub` | ALL PROOFS CHECK, 34 files | |

The flake's other checks (proofs, modules, mutants, with both bends) were
not run through nix for the relational layer: nix runs them outside the
slice on every core, so the same scripts were run directly instead (the
table above). For 1.0.0.0, measured 2026-12-08 on delfos (8 cores, inside
mugen-rw.slice; peak memory of the slice 1.3 GB):

| run | Bend 2.0.39 | upstream 0e2f38f7 |
|---|---|---|
| `check.zsh` (`--verdict`) | 18 of 18 ALL PROOFS CHECK, each 0 to 2 s | 18 of 18 ALL PROOFS CHECK, each 0 to 2 s |
| `mutants.zsh` (`--check-only`) | 150 of 150 refused | 150 of 150 refused |
| `nix flake check` | proofs, modules, mutants, hub: pass | proofs-upstream, mutants-upstream: pass (47 s in all) |

The flake pins bend-libs' inputs (bend-frp 2506373 and its nixpkgs
0bb7ec54: Bend 2.0.39 with BendTT, no nixpkgs update) and bendlang/bend
0e2f38f7 as ~/src/bendbis-laws pins it; both bends are the same store
paths those repositories use.

A mutant is a wrong variant of a law: a false statement (each example's
law), or a library lemma with a hypothesis it needs made vacuous
(`H: Empty -> T`, which anything inhabits) or, where it has none, a false
statement. Each is refused by bend's checker at the law or lemma it
breaks (`mutants.txt` says why each is wrong). The kernel is not run on
them (bend's checker refuses them first).

## The laws, by level

Every law below is proved: `bend --verdict` ALL PROOFS CHECK under Bend
2.0.39 and under upstream 0e2f38f7, and its mutant is refused under both.
Nothing in this library is only tested.

### The library (generic: every language)

| level | lemmas | module |
|---|---|---|
| 0. the order | `le.refl`, `le.trans`, `le.same`, `same.refl`, `same.sym`, `same.trans`, `le.bot`; answers: `none.some`, `some.inj`, `mapM.inv`, `mapM.id`, `mapM.comp`, `mapM.back`, `mapM.ret`, `bind.sq` | Order |
| 1. homomorphism, Free -\| U | `ext.app`, `ext.one`, `ext.uniq`, `hom.ext`, `ext.post`, `act.app`, `act.uniq`, `compile.ok`, `ops.sq`, `ops.Sq` | Free |
| 2. functor | `fun.mono`, `fun.refl`, `sq.at.id`, `sq.at.comp`, `keep.comp.id`, `keep.comp` | Functor |
| 3. squares | `sq.ref`, `sq.back`, `sq.id`, `sq.comp`, `ref.id`, `ref.comp`, `back.id`, `back.comp` | Square |
| 4. the way back | `back.nose`, `F.inj`, `G.onto`, `back.same` | Back |
| 5. adjunction (preorders) | `gc.l`, `gc.r`, `adj.unit`, `adj.counit`, `adj.F.mono`, `adj.G.mono`, `tri.F.up`, `tri.F.dn`, `tri.G.up`, `tri.G.dn`, `adj.comp.l`, `adj.comp.r`, `adj.uniq`, `equiv.l`, `equiv.r` | Galois |
| 5. adjunction (languages) | `adj.l`, `adj.r`, `adj.unit`, `adj.counit`, `adj.homL`, `adj.homR`, `sq.adj.l`, `sq.adj.r`; refutation: `le.not`, `adj.not.r`, `adj.not.l` | Adj |
| 6. equivalence | `eq.FG.l`, `eq.FG.r`, `eq.GF.l`, `eq.GF.r`, `unit.inv`, `counit.inv` | Equiv |

75 lemmas, 75 mutants refused (one each). Free.bend's `model.*` defs are
its lemmas at (Nat, +, 0), there so that the kernel has a model of each
template; they are examples, not laws.

The relational layer: Rel 45 lemmas, RSquare 14, RAdj 15, Fuel 16 (its
`model.*` are examples), RNat 41 (17, and 24 for the agreement away from
0: Nat's laws, Nat.divmod's invariants, uniqueness, `divmod.sound`,
`divmod.agree`, `div.agree`, `mod.agree` and their `.r`): 131 lemmas,
131 mutants refused (one each: a needed hypothesis made vacuous, or a
false statement where a lemma has none).

### The instances (`examples/*/LAWS.bend`, proved in `PROOF.bend`)

| level | cata (Haskell, Bend) | ana (programs, kernel programs) | bendbis (upstream, bendbis) | stack (expressions, code) |
|---|---|---|---|---|
| 1. homomorphism | `F.id`, `F.comp`, `F.fold`, `G.id`, `G.comp`, `G.fold` | `low.app`, `run.app`, `push.low`, `C.hom`, `join.low`, `app.assoc`; `t.low.ext`, `t.low.app`, `t.C.ext` | `fold.app`, `fold.idem`, `fold.plain` | `exec.app` |
| 2. functor | `mh.id`, `mh.comp`, `mb.id`, `mb.comp`, `sq.comp`, `F.mono`, `F.refl` | | `F.mono`, `F.refl` | `cf.mono`, `comp.refl` |
| 3. squares | `sq.F`, `sq.G`, `sq.GF` | `sq.C`, `sq.low`, `run.C`; `t.run.C` | `sq.F`, `sq.G` | `sq.cf`, `sq.comp`, `sq.pipe`, `comp.back` |
| 4. the way back | `back.GF`, `back.FG` | `low.C` | `back.GF`, `back.GF.same`, `back.FG`, `FG.not` | |
| 5. adjunction | `adj.FG.l`, `adj.FG.r`, `unit`, `counit` | `adj.C.low.l`, `adj.C.low.r` | `adj.FG.l`, `adj.FG.r`, `unit`, `counit` | |
| 6. equivalence | `adj.GF.l`, `adj.GF.r`, `unit.inv`, `counit.inv` | `adj.low.C.l`, `adj.low.C.r` | `adj.GF.l`, `adj.GF.r`, `unit.inv`, `counit.inv` | |
| refuted (proved: Empty) | `tot.below`, `tot.not`, `tot.not.left` (F.tot is no left adjoint of G); `int.unit.not`, `int.not.left` (F -\| G at Int, off by -1) | | | |
| laws / mutants refused | 31 / 31 | 18 / 18 | 18 / 18 | 7 / 7 |

examples/cata/rec (cata's loops, relational): fuel `ah.step`, `ab.step`,
`ah.mono`, `ab.mono`; the deployed defs `bl.fill`, `gl.fill`,
`def.sound`; squares per n `run.F`, `run.G`; the unions' halves `ref.F`,
`back.F`, `ref.G`, `back.G`; adjunction and equivalence `adj.FG.l`,
`adj.FG.r`, `unit`, `counit`, `adj.GF.l`, `adj.GF.r`; the loop that never
stops `hn.nopair`, `Fhn.nopair`, `hn.default`; refuted `fuel.not.left`
(with the default as a pair, F is no left adjoint at any fuel); Natural's
partial operations `sub.h.l`, `sub.h.r`, `div0.h`, `mod0.h`; Int refuted
`int.unit.not.rel`, `int.not.left.rel`; the function-level case
`graph.adj.FG.l`, `graph.adj.FG.r`: 31 laws, 31 mutants refused.

ana's laws with `t.` are at the toy instance (Kern.bend's `Op`, `t.step`,
`t.fuse`); the rest hold for every op type, store, op meaning and fusion
rule. cata's Int counterexample is in both forms: refuted as a law
(`int.not.left`: F -| G at Int gives Empty), and claimed as one (mutant
`cata.int.adj`: `adj.FG.l` at Int), which the checker refuses.

## Relations and fuel, in plain words

Why relations. At function level a program means a function from inputs
to `Maybe` answers, and the function must be a total Bend function. A
program that may run forever (Haskell's `until p s`, or any general
recursion) has no such function: Bend cannot compute "never". The usual
patch is fuel (run at most n steps) and a default answer where the fuel
runs out, and the default is what broke cata's adjunction: it is a value
the Haskell program never answers. So in the relational layer a program
means the set of (input, answer) pairs it can end with. A program that
never stops at x simply has no pair at x: no default, no error value.
Natural's `-`, `div` and `mod` become relations the same way, with no
pair where they are undefined (RNat.bend).

What fuel means now. Fuel is not part of the meaning; it is how the
meaning is approximated. Within n steps a program reaches some pairs
(more with more steps: `AStep`, `amono`), and its meaning is the union
over all n (`Lim`). Laws are proved per n, possibly with a fuel shift (a
translation may need more steps than its source), and Fuel.bend turns
them into laws of the unions: the order, the squares' halves, and F -| G.
A fuelled def as deployed (cata's, with its fuel 2^32 - 1 and its
default) is then its run at its own fuel, the default filled in where
that run is out (`bl.fill`, `def.sound` in examples/cata/rec).

What is proved (`--verdict` under both bends, a refused mutant for each):
the relational layer's lemmas; the function-level library is its
single-valued case (`le.of`, `of.le`, `ref.of`, `back.of`, `adj.l.of`,
`adj.r.of`, ...); for cata's loops, F -| G and G -| F hold for every
loop, the ones that never stop included; the loop that never stops has
no pair, nor does F's def of it, while the deployed def answers its
default 0 at every fuel; with that default counted as a pair, F is no
left adjoint at any fuel (`fuel.not.left`); F -| G at Int stays false;
and, away from 0, Div and Mod are exactly Bend's Nat.divmod.

What is only argued, not proved: that the relational meaning is the
right one, i.e. that a fuelled def's own fuel and its default are not
part of what it means (a modelling choice: DESIGN.md); that each mutant
is wrong (mutants.txt). And `div`/`mod` agreement is stated for
Nat.divmod's halves, which Nat.div and Nat.mod are by their one-line
definitions, not for Nat.div and Nat.mod by name (the two bends define
them through different projections, so one proof cannot unfold both).

## What the proofs do not say

The library:

1. **Meanings are pointwise.** Bend has no function extensionality: two
   programs mean the same when they answer the same at every input, and
   "the meaning is a homomorphism" is stated applied to an input or a
   state.
2. **The categories are preorders of programs.** An adjunction here is a
   Galois connection between programs ordered by meaning (the form cata's
   adj/ and bendbis-laws' impl/adj/ proved); the hom-set bijection is a
   pair of implications and naturality and the triangles hold trivially.
   The categories with types as objects and programs as arrows (cata's
   PLAN, informally) are not modelled.
3. **Level 1 is generic only for the free monoid.** "A translation is a
   fold over the syntax" is Free.bend's theorem for programs that are
   lists of ops. For any other syntax (cata's terms) it is a law per
   constructor and the squares an induction the instance does on its own
   syntax.
4. **Programs that may run forever need the relational layer.** At
   function level a meaning is a total Bend function, so a language
   whose programs may run forever (Haskell's general recursion) is not one
   as it stands; Rel.bend and Fuel.bend give it a relational meaning (see
   "Relations and fuel" above), and examples/cata/rec re-expresses cata's
   REC that way. That a fuelled def's own fuel and default are outside its
   relational meaning is a modelling choice, argued and not proved
   (DESIGN.md). Not re-expressed: cata's LAZY, HSINT, CATA (GHC-checked
   data), `agree` and G -| F at Int under it, and its certificates.
   Relations are ordered by inclusion and stated pointwise, as functions
   are; Bend has no quotients either, so "the same relation" is inclusion
   both ways.
5. **Kernel limits found here** (DESIGN.md): templates that are lambdas in
   a proof template's type, and template lambdas that differ in a bound
   name, are out of BendTT's scope; ana's Free-route laws are at a toy
   instance because of the first.
6. **Mutants are refused by bend's checker** (`--check-only`); that each
   variant is wrong is argued in mutants.txt, not proved, except where the
   variant contradicts a proved refutation.

The instances:

- **cata**: about cata's model of its fragment (Core.bend, copied from
  cata's adj/), not about Fold.bend's translation; the squares (Facts.bend)
  are cata's own proofs, copied. The Int languages (Lang.bend) are the
  model's: Haskell at Int with Int's arithmetic (cata's eval.z), and G's
  Haskell, at Natural, used at Int through fromIntegral and toInteger
  (cata's gz). That F -| G fails there says that unit fails at -1; it says
  nothing of cata's real G, which keeps h's Int.
- **ana**: a program's meaning is any op meaning (a template), so nothing
  here is about Bulk.bend's floats; the property ana tests bit for bit (a
  fused launch, run point by point, leaves what its ops leave) is not
  here. ana's store is an Array (a Type); the example's is any Data type.
- **bendbis**: a toy with impl/adj's shape (programs of declarations, an
  addition and its definition, a book as meaning), not bendbis's reader,
  text, linker, checker or lanes; every program lowers.
- **stack**: no translation back, so no adjunction; the compiler reflects
  the order and does not keep it (its inputs do not come back).

## A new pair of languages: the worked example

`examples/stack/` from nothing, in five steps. Each language is three
types and a meaning; the meaning's parameters are plain (affine), as the
library's templates name them (wrap a def that needs `+`).

1. **The languages** (Stack.bend). Expressions `Ex` with
   `me(e, x) = Some{ev(e, x)}`; code `List<In>` on a state `St` (the
   variable and a stack) with `ms(p, st)`, `None` where it finds too few
   to add.
2. **The translations and the values.** `comp : Ex -> List<In>`; how an
   input goes in (`St0(x)`: the variable, an empty stack) and an answer
   comes out (`one(v)`: the stack holding it); `cf`, constant folding.
3. **The instance's facts**, by induction on your own syntax: here
   `comp.ok` (e's code before k leaves what k leaves with e's value
   pushed) and `cf.ev`.
4. **The laws**, in the library's terms (LAWS.bend), e.g. the compiler's
   square:

        law sq.comp:
          for +e: S.Ex
          Q.Sq.at(~S.Ex, ~Nat, ~Nat, ~S.me, ~List<&2, S.In>, ~S.St, ~List<&2, Nat>, ~S.ms, ~S.comp, ~S.St0, ~S.one, e)

   and their proofs (PROOF.bend), each the fact or a library lemma at
   your templates. The optimizing compiler's square is the two squares
   pasted, one line:

        def P.sq.pipe(e):
          Q.sq.comp(..., ~S.cf, ~S.idn, ~S.idn, ~S.comp, ~S.St0, ~S.one, e, P.sq.cf(e), P.sq.comp(S.cf(e)))

   With a translation back and exact squares both ways, Equiv.bend gives
   F -| G and G -| F in four lines (examples/bendbis/PROOF.bend's
   `adj.*`); with only one half of a square, Adj.bend's `adj.l` or
   `adj.r` alone.
5. **Check**: `bend examples/stack/PROOF.bend --verdict`, and a wrong
   variant of each law in mutants.txt.

Two rules the kernel needs: write a template lambda the same way
everywhere (`~(v => v)`, never `~(w => w)` for the same map), and pass a
proof template's maps as defs' names, not lambdas.

## From the Bend hub

The name (the user, 12-08): `bend-squares`, "since there are several
with one being the adjoint square". The library is published as
`hhefesto-squares@1.0.0.0` (`0x0e34ba1cf6853295f057fdd5402b7301`: 25
files, the package `nix build .#hub` makes at 959f9c7, with the MIT
`LICENSE`; public and permanent), by `bend $(nix build .#hub
--print-out-paths)/Functor.bend --publish hhefesto-squares@1.0.0.0`
under Bend 2.0.39. `--publish` printed

```python
import hhefesto-squares@1.0.0.0/Functor.bend as Functor
```

which is the package's entry (`hub/Functor.bend`): it imports every
module, so the package holds them all, each at its path here under
`bend-squares/`. A pair of languages imports the modules it uses:

```python
import hhefesto-squares@1.0.0.0/bend-squares/Order.bend as O
import hhefesto-squares@1.0.0.0/bend-squares/Square.bend as Q
import hhefesto-squares@1.0.0.0/bend-squares/Galois.bend as K
import hhefesto-squares@1.0.0.0/bend-squares/Adj.bend as A
```

Tested on 2026-12-08 with Bend 2.0.39, in a directory of its own with an
empty `BEND_LIB`: a file importing only the package fetched its 25
files, printed ALL PROOFS CHECK under `--verdict` and ran. The hub's
versions have four parts (`1.0.0.0`), as `hhefesto-deck@1.0.0.0`.

1.0.0.0 does not hold the relational layer. This tree's entry
(hub/Functor.bend) imports it and examples/cata/rec too, and says
1.1.0.0: `nix build .#checks.x86_64-linux.hub` checks that package (34
files, ALL PROOFS CHECK under 2.0.39). It is NOT published: publishing
1.1.0.0 is public and permanent and waits for the user's OK.
