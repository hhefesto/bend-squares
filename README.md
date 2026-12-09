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
| `examples/cata/` | all | cata's fragment (a copy of cata's adj/Core.bend's first part and its squares' proofs): every level, F.tot no left adjoint, F -| G false at Int |
| `examples/ana/` | 1-6 | ana's Kern.bend with op type, store, op meaning and fuse as templates: ana's laws, C and low an adjoint equivalence, C the unique fold into (kernel programs, join) |
| `examples/bendbis/` | 1-6 | a toy with bendbis-laws impl/adj's shape: G the lowering as a fold over declarations, F the inclusion, an equivalence; F(G(q)) is not q |
| `examples/stack/` | 1-3 | the worked example: expressions and a stack machine, written from nothing (below) |
| `hub/Functor.bend` | | the Bend hub package's entry: imports every module (published as `hhefesto-squares@1.0.0.0`) |

## Checking

Every module and every example's proofs, `bend FILE --verdict`, all at
once (each file is independent of the others' runs):

    BEND=/path/to/bend ./check.zsh          # 18 files
    BEND=/path/to/bend ./mutants.zsh        # 150 mutants, each in its own copy
    nix flake check                         # both, with both bends, and the hub package

Measured 2026-12-08 on delfos (8 cores, inside mugen-rw.slice; peak memory
of the slice 1.3 GB):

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

ana's laws with `t.` are at the toy instance (Kern.bend's `Op`, `t.step`,
`t.fuse`); the rest hold for every op type, store, op meaning and fusion
rule. cata's Int counterexample is in both forms: refuted as a law
(`int.not.left`: F -| G at Int gives Empty), and claimed as one (mutant
`cata.int.adj`: `adj.FG.l` at Int), which the checker refuses.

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
4. **A language's meaning must be a total Bend function.** A language
   whose programs may run forever (Haskell's general recursion) is not
   one as it stands. cata's REC (fuel: F -| G for the programs that stop
   within the fuel, refuted for one that never stops) is not re-expressed;
   neither are cata's LAZY, HSINT, CATA (GHC-checked data), `agree` and G
   -| F at Int under it, or its certificates. The shape REC has (F more
   defined than h: one half of the adjunction and not the other) is the
   library's `Ref.at` without `Back.at`, shown by F.tot.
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
