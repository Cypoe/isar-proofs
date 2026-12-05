---
type: frag
id: 0074
provenance: devin-cli
ts: 2026-12-04
tags: [isar, garrowflow, free-construction, initiality, signature,
       law-equivalence, coproducts, elgot-iteration, august-square]
---

# 0074 — The free/initial `GArrowFlow` over a signature

## What landed

`src/ISAR/GArrowFree.lean` constructs the wiring/syntax side of the August
square.  A signature is only presentation data:

```text
GArrowSig.ObjT : Type
GArrowSig.Leaf : ObjT → ObjT → Type
```

Leaves are indexed by base objects, not by arbitrary coproduct-closed objects.
That is the simpler and correct division of labor: coproducts are wiring output,
not extra generator input.  A signature needing coproduct-indexed operations can
still present their coproduct behavior through wiring rather than by changing
what “generator” means.

Over that signature the module defines:

```text
FreeObj    -- base objects closed under coprod
FreeSyn    -- leaf/id/comp/inl/inr/fanin/iter syntax
LawEq      -- exactly the GArrowFlow laws + equivalence/congruence closure
freeArrow  -- the free syntactic GArrowFlow
```

The shapes deliberately mirror `CArrow` from frag 0073.  That kinship is real:
the C99 chart had already exercised half of this pattern.  The difference is
the equality relation.  `c99Arrow` observes syntax by a denotational fuel
semantics, so syntactically different programs can be equal because they have
the same eventual behavior.  The free construction instead takes `HomEq` to be
`LawEq` and nothing else.  No model, evaluator, fuel semantics, or observational
coincidence is allowed to add identifications.  That is what “free” means here.

## The quotient correction — the load-bearing design decision

The naive implementation plan says: quotient `FreeSyn` immediately by `LawEq`,
let hom equality be propositional equality of Lean quotient classes, and then
interpret into any `GArrowFlow`.  That cannot be done honestly in intensional
type theory.

The reason is not a missing tactic trick.  `Quotient.lift` into a type requires
law-related representatives to map to **propositionally equal** target values.
Interpretation into an arbitrary `GArrowFlow` only proves target `HomEq`, and
`HomEq` is not generally `Eq`.  The existing `GArrowFlow.factorQuot` already
exposes exactly this boundary: it requires the target to be exact.

The construction therefore keeps two objects distinct:

```text
freeArrow       -- homs are syntax; HomEq is LawEq; initial in the full weak setting
freeExactArrow  -- freeArrow.quot; homs are LawEq-classes; exact
freeToExact     -- the quotient projection
```

This is not a retreat from the laws.  `freeExactArrow` really is the exact
quotient by `LawEq`, obtained through the chart-independent quotient machinery;
`freeExactArrow_hom` exposes its hom-family as exactly
`Quotient (freeSetoid S a.down b.down)`.  But the object with a universal
interpretation into **non-exact** targets is
necessarily the syntactic setoid object `freeArrow`.  Collapsing those two
levels would either make the false type-theoretic descent claim or silently
restrict initiality to exact targets.

## The free chart instance

`freeArrow S` supplies every `GArrowFlow` field structurally:

- objects are the one-universe lift `ULift (FreeObj S)`;
- homs are raw `FreeSyn` trees;
- `HomEq` is `LawEq`;
- operations are the corresponding syntax constructors;
- each law field is the corresponding `LawEq` constructor;
- congruence fields are the congruence constructors.

There is no separate soundness proof for the instance laws because the instance
is literally built from the law presentation.  The nontrivial content is in
interpreting that presentation into other charts.

## Universal property — exact final form proved here

Given a target `G : GArrowFlow`, object interpretation

```text
objI : S.ObjT → G.Obj
```

and leaf interpretation

```text
leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b)
```

the module defines object and syntax recursion:

```text
interpObj  : FreeObj S → G.Obj
interpSyn  : FreeSyn S a b → G.Hom (interpObj objI a) (interpObj objI b)
```

`interpObj` sends `coprod x y` structurally to `G.sum (interpObj x)
(interpObj y)`.  Consequently the coproduct comparison required of a
`GArrowFlowHom` is identity-shaped: `sumInv := G.id`.  This is why the object
recursion is load-bearing rather than cosmetic.

The central soundness theorem is:

```text
interpSyn_respects :
  LawEq S f g →
  G.HomEq (interpSyn objI leafI f) (interpSyn objI leafI g)
```

Every `LawEq` case is discharged by exactly the corresponding target law or
congruence.  In particular `iter_unfold` uses target `iter_unfold` and
`iter_natural` uses target `iter_natural`; no iteration equation is simulated
or weakened.

The existence half of the universal property is the full homomorphism

```text
freeInterp objI leafI : GArrowFlowHom (freeArrow S) G
```

including `sumInv`, both inverse-comparison laws, and `map_iter`.  It strictly
agrees with the generating interpretation:

```text
freeInterp_obj_base   -- mapObj (base a) = objI a
freeInterp_obj_coprod -- coproduct objects recurse through G.sum
freeInterp_leaf       -- mapHom (leaf l) = leafI l
```

For exact targets the interpretation descends through the exact quotient:

```text
freeExactInterp objI leafI hG :
  GArrowFlowHom (freeExactArrow S) G

freeExactInterp_comm :
  freeExactInterp ... ((freeToExact S).mapHom f)
    = freeInterp ... f
```

That pair is the precise exact-chart fragment of the universal property.

## Uniqueness — what was proved and what was not overclaimed

The file proves fixed-object uniqueness:

```text
interpSyn_unique
```

If `k` has the same object-indexed type as `interpSyn` and preserves leaves,
identity, composition, injections, fanin, and iteration modulo target `HomEq`,
then for every syntax tree `f`,

```text
G.HomEq (k f) (interpSyn objI leafI f)
```

The proof is induction on the syntax representative, as initiality requires.

The file does **not** claim strict pointwise uniqueness for every arbitrary
`GArrowFlowHom` merely from agreement on base objects and leaves.  That stronger
statement is not justified by the interface: coproducts are preserved only up
to the `sumInv` comparison isomorphism, so an arbitrary homomorphism may twist
coproduct objects by nontrivial comparison data while still being a lawful
homomorphism.  Even comparing its values with `interpSyn` requires transporting
across object-level equalities or comparison isomorphisms.  Exact functor
equality is therefore too strong in intensional type theory, and even the
natural pseudo-uniqueness statement must mention the coproduct comparison.
The honest uniqueness theorem landed is uniqueness of operation-respecting
interpretations at fixed interpreted objects, up to pointwise target `HomEq`.
Full pseudo-uniqueness for arbitrary weakly coproduct-preserving homomorphisms
is named future work, not a hidden gap.

## The August square now

The wiring/syntax corner is now initial in the weak chart world:

```text
signature (S)
    │
    ▼
freeArrow S ──freeInterp──▶ any GArrowFlow G
    │
    │ freeToExact
    ▼
freeExactArrow S ──factor──▶ exact G
```

This complements the terminal/observational quotient side already present in
`GArrowFlowCore`: every chart has its exact `HomEq` quotient, and exact targets
factor through it.  The important subtlety is that initial wiring syntax and
exact quotient syntax are adjacent but not interchangeable corners.  The former
maps into weak targets; the latter is exact and maps into exact targets.

## Verification

- `lake build ISAR.GArrowFree`: exit 0, 3 jobs.
- Full `lake build`: exit 0, 3180 jobs.
- `grep` for `sorry`/`axiom` in `src/ISAR/GArrowFree.lean`: no hits.
- No new axiom and no weakened coproduct or iteration law.
