---
type: frag
id: 0069
provenance: devin-cli
ts: 2026-12-04
tags: [isar, isk, extensional-layer, applicative-quotient, opereq,
       ski, invariant-layer, strict-collapse]
---

# 0069 — `ExtLayer`: the strict applicative quotient, with a proved
application descent refusal

## What landed (`ExtLayer.lean`)

`ExtLayer` is the quotient of closed pure-SKI terms by applicative
equivalence:

```text
ExtLayer := Quotient appEqSetoid
```

It is the first inhabitant of the representation-free invariant-layer
direction.  Where `InvariantLayer` remembers operational implementation
shape through joinability, `ExtLayer` identifies exactly those closed terms
that agree on every closed argument.

Composition descends to this quotient:

```text
ExtLayer.comp :
  ExtLayer → ExtLayer → ExtLayer
```

and the applicative category laws from `GArrowISK.lean` become real
equalities of quotient classes:

```text
ext_comp_id_left  : ExtLayer.comp ExtLayer.id f = f
ext_comp_id_right : ExtLayer.comp f ExtLayer.id = f
ext_comp_assoc    :
  ExtLayer.comp (ExtLayer.comp f g) h =
    ExtLayer.comp f (ExtLayer.comp g h)
```

These are not `AppEq` evidence statements about representatives; they are
`Eq` statements in the extensional layer.

## The collapse is strict

Every operationally equal pair is applicatively equal:

```text
operEq_to_appEq : OperEq f g → AppEq f g
```

so there is a canonical collapse

```text
extCollapse : InvariantLayer → ExtLayer
```

which is surjective:

```text
extCollapse_surjective : Function.Surjective extCollapse
```

The separation witness is again `S K K` versus `I`:

```text
extCollapse_strict :
  extCollapse (toInvariantLayer skkISK) =
    extCollapse (toInvariantLayer iskI) ∧
  toInvariantLayer skkISK ≠ toInvariantLayer iskI
```

The first conjunct uses `appEq_skk_id`; the second uses the already proved
operational non-joinability of the two distinct normal forms.  Therefore

```text
extCollapse_not_injective : ¬ Function.Injective extCollapse
```

This settles the boundary question from frag 0068 in one direction: the
intensional `OperEq` layer is a strict refinement of the extensional layer,
not the observational layer itself.

## Raw application does not descend — and this is proved, not assumed

The naive accompanying statement

```text
AppEq f f' → AppEq g g' → AppEq (app_raw f g) (app_raw f' g')
```

is false in this carrier.  The same `S K K`/`I` pair supplies the
counterexample when placed in the argument of `K`:

```text
appEq_app_congruence_fails :
  ∃ f f' g g',
    AppEq f f' ∧ AppEq g g' ∧
      ¬ AppEq (app_raw f g) (app_raw f' g')
```

Concretely, `S K K` and `I` are applicatively equal, but after one further
argument the terms `K (S K K)` and `K I` erase that argument and expose the
operationally distinct implementations `S K K` and `I`.  Confluence plus
normality of those implementations proves

```text
not_appEq_konst_skk_id :
  ¬ AppEq (K (S K K)) (K I)
```

where the displayed applications are `app_raw`.

Consequently the stronger theorem is a refusal:

```text
no_extLayer_raw_application :
  ¬ ∃ ap : ExtLayer → ExtLayer → ExtLayer,
    ∀ f g,
      ap (toExtLayer f) (toExtLayer g) =
        toExtLayer (app_raw f g)
```

No `ExtLayer.ap` operator is defined.  This is not a missing congruence
proof or a temporary proof-engineering gap: the requested operator is
inconsistent with the quotient.  Composition survives because `composeISK`
uses its inputs as functions; raw application can expose an applicatively
equal implementation as a value before that implementation is ever applied.

## Load-bearing caveat for the representation-free program

`AppEq` is transitive here because it is pointwise `OperEq`, and `OperEq`
is transitive only through the proved fragment confluence.  That proof
shape is carrier-specific.  It does not provide a universal method for
arbitrary carriers, especially carriers without confluence or without a
comparable finite-joinability characterization.

The new counterexample sharpens the caveat.  Even when pointwise equality
is an equivalence, it need not be a congruence for every primitive
operation.  Operations descending to a representation-free layer must be
individually extensional in the quotiented behavior.  A universal property
over arbitrary carriers therefore cannot merely say “quotient by applicative
equivalence”; it must say which operations are required to descend and must
carry their congruence evidence.  For carriers lacking confluence or a
context lemma, this is logical-relation territory rather than a quotient
construction that comes for free.

## Boundary consequence

`ExtLayer` is still a real extensional invariant layer, but its honest
algebraic surface is composition, identity, and their category equations.
It is not a raw applicative algebra.  Claims that need application as a
quotient operation must either

1. move to a stronger observational/logical relation for which application
   congruence is proved, or
2. carry raw application only at representative level and explicitly refuse
   to treat it as extensional-layer structure.

The file chooses the second boundary and proves why the first cannot be
obtained by the naive quotient alone.

## Trade-offs / refusals

- `ExtLayer` is intentionally small: no coproducts, iteration, or typed
  port structure are fabricated.
- No raw application operator is exported from the quotient.  This is a
  proved impossibility for `app_raw`, recorded by
  `no_extLayer_raw_application`.
- The strict collapse does not erase the usefulness of `InvariantLayer`;
  it shows exactly which implementation distinctions that layer retains.
- The construction remains carrier-specific.  The universal-property story
  must abstract both transitivity evidence and operationwise congruence
  evidence rather than treating either as a definitional consequence of
  pointwise equality.
