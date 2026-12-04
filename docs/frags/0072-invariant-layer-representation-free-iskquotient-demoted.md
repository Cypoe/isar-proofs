---
type: frag
id: 0072
provenance: devin-cli
ts: 2026-12-04
tags: [isar, invariant-layer, garrowflow, quotient, iskquotient,
       representation-free, realization, demotion]
---

# 0072 — the invariant layer is the exact `GArrowFlow` quotient; the SKI
quotient is demoted to `ISKQuotient`

## The pivot

The net-congruence wire-list grind is parked deliberately.  Frag 0071 reduced
the remaining interaction-net congruence problem to two precise obligations:
raw splicing under embedding and validation-count preservation.  That proof is
still real work, but its difficult parts — wire ordering, accumulator shape,
fresh-agent placement, endpoint multiplicity — are implementation artifacts of
one particular R-machine.  They matter for realizing the interaction-net chart;
they do not determine what the invariant layer **is**.

The category mistake was to keep looking for a privileged syntax or datatype
called `InvariantLayer`.  The representation-free object was already present in
`GArrowFlow.lean` as machinery rather than as a separate ontology:

```text
GArrowFlow.quot          -- homs quotiented by HomEq
GArrowFlow.quot_exact    -- observation is equality there
GArrowFlow.toQuot        -- canonical chart realization
GArrowFlow.factorQuot    -- existence half of factorization
GArrowFlow.factorQuot_uniq
GArrowFlowHom.mapQuot    -- descent of chart realizations
```

After the core split, these declarations live in `GArrowFlowCore.lean`;
`src/ISAR/GArrowInvariant.lean` now names that interface directly:

```text
GArrowFlow.InvariantLayer G := G.quot
invariantLayer_exact
GArrowFlow.toInvariantLayer
factorInvariantLayer
factorInvariantLayer_comm
factorInvariantLayer_uniq
GArrowFlowHom.mapInvariantLayer
```

The important point is the `abbrev`: there is no new invariant datatype and no
representing carrier.  The invariant layer of a wiring chart is its exact
hom-quotient.  Representation-freeness lives in the universal property — every
realization into an exact target factors uniquely through the quotient — not in
a chart-independent type pretending to sit outside all representations.

To make that independence literal rather than merely textual, the
chart-independent interface was split into `src/ISAR/GArrowFlowCore.lean`.  The
core contains only the generalized-arrow structure, its homomorphisms,
exactness, and quotient universal property.  `src/ISAR/GArrowFlow.lean` still
imports the core and therefore preserves the historical module surface, while
owning the fuel-monotone semantic carrier and the Koru/`runK` realization
machinery.  `GArrowInvariant.lean` imports only `GArrowFlowCore`; neither file
mentions `SKI`, `ITerm`, `ISKSubtype`, `OperEq`, `InteractionNet`, Koru,
`runK`, or `FuelHom`.  ISK, Koru, and nets are charts or realization media,
not the layer itself.

## The demotion

The old SKI-specific name collision is removed.  The file and API are now
explicitly chart-scoped:

```text
src/ISAR/InvariantLayer.lean  ->  src/ISAR/ISKQuotient.lean

InvariantLayer                ->  ISKQuotient
toInvariantLayer              ->  toISKQuotient
InvariantLayer.app            ->  ISKQuotient.app
InvariantLayer.HasNF          ->  ISKQuotient.HasNF
InvariantLayer.canonical_rep  ->  ISKQuotient.canonical_rep
```

All confluence, complete-development, normal-form, fuel, and representative
machinery is unchanged in behavior.  What changed is the ontological claim:
these are theorems about one operational coordinate chart.  The module header
now says so explicitly.

The migration covered the Lean tree and the machine-facing references around
it: imports, types, theorem names, collapse types, decode types, blueprint
declarations, the lake obligation in `host/battery.py`, tests, live docs, and
visualization labels.  In particular the collapse chain is now honestly typed
as chart structure:

```text
extCollapse : ISKQuotient -> ExtLayer
obsCollapse : ISKQuotient -> ObsLayer
```

There is deliberately **no compatibility alias**.  A leftover global
`InvariantLayer := ISKQuotient` would preserve exactly the confusion being
removed.  The surviving use of the name `GArrowFlow.InvariantLayer` is the new
representation-free quotient interface, not the SKI quotient.

## Why this is not just renaming

The refutations recorded in the handoff already showed that the SKI operational
quotient cannot be the universal realization target:

- joinability is too intensional for categorical left identity;
- applicative equality is strictly coarser than joinability;
- untyped single-object coproducts cannot carry the required choice structure.

Those theorems left an apparent gap: if the SKI quotient was not the invariant
layer, where was the layer?  The answer was already formalized.  Exactness is
the layer property, and `GArrowFlow.quot` is the exactness construction.  The
demotion therefore does not weaken the SKI development; it puts it in the only
position compatible with the proved obstructions.

## What remains open

1. **The wiring-side universal object.**  A free/initial `GArrowFlow` is still
   missing.  `GArrowFlow.InvariantLayer G` is invariant relative to a chart and
   universal for exact realizations out of that chart; it is not yet the
   initial wiring object of the August square.
2. **The fragment relationship.**  `GArrowISK`, `ExtLayer`, `ObsLayer`, and
   `ISKQuotient` now have precise chart-local meanings, but their categorical
   relationship to invariant layers of compositional `GArrowFlow` charts is
   still open.  In particular, applicative/contextual equality is not
   automatically the same equality as a chosen `HomEq` in a future ISK wiring
   chart.
3. **Nets and Koru as charts.**  Koru already has `koruSemanticArrow`; the net
   chart still needs its realization story.  The wire-list splice/check proof
   from frag 0071 remains necessary for interaction-net congruence, but as a
   chart-realization theorem rather than as a blockage on the definition of
   the invariant layer.
4. **A genuine multi-chart comparison theorem.**  `mapInvariantLayer` gives
   functorial descent once a `GArrowFlowHom` exists.  It does not manufacture
   realizations between unrelated charts; those still have to be constructed
   and proved.

## Verification and refusals

- Full `lake build`: **exit 0, 3178 jobs**.
- No `sorry` or new axiom was introduced.
- No semantic theorem was restated as a stronger theorem.  The new interface is
  a thin, explicit framing of `quot`/`toQuot`/`factorQuot`/`mapQuot`.
- Historical frags and concept notes are not rewritten as if the old name had
  never existed; they record the state under which their results were proved.
  Live handoff, README/status, blueprint, and visualization text now point at
  `ISKQuotient` and `GArrowInvariant`.
