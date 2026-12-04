---
type: frag
id: 0070
provenance: devin-cli
ts: 2026-12-05
tags: [isar, isk, observational-layer, contextual-equivalence, opereq,
       ctxeq, ski, invariant-layer, collapse-chain, conjecture]
---

# 0070 — `ObsLayer`: contextual equivalence, where application finally
descends

## What landed (`ObsLayer.lean`)

`ObsLayer` is the quotient of closed pure-SKI terms by *contextual*
(observational) equivalence — the representation-free-shaped invariant layer
candidate:

```text
ICtx          := hole | appL ICtx ITerm | appR ITerm ICtx
Converges t   := ∃ v, IRed t v ∧ NormalI v
CtxEq t u     := ∀ C, C.IsISK →
                   (Converges (C.plug t.val) ↔ Converges (C.plug u.val))
ObsLayer      := Quotient ctxEqSetoid
```

The definition quantifies only over contexts and the termination
observation.  Nowhere does it mention the implementation shape of the
representatives — no joinability, no normal forms, no syntax.  This is
exactly the shape of the `ObservationRegime` contract
(`ObservationRegime.lean`): a family of observers (the ISK contexts) feeding
a fixed observation predicate (convergence) with the induced equivalence.
`CtxEq` is the observational regime `sim` specialized to the applicative
context algebra of the SKI fragment — the first inhabitant of that contract
whose observations are context-indexed rather than a single decode map.

## Congruence is the definition — application descends

Frag 0069 proved the refusal `no_extLayer_raw_application`: under one-level
applicative equality, `K (S K K)` versus `K I` erases the argument and
exposes depth-zero intensional difference, so raw application cannot descend
to `ExtLayer`.  Contextual equivalence is immune by construction: plugging
`t u` into a context `C` *is* plugging `t` into the composite context
`C ∘ (□ u)`.  The proof is pure re-bracketing:

```text
ICtx.comp       -- context composition (plugging one context into another)
plug_comp       -- (C.comp D).plug t = C.plug (D.plug t)
comp_isk        -- composition preserves the ISK fragment
ctxEq_app_congr -- CtxEq t t' → CtxEq u u' →
                   CtxEq (app_raw t u) (app_raw t' u')
ObsLayer.ap     -- application descends to the quotient
```

`ObsLayer` is the first layer in the collapse chain where the applicative
structure itself exists as quotient structure — precisely the operation
`ExtLayer` provably cannot carry.

Composition descends too, and the proof never touches β-reduction:
`composeISK f g` is literally `(B f) g` as applications with the fixed
combinator `B` (`composeISK_eq_app_app` is `rfl`), so congruence is two
uses of `ctxEq_app_congr` with `CtxEq.refl compSKIisk`:

```text
ctxEq_comp_congr -- pure congruence, no reduction content
ObsLayer.comp
ObsLayer.id
```

## Reduction is observationally silent

The key semantic lemma:

```text
converges_ired_congr : IRed t u → (Converges t ↔ Converges u)
```

The backward direction uses general confluence (`IRed_confluence`, proved
for all `ITerm` in `Kernel.lean` — no fragment restriction was needed, so no
new confluence machinery): a normal reduct of `t` is a reduct of every
reduct of `t`, because the normal side of the confluence diamond cannot
step.  Lifted through contexts by `ired_plug` (induction on the context
using the `appL`/`appR` congruence rules), this gives:

```text
ctxEq_of_ired   : IRed t.val u.val → CtxEq t u
operEq_to_ctxEq : OperEq t u → CtxEq t u
obsCollapse     : InvariantLayer → ObsLayer   (surjective)
```

The collapse chain is now

```text
InvariantLayer --obsCollapse--> ObsLayer
InvariantLayer --extCollapse--> ExtLayer
```

The exact relationship between `AppEq` and `CtxEq` is **open** and recorded
honestly: `K (S K K)` versus `K I` fails `AppEq` but should satisfy `CtxEq`
(intensional difference is invisible unless applied), while the converse
direction is unexamined.  Neither inclusion is proved in this frag.

## The named conjectures — what is deliberately NOT proved

The category laws for `ObsLayer.comp` are **not** in the file.  This is a
scope decision, not an omission-by-accident.  `compose iskI f` does not
reduce to `f` — that is exactly `operEq_comp_id_left_fails` — so
reduction-silence does not apply, and the observational equality of
`(B I) f` with `f` is an η-like fact: the two sides differ by a use-occlusion
that only applicative behavior can erase.  The same holds for the strictness
witness:

- **Conjecture `obs_comp_id_left/right/assoc`**: the descended composition
  obeys the category laws as quotient equalities.  η-like; requires a
  CIU-style context lemma or fundamental lemma (logical relation).
- **Conjecture `ctxEq_skk_id`**: `CtxEq skkISK iskI` — would show the
  collapse `obsCollapse` is strict, i.e. `CtxEq` is strictly coarser than
  `OperEq`.  Same proof family: `S K K` and `I` are both normal, so silence
  cannot witness it; only their applicative behavior agrees.

Both are future work and appear nowhere as `sorry`; the file proves the
layer, the descents, congruence, silence, and the collapse — nothing is
weakened to go green.

## Trade-offs / refusals

- `Converges` is termination-only observation.  Nothing stronger (e.g.
  normal-form shape observation) is fabricated; with a normal-form-valued
  observation `CtxEq` would collapse back toward `OperEq`-adjacent territory.
- Contexts are applicative-only (`appL`/`appR`) — the full SKI context
  algebra.  No refinement (e.g. linear or duplication-controlled contexts)
  is invented.
- `ctxEqSetoid` is deliberately not a typeclass instance: `operEqSetoid`
  already occupies that channel for `ISKSubtype`.
- The `AppEq`/`CtxEq` incommensurability question is documented, not
  settled.
