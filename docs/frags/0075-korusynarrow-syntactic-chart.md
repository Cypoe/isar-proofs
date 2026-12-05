---
type: frag
id: 0075
provenance: devin-cli
ts: 2026-12-05
tags: [isar, garrowflow, koru, syntactic-chart, desugaring-decision,
       scan-order, fallthrough, elgot-iteration, emitc99-stage-1]
---

# 0075 — `koruSynArrow`: the syntactic Koru wiring chart (emitC99-as-hom, stage 1)

## What landed

`src/ISAR/KoruSynArrow.lean` defines the third `GArrowFlow` inhabitant and the
first one whose homs are *Koru* wiring syntax:

```text
koruSynArrow : GArrowFlow
```

Homs are an inductive `KSyn` — leaves are real Koru invocations (a named
callable against a resolved `KGraph`/`KOracle`, a whole flow entry, one loop
iteration step), wiring constructors are the GArrow shape
(`id`/`comp`/`inl`/`inr`/`fanin`/`iter`).  Hom equality is eventual
fuel-observational agreement of denotations (`denoteKSyn` into the same
`koruSemanticArrow` combinators), and every law is inherited through the
denotation — the `c99Arrow` pattern, not the free construction of 0074.

Objects follow `CObj`: two bases — the Koru data packet
(`List (String × KVal)`, the carrier `denoteFlowLoop` actually operates on)
and the result packet (`KResult`) — closed under genuine coproducts whose
carriers are Lean `Sum`s, tagged by construction.

## The design decision: (b), with inverted coverage

The brief's open question: how does `KSyn` wiring relate to actual `KFlow`
syntax, given that arm dispatch is a scan-ordered fallthrough chain rather
than n-way coproduct dispatch?

Chosen: **(b) — but the coverage is total and the compositionality is what
is staged.**  Reasoning:

* Option (a) — desugaring scan-ordered arm chains into nested binary
  coproducts with a correctness theorem — is not a syntax reshuffle.  Each
  arm trial is itself a *computing* sub-computation: payload binding can
  refuse, guard evaluation can error or skip, the arm body can invoke with
  nested continuation arms.  A faithful binary-coproduct decomposition is a
  piecewise reimplementation of `dispatchTag`/`armTry`/`armWalk` as wiring,
  plus a re-proof of the kernel at that granularity.  Doing it halfway —
  a static case split on the result tag — would silently drop scan order,
  skip-fallthrough, and refusal behavior.  That is exactly the semantics
  stage 1 exists to preserve, so the fake is rejected by name.

* Instead every `KFlow` is covered **as a leaf**.  The leaf denotations are
  the already-proven `denoteInvoke` / `denoteFlow` / `denoteFlowStep` of
  `GArrowFlow.lean`, which *are* `runK` under `asKResult`.  Scan order,
  tagged-vs-bare dispatch, `.done`/`.skip`/refusal, nested continuation
  arms, and `preLabel` jump matching survive exactly — because nothing is
  translated.  The leaf is the kernel.

* The genuinely GArrow-shaped content is exposed at the wiring level where
  it actually is GArrow-shaped: the `#label` feedback loop.  `KSyn.flowLoop`
  is *not* a leaf — it is `iter` of the one-step leaf `flowStep`, and the
  adequacy theorem is a one-line reuse:

```text
denoteKSyn_flowLoop_eq :
  (denoteKSyn (.flowLoop g o fl env)).run fuel hargs =
    asKResult (runK g o fuel (.loop fl env hargs))
```

  — pointwise, not just eventual-fuel, because it *is* `denoteFlowLoop_eq`
  with the denotation unfolded.  The fallthrough chain's correctness is
  never at stake: it lives inside `flowStep`'s denotation, which is `runK`'s
  `.loop` match-tree verbatim.

## Exact coverage

IN, denotationally total (no fragment restriction):

* any named callable invocation (`invoke` leaf — thunk/bare/subflow,
  oracle-asserted or refusing);
* any whole flow entry including head-argument evaluation (`flow` leaf);
* any one-step loop iteration of any flow (`flowStep` leaf), and therefore
  any `#label` loop as wiring-level `iter` (`flowLoop`);
* all GArrow wiring over those: composition chains, coproduct routing,
  feedback.

OUT at the wiring level (inside leaves, invisible to wiring rewrites):

* the interior of arm chains — scan position, guards, payload binding,
  nested continuation arms;
* head-argument expression evaluation (inside the `flow` leaf);
* arm-body invocation composition (inside `armWalk`, hence inside leaves).

Also out entirely: there is no `arr` — host functions are not embedded, so
cross-flow plumbing that the kernel does not itself perform cannot be
invented at the wiring level.

## Evidence

Fixtures reuse the `FlowDialect` programs; all are `native_decide`/`rfl`
kernel-checked at compile time:

* `ksyn_flowLoop_count_eval` + `ksyn_flowLoop_count_runK_eval` — the
  `kCount` `#label` loop through the oracle, wiring-level `iter` and direct
  `runK` both decide `int 7` at fuel 64;
* `ksyn_flow_kArith_eval` — `kArith`'s bare-dispatch continuation chain
  (`add` → `mul` → produce) decides `int 20` through the `flow` leaf;
* `ksyn_invoke_kArith` — the invoke leaf at program entry *is* `evalKProg`
  (proved by `rfl`);
* `ksyn_flow_when_skip_eval` — the `kWhen` fallthrough: first `go` arm's
  guard is false and *skips*, second fires — scan order produces `5`, not
  `99`;
* `ksyn_flow_nomatch_refuses` — scan exhaustion refuses; refusals are
  preserved, not just successes;
* `ksyn_comp_wiring_eval`, `ksyn_fanin_wiring_eval`,
  `ksyn_inl_inr_wiring_eval` — the wiring constructors themselves evaluated
  on concrete inputs.

## What stage 2 needs from this foundation

Stage 2 is the compile hom `koruSynArrow → c99Arrow` (a `GArrowFlowHom`).
This stage provides:

* the source chart, with homs as inspectable syntax — `mapHom` can case on
  `KSyn` constructors;
* denotation-carrying leaves whose target-side compilation can be stated
  leaf-by-leaf: compiling `.invoke`/`.flow`/`.flowStep` means emitting C
  that agrees with `runK` on that leaf — a statement already expressible
  because both sides are `FuelHom`-denoted;
* the adequacy hinge: since `flowLoop` is wiring-level `iter`, `map_iter`
  for loops reduces to compiling the *step* — the C `while` shape of
  `c99Arrow`'s `iter` is the natural target.

What it does **not** provide, honestly:

* leaf interior access — stage 2 must either compile leaves as opaque units
  (needs a C emission for `runK` leaf shapes, a large but mechanical
  artifact) or the (a)-shaped arm-chain opening must land first for a
  compositional compile;
* the object map for `KResult`/`packet` into the C flat store — `CObj`
  coproducts are typed `Sum`s, so `sumInv` for the hom is the trivial
  identity shape, but `packet`/`result` carriers need a store encoding that
  does not yet exist (`c99Arrow`'s only base object is the scalar store);
* expression-level compilation — `evalKE` inside leaf heads/guards is part
  of leaf semantics, not yet wired.

## Trade-offs stated

* The chart is thin at the wiring level by design: most Koru semantics is
  inside leaves.  The alternative — pretending arm chains are binary
  coproducts — was rejected because it would bake a semantics-changing
  translation into the chart's foundation, and every downstream theorem
  would inherit the lie.
* Duplicated fixture flows (`kCountFl`, `kArithMainFl`, …) restate subflows
  of `FlowDialect` programs literally, because `KGraph.lookup` extraction
  would obscure the fixtures; the `invoke`/`rfl` evidence ties them back to
  the shared programs.
