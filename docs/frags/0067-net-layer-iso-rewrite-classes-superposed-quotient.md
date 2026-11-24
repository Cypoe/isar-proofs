---
type: frag
id: 0067
provenance: devin-cli
ts: 2026-11-19
tags: [isar, interaction-net, net-layer, isomorphism, joinability,
       equational-closure, superposed, invariant-layer, switcheroo]
---

# 0067 — `.superposed` gets a real quotient: `NetLayer` =
rewrite+iso classes; simulation-shape evidence on β-reducts

## The switcheroo question, answered

A BCKW↔SKI quotient isomorphism was proposed as the cheapest
"basis-independence" witness for `InvariantLayer`. It was rejected —
correctly — as a switcheroo: BCKW and SKI are two alphabets of the
same combinatory algebra; proving their quotients isomorphic swaps
one presentation for another while `ISKSubtype` remains the
definitional hub. Nothing about it shows the layer is independent of
*combinatory logic itself*. (`IotaView.lean` is already vendored;
same theater, smaller alphabet.)

The honest discharge is a *different operational model* landing in
the same quotient: `DegenerateNet / NetEq ≃ InvariantLayer`. That is
what this stage builds toward — and its first half is making the
non-degenerate half of net-space a real equivalence structure
instead of a raw syntactic fallback.

## What landed (`InteractionNet.lean`)

**`NetIso` — relabeling equivalence.** A net is a graph: its content
is the wiring, not the agent indices. `NetIso n m` asserts a
live-agent relabeling `f : Nat → Nat` preserving agent content,
`freeArity`, and the wire *set* (each wire unordered: either end
order counts — set rather than multiset equality, they coincide on
`check`-valid nets where every end occurs once). Without iso,
`nf (compile! ((λx.x x) y))` and `compile! (y y)` are in *different*
classes purely from agent-index layout — the class-id would be
semantically wrong.

**`NetStepRel` / `NetStepStar` / `NetJoin`** — one validated step
(`netStep = some (some n')`), reflexive-transitive reachability, and
joinability (common reduct) as first-class relations.

**`NetEq` / `netEqSetoid` / `NetLayer`** — the equational closure
`EqvGen (step ∨ iso)`; a setoid by construction, *no confluence
proof needed*. This is the deliberate design call: literal
joinability is not provably transitive without confluence, and
net-confluence is Lafont's theorem — believed, not yet proven here.
`NetEq` coincides with joinability wherever confluence holds;
`NetJoin.toNetEq` proves the joinable side sits inside the closure
(the common reduct is the zigzag apex).

**`netIsoCheck` + `netIsoCheck_sound`** — a bounded
candidate-witness checker (agent map, live coverage, unordered
wire-set membership both directions) whose soundness lemma is
*proven*: a true check exhibits `f` as a `NetIso` witness. The bool
is now evidence machinery feeding real `NetIso`/`NetEq` terms, not
a parallel story.

## What landed (`LambdaNet.lean`)

`LObs` is parameterized by the rule table; `.superposed` now carries
`NetLayer rt` — the nf's rewrite+iso **class**, not the literal
`Net`. Both halves of net-space now have a quotiented observation:
`.nf` lands in `Quotient operEqSetoid` (ISK-presented), `.superposed`
lands in `Quotient (step ∨ iso)-closure` (net-presented). The
`.nf`/`.superposed` split is now the explicit boundary between the
two layers — degenerate nets project into the SKI-presented layer,
superposed nets live in the net layer.

## Mechanical evidence — forward simulation proved per-term

The flagship is not a bool but a `NetEq` proof term — the full
chain `compile! redex →step nf →iso compile! reduct`:

| claim | proof |
|---|---|
| `NetEq γδε (compile! ((λx.x x) y)) (compile! (y y))` | one γγ step (`decide` on the `netStep` equality), then `netIsoCheck_sound` on `2↦1` — the splice leaves holes `{_,1,_,3}`, the direct compile packs `{0,1}` — wiring identical |
| `NetEq γδε (compile! ((λx.λy.x) z)) (compile! (λy.z))` | same shape, `3↦1` |
| `NetEq γδε (compile! ((λx.x) y)) (compile! y)` | same shape, identity relabeling |

Each β-redex is a single γγ-annihilation from its nf, verified by
`decide` on the `netStep` equality; the iso half is `decide` +
soundness. This is forward simulation *for these terms* in the
net layer — the uniform `LRed t u → NetEq (compile! t) (compile! u)`
(substitution commuting with `compile`) is the named next step.

## Trade-offs / refusals

- `NetEq` is strictly the equational closure — it *contains*
  joinability (`NetJoin.toNetEq`) but may exceed it off the
  confluent fragment. For γδε, confluence is expected (Lafont);
  stating `EqvGen` keeps the quotient honest without asserting an
  unproven theorem. When/if a net-confluence proof lands, `NetEq`
  collapses to joinability and the class-id tightens for free.
- `NetIso`'s wire clause is set membership both directions, not
  `List.Perm` of wire-multisets — they coincide on `check`-valid
  nets (each end used once, so no multiplicity to track); the set
  form is what `netIsoCheck_sound` discharges today. A multiset
  refinement is available if non-checked nets ever need iso.
- `netIsoCheck` verifies a *candidate* `f`; it is not iso-decision
  (graph-canonization is deliberately out of scope at this stage).
- `.nf`'s root-projection limitation (named in frag 0066) is
  unchanged — `lambdaObs` still observes the root branch's term
  shape, not a whole-net semantics claim.
