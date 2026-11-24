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
`freeArity`, and the wire multiset (each wire an unordered
two-element multiset of ends, so end order is representation, not
content). Without iso, `nf (compile! ((λx.x x) y))` and
`compile! (y y)` are in *different* classes purely from
agent-index layout — the class-id would be semantically wrong.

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

**`netIsoCheck`** — a bounded candidate-witness checker (agent map,
live coverage, wire multiset via canonical end-keys). Evidence
machinery; the `netIsoCheck → NetIso` soundness lemma is the named
next step, not asserted.

## What landed (`LambdaNet.lean`)

`LObs` is parameterized by the rule table; `.superposed` now carries
`NetLayer rt` — the nf's rewrite+iso **class**, not the literal
`Net`. Both halves of net-space now have a quotiented observation:
`.nf` lands in `Quotient operEqSetoid` (ISK-presented), `.superposed`
lands in `Quotient (step ∨ iso)-closure` (net-presented). The
`.nf`/`.superposed` split is now the explicit boundary between the
two layers — degenerate nets project into the SKI-presented layer,
superposed nets live in the net layer.

## Mechanical evidence (all `decide`-checked)

| claim | check |
|---|---|
| `nf (compile! ((λx.x x) y))` ~iso `compile! (y y)` | `netIsoCheck` with `2↦1` — the splice leaves agent holes `{_,1,_,3}`, the direct compile packs `{0,1}` — **wiring identical** |
| `nf (compile! ((λx.λy.x) z))` ~iso `compile! (λy.z)` | `netIsoCheck` with `3↦1` |
| `nf (compile! ((λx.x) y))` ~iso `compile! y` | identity relabeling |

These are the forward-simulation *shape* verified per-term: the
net-level β-reduct is exactly the compiled λ-reduct modulo
relabeling — `NetEq`, not just `sim`. The `LRed t u →
NetEq γδε (compile! t) (compile! u)` theorem itself is the named
next step.

## Trade-offs / refusals

- `NetEq` is strictly the equational closure — it *contains*
  joinability (`NetJoin.toNetEq`) but may exceed it off the
  confluent fragment. For γδε, confluence is expected (Lafont);
  stating `EqvGen` keeps the quotient honest without asserting an
  unproven theorem. When/if a net-confluence proof lands, `NetEq`
  collapses to joinability and the class-id tightens for free.
- `NetIso`'s wire clause is `List.Perm` of wire-multisets —
  semantic, not executable; `netIsoCheck` is the decidable side and
  its soundness lemma is pending.
- `netIsoCheck` verifies a *candidate* `f`; it is not iso-decision
  (graph-canonization is deliberately out of scope at this stage).
- `.nf`'s root-projection limitation (named in frag 0066) is
  unchanged — `lambdaObs` still observes the root branch's term
  shape, not a whole-net semantics claim.
