---
type: frag
id: 0071
provenance: devin-cli
ts: 2026-12-05
tags: [isar, interaction-nets, neteq, congruence, plugging, embedding,
       forward-simulation, stage-1]
---

# 0071 — the `NetEq` plugging boundary is explicit; the splice lemmas are
now the whole remaining problem

## What landed (`NetCongruence.lean`)

Stage 1 of the net forward-simulation program now has a concrete embedding
representation and a congruence kernel in `src/ISAR/NetCongruence.lean`:

```text
shiftEnd agentOff freeOff
shiftWire agentOff freeOff
Net.embed ctx sub
```

`Net.embed` is a **disjoint parallel embedding**.  The context occupies the
low agent indices and low free-port indices.  Subnet agent indices are shifted
by `ctx.agents.size`; subnet interface indices by `ctx.freeArity`.  The wire
list is ordered as

```text
shifted subnet wires ++ context wires
```

This ordering is deliberate.  `netStepRaw` is not a relationally unordered
interpreter: it selects the **first** principal pair in the wire list.  Any
congruence proof for the executable rewrite must therefore control list
order, not merely the wire set.  Putting subnet wires first makes a subnet
redex the first composite redex when one exists.

## Proved composition facts

The file proves the representation-sensitive facts that do not depend on the
splice recursion:

```text
shiftEnd_injective
  : Function.Injective (shiftEnd agentOff freeOff)

Net.embed_getElem?_shift
  : (ctx.embed sub).agents[a + ctx.agents.size]? = sub.agents[a]?

Net.isPrincipalEnd_embed_shift
  : (ctx.embed sub).isPrincipalEnd (ctx.embedEnd e)
      = sub.isPrincipalEnd e

Net.principalPairs_embed
  : ctx.wireAgentsBounded →
    (ctx.embed sub).principalPairs =
      sub.principalPairs.map (shiftWire ctx.agents.size ctx.freeArity)
        ++ ctx.principalPairs
```

The last theorem is the redex-scheduling fact: filtering principal pairs in
the composite decomposes exactly into shifted subnet redexes followed by
context redexes.  Its side condition is deliberately weak:
`ctx.wireAgentsBounded` only says context wire endpoints do not point beyond
`ctx.agents.size`.  Full `ctx.check` is not needed for this scheduling lemma.

Isomorphism extension is proved, not merely abstracted away:

```text
netIso_embed
  : ctx.wireAgentsBounded → NetIso a b →
      NetIso (ctx.embed a) (ctx.embed b)
```

The witness is `extendAgentMap`: the identity on low context indices and the
subnet iso shifted above them.  This is the relabeling half of the concrete
congruence.

## The validation split is exact

`netStep` is raw splicing followed by translation validation.  The file now
names the two independent obligations:

```text
NetEmbedPreservesRawStep rt ctx :=
  ∀ {a b}, NetRawStepRel rt a b →
    NetRawStepRel rt (ctx.embed a) (ctx.embed b)

NetEmbedPreservesCheck ctx :=
  ∀ sub, ctx.check = true → sub.check = true →
    (ctx.embed sub).check = true
```

and proves the decomposition:

```text
netStep_embed_of_rawStep_and_check
  : NetEmbedPreservesRawStep rt ctx →
    NetEmbedPreservesCheck ctx →
    ctx.check = true →
    NetStepRel rt a b →
    NetStepRel rt (ctx.embed a) (ctx.embed b)
```

No part of the remaining difficulty is smuggled into an informal side note.
The first hypothesis is the rewiring problem (`resolveEnd`, `rewire.go`,
mirror-duplicate collapse, fresh-agent indices).  The second is the exact-count
problem (`liveEnds`, `flatMap`, endpoint multiplicity under disjoint union).
They are orthogonal and can be attacked independently.

## The congruence kernel is proved generically

The closure argument is isolated in

```text
NetEmbedding.netEq_congruent
NetPlugging.netEq_congruent_sub
NetPluggingSymmetric.netEq_congruent_ctx
NetPluggingSymmetric.netEq_congruent
```

One design correction matters for stages 2–3: the step field of
`NetEmbedding` returns `NetEq`, not necessarily one syntactic `netStep`.
That is not a weakening of the final congruence.  It is the correct induction
invariant because net reduction can append agents.  Depending on layout,
fresh context agents may be exact only up to a relabeling permutation.
`NetEq` already contains relabeling, so forcing a one-step exact generator
would reject valid embeddings for a representation reason rather than a
semantic one.

The concrete embedding is packaged conditionally as

```text
NetEmbedding.embedOfStep
netEq_embed_congruent_of_step
```

The iso half in this package is the proved `netIso_embed`; the step half is
explicitly the remaining validated-step obligation.  **The unconditional
theorem**

```text
NetEq rt a b → NetEq rt (ctx.embed a) (ctx.embed b)
```

is therefore still open.  It is not hidden behind a weaker theorem or a
vacuous definition.

## Why the raw lemma is representation-heavy

The first attempt to reduce the problem further exposed the exact recursive
shape of `rewire`: the local accumulation pass is available internally as
`ISAR.rewire.go`, and one-step unfolding is definitional.  That is good news
for stage 2, but the required proof is a generalized accumulator simulation:
the embedded accumulator is the shifted subnet accumulator; duplicate tests
must be shown equivalent; and context wires must be shown disjoint from every
shifted endpoint, including fresh-agent endpoints produced by commutation or
erasure.  A non-generalized induction hypothesis collapses immediately.

The validation half has a different shape: `liveEnds` orders all agent ends
before interface ends, while `embed` orders subnet wires before context
wires.  Hence the proof needs count/membership algebra rather than list-order
equality.  Neither half is a one-line `simp` consequence of disjointness.

## Context-position congruence is a separate design problem

The symmetric congruence cannot be obtained merely by repeating the subnet
argument.  In `ctx.embed sub`, subnet indices depend on `ctx.agents.size`.
When a context step appends fresh agents, the standalone enlarged context
`ctx'` places those agents before the subnet if re-embedded as
`ctx'.embed sub`; the directly stepped composite appends them after the
existing composite array.  Thus the exact target is not generally
`ctx'.embed sub`, though it should be iso-related under a permutation of
agent indices.  This is precisely why the abstract step compatibility is up
to `NetEq`.

There is also a scheduling condition: because subnet wires precede context
wires, a context redex is first only when the subnet contributes no earlier
principal pair.  A stage-2 context embedding therefore needs either

1. a fixed-layout arena/offset discipline so context growth does not shift
   the subnet, or
2. an up-to-iso step theorem plus explicit control of principal-pair order.

The abstract `NetPluggingSymmetric` interface already permits the second
design; the concrete disjoint embedding does not yet inhabit it.

## Trade-offs / refusals

- The embedding is **disjoint parallel composition**, not interface-gluing.
  This is intentional for stage 1.  Interface identification requires a
  quotienting/merge operation on free ports and changes both `check` and
  iso extension; it is not silently approximated here.
- No unconditional concrete `NetEq` congruence is claimed.  The exact proof
  obligations are named as data (`NetEmbedPreservesRawStep`,
  `NetEmbedPreservesCheck`).
- The wire-list representation is not treated as a set.  Order matters for
  redex selection; `NetIso` is set-like, but `netStepRaw` is not.  Stage 2
  must keep those two levels separate.
- No axioms, `sorry`, or weakened generator relations were introduced.
