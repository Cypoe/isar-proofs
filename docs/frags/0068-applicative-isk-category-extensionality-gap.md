---
type: frag
id: 0068
provenance: devin-cli
ts: 2026-12-03
tags: [isar, isk, applicative-category, extensionality, opereq,
       ski, garrowflow, invariant-layer]
---

# 0068 — Closed ISK is an applicative category; `OperEq` is too
intensional to be its `HomEq`

## What landed (`GArrowISK.lean`)

Closed pure-SKI terms now have a formally proved applicative category
core.  Composition is the standard bracketing combinator

```text
B = S (K S) K
```

realized as `compSKI`, with `composeISK f g = B f g`.  The explicit
small-step calculation proves the expected applicative beta law:

```text
composeISK_beta :
  OperEq ((composeISK f g) x) (f (g x))
```

where the displayed applications are `app_raw` on closed `ISKSubtype`
terms.  Applicative equality

```text
AppEq f g := ∀ x, OperEq (f x) (g x)
```

is a setoid (`appEqSetoid`).  Under this equality the file proves left
and right identity, associativity, and congruence of composition, and
bundles that evidence as `iskCategoryEvidence`.

This is deliberately **not** a `GArrowFlow` instance.  The evidence
bundle contains only the category fragment that untyped SKI actually
has; no coproduct injections, case-eliminator, or Elgot iterator are
fabricated from Church encodings.

## Why `OperEq` cannot be the categorical equality

`OperEq` is joinability of reduction.  It remembers implementation
shape whenever two implementations have distinct normal forms.  Raw
composition does not satisfy even the left-identity law inside that
quotient:

```text
operEq_comp_id_left_fails :
  ∃ f, ¬ OperEq (composeISK iskI f) f
```

The witness is already `f = I`.  The composite `(B I) I` reduces to
the normal term `S (K I) I`, while the right-hand side is the normal
atom `I`.  These are different normal forms; by fragment confluence
and unique normal forms they are not joinable.  Yet for every argument
`x`, `(B I I) x` reduces to `I (I x)` and then to `x`, exactly like
`I x`.  The category law is observationally true but syntactically
false.

That is the central mismatch: `OperEq` is the right equality for the
representation-sensitive invariant quotient developed so far, but it
is not extensional enough to be `HomEq` for an applicative category.
Using it as `HomEq` would make the required `comp_id_left` field
uninhabitable rather than merely inconvenient.

## The load-bearing separation witness

The sharper theorem is the classic `S K K` versus `I` gap:

```text
appEq_skk_id         : AppEq skkISK iskI
not_operEq_skk_id    : ¬ OperEq skkISK iskI
applicative_strictly_coarser :
  ∃ f g, AppEq f g ∧ ¬ OperEq f g
```

For every `x`, `S K K x` reduces through `(K x) (K x)` to `x`, and
`I x` also reduces to `x`; hence the two are applicatively equal.
But unapplied `S K K` is already normal — it is one argument short of
an `S` redex — and `I` is normal too.  Since they are syntactically
distinct normal forms, no common reduct exists.

This is not a technicality of one presentation.  It is the precise
extensionality gap: applicative behavior identifies implementations
that reduction joinability keeps apart.  Consequently the existing
`OperEq` quotient is too intensional to serve directly as the
realization target for categorical structure whose laws are stated up
to applicative behavior.

## Coproducts and iteration are absent by design

The absence of `sum`, `fanin`, and `iter` is a refusal, not an
oversight.  Untyped SKI can encode booleans, numerals, recursion
combinators, and control flow in many incompatible ways, but those are
representations chosen by a discipline outside the combinatory
calculus.  They do not determine a canonical coproduct object or an
Elgot iteration operator on closed ISK terms.

That missing structure belongs to Koru's layer: typed ports, `tor`
exits, branch dispatch, labels, jumps, and fuel/partiality discipline
are control-flow facts, not pure SKI facts.  `GArrowFlow` remains the
interface for languages that honestly carry that structure.  This file
does not smuggle it backwards into the substitution kernel.

## Consequence for the representation-free invariant layer

A representation-free invariant layer cannot simply mean "the
`OperEq` quotient with categorical names added."  If the desired
semantics is categorical/applicative, its equality must be
observational — at least as extensional as `AppEq` in the closed SKI
fragment — or else the realization theorem must explicitly carry the
gap as evidence.  Quotienting by `OperEq` preserves implementation
distinctions such as `S K K` versus `I`; those distinctions are real
for invariant-layer accounting but invisible to applicative category
laws.

The next honest realization target therefore has a boundary choice:

1. keep `OperEq` and refuse categorical `HomEq` laws, or
2. move to an observational/extensional equality for the categorical
   realization and treat the intensional quotient as a separate,
   representation-sensitive layer.

This stage chooses the boundary explicitly rather than hiding it in a
fake `GArrowFlow` instance.

## Trade-offs / refusals

- `ISKCategoryEvidence` is an evidence bundle, not a typeclass or a
  `GArrowFlow`.  It records exactly the laws proved and avoids
  claiming choice, coproducts, or iteration.
- `AppEq` is pointwise operational agreement on closed ISK arguments.
  This is the right local extensionality witness for the untyped
  fragment, not yet a typed port semantics.
- The impossibility evidence is constructive in the proof-theoretic
  sense: distinct normal forms plus fragment confluence.  No model
  completeness or stronger observational equivalence theorem is
  asserted.
- Church-encoded branching or fixed points were not used to imitate
  coproducts/iteration.  Such an encoding would answer a different,
  representation-dependent question.
