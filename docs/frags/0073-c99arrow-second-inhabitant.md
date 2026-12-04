---
type: frag
id: 0073
provenance: devin-cli
ts: 2026-12-04
tags: [isar, invariant-layer, garrowflow, c99, koru, fuel,
       coproducts, elgot-iteration, second-inhabitant]
---

# 0073 — `c99Arrow`: C99 statements are the second genuine `GArrowFlow` inhabitant

## What landed

`src/ISAR/C99Arrow.lean` now defines a minimal, honest C99 statement-semantics
chart and proves that it is a `GArrowFlow`:

```text
c99Arrow : GArrowFlow
```

This is the second genuine inhabitant after `koruSemanticArrow`, but it is not
the same inhabitant in a new costume.  Koru's chart homs are semantic
fuel-monotone functions.  The C99 chart homs are typed syntax trees:

```text
CArrow.store leaf   -- a real CStmt transforming the flat scalar store
CArrow.id/comp      -- categorical wiring
CArrow.inl/inr/fanin -- coproduct wiring
CArrow.iter         -- Elgot feedback
```

Every leaf is the denotation of actual C statement syntax.  Expressions are
integer literals, scalar variables, `+ - * / %`, and unary negation.
Statements are `skip`, assignment, sequencing, `if/else`, `while`, and a
main-shape `return`.  This is deliberately not CompCert-lite; it is the small
calculus whose expression subset already matches `renderCExpr`.

## The object/tag decision — the important one

The naive flat-store encoding of coproducts would put a discriminant in a
scalar cell.  That fails `fanin_eta` honestly: unrestricted homs can observe or
depend on malformed tag cells and inactive branch payloads, so eta survives
only after adding a well-formedness side condition.  We did not take that
weakening.

The chart uses typed objects instead:

```text
CObj.store
CObj.coprod a b

CObjCarrier store       = CStore
CObjCarrier (coprod a b) = Sum (CObjCarrier a) (CObjCarrier b)
```

Thus coproduct states are tagged by construction.  There is no tag cell, no
active/inactive payload discipline, and no invariant that a hom must be
trusted to preserve.  `inl` and `inr` are constructor injections and `fanin`
is constructor elimination.  Full-strength `fanin_eta` holds for every hom,
not merely for a disciplined fragment.

One technical wrinkle is universe size, not semantics: `GArrowFlow.Obj` is a
`Type 1` field, while the finite object syntax `CObj` is small.  The instance
therefore uses `CObj1 := ULift CObj`; homs remain the small syntax type
`CArrow a.down b.down`.  This lift carries no state information and is not a
representation backdoor.

## State, return control, and division

The store is a total flat scalar function

```text
CStore := Nat → Int
```

with zero as the default value.  User variable `x` is rendered as `v<x>` and
stored at cell `x + 2`.  Cells `0` and `1` are the explicit main-shape ABI:
cell `0` is the sticky already-returned flag and cell `1` is the return value.
This keeps early-return control inside a flat scalar store without letting it
collide with user variables.  Sequencing, conditionals, loops, assignment, and
repeated returns are no-ops once the flag is set, so `return` really is
control flow rather than merely an assignment.

`evalCExpr` is total.  Division and modulo call `ktdiv`/`ktmod` directly.
Consequently zero-division behavior is the zero-clamped totalization already
inherent in those integer functions: division by zero is zero, and modulo by
zero is the dividend.  C99 proper leaves zero division undefined.  The renderer
therefore emits the syntax, but the semantic license claimed for emitted `/`
and `%` is currently the nonzero-divisor fragment; the concrete agreement
evidence stays inside that fragment.  Values are unbounded Lean `Int`s,
following `runK`; C `int` width and overflow are not modeled, so the emission
adequacy claim is additionally confined to the non-overflowing machine-`int`
range.  These are documented modeling choices, not hidden proof gaps.

## Iteration

Object-level `while` is not an ad-hoc recursive interpreter.  It is literally
Elgot iteration of a one-step transformer:

```text
execC_while_iter_shape :
  execC fuel (.while cond body) s =
    fuelIterGo (whileStepHom cond (denoteCStmt body)) fuel s
```

The step exits with `inl` when the condition is false or the body has returned,
and loops with `inr` otherwise.  `fuelIterGo` consumes one fuel per iteration.
`execC_mono` and `execC_mono_le` establish that fuel is only a resource cap.

Chart-level `CArrow.iter` has the same shape over typed coproduct states: run
the body, exit on `inl`, feed back on `inr`.  Its denotation is intentionally
the already-verified semantic `koruSemanticArrow.iter` combinator.  All
category, coproduct, congruence, eta, and iteration laws of `c99Arrow` are
then exact instances of the corresponding proved `koruSemanticArrow` laws.
No law is weakened, duplicated superficially, or proved only on a well-formed
tag fragment.  The novelty is the different hom syntax and the C99 leaf
semantics, not a second copy of the same fuel-induction proof.

## Rendering and bridge evidence

The module contains two renderers:

```text
C99.renderC99        : CStmt → String  -- statement fragment
C99.renderC99Program : CStmt → String  -- declaration-bearing int main(void) body
```

Both are goto-free and use only block-structured integer C99: braces,
`if/else`, `while`, assignment, and `return`; no VLA and no `_Complex`.
They are namespaced as `ISAR.C99.renderC99` because the pre-existing
`ISAR.renderC99` in `KoruEmit` is the compiler-result extractor, not a
statement printer; the older name was not repurposed.  `renderC99Program`
declares the finitely many used scalar variables as zero-initialized
`int v0 = 0; …`, matching the store's zero default.

The connection to the existing Koru emitter is concrete but real:

```text
cexprOfKExpr_fixture          -- closed arithmetic translation succeeds
evalCExpr_runK_fixture        -- both sides evaluate the fixture to 16
renderC99_emitC99_bridge_fixture
  -- emitC99 of [("main", .bare fixture)] is exactly the wrapped
  -- renderC99 of .ret translated-fixture
renderC99Program_fixture      -- exact freestanding emitted text
execC_countdown_fixture       -- fueled three-iteration countdown terminates
```

These are `native_decide` fixtures at this stage, not yet a schema-level
correctness theorem over every expression.  They pin the shared arithmetic
subset, including truncating division, and pin the existing
`[("main", .bare e)]` emission shape to the new return-statement renderer.

## What this makes possible — and what it does not claim

`c99Arrow` can now inhabit the representation-free invariant-layer interface:

```text
GArrowFlow.InvariantLayer c99Arrow
c99Arrow.toInvariantLayer
```

So the invariant layer is no longer a one-chart construction inhabited only by
the Koru semantic carrier.  Two independently named charts can now be compared
through realizations and their descended quotient maps.

The next increment is compositional emission as a `GArrowFlowHom`: map Koru
wiring to C99 wiring and prove that emission preserves identity, composition,
coproducts, and iteration modulo target observation.  That increment is **not**
already here.  In particular, compilation-as-hom needs a syntactic Koru chart:
`koruSemanticArrow`'s homs are arbitrary semantic fuel functions, so there is
no general Koru syntax for the emitter to inspect.  Constructing that syntactic
Koru chart is the identified follow-up.

A second boundary is also explicit: `renderC99` currently renders `CStmt`
leaves and complete straight-line/loop statement programs.  It does not yet
compile every typed `CArrow` coproduct/feedback wiring tree into one flat C99
function.  The typed coproduct discipline is precisely what makes such a
compiler a nontrivial future realization rather than a fake tag-cell eta
assumption.

## Verification

- `lake build ISAR.C99Arrow`: exit 0, 2983 jobs.
- Full `lake build`: **exit 0, 3179 jobs**.
- `grep` for `sorry`/`axiom` in `src/ISAR/C99Arrow.lean`: no hits.
- No new axiom, no `sorry`, and no weakened eta or iteration law.
