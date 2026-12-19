---
type: frag
id: 0077
provenance: perplexity-computer
ts: 2026-12-19
tags: [isar, distinction, iob, immanent-isa, garrowflow, invariant-layer,
       nibble, multi-r, causal-cones, conservation, non-circular]
---

# 0077 — Non-circular `Distinction -> IOB -> ImmanentISA -> GArrowFlow -> InvariantLayer` chain

## What landed

Two new zero-Mathlib, zero-SKI Lean 4 modules wired into `src/ISAR.lean`:

* `src/ISAR/DistinctionIOB.lean` (zero imports):
  * `Distinction` (`void | mark`), `Distinction.flip`, `Distinction.flip_flip`;
  * `Nibble := Distinction × Distinction` with explicit bijection `toFin4` / `ofFin4` (`ofFin4_toFin4`, `toFin4_ofFin4`);
  * `IOBBase` (Identity, Operator, Body without any rewrite relation `R`) and inductive state closure `IOBClosure`;
  * canonical `Nibble.iob` with unitality (`iob_O_I_left`, `iob_O_I_right`) and involution (`iob_B_B`).
* `src/ISAR/ImmanentISA.lean` (imports only `DistinctionIOB`, `GArrowFlowCore`, `GArrowFree`, `GArrowInvariant`):
  * `ImmanentISA`: discrete, head-free, continuum-free `I + S + A` substrate (`Locus`, `State`, tagged `split`, relational adjacency `AdjRel`, no `arr`, no global clock/fuel, no baked-in `R`);
  * `ImmanentISA.toGArrowFlow`: proves every `ImmanentISA` projects directly to a full `GArrowFlow` (including Elgot iteration via inductive local reachability `AdjIter`), establishing `GArrowFlow` as a derivative directed-wiring view of `I + S + A`;
  * `freeArrow_to_immanentISA` and `freeArrow_factors_through_invariantLayer`: closes the non-circular chain from `GArrowFree.freeArrow` through `ImmanentISA.toGArrowFlow` into `ImmanentISA.InvariantLayer` (`G.quot`);
  * `multi_R_same_invariant_layer`, `gauge_invariance`, and the concrete pair-of-pairs witness (`nibble_machines_distinct`, `nibble_multi_R_same_invariant`) showing two provably distinct step machines on `Nibble` (`R_sync` vs `R_async`) collapse to the exact same `InvariantLayer` morphism;
  * `futureCone_monotone`: reflexive, transitive, monotonically shrinking discrete causal cones from adjacency `A` alone (zero continuum, zero axioms);
  * `conserved_along_causalReach` and `conservation_invariant_across_R`: conservation propagates along causal chains and is invariant under switching `R`-machines in the same `InvariantLayer` class.

## Verification & axiom audit

Compiled directly with `leanprover/lean4:v4.31.0` (`lean -o` across the 5-module DAG `DistinctionIOB`, `GArrowFlowCore`, `GArrowFree`, `GArrowInvariant`, `ImmanentISA`):

* Zero errors, zero warnings on both new modules, zero `sorry`.
* `#print axioms` audit confirms only standard Lean foundations (`propext`, `Quot.sound`), with `futureCone_monotone` and `conserved_along_causalReach` depending on zero axioms.
* Note: full `lake build` of the Mathlib-dependent modules (`Holonomic*`, `RischDE`, etc.) was not re-run in this sandbox; `src/ISAR.lean` only adds two additive imports with zero modifications to existing Lean modules.

## Honest boundary

This closes the structural and categorical chain (`Distinction -> IOB -> ImmanentISA -> GArrowFlow -> InvariantLayer`) with `R` strictly above the quotient. It does not claim to derive empirical physical constants from `∅` alone.
