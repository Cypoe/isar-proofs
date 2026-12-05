# GArrowFlow Handoff: Formalizing Koru & ISAR Staging via Generalized Arrows

**Branch:** `host-invariant-realization-pipeline`  
**Commit landed:** `4185c49467afdd9296f25a6c385c15e640e5aa28` (`src/ISAR/GArrowFlow.lean`)  
**Toolchain:** `leanprover/lean4:v4.31.0`

---

## 1. Architectural Decision: Closing the August Square via Generalized Arrows

### 1.1 Why Generalized Arrows (Megacz) over Free Monad + S4 + Distributive Laws

We evaluated two candidate formalizations for Koru and ISAR's host-independent realization pipeline:

- **Rejected — Free Monad + S4 Modal Logic + Beck Distributive Laws (`F G -> G F`):**
  - Davies & Pfenning's S4 modal type theory assumes *homogeneous* staging where guest code lives inside the host's value/type universe. Koru compiles to *heterogeneous* hosts (C99, Zig, C#, FASM) with distinct value universes and runtimes.
  - Beck distributive laws between monads frequently fail to exist (no-go theorems) and require heavy coherence axioms.
  - Koru's `tor` is a named, multi-exit continuation edge statically visible at both ends, not a value-returning Kleisli arrow `a -> F b`.

- **Adopted — Generalized Arrows (Adam Megacz) + Coproduct Choice + Elgot Iteration (`GArrowFlow`):**
  - Megacz proved an isomorphism between *heterogeneous* multi-level languages and Generalized Arrows by **dropping `arr : (a -> b) -> g a b`**. Stage `n` (the host) orchestrates and flattens expressions into a `GArrow`-polymorphic morphism targeting stage `n+1` (the guest) without embedding arbitrary host functions into the guest.
  - Enforces the same strict **adjacency boundary** as Brian Cantwell Smith's **3-Lisp reflective tower** (each level `n` can only observe, manipulate, or prove invariants about the adjacent level `n+1`, never collapsing into itself), except *heterogeneous* across levels and grounded at concrete target instances (`C99`, `FASM`, `ISK`, `InteractionNet`, etc.).
  - Extends Megacz's monoidal GArrows with:
    - **Coproduct choice (`sum`, `inl`, `inr`, `fanin`)** for Koru's multi-exit `KArm` / `tor` dispatch (`dispatchTag` / `dispatchBare`).
    - **Elgot feedback (`iter : Hom a (sum b a) -> Hom a b`)** for `KFlow.preLabel` + `KArmNode.jump` loops (`runK ... (.loop ...)`).

### 1.2 I, S, A in the Base — R Strictly Above the Quotient

This aligns directly with the ISA-Physics / Plex foundation (`ISAR_AXIOMS.md`, `ontology_vs_semantics.md`):

- **I (Identity):** `Obj` + `id : Hom a a` (lives at level `n`).
- **S (State):** Port carriers / environments (`KEnv`, `KResult`, wire state; lives at level `n`).
- **A (Adjacency):** Composable wiring `Hom a b`, `comp`, `fanin`, `iter` without `arr` (lives at level `n` — this *is* the GArrow structure).
- **R (Rule / Rewrite / Observation):** Degenerate at level `n`; sits **above the quotient** as `HomEq` or a realization functor `GArrowFlowHom : G_n -> G_{n+1}` between adjacent levels.

Forcing a concrete `R` (specifically SKI `IRed` / `ITerm`) into the base layer is what forced every hosted dialect to project through SKI.

### 1.3 Closing the August Square & Naming Correction

In the philosophy (`ISAR_AXIOMS.md` Axioms 5–6, `ontology_vs_semantics.md`), **`InvariantLayer` is representation-free** — defined by its universal property:
- **Wiring / syntax side (I, S, A before choosing `R`):** the **initial / free `GArrowFlow`** (pure adjacency/composition with no `arr` and no baked-in rewrite rules).
- **Observation / quotient side (after choosing `O`):** the **terminal object** in the category of admissible views over `O` (`substrateKernel_terminal` in `KernelCategory.lean`).

In the current Lean code, the right side of the August square (`ObservationRegime -> QuotientMap -> CoGen/Realize`) is already built.  The former corner anchor has been demoted: `src/ISAR/ISKQuotient.lean` defines `ISKQuotient := Quotient operEqSetoid` over `ISKSubtype`, while `src/ISAR/GArrowInvariant.lean` frames the representation-free invariant layer as the exact `GArrowFlow` hom-quotient.

**Naming & demotion target:**
1. **Do NOT delete `ObservationRegime.lean`, `QuotientMap`, or `CoGen.lean`** — `ObservationRegime P` is the closed-program (0-morphism) slice of `O`, and `GArrowFlow` is its compositional (I, S, A) lift.
2. **Demote `ISKSubtype / OperEq` to an `R`-chart (`ISKQuotient` / `ISKRealization`)** — one coordinate chart among peers, not the definition of `InvariantLayer`.
3. **Reserve `InvariantLayer` for the representation-free universal property** (the free `GArrowFlow` / terminal quotient over `O`), inhabited by genuinely distinct operational models (`ISK/OperEq`, `DegenerateNet/NetJoin`, `KFlow/FuelHom`, `C99`).

---

## 2. File-by-File Map on `host-invariant-realization-pipeline`

| File | Current Role | Target Role / Relationship to `GArrowFlow` |
| :--- | :--- | :--- |
| `src/ISAR/ISKQuotient.lean` | Defines `ISKSubtype`, `OperEq`, `ISKQuotient := Quotient operEqSetoid`, `app` congruence, `cd_loop_fuel`. | The demoted ISK `R`-chart. Keep all existing confluence and `LinearIKTerm` proofs intact as proofs about the SKI coordinate chart, not as the universal ground. |
| `src/ISAR/DialectKernel.lean` | Legacy `Dialect` structure still hard-wired to `encode : Object -> ISKSubtype` and `decode : ISKQuotient -> Obs`. | Legacy SKI-transit layer; do not route new Koru/target realizations through `ISKSubtype` unless explicitly building an SKI backend. |
| `src/ISAR/ObservationRegime.lean` | Decision 068: parameterized `ObservationRegime P` and `QuotientMap P R Q S` away from `ISKSubtype`, operating on closed terms `P : Type`. | Keep intact as the closed-program slice of `O`. `GArrowFlow` is its compositional (I, S, A) categorical lift (`Hom a b` modulo `HomEq`); `GArrowFlowHom` is the compositional lift of `QuotientMap`. |
| `src/ISAR/KernelCategory.lean` | `Kernel P R` and per-regime `substrateKernel_terminal` theorem. | Terminality stays per-regime; `GArrowFlowHom` handles cross-regime realization without requiring a global `decode : Carrier -> P` for irreversible emissions (`KBackend.emit`). |
| `src/ISAR/InteractionNet.lean` | Interaction net operational model (`DegenerateNet` / `NetJoin`). | Second genuinely non-SKI coordinate chart inhabiting `O` alongside `ISK/OperEq` and `KFlow/FuelHom`. |
| `src/ISAR/FlowView.lean` | Tagged-tree codec `encProg`/`decProg : KProg <-> TTerm` with round-trip proof. Explicitly defers ISK-level semantic congruence. | Remains the wire/codec layer (`KEncoding KProg`). `GArrowFlow` sidesteps the need to write a `runK` interpreter inside SKI in order to prove backend soundness. |
| `src/ISAR/FlowDialect.lean` | Reference `runK` evaluator (`KVal`, `KExpr`, `KArm`, `KFlow`, `KCallable`, `KProg`, `KOutcome`, `KResult`, `KOracle`) + `runK_mono` + fixtures (`kArith`, `kCount`). | Directly lifted into `koruSemanticArrow : GArrowFlow` via `FuelHom`, reusing `runK_mono` for `denoteInvoke`, `denoteFlow`, `denoteFlowStep`, and `denoteFlowLoop`. |
| `src/ISAR/KoruDialect.lean` | `KoruLayers` (`KEncoding`, `KGrammar`/`wfProg`, `KSurface`, `KBackend`/`emitC99`) and `SelfHosting` / `SelfHostingC99` Futamura fixpoint propositions. | `emitC99` currently handles only `[("main", .bare e)]`. Extending `emitC99` to full `KFlow`s can be factored as a `GArrowFlowHom` into a `c99Arrow : GArrowFlow` (sequential statements, `switch`/`if-else`, `while`/`goto`), proving soundness per combinator (`comp`, `fanin`, `iter`). |
| `src/ISAR/GArrowFlowCore.lean` / `src/ISAR/GArrowFlow.lean` | The chart-independent core defines only `GArrowFlow`, `GArrowFlowHom`, and the exact quotient interface machinery. `GArrowFlow.lean` imports the core and owns the fuel-monotone semantic carrier (`FuelHom`, `koruSemanticArrow`) plus the Koru `runK` denotations (`denoteInvoke`, `denoteFlow`, `denoteFlowStep`, `denoteFlowLoop`, `denoteInvoke_kArith`). | Compiled and imported; the core split is what makes `GArrowInvariant.lean` independent of chart-specific carriers and realizations. |
| `src/ISAR.lean` | Root import list for the Lean library. | Needs `import ISAR.GArrowFlow` once `lake build ISAR.GArrowFlow` passes cleanly. |

---

## 3. Concrete Tasks for Local Agent

### Task 1: Compile & fix `src/ISAR/GArrowFlow.lean`
- Checkout `host-invariant-realization-pipeline` and run `lake build ISAR.GArrowFlow` under `leanprover/lean4:v4.31.0`.
- Fix any Lean 4.31 tactic/`simp`/elaboration issues in:
  - `koruSemanticArrow` (`comp_id_left`, `comp_id_right`, `comp_assoc`, `comp_congr`, `fanin_inl`, `fanin_inr`)
  - `fuelIterGo_mono`
  - `denoteFlowStep`
  - `denoteInvoke_kArith`
- Verify **zero `sorry`s** and **zero new axioms**.

### Task 2: Wire into `src/ISAR.lean`
- Add `import ISAR.GArrowFlow` to `src/ISAR.lean` (alongside `ISAR.FlowDialect` / `ISAR.KoruDialect`).
- Run a full `lake build` and confirm no regressions across existing modules.

### Task 3: Discharge Loop Adequacy (`denoteFlowLoop` <-> `runK ... .loop`)
- Prove that `denoteFlowLoop g o fl env` (defined as `koruSemanticArrow.iter (denoteFlowStep g o fl env)`) is `FuelHom.equiv` to:
  ```lean
  fun fuel hargs => asKResult (runK g o fuel (.loop fl env hargs))
  ```
- Note on fuel accounting: `denoteFlowStep` evaluates both `.invoke fl.head.1` and `.dispatchTag`/`.dispatchBare` at the same `fuel` parameter, while `runK` spends 1 fuel per `.loop` step; use `FuelHom.mono_le` / `runK_mono` in both directions of `FuelHom.equiv` (`∃ k, ...`).
- Add a `kCount` fixture check exercising `#label` / `@jump` iteration through `denoteFlowLoop`.

### Task 4: Close the August Square (Naming & Multi-Chart Realizations)
- **Demote ISK naming (staged refactor — avoid breaking downstream imports in one shot):**
  - `ISKQuotient` is now the explicit name for `Quotient operEqSetoid`; there is no compatibility alias.
  - The representation-free invariant-layer name is now the exact quotient interface `GArrowFlow.InvariantLayer` in `GArrowInvariant.lean`; its dependency cone is `GArrowFlowCore`, not `ITerm` / `ISKSubtype` or any other chart.
- **Extend `GArrowFlowHom`:**
  - Add choice and iteration preservation laws (`map_sum`, `map_fanin`, `map_iter`) once the object-mapping convention is settled.
- **Exhibit multiple coordinate charts inhabiting the same interface:**
  1. `koruSemanticArrow` (`KFlow / FuelHom`) — fuel-monotone semantic carrier in `GArrowFlow.lean`, together with the Koru `runK` realization machinery.
  2. `c99Arrow` (starting with `KoruDialect.renderCExpr`, then `fanin` -> `if`/`switch` and `iter` -> `while`/`goto`) with `emitC99` as a `GArrowFlowHom`.
  3. `ISKSubtype / operEqRegime` as a degenerate single-object `GArrow` chart (`Obj = Unit`, `Hom () () = ISKSubtype`).
  4. `DegenerateNet / NetJoin` (`InteractionNet.lean`) as a non-SKI operational witness alongside `ISK` and `KFlow`.

---

## 4. Execution Status (post-handoff, this branch)

### Tasks 1–3 — DONE

- **Task 1 (compile & fix):** done. `GArrowFlow` needed `Obj : Type 1` (structure at `Type 2`) so `koruSemanticArrow` can take `Obj := Type`; `comp_congr` needed `.run`-projection reduction before `rw`; `denoteFlowStep.mono` mirrors `runK_mono`'s `rw`-style.
- **Task 2 (import):** done — `import ISAR.GArrowFlow` in `src/ISAR.lean`.
- **Task 3 (loop adequacy):** done **stronger than asked** — `denoteFlowLoop_eq` is *pointwise* in fuel (not just `FuelHom.equiv`): the `iter`/`fuelIterGo` recursion and `runK`'s `.loop` unfold to the same match tree, `inl`/`inr` exactly where `runK` has `.result`/the recursive loop call. `denoteFlowLoop_adequacy` is the one-line `FuelHom.equiv` corollary.

### Task 4 — PARTIALLY DONE; item 3 REFUTED BY THEOREM

- **`GArrowFlowHom` extended** — not with naive `map_sum`, but with the correct coproduct-comparison-iso shape (`sumInv`/`sumInv_left`/`sumInv_right` + `map_iter`), from which `map_inl`/`map_inr`/`map_fanin` are *derived theorems*, avoiding all `Eq.rec`/cast hell. `GArrowFlowHom` is now a genuine category (`id`/`comp`).
- **`GArrowFlow` spec hardened** — `fanin_congr`/`fanin_eta` + Elgot laws `iter_congr`/`iter_unfold`/`iter_natural` (all proved for `koruSemanticArrow`), closing the "charts can fake `iter`" leak. `GArrowFlow.quot` (exact quotient by `HomEq`) + `toQuot`/`factorQuot`/`factorQuot_comm`/`factorQuot_uniq` — the universal property machinery.
- **Item 3 — `ISKSubtype/operEqRegime` as degenerate single-object chart: REFUTED BY THEOREM, do not re-attempt.** Three independent formal obstructions, all proved in this branch:
  1. `operEq_comp_id_left_fails` (`GArrowISK.lean`): categorical left identity *provably fails* under `OperEq` — `(B I) I` reduces to the stuck normal form `S(KI) I`, unjoinable with `I`. Joinability is too intensional to be any categorical `HomEq`.
  2. `applicative_strictly_coarser` (`GArrowISK.lean`): `SKK` and `I` are applicatively equal but not joinable — so no extensional chart can satisfy `map_congr` into `Quotient operEqSetoid` either. The intensional layer is disqualified as universal realization target *twice independently*.
  3. Coproducts cannot exist in untyped SKI: single-object coproducts collapse (`inl = inr` forces all homs equal via fanin-beta); Church-encoded coproducts satisfy beta but fail `fanin_eta` off-image. The computation/control-flow split is real mathematical structure — coproduct+iter belongs to the Koru layer, not the SKI fragment.
- **What exists instead** (the correct shape, per the theorems):
  - `GArrowISK.lean` — the *applicative category* of ISK (composition `B = S(KS)K` in pure SKI, all laws under `AppEq`), deliberately not a `GArrowFlow`.
  - `ExtLayer.lean` — `Quotient appEqSetoid`; composition descends, category laws as quotient equalities; `extCollapse : ISKQuotient → ExtLayer` surjective and *provably strict* (`extCollapse_strict`, `extCollapse_not_injective`). `no_extLayer_raw_application`: application provably cannot descend — one-level applicative equality is not a congruence (`K(SKK)` vs `K(I)` counterexample).
  - `ObsLayer.lean` — `CtxEq` (contextual convergence equivalence) *is* a congruence by construction; `ObsLayer.ap` descends — the exact operation impossible in `ExtLayer`. `obsCollapse : ISKQuotient → ObsLayer` surjective. Representation-free in form: quantifies only over contexts + observations, the `ObservationRegime` shape. Category laws and `SKK ~ctx I` are named conjectures (CIU/fundamental-lemma territory), no sorry.
- **Remaining of Task 4:** `c99Arrow` chart (item 2) untouched; `DegenerateNet/NetJoin` realization into the observational structure (item 4) is the next major proof — the substitution-splicing commutation theorem is its load-bearing lemma.  The ISK renaming/demotion is now landed: the chart quotient is `ISKQuotient`, and `GArrowInvariant.lean` names the representation-free quotient interface `GArrowFlow.InvariantLayer`.

**Future agents: read `GArrowISK.lean`/`ExtLayer.lean`/`ObsLayer.lean` and frags 0068–0070 before touching Task 4. The single-object ISK chart is not "unimplemented" — it is impossible, and the impossibility is a theorem in this repo.**

---

## 5. Closure: the compiler-correctness boundary is deliberate (decision recorded)

The emitC99-as-`GArrowFlowHom` program was executed through stage 2 and **stopped by decision, not by failure** (frag 0076):

- Stage 1 (`KoruSynArrow`, frag 0075): syntactic Koru chart — leaves are opaque `runK` tasks, `#label` loops exposed as wiring-level `iter` with pointwise adequacy. Landed, green.
- Stage 2 (`KoruC99Compile`, frag 0076): scalar codec (type-celled static layout, tag table, round-trip evidence), trap semantics, total compilation with compile-time inlining, fixture evidence (`kArith` → 20, `kCount` → 7, with the count case disclosed as compile-time partial evaluation of the finite-oracle idiom). Landed, green.
- **The unconditional `koruC99Hom` was not built, and that is the correct end state.** `map_congr` is isolated as `KoruC99MapCongrObligation`: it is not an implementation detail but full compiler correctness itself — opening leaf interiors (guards, payload binding, scan-order fallthrough, skip/done/refusal as generated code) is a mini-CompCert project, re-implementing Koru's runtime semantics as verified code generation.
- **Decision: the Lean side is frozen as the executable specification and differential oracle for `ccomp`.** `FlowDialect.runK`, `GArrowFlow`, `c99Arrow`, the scalar codec, and the `KoruC99MapCongrObligation` are the formal reference semantics and representation contract. Interior compilation is NOT the plan; if a future agent considers it, the correct question is "do we want a verified compiler in Lean" — a project-direction decision, not a task to pick up by inertia.
