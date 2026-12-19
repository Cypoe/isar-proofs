import ISAR.DistinctionIOB
import ISAR.GArrowFlowCore
import ISAR.GArrowFree
import ISAR.GArrowInvariant

/-!
# ImmanentISA — The Non-Circular `Distinction -> IOB -> ISA | R -> GArrowFlow -> InvariantLayer` Chain

This module connects the zero-import `DistinctionIOB` base to the zero-import
`GArrowFlowCore` / `GArrowFree` / `GArrowInvariant` layer without touching
`ISKQuotient`, `ITerm`, `Koru`, or `C99`.

## What Is Proved (Zero `sorry`, Zero Extra Axioms)

1. **Derivative View (`ImmanentISA.toGArrowFlow`)**:
   Any discrete, head-free, continuum-free `I + S + A` relational substrate
   projects directly to a full `GArrowFlow` (category + coproduct choice +
   Elgot iteration via inductive local reachability `AdjIter`), with no `arr`,
   no global clock/fuel, and no baked-in rewrite rule `R`.

2. **Full Chain Factorization (`freeArrow_to_immanentISA`, `freeArrow_factors_through_invariantLayer`)**:
   Every signature interpretation of initial wiring (`GArrowFree.freeArrow S`)
   into `M.toGArrowFlow` factors uniquely through `M.InvariantLayer`, closing
   the non-circular chain from `Distinction`/`IOB` through `ImmanentISA` and
   `GArrowFlow` to the exact `InvariantLayer` quotient.

3. **Multi-`R` Hosting & Gauge Invariance (`multi_R_same_invariant_layer`, `gauge_invariance`,
   `nibble_machines_distinct`, `nibble_multi_R_same_invariant`)**:
   Two genuinely distinct local rewrite machines (`R_sync` vs `R_async`, proved
   non-equal as step relations on the `Nibble` pair-of-pairs carrier) collapse
   to the exact same morphism in `InvariantLayer`.

4. **Discrete Causal Cones Without a Continuum (`futureCone_monotone`)**:
   Adjacency `A` alone induces a reflexive, transitive causal preorder whose
   future cones shrink monotonically along every causal trajectory.

5. **Machine-Independent Conservation (`conserved_along_causalReach`,
   `conservation_invariant_across_R`)**:
   Any quantity conserved by local adjacency propagates along all causal chains
   and is invariant under switching between `R`-machines in the same
   `InvariantLayer` class.
-/

namespace ISAR

/-! ## 1. The Immanent `I + S + A` Substrate -/

/-- A discrete, head-free, continuum-free `I + S + A` substrate.
    - `I` (`Locus`): distinguishable identities/loci, closed under binary distinction `split`.
    - `S` (`State`): local state space at each locus, with disjoint tagged sums at `split`.
    - `A` (local relational adjacency `State a → State b → Prop`): no external evaluator,
      no global clock/fuel, no `arr`, and no privileged rewrite rule `R`. -/
structure ImmanentISA : Type 2 where
  Locus : Type 1
  State : Locus → Type
  split : Locus → Locus → Locus
  splitEquiv : ∀ a b, State (split a b) → Sum (State a) (State b)
  splitInv   : ∀ a b, Sum (State a) (State b) → State (split a b)
  split_left_inv  : ∀ a b s, splitInv a b (splitEquiv a b s) = s
  split_right_inv : ∀ a b s, splitEquiv a b (splitInv a b s) = s

/-- Local relational adjacency between two loci in an `ImmanentISA` substrate. -/
def AdjRel (S : ImmanentISA) (a b : S.Locus) : Type :=
  S.State a → S.State b → Prop

/-- Observational equivalence of two adjacency relations: exact relational agreement. -/
def AdjRelEq {S : ImmanentISA} {a b : S.Locus} (R1 R2 : AdjRel S a b) : Prop :=
  ∀ x y, R1 x y ↔ R2 x y

theorem adjRelEq_equiv (S : ImmanentISA) (a b : S.Locus) :
    Equivalence (@AdjRelEq S a b) where
  refl _ _ _ := Iff.rfl
  symm h x y := (h x y).symm
  trans h1 h2 x y := (h1 x y).trans (h2 x y)

/-- Identity adjacency (`I`): diagonal relation. -/
def adjId (S : ImmanentISA) {a : S.Locus} : AdjRel S a a :=
  fun x y => x = y

/-- Adjacency composition (`A`): local relational contraction (no external head). -/
def adjComp {S : ImmanentISA} {a b c : S.Locus}
    (R1 : AdjRel S a b) (R2 : AdjRel S b c) : AdjRel S a c :=
  fun x z => ∃ y, R1 x y ∧ R2 y z

/-- Left and right injections into a distinguished `split` locus. -/
def adjInl (S : ImmanentISA) {a b : S.Locus} : AdjRel S a (S.split a b) :=
  fun x s => s = S.splitInv a b (Sum.inl x)

def adjInr (S : ImmanentISA) {a b : S.Locus} : AdjRel S b (S.split a b) :=
  fun y s => s = S.splitInv a b (Sum.inr y)

/-- Distinction dispatch (`fanin`) across a `split` locus. -/
def adjFanin {S : ImmanentISA} {a b c : S.Locus}
    (f : AdjRel S a c) (g : AdjRel S b c) : AdjRel S (S.split a b) c :=
  fun s z =>
    match S.splitEquiv a b s with
    | Sum.inl x => f x z
    | Sum.inr y => g y z

/-- Immanent feedback closure (`iter`) via inductive local causal reachability.
    No global clock or fuel bound is postulated. -/
inductive AdjIter {S : ImmanentISA} {a b : S.Locus}
    (f : AdjRel S a (S.split b a)) : S.State a → S.State b → Prop where
  | exit {x : S.State a} {y : S.State b} :
      f x (S.splitInv b a (Sum.inl y)) → AdjIter f x y
  | step {x x' : S.State a} {y : S.State b} :
      f x (S.splitInv b a (Sum.inr x')) → AdjIter f x' y → AdjIter f x y

theorem adjIter_congr {S : ImmanentISA} {a b : S.Locus}
    {f g : AdjRel S a (S.split b a)} (h : AdjRelEq f g) :
    AdjRelEq (AdjIter f) (AdjIter g) := by
  intro x y
  constructor
  · intro hf
    induction hf with
    | exit hfx => exact AdjIter.exit ((h _ _).mp hfx)
    | step hfx _ ih => exact AdjIter.step ((h _ _).mp hfx) ih
  · intro hg
    induction hg with
    | exit hgx => exact AdjIter.exit ((h _ _).mpr hgx)
    | step hgx _ ih => exact AdjIter.step ((h _ _).mpr hgx) ih

theorem adjIter_unfold {S : ImmanentISA} {a b : S.Locus}
    (f : AdjRel S a (S.split b a)) :
    AdjRelEq (AdjIter f) (adjComp f (adjFanin (adjId S) (AdjIter f))) := by
  intro x y
  constructor
  · intro hf
    cases hf with
    | exit hfx =>
      refine ⟨S.splitInv b a (Sum.inl y), hfx, ?_⟩
      simp [adjFanin, adjId, S.split_right_inv]
    | step hfx hrest =>
      rename_i x'
      refine ⟨S.splitInv b a (Sum.inr x'), hfx, ?_⟩
      simp [adjFanin, S.split_right_inv]
      exact hrest
  · rintro ⟨s, hfx, hfan⟩
    have hs : s = S.splitInv b a (S.splitEquiv b a s) := (S.split_left_inv b a s).symm
    cases heq : S.splitEquiv b a s with
    | inl y' =>
      simp [adjFanin, adjId, heq] at hfan
      subst hfan
      rw [hs, heq] at hfx
      exact AdjIter.exit hfx
    | inr x' =>
      simp [adjFanin, heq] at hfan
      rw [hs, heq] at hfx
      exact AdjIter.step hfx hfan

theorem adjIter_natural {S : ImmanentISA} {a b c : S.Locus}
    (f : AdjRel S a (S.split b a)) (g : AdjRel S b c) :
    AdjRelEq
      (adjComp (AdjIter f) g)
      (AdjIter (adjComp f (adjFanin (adjComp g (adjInl S)) (adjInr S)))) := by
  intro x z
  constructor
  · rintro ⟨y, hf, hgy⟩
    induction hf with
    | exit hfx =>
      apply AdjIter.exit
      refine ⟨S.splitInv b a (Sum.inl _), hfx, ?_⟩
      simp [adjFanin, adjComp, adjInl, S.split_right_inv]
      exact ⟨_, hgy, rfl⟩
    | @step x0 x1 _ hfx _ ih =>
      apply AdjIter.step (x' := x1)
      · refine ⟨S.splitInv b a (Sum.inr x1), hfx, ?_⟩
        simp [adjFanin, adjInr, S.split_right_inv]
      · exact ih hgy
  · intro h
    induction h with
    | @exit x0 z0 hstep =>
      rcases hstep with ⟨s, hfx, hfan⟩
      have hs : s = S.splitInv b a (S.splitEquiv b a s) := (S.split_left_inv b a s).symm
      cases heq : S.splitEquiv b a s with
      | inl y =>
        simp [adjFanin, adjComp, adjInl, heq] at hfan
        rcases hfan with ⟨y', hgy, hinj⟩
        have hsum : Sum.inl z0 = (Sum.inl y' : Sum (S.State c) (S.State a)) := by
          have := congrArg (S.splitEquiv c a) hinj
          simpa [S.split_right_inv] using this
        cases hsum
        rw [hs, heq] at hfx
        exact ⟨y, AdjIter.exit hfx, hgy⟩
      | inr x' =>
        simp [adjFanin, adjInr, heq] at hfan
        have hsum : Sum.inl z0 = (Sum.inr x' : Sum (S.State c) (S.State a)) := by
          have := congrArg (S.splitEquiv c a) hfan
          simp [S.split_right_inv] at this
        cases hsum
    | @step x0 x1 z0 hstep _ ih =>
      rcases hstep with ⟨s, hfx, hfan⟩
      have hs : s = S.splitInv b a (S.splitEquiv b a s) := (S.split_left_inv b a s).symm
      cases heq : S.splitEquiv b a s with
      | inl y =>
        simp [adjFanin, adjComp, adjInl, heq] at hfan
        rcases hfan with ⟨y', _, hinj⟩
        have hsum : Sum.inr x1 = (Sum.inl y' : Sum (S.State c) (S.State a)) := by
          have := congrArg (S.splitEquiv c a) hinj
          simp [S.split_right_inv] at this
        cases hsum
      | inr x' =>
        simp [adjFanin, adjInr, heq] at hfan
        have hsum : Sum.inr x1 = (Sum.inr x' : Sum (S.State c) (S.State a)) := by
          have := congrArg (S.splitEquiv c a) hfan
          simpa [S.split_right_inv] using this
        cases hsum
        rw [hs, heq] at hfx
        rcases ih with ⟨y, hrest, hgy⟩
        exact ⟨y, AdjIter.step hfx hrest, hgy⟩

/-! ## Theorem 1: `GArrowFlow` Is a Derivative View of `ImmanentISA` -/

/-- Projection functor from any immanent `I + S + A` substrate to `GArrowFlow`. -/
def ImmanentISA.toGArrowFlow (S : ImmanentISA) : GArrowFlow where
  Obj      := S.Locus
  Hom      := AdjRel S
  HomEq    := @AdjRelEq S
  is_equiv := fun {a b} => adjRelEq_equiv S a b
  id       := @adjId S
  comp     := @adjComp S
  sum      := S.split
  inl      := @adjInl S
  inr      := @adjInr S
  fanin    := @adjFanin S
  iter     := @AdjIter S
  comp_id_left := by
    intro a b f x y
    simp [adjComp, adjId]
  comp_id_right := by
    intro a b f x y
    simp [adjComp, adjId]
  comp_assoc := by
    intro a b c d f g h x w
    constructor
    · rintro ⟨z, ⟨y, h1, h2⟩, h3⟩; exact ⟨y, h1, z, h2, h3⟩
    · rintro ⟨y, h1, z, h2, h3⟩; exact ⟨z, ⟨y, h1, h2⟩, h3⟩
  comp_congr := by
    intro a b c f1 f2 g1 g2 hf hg x z
    constructor
    · rintro ⟨y, h1, h2⟩; exact ⟨y, (hf _ _).mp h1, (hg _ _).mp h2⟩
    · rintro ⟨y, h1, h2⟩; exact ⟨y, (hf _ _).mpr h1, (hg _ _).mpr h2⟩
  fanin_inl := by
    intro a b c f g x z
    simp [adjComp, adjInl, adjFanin, S.split_right_inv]
  fanin_inr := by
    intro a b c f g y z
    simp [adjComp, adjInr, adjFanin, S.split_right_inv]
  fanin_congr := by
    intro a b c f1 f2 g1 g2 hf hg s z
    simp only [adjFanin]
    cases S.splitEquiv a b s with
    | inl x => exact hf x z
    | inr y => exact hg y z
  fanin_eta := by
    intro a b c h s z
    simp only [adjFanin, adjComp, adjInl, adjInr]
    have hs : s = S.splitInv a b (S.splitEquiv a b s) := (S.split_left_inv a b s).symm
    cases heq : S.splitEquiv a b s with
    | inl x =>
      simp only []
      rw [← heq, ← hs]
      simp
    | inr y =>
      simp only []
      rw [← heq, ← hs]
      simp
  iter_congr := @adjIter_congr S
  iter_unfold := @adjIter_unfold S
  iter_natural := @adjIter_natural S

/-- The representation-free `InvariantLayer` directly on an `ImmanentISA` substrate:
    the exact quotient of its derivative `GArrowFlow` view. -/
abbrev ImmanentISA.InvariantLayer (S : ImmanentISA) : GArrowFlow :=
  S.toGArrowFlow.InvariantLayer

theorem ImmanentISA.invariantLayer_exact (S : ImmanentISA) :
    S.InvariantLayer.IsExact :=
  GArrowFlow.quot_exact S.toGArrowFlow

/-! ## Theorem 2: Non-Circular Factorization From `GArrowFree` Into `ImmanentISA.InvariantLayer` -/

/-- Any signature interpretation into an `ImmanentISA` substrate induces a
    structure-preserving realization out of `GArrowFree.freeArrow Sig`. -/
def freeArrow_to_immanentISA {Sig : GArrowSig} (M : ImmanentISA)
    (objI : Sig.ObjT → M.Locus)
    (leafI : ∀ {a b}, Sig.Leaf a b → AdjRel M (objI a) (objI b)) :
    GArrowFlowHom (GArrowFree.freeArrow Sig) M.toGArrowFlow :=
  GArrowFree.freeInterp (G := M.toGArrowFlow) objI leafI

/-- Composing with the exact quotient yields a realization into `M.InvariantLayer`
    that factors uniquely through `(GArrowFree.freeArrow Sig).InvariantLayer`. -/
def freeArrow_to_immanentISA_invariant {Sig : GArrowSig} (M : ImmanentISA)
    (objI : Sig.ObjT → M.Locus)
    (leafI : ∀ {a b}, Sig.Leaf a b → AdjRel M (objI a) (objI b)) :
    GArrowFlowHom (GArrowFree.freeArrow Sig).InvariantLayer M.InvariantLayer :=
  GArrowFlowHom.mapInvariantLayer (freeArrow_to_immanentISA M objI leafI)

theorem freeArrow_factors_through_invariantLayer {Sig : GArrowSig} (M : ImmanentISA)
    (objI : Sig.ObjT → M.Locus)
    (leafI : ∀ {a b}, Sig.Leaf a b → AdjRel M (objI a) (objI b))
    {a b : GArrowFree.FreeObj1 Sig} (f : (GArrowFree.freeArrow Sig).Hom a b) :
    (factorInvariantLayer
      (GArrowFlowHom.comp (freeArrow_to_immanentISA M objI leafI) M.toGArrowFlow.toInvariantLayer)
      M.invariantLayer_exact).mapHom
        ((GArrowFree.freeArrow Sig).toInvariantLayer.mapHom f) =
      M.toGArrowFlow.toInvariantLayer.mapHom
        ((freeArrow_to_immanentISA M objI leafI).mapHom f) :=
  rfl

/-! ## Theorem 3: Multi-`R` Hosting & Gauge Invariance Above the Quotient -/

/-- A local rewrite machine `R` over loci `a, b` in an `ImmanentISA` substrate:
    a single-step transition relation `step` together with its observable boundary
    behavior `obs`. -/
structure LocalMachine (S : ImmanentISA) (a b : S.Locus) where
  step : S.State a → S.State b → Prop
  obs  : AdjRel S a b

/-- Two different local machines `R1` and `R2` with observationally equivalent
    boundary adjacency collapse to the exact same morphism in `InvariantLayer`. -/
theorem multi_R_same_invariant_layer (S : ImmanentISA) {a b : S.Locus}
    (R1 R2 : LocalMachine S a b)
    (h : AdjRelEq R1.obs R2.obs) :
    S.toGArrowFlow.toInvariantLayer.mapHom R1.obs =
      S.toGArrowFlow.toInvariantLayer.mapHom R2.obs := by
  exact Quot.sound h

/-- Gauge invariance: every observable on `InvariantLayer` is strictly invariant
    under switching between observationally equivalent `R`-machines. -/
theorem gauge_invariance (S : ImmanentISA) {a b : S.Locus} {α : Type}
    (O : S.InvariantLayer.Hom a b → α)
    (R1 R2 : LocalMachine S a b)
    (h : AdjRelEq R1.obs R2.obs) :
    O (S.toGArrowFlow.toInvariantLayer.mapHom R1.obs) =
      O (S.toGArrowFlow.toInvariantLayer.mapHom R2.obs) := by
  rw [multi_R_same_invariant_layer S R1 R2 h]

/-! ### Concrete Witness Built From `DistinctionIOB.Nibble` -/

/-- Canonical discrete `ImmanentISA` substrate over types (hosting `Distinction`,
    `Nibble`, and arbitrary `IOBClosure` subtypes without any continuum). -/
def DiscreteISA : ImmanentISA where
  Locus           := Type
  State           := fun T => T
  split           := Sum
  splitEquiv      := fun _ _ s => s
  splitInv        := fun _ _ s => s
  split_left_inv  := fun _ _ _ => rfl
  split_right_inv := fun _ _ _ => rfl

/-- Machine `R_sync`: a synchronous 1-step cyclic transition on `Nibble`
    (`x ↦ x + 2 mod 4` under `Nibble.toFin4`). -/
def R_sync : LocalMachine DiscreteISA Nibble Nibble where
  step := fun x y => (Nibble.toFin4 y).val = ((Nibble.toFin4 x).val + 2) % 4
  obs  := fun x y => (Nibble.toFin4 y).val = ((Nibble.toFin4 x).val + 2) % 4

/-- Machine `R_async`: an asynchronous local rewrite machine whose primitive step
    advances by `+1 mod 4` on `Nibble`, and whose 2-hop composition `adjComp step step`
    realizes the exact same boundary relation. -/
def R_async_step : AdjRel DiscreteISA Nibble Nibble :=
  fun x y => (Nibble.toFin4 y).val = ((Nibble.toFin4 x).val + 1) % 4

def R_async : LocalMachine DiscreteISA Nibble Nibble where
  step := R_async_step
  obs  := adjComp R_async_step R_async_step

/-- Proof that `R_sync` and `R_async` are genuinely distinct step machines on `Nibble`. -/
theorem nibble_machines_distinct : R_sync.step ≠ R_async.step := by
  intro heq
  have h02 : R_sync.step (.void, .void) (.mark, .void) := by
    simp [R_sync, Nibble.toFin4]
  rw [heq] at h02
  simp [R_async, R_async_step, Nibble.toFin4] at h02

/-- Yet `R_sync` and `R_async` collapse to the exact same morphism in `InvariantLayer`. -/
theorem nibble_multi_R_same_invariant :
    DiscreteISA.toGArrowFlow.toInvariantLayer.mapHom R_sync.obs =
      DiscreteISA.toGArrowFlow.toInvariantLayer.mapHom R_async.obs := by
  apply multi_R_same_invariant_layer
  intro x y
  simp only [R_sync, R_async, R_async_step, adjComp]
  constructor
  · intro h
    let k : Fin 4 := ⟨((Nibble.toFin4 x).val + 1) % 4, Nat.mod_lt _ (by decide)⟩
    refine ⟨Nibble.ofFin4 k, ?_, ?_⟩
    · simp [Nibble.toFin4_ofFin4, k]
    · simp [Nibble.toFin4_ofFin4, k]
      omega
  · rintro ⟨m, hm1, hm2⟩
    omega

/-! ## Theorem 4: Discrete Causal Cones Directly From Adjacency `A` (No Continuum) -/

/-- Causal reachability induced purely by local adjacency `A` on a locus `a`. -/
inductive CausalReach {S : ImmanentISA} {a : S.Locus} (A : AdjRel S a a) :
    S.State a → S.State a → Prop where
  | refl (x : S.State a) : CausalReach A x x
  | step {x y z : S.State a} : A x y → CausalReach A y z → CausalReach A x z

theorem causalReach_trans {S : ImmanentISA} {a : S.Locus} {A : AdjRel S a a}
    {x y z : S.State a} (h1 : CausalReach A x y) (h2 : CausalReach A y z) :
    CausalReach A x z := by
  induction h1 with
  | refl _ => exact h2
  | step hxy _ ih => exact CausalReach.step hxy (ih h2)

/-- The discrete future causal cone of state `x` under adjacency `A`. -/
def FutureCone {S : ImmanentISA} {a : S.Locus} (A : AdjRel S a a) (x : S.State a) :
    S.State a → Prop :=
  fun y => CausalReach A x y

/-- Future causal cone monotonicity: moving causally from `x` to `y` strictly
    narrows (never expands) the reachable future cone. Zero manifold required. -/
theorem futureCone_monotone {S : ImmanentISA} {a : S.Locus} (A : AdjRel S a a)
    {x y z : S.State a} (hxy : CausalReach A x y) (hyz : FutureCone A y z) :
    FutureCone A x z :=
  causalReach_trans hxy hyz

/-! ## Theorem 5: Machine-Independent Conservation Laws From Quotient Invariance -/

/-- A quantity `Q : S.State a → α` is conserved by local adjacency `A` if every
    `A`-connected pair preserves `Q`. -/
def ConservedBy {S : ImmanentISA} {a : S.Locus} {α : Type}
    (Q : S.State a → α) (A : AdjRel S a a) : Prop :=
  ∀ x y, A x y → Q x = Q y

/-- Conservation propagates automatically across all causal chains (`CausalReach`). -/
theorem conserved_along_causalReach {S : ImmanentISA} {a : S.Locus} {α : Type}
    (Q : S.State a → α) (A : AdjRel S a a)
    (hQ : ConservedBy Q A) {x y : S.State a} (h : CausalReach A x y) :
    Q x = Q y := by
  induction h with
  | refl _ => rfl
  | step hstep _ ih => exact (hQ _ _ hstep).trans ih

/-- Machine-independence of conservation: if `Q` is conserved by `R1.obs`, and `R2`
    lands in the same `InvariantLayer` class as `R1`, then `Q` is conserved by `R2.obs`. -/
theorem conservation_invariant_across_R (S : ImmanentISA) {a : S.Locus} {α : Type}
    (Q : S.State a → α) (R1 R2 : LocalMachine S a a)
    (hInv : S.toGArrowFlow.toInvariantLayer.mapHom R1.obs =
            S.toGArrowFlow.toInvariantLayer.mapHom R2.obs)
    (hQ : ConservedBy Q R1.obs) :
    ConservedBy Q R2.obs := by
  have heq : AdjRelEq R1.obs R2.obs := Quotient.exact hInv
  intro x y h2
  exact hQ x y ((heq x y).mpr h2)

end ISAR
