import ISAR.GArrowFlowCore
import ISAR.FlowDialect

/-!
# GArrowFlow — generalized arrows and the Koru semantic realization

The chart-independent `GArrowFlow` interface is provided by
`ISAR.GArrowFlowCore` (imported here, so the historical `ISAR.GArrowFlow`
module surface remains available).  This module adds the fuel-monotone semantic
carrier (`FuelHom` and `koruSemanticArrow`) and the Koru/`runK` denotations and
adequacy theorems for that realization chart.
-/

namespace ISAR

/-! ## Fuel-Monotone Semantic Carrier (`koruSemanticArrow`) -/

/-- A fuel-monotone partial transition `Nat → a → Option b`.
    Fuel is a resource cap, never a semantics change. -/
structure FuelHom (a b : Type) where
  run  : Nat → a → Option b
  mono : ∀ fuel x y, run fuel x = some y → run (fuel + 1) x = some y

/-- Monotonicity lifted to arbitrary `k1 ≤ k2`. -/
theorem FuelHom.mono_le {a b : Type} (f : FuelHom a b) :
    ∀ {k1 k2 : Nat} {x : a} {y : b},
      k1 ≤ k2 → f.run k1 x = some y → f.run k2 x = some y := by
  intro k1 k2 x y hle h
  induction hle with
  | refl => exact h
  | step _ ih => exact f.mono _ x y ih

/-- Eventual observational equivalence: two `FuelHom`s agree iff they decide
    the same outputs at some fuel. -/
def FuelHom.equiv {a b : Type} (f g : FuelHom a b) : Prop :=
  ∀ x y, (∃ k, f.run k x = some y) ↔ (∃ k, g.run k x = some y)

/-- Helper loop for `FuelHom` Elgot iteration. -/
def fuelIterGo {a b : Type} (step : FuelHom a (Sum b a)) : Nat → a → Option b
  | 0, _ => none
  | k + 1, x =>
      match step.run k x with
      | some (.inl res) => some res
      | some (.inr next) => fuelIterGo step k next
      | none => none

theorem fuelIterGo_mono {a b : Type} (step : FuelHom a (Sum b a)) :
    ∀ (fuel : Nat) (x : a) (y : b),
      fuelIterGo step fuel x = some y → fuelIterGo step (fuel + 1) x = some y := by
  intro fuel
  induction fuel with
  | zero =>
    intro x y h
    simp [fuelIterGo] at h
  | succ k ih =>
    intro x y h
    simp only [fuelIterGo] at h ⊢
    cases hs : step.run k x with
    | none => simp [hs] at h
    | some r =>
      simp [hs] at h
      rw [step.mono k x r hs]
      cases r with
      | inl res => exact h
      | inr next => exact ih next y h

/-- `fuelIterGo` monotonicity lifted to arbitrary `k1 ≤ k2`. -/
theorem fuelIterGo_mono_le {a b : Type} (step : FuelHom a (Sum b a)) :
    ∀ {k1 k2 : Nat} {x : a} {y : b},
      k1 ≤ k2 → fuelIterGo step k1 x = some y → fuelIterGo step k2 x = some y := by
  intro k1 k2 x y hle h
  induction hle with
  | refl => exact h
  | step _ ih => exact fuelIterGo_mono step _ _ _ ih

/-- If every observation of `f` is reproduced by `g`, then every iterated
    observation of `f` is reproduced by iterated `g`. -/
theorem fuelIterGo_congr_dir {a b : Type} (f g : FuelHom a (Sum b a))
    (h : ∀ x y, (∃ k, f.run k x = some y) → ∃ k, g.run k x = some y) :
    ∀ (k : Nat) (x : a) (z : b),
      fuelIterGo f k x = some z → ∃ k', fuelIterGo g k' x = some z := by
  intro k
  induction k with
  | zero =>
    intro x z hr
    simp [fuelIterGo] at hr
  | succ k ih =>
    intro x z hr
    cases hs : f.run k x with
    | none => simp [fuelIterGo, hs] at hr
    | some r =>
      cases r with
      | inl res =>
        simp only [fuelIterGo, hs] at hr
        obtain ⟨kg, hg⟩ := h x (.inl res) ⟨k, hs⟩
        refine ⟨kg + 1, ?_⟩
        simp only [fuelIterGo, hg, hr]
      | inr n =>
        simp only [fuelIterGo, hs] at hr
        obtain ⟨kg, hg⟩ := h x (.inr n) ⟨k, hs⟩
        obtain ⟨k2, hk2⟩ := ih n z hr
        refine ⟨max kg k2 + 1, ?_⟩
        simp only [fuelIterGo, g.mono_le (Nat.le_max_left kg k2) hg,
                   fuelIterGo_mono_le g (Nat.le_max_right kg k2) hk2]

/-- Post-composing `iter f` with `g` lands inside the fused iteration:
    every fuelled run of `f` that outputs `y` followed by a `g`-run at fuel `kg`
    is reproduced by one run of the fused step `x ↦ (f ; [g;inl, inr]) x`. -/
theorem fuelIterGo_natural_left {a b c : Type} (f : FuelHom a (Sum b a)) (g : FuelHom b c)
    (kg : Nat) (step : FuelHom a (Sum c a))
    (hstep : ∀ k x, step.run k x = (f.run k x).bind (fun s =>
      match s with
      | .inl y => (g.run k y).bind (fun r => some (.inl r))
      | .inr n => some (.inr n))) :
    ∀ (k : Nat) (x : a) (y : b) (z : c),
      fuelIterGo f k x = some y → g.run kg y = some z →
      ∃ k', fuelIterGo step k' x = some z := by
  intro k
  induction k with
  | zero =>
    intro x y z hy hz
    simp [fuelIterGo] at hy
  | succ k ih =>
    intro x y z hy hz
    cases hs : f.run k x with
    | none => simp [fuelIterGo, hs] at hy
    | some r =>
      cases r with
      | inl res =>
        simp only [fuelIterGo, hs, Option.some.injEq] at hy
        subst hy
        refine ⟨max kg k + 1, ?_⟩
        simp only [fuelIterGo, hstep, Option.bind,
                   f.mono_le (Nat.le_max_right kg k) hs,
                   g.mono_le (Nat.le_max_left kg k) hz]
      | inr n =>
        simp only [fuelIterGo, hs] at hy
        obtain ⟨k2, hk2⟩ := ih n y z hy hz
        refine ⟨max k k2 + 1, ?_⟩
        simp only [fuelIterGo, hstep, Option.bind,
                   f.mono_le (Nat.le_max_left k k2) hs,
                   fuelIterGo_mono_le step (Nat.le_max_right k k2) hk2]

/-- A run of the fused step always splits into an `f`-iteration result and a
    subsequent `g`-run. -/
theorem fuelIterGo_natural_right {a b c : Type} (f : FuelHom a (Sum b a)) (g : FuelHom b c)
    (step : FuelHom a (Sum c a))
    (hstep : ∀ k x, step.run k x = (f.run k x).bind (fun s =>
      match s with
      | .inl y => (g.run k y).bind (fun r => some (.inl r))
      | .inr n => some (.inr n))) :
    ∀ (k : Nat) (x : a) (z : c),
      fuelIterGo step k x = some z →
      ∃ y, (∃ k1, fuelIterGo f k1 x = some y) ∧ (∃ k2, g.run k2 y = some z) := by
  intro k
  induction k with
  | zero =>
    intro x z h
    simp [fuelIterGo] at h
  | succ k ih =>
    intro x z h
    simp only [fuelIterGo] at h
    cases hs : step.run k x with
    | none => simp [hs] at h
    | some r =>
      cases r with
      | inl res =>
        simp [hs] at h
        rw [hstep] at hs
        cases hf : f.run k x with
        | none => simp [hf, Option.bind] at hs
        | some r' =>
          rw [hf] at hs
          cases r' with
          | inl y =>
            simp only [Option.bind] at hs
            cases hg : g.run k y with
            | none => simp [hg] at hs
            | some z' =>
              simp only [hg, Option.some.injEq, Sum.inl.injEq] at hs
              subst h
              subst hs
              exact ⟨y, ⟨k + 1, by simp only [fuelIterGo, hf]⟩, ⟨k, hg⟩⟩
          | inr n =>
            simp [Option.bind] at hs
      | inr next =>
        simp only [hs] at h
        rw [hstep] at hs
        cases hf : f.run k x with
        | none => simp [hf, Option.bind] at hs
        | some r' =>
          rw [hf] at hs
          cases r' with
          | inl y =>
            simp only [Option.bind] at hs
            cases hg : g.run k y with
            | none => simp [hg] at hs
            | some z' => simp [hg] at hs
          | inr n =>
            simp only [Option.bind, Option.some.injEq, Sum.inr.injEq] at hs
            subst hs
            obtain ⟨y, h1, h2⟩ := ih _ z h
            obtain ⟨k1, hk1⟩ := h1
            obtain ⟨k2, hk2⟩ := h2
            refine ⟨y, ⟨max k1 k + 1, ?_⟩, ⟨k2, hk2⟩⟩
            simp only [fuelIterGo, f.mono_le (Nat.le_max_right k1 k) hf,
                       fuelIterGo_mono_le f (Nat.le_max_left k1 k) hk1]

/-- Semantic `GArrowFlow` instance for fuel-monotone partial computations. -/
def koruSemanticArrow : GArrowFlow where
  Obj := Type
  Hom := FuelHom
  HomEq := @FuelHom.equiv
  is_equiv := by
    intro a b
    exact ⟨fun _ _ _ => Iff.rfl,
           fun h x y => (h x y).symm,
           fun h1 h2 x y => (h1 x y).trans (h2 x y)⟩
  id := {
    run  := fun _ x => some x
    mono := fun _ _ _ h => h
  }
  comp := fun f g => {
    run  := fun fuel x => (f.run fuel x).bind (g.run fuel)
    mono := by
      intro fuel x z h
      cases hf : f.run fuel x with
      | none => simp [hf] at h
      | some y =>
        simp [hf] at h
        rw [f.mono fuel x y hf]
        exact g.mono fuel y z h
  }
  sum := Sum
  inl := {
    run  := fun _ x => some (.inl x)
    mono := fun _ _ _ h => h
  }
  inr := {
    run  := fun _ x => some (.inr x)
    mono := fun _ _ _ h => h
  }
  fanin := fun f g => {
    run := fun fuel s => match s with
      | .inl a => f.run fuel a
      | .inr b => g.run fuel b
    mono := by
      intro fuel s z h
      cases s with
      | inl a => exact f.mono fuel a z h
      | inr b => exact g.mono fuel b z h
  }
  iter := fun step => {
    run  := fuelIterGo step
    mono := fuelIterGo_mono step
  }
  comp_id_left := by
    intro a b f x y
    simp [Option.bind]
  comp_id_right := by
    intro a b f x y
    constructor
    · rintro ⟨k, hk⟩
      cases h : f.run k x with
      | none => simp [h] at hk
      | some z => simp [h] at hk; exact ⟨k, hk ▸ h⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by simp [hk]⟩
  comp_assoc := by
    intro a b c d f g h x w
    constructor
    · rintro ⟨k, hk⟩
      cases hf : f.run k x with
      | none => simp [hf] at hk
      | some y =>
        simp [hf] at hk
        cases hg : g.run k y with
        | none => simp [hg] at hk
        | some z =>
          simp [hg] at hk
          exact ⟨k, by simp [hf, hg, hk]⟩
    · rintro ⟨k, hk⟩
      cases hf : f.run k x with
      | none => simp [hf] at hk
      | some y =>
        simp [hf] at hk
        cases hg : g.run k y with
        | none => simp [hg] at hk
        | some z =>
          simp [hg] at hk
          exact ⟨k, by simp [hf, hg, hk]⟩
  comp_congr := by
    intro a b c f1 f2 g1 g2 hf hg x z
    constructor
    · rintro ⟨k, hk⟩
      cases h1 : f1.run k x with
      | none => simp [h1] at hk
      | some y =>
        simp [h1] at hk
        obtain ⟨kf, hkf⟩ := (hf x y).mp ⟨k, h1⟩
        obtain ⟨kg, hkg⟩ := (hg y z).mp ⟨k, hk⟩
        refine ⟨max kf kg, ?_⟩
        show (f2.run (max kf kg) x).bind (g2.run (max kf kg)) = some z
        rw [f2.mono_le (Nat.le_max_left kf kg) hkf]
        exact g2.mono_le (Nat.le_max_right kf kg) hkg
    · rintro ⟨k, hk⟩
      cases h2 : f2.run k x with
      | none => simp [h2] at hk
      | some y =>
        simp [h2] at hk
        obtain ⟨kf, hkf⟩ := (hf x y).mpr ⟨k, h2⟩
        obtain ⟨kg, hkg⟩ := (hg y z).mpr ⟨k, hk⟩
        refine ⟨max kf kg, ?_⟩
        show (f1.run (max kf kg) x).bind (g1.run (max kf kg)) = some z
        rw [f1.mono_le (Nat.le_max_left kf kg) hkf]
        exact g1.mono_le (Nat.le_max_right kf kg) hkg
  fanin_inl := by
    intro a b c f g x y
    simp [Option.bind]
  fanin_inr := by
    intro a b c f g x y
    simp [Option.bind]
  fanin_congr := by
    intro a b c f1 f2 g1 g2 hf hg x z
    cases x with
    | inl x' => exact hf x' z
    | inr x' => exact hg x' z
  fanin_eta := by
    intro a b c h x z
    cases x with
    | inl _ => exact Iff.rfl
    | inr _ => exact Iff.rfl
  iter_congr := by
    intro a b f g h x z
    constructor
    · rintro ⟨k, hk⟩
      exact fuelIterGo_congr_dir f g (fun x y => (h x y).mp) k x z hk
    · rintro ⟨k, hk⟩
      exact fuelIterGo_congr_dir g f (fun x y => (h x y).mpr) k x z hk
  iter_unfold := by
    intro a b f x z
    constructor
    · rintro ⟨k, hk⟩
      change fuelIterGo f k x = some z at hk
      cases k with
      | zero => simp [fuelIterGo] at hk
      | succ k' =>
        refine ⟨k', ?_⟩
        cases hfr : f.run k' x with
        | none => simp [fuelIterGo, hfr] at hk
        | some r =>
          cases r with
          | inl res =>
            simp only [fuelIterGo, hfr] at hk
            dsimp only
            rw [hfr]
            exact hk
          | inr n =>
            simp only [fuelIterGo, hfr] at hk
            dsimp only
            rw [hfr]
            exact hk
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      change fuelIterGo f (k + 1) x = some z
      simp only [fuelIterGo]
      dsimp only at hk
      cases hfr : f.run k x with
      | none => simp [hfr, Option.bind] at hk
      | some r =>
        rw [hfr] at hk
        cases r with
        | inl _ => exact hk
        | inr _ => exact hk
  iter_natural := by
    intro a b c f g x z
    constructor
    · rintro ⟨k, hk⟩
      change (fuelIterGo f k x).bind (g.run k) = some z at hk
      cases hfi : fuelIterGo f k x with
      | none => simp [hfi, Option.bind] at hk
      | some y =>
        rw [hfi] at hk
        change g.run k y = some z at hk
        refine fuelIterGo_natural_left f g k _ ?_ k x y z hfi hk
        intro k' x'
        dsimp only
        apply congrArg (Option.bind (f.run k' x'))
        funext s
        cases s with
        | inl y => rfl
        | inr n => rfl
    · rintro ⟨k, hk⟩
      refine Exists.elim (fuelIterGo_natural_right f g _ ?_ k x z hk) ?_
      · intro k' x'
        dsimp only
        apply congrArg (Option.bind (f.run k' x'))
        funext s
        cases s with
        | inl y => rfl
        | inr n => rfl
      · rintro y ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩
        refine ⟨max k1 k2, ?_⟩
        change (fuelIterGo f (max k1 k2) x).bind (g.run (max k1 k2)) = some z
        rw [fuelIterGo_mono_le f (Nat.le_max_left k1 k2) h1]
        exact g.mono_le (Nat.le_max_right k1 k2) h2

/-! ## Lifting `FlowDialect` (`runK`) into `FuelHom` -/

/-- Lift any `KGraph`/`KOracle` invocation of a named callable into a
    `FuelHom (List (String × KVal)) KResult`, reusing `runK_mono`. -/
def denoteInvoke (g : KGraph) (o : KOracle) (name : String) :
    FuelHom (List (String × KVal)) KResult where
  run  := fun fuel args => asKResult (runK g o fuel (.invoke name args))
  mono := by
    intro fuel args res h
    unfold asKResult at h ⊢
    cases hr : runK g o fuel (.invoke name args) with
    | none => simp [hr] at h
    | some oc =>
      simp [hr] at h
      cases oc with
      | result r =>
        rw [runK_mono g o fuel (.invoke name args) (.result r) hr]
        exact h
      | jump _ _ => simp at h
      | done => simp at h
      | skip => simp at h

/-- Lift a `KFlow` directly into `FuelHom (List (String × KVal)) KResult`. -/
def denoteFlow (g : KGraph) (o : KOracle) (fl : KFlow) :
    FuelHom (List (String × KVal)) KResult where
  run  := fun fuel args => asKResult (runK g o fuel (.flow fl args))
  mono := by
    intro fuel args res h
    unfold asKResult at h ⊢
    cases hr : runK g o fuel (.flow fl args) with
    | none => simp [hr] at h
    | some oc =>
      simp [hr] at h
      cases oc with
      | result r =>
        rw [runK_mono g o fuel (.flow fl args) (.result r) hr]
        exact h
      | jump _ _ => simp at h
      | done => simp at h
      | skip => simp at h

/-- One iteration step of a `KFlow` loop as a `FuelHom` into a coproduct:
    `inl r` = flow exits with `KResult`, `inr jargs` = flow jumps back to `preLabel`.
    Mirrors `runK`'s `.loop` case one-for-one: same matches, `inl`/`inr` in place of
    `some (.result …)` / the recursive `.loop` call. -/
def denoteFlowStep (g : KGraph) (o : KOracle) (fl : KFlow) (env : KEnv) :
    FuelHom (List (String × KVal)) (Sum KResult (List (String × KVal))) where
  run := fun fuel hargs =>
    match runK g o fuel (.invoke fl.head.1 hargs) with
    | some (.result r) =>
        if fl.arms.isEmpty then some (.inl r)
        else
          match r.branch with
          | some b =>
              match runK g o fuel (.dispatchTag env fl.arms b r) with
              | none => none
              | some (.result rr) => some (.inl rr)
              | some .done => some (.inl {})
              | some (.jump lbl jargs) =>
                  if fl.preLabel == some lbl then some (.inr jargs) else none
              | some .skip => none
          | none =>
              match runK g o fuel (.dispatchBare env fl.arms r) with
              | none => none
              | some (.result rr) => some (.inl rr)
              | some .done => some (.inl {})
              | some (.jump lbl jargs) =>
                  if fl.preLabel == some lbl then some (.inr jargs) else none
              | some .skip => none
    | _ => none
  mono := by
    intro fuel hargs out h
    cases hr : runK g o fuel (.invoke fl.head.1 hargs) with
    | none => rw [hr] at h; exact nomatch h
    | some oc =>
      rw [hr] at h
      cases oc with
      | result r =>
        rw [runK_mono g o fuel (.invoke fl.head.1 hargs) (.result r) hr]
        dsimp only at h ⊢
        cases hE : fl.arms.isEmpty with
        | true => rw [hE] at h; exact h
        | false =>
          rw [hE] at h
          cases hbr : r.branch with
          | some b =>
            rw [hbr] at h
            dsimp only at h ⊢
            cases hD : runK g o fuel (.dispatchTag env fl.arms b r) with
            | none => rw [hD] at h; exact nomatch h
            | some o2 =>
              rw [hD] at h
              rw [runK_mono g o fuel (.dispatchTag env fl.arms b r) o2 hD]
              cases o2 with
              | result rr => exact h
              | done => exact h
              | jump lbl jargs =>
                dsimp only at h ⊢
                cases hl : (fl.preLabel == some lbl) with
                | true => rw [hl] at h; exact h
                | false => rw [hl] at h; exact nomatch h
              | skip => exact nomatch h
          | none =>
            rw [hbr] at h
            dsimp only at h ⊢
            cases hD : runK g o fuel (.dispatchBare env fl.arms r) with
            | none => rw [hD] at h; exact nomatch h
            | some o2 =>
              rw [hD] at h
              rw [runK_mono g o fuel (.dispatchBare env fl.arms r) o2 hD]
              cases o2 with
              | result rr => exact h
              | done => exact h
              | jump lbl jargs =>
                dsimp only at h ⊢
                cases hl : (fl.preLabel == some lbl) with
                | true => rw [hl] at h; exact h
                | false => rw [hl] at h; exact nomatch h
              | skip => exact nomatch h
      | done => exact nomatch h
      | jump _ _ => exact nomatch h
      | skip => exact nomatch h

/-- Running a `KFlow` via `koruSemanticArrow.iter (denoteFlowStep g o fl env)`
    gives a `FuelHom` for the loop body directly from the GArrow feedback combinator. -/
def denoteFlowLoop (g : KGraph) (o : KOracle) (fl : KFlow) (env : KEnv) :
    FuelHom (List (String × KVal)) KResult :=
  koruSemanticArrow.iter (denoteFlowStep g o fl env)

/-- `denoteFlowStep`'s run is definitionally the `.loop` match-tree with
    `inl`/`inr` payloads — the unfold lemma the adequacy proof rewrites by. -/
theorem denoteFlowStep_run (g : KGraph) (o : KOracle) (fl : KFlow) (env : KEnv)
    (fuel : Nat) (hargs : List (String × KVal)) :
    (denoteFlowStep g o fl env).run fuel hargs =
      match runK g o fuel (.invoke fl.head.1 hargs) with
      | some (.result r) =>
          if fl.arms.isEmpty then some (.inl r)
          else
            match r.branch with
            | some b =>
                match runK g o fuel (.dispatchTag env fl.arms b r) with
                | none => none
                | some (.result rr) => some (.inl rr)
                | some .done => some (.inl {})
                | some (.jump lbl jargs) =>
                    if fl.preLabel == some lbl then some (.inr jargs) else none
                | some .skip => none
            | none =>
                match runK g o fuel (.dispatchBare env fl.arms r) with
                | none => none
                | some (.result rr) => some (.inl rr)
                | some .done => some (.inl {})
                | some (.jump lbl jargs) =>
                    if fl.preLabel == some lbl then some (.inr jargs) else none
                | some .skip => none
      | _ => none := rfl

/-- **Loop adequacy, pointwise**: the GArrow `iter` combinator applied to the
    one-step denotation *is* `runK`'s `.loop`, `asKResult`-unwrapped — not just
    eventual-fuel equivalent. Induction on fuel; every arm mirrors `runK`'s
    `.loop` case, with the `jump`-to-`preLabel` recursion discharged by IH. -/
theorem denoteFlowLoop_eq (g : KGraph) (o : KOracle) (fl : KFlow) (env : KEnv) :
    ∀ fuel hargs, (denoteFlowLoop g o fl env).run fuel hargs =
                  asKResult (runK g o fuel (.loop fl env hargs)) := by
  intro fuel
  induction fuel with
  | zero => intro hargs; rfl
  | succ k ih =>
    intro hargs
    change fuelIterGo (denoteFlowStep g o fl env) (k + 1) hargs = _
    simp only [fuelIterGo]
    rw [denoteFlowStep_run]
    simp only [runK]
    cases hr : runK g o k (.invoke fl.head.1 hargs) with
    | none => rfl
    | some oc =>
      cases oc with
      | result r =>
        cases hE : fl.arms.isEmpty with
        | true => simp [asKResult]
        | false =>
          cases hbr : r.branch with
          | some b =>
            cases hD : runK g o k (.dispatchTag env fl.arms b r) with
            | none => simp [hbr, hD, asKResult]
            | some o2 =>
              cases o2 with
              | result rr => simp [hbr, hD, asKResult]
              | done => simp [hbr, hD, asKResult]
              | jump lbl jargs =>
                cases hl : (fl.preLabel == some lbl) with
                | true => simp [hbr, hD, hl, asKResult]; exact ih jargs
                | false => simp [hbr, hD, hl, asKResult]
              | skip => simp [hbr, hD, asKResult]
          | none =>
            cases hD : runK g o k (.dispatchBare env fl.arms r) with
            | none => simp [hbr, hD, asKResult]
            | some o2 =>
              cases o2 with
              | result rr => simp [hbr, hD, asKResult]
              | done => simp [hbr, hD, asKResult]
              | jump lbl jargs =>
                cases hl : (fl.preLabel == some lbl) with
                | true => simp [hbr, hD, hl, asKResult]; exact ih jargs
                | false => simp [hbr, hD, hl, asKResult]
              | skip => simp [hbr, hD, asKResult]
      | done => rfl
      | jump _ _ => rfl
      | skip => rfl

/-- The `runK`-side `.loop` packaged as a `FuelHom` for the equiv statement. -/
def denoteFlowLoopK (g : KGraph) (o : KOracle) (fl : KFlow) (env : KEnv) :
    FuelHom (List (String × KVal)) KResult where
  run  := fun fuel hargs => asKResult (runK g o fuel (.loop fl env hargs))
  mono := by
    intro fuel hargs res h
    unfold asKResult at h ⊢
    cases hr : runK g o fuel (.loop fl env hargs) with
    | none => simp [hr] at h
    | some oc =>
      simp [hr] at h
      cases oc with
      | result r =>
        rw [runK_mono g o fuel (.loop fl env hargs) (.result r) hr]
        exact h
      | jump _ _ => simp at h
      | done => simp at h
      | skip => simp at h

/-- **Loop adequacy**: the Elgot-`iter` denotation and `runK`'s `.loop` are
    `FuelHom.equiv` — they decide the same outputs at some fuel. This is the
    direct corollary of the pointwise equality `denoteFlowLoop_eq`. -/
theorem denoteFlowLoop_adequacy (g : KGraph) (o : KOracle) (fl : KFlow) (env : KEnv) :
    FuelHom.equiv (denoteFlowLoop g o fl env) (denoteFlowLoopK g o fl env) := by
  intro hargs r
  constructor <;> rintro ⟨k, hk⟩
  · have hk2 : asKResult (runK g o k (.loop fl env hargs)) = some r :=
      denoteFlowLoop_eq g o fl env k hargs ▸ hk
    exact ⟨k, hk2⟩
  · have hk' : asKResult (runK g o k (.loop fl env hargs)) = some r := hk
    exact ⟨k, (denoteFlowLoop_eq g o fl env k hargs).symm ▸ hk'⟩

/-! ## Fixtures — checking `denoteInvoke` against `kArith` -/

theorem denoteInvoke_kArith :
    (denoteInvoke kArith.graph [] "main").run 32 [] =
      evalKProg kArith [] 32 := by
  rfl

end ISAR
