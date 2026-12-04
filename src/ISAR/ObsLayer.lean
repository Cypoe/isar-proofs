import ISAR.ExtLayer

open Relation

namespace ISAR

/-!
# The observational (contextual) invariant layer

`InvariantLayer` quotients by operational joinability; `ExtLayer` quotients by
one-level applicative agreement — and `no_extLayer_raw_application` proves that
raw application cannot descend to it, because one argument-erasing use exposes
depth-zero intensional difference (`K (S K K)` versus `K I`).  This file forms
the next quotient in the chain: two closed ISK terms are identified when no
ISK *context* can distinguish them by the termination observation.  This is
the representation-free-shaped invariant layer candidate: `CtxEq` quantifies
only over contexts and the convergence predicate, never over the
implementation shape of representatives.

The load-bearing contrast with `ExtLayer`: raw application **does** descend
here (`ObsLayer.ap`), because congruence is essentially the defining property
of contextual equivalence — plugging `t u` into `C` is plugging `t` into the
composite context `C ∘ (□ u)`, so the hypotheses on the components apply
directly.  Composition descends as well (`ObsLayer.comp`), by pure congruence:
`composeISK f g` is a fixed-context application expression in `f` and `g`.

What is *not* proved here, honestly: the category laws for `ObsLayer.comp`.
`compose iskI f` does not reduce to `f` (`operEq_comp_id_left_fails`), so
reduction-silence does not apply, and the observational equality is an η-like
fact of exactly the same family as `S K K ~ I`: both require a CIU-style
context lemma or fundamental lemma, which is future work.  They are recorded
as named conjectures in frag 0070 — documented future work, never admitted.
-/

/- =========================================================
   1. Contexts
   ========================================================= -/

/-- One-hole applicative contexts over `ITerm`. -/
inductive ICtx : Type where
  | hole : ICtx
  | appL : ICtx → ITerm → ICtx    -- `C[·]` applied to a fixed argument: `(C[·] u)`
  | appR : ITerm → ICtx → ICtx    -- fixed term applied to `C[·]`: `(u C[·])`

/-- Plugging a term into the hole of a context. -/
def ICtx.plug : ICtx → ITerm → ITerm
  | .hole, t => t
  | .appL c u, t => .app (c.plug t) u
  | .appR u c, t => .app u (c.plug t)

/-- A context is in the ISK fragment when every fixed term in it is. -/
inductive ICtx.IsISK : ICtx → Prop where
  | hole : IsISK .hole
  | appL {c : ICtx} {u : ITerm} : IsISK c → ISKTerm u → IsISK (.appL c u)
  | appR {u : ITerm} {c : ICtx} : ISKTerm u → IsISK c → IsISK (.appR u c)

/-- Plugging an ISK term into an ISK context stays in the ISK fragment. -/
theorem plug_isk {c : ICtx} {t : ITerm} (hc : ICtx.IsISK c) (ht : ISKTerm t) :
    ISKTerm (c.plug t) := by
  induction hc with
  | hole => exact ht
  | appL _ hu ih => exact ISKTerm.app ih hu
  | appR hu _ ih => exact ISKTerm.app hu ih

/-- Context composition: `(C.comp D)` is `D` plugged into the hole of `C`. -/
def ICtx.comp : ICtx → ICtx → ICtx
  | .hole, d => d
  | .appL c u, d => .appL (c.comp d) u
  | .appR u c, d => .appR u (c.comp d)

/-- Plugging through a composite context re-brackets exactly as expected. -/
theorem plug_comp (C D : ICtx) (t : ITerm) :
    (C.comp D).plug t = C.plug (D.plug t) := by
  induction C with
  | hole => rfl
  | appL c u ih => simp only [ICtx.comp, ICtx.plug, ih]
  | appR u c ih => simp only [ICtx.comp, ICtx.plug, ih]

/-- Context composition preserves the ISK fragment. -/
theorem comp_isk {C D : ICtx} (hC : ICtx.IsISK C) (hD : ICtx.IsISK D) :
    ICtx.IsISK (C.comp D) := by
  induction hC with
  | hole => exact hD
  | appL _ hu ih => exact ICtx.IsISK.appL ih hu
  | appR hu _ ih => exact ICtx.IsISK.appR hu ih

/- =========================================================
   2. The termination observation and contextual equivalence
   ========================================================= -/

/-- The observation: a term converges when some reduct is normal. -/
def Converges (t : ITerm) : Prop :=
  ∃ v, IRed t v ∧ NormalI v

/-- Contextual (observational) equivalence on closed ISK terms: no ISK context
can distinguish `t` from `u` by the convergence observation. -/
def CtxEq (t u : ISKSubtype) : Prop :=
  ∀ C : ICtx, ICtx.IsISK C → (Converges (C.plug t.val) ↔ Converges (C.plug u.val))

theorem CtxEq.refl (t : ISKSubtype) : CtxEq t t :=
  fun _ _ => Iff.rfl

theorem CtxEq.symm {t u : ISKSubtype} (h : CtxEq t u) : CtxEq u t :=
  fun C hC => (h C hC).symm

theorem CtxEq.trans {t u w : ISKSubtype} (h1 : CtxEq t u) (h2 : CtxEq u w) :
    CtxEq t w :=
  fun C hC => Iff.trans (h1 C hC) (h2 C hC)

/-- Contextual equivalence bundled as a setoid on closed ISK terms.  Not an
instance: `operEqSetoid` already occupies the instance channel for
`ISKSubtype`. -/
def ctxEqSetoid : Setoid ISKSubtype where
  r := CtxEq
  iseqv := {
    refl := CtxEq.refl
    symm := CtxEq.symm
    trans := CtxEq.trans
  }

/- =========================================================
   3. Reduction is observationally silent
   ========================================================= -/

/-- Reduction lifts through any context plugging, by the `appL`/`appR`
congruence rules of `IStep`. -/
theorem ired_plug (C : ICtx) {a b : ITerm} (h : IRed a b) :
    IRed (C.plug a) (C.plug b) := by
  induction C with
  | hole => exact h
  | appL c u ih => exact IRed_app_left ih
  | appR u c ih => exact IRed_app_right ih

/-- The key lemma: reduction does not change the convergence observation.
Forward is joining the reductions; backward uses confluence — a normal reduct
of `t` is a reduct of every reduct of `t`. -/
theorem converges_ired_congr {t u : ITerm} (h : IRed t u) :
    Converges t ↔ Converges u := by
  constructor
  · intro ⟨v, htv, hnv⟩
    match IRed_confluence htv h with
    | ⟨w, hvw, huw⟩ =>
        have heq := IRed_normal_eq hnv hvw
        subst heq
        exact ⟨v, huw, hnv⟩
  · intro ⟨v, huv, hnv⟩
    exact ⟨v, Relation.ReflTransGen.trans h huv, hnv⟩

/-- Reduction implies contextual equivalence: reduction is observationally
silent in every context. -/
theorem ctxEq_of_ired {t u : ISKSubtype} (h : IRed t.val u.val) : CtxEq t u :=
  fun C _ => converges_ired_congr (ired_plug C h)

/- =========================================================
   4. Congruence and descent
   ========================================================= -/

/-- Contextual equivalence is a congruence for raw application — the property
that provably fails for `AppEq` in `ExtLayer.lean`.  The proof re-brackets
plugging: `C[(t u)]` is `t` plugged into the composite context
`C ∘ (□ u)`, and symmetrically for the argument side. -/
theorem ctxEq_app_congr {t t' u u' : ISKSubtype}
    (ht : CtxEq t t') (hu : CtxEq u u') :
    CtxEq (app_raw t u) (app_raw t' u') := by
  intro C hC
  have hCt : ICtx.IsISK (C.comp (.appL .hole u.val)) :=
    comp_isk hC (ICtx.IsISK.appL ICtx.IsISK.hole u.property)
  have hCu : ICtx.IsISK (C.comp (.appR t'.val .hole)) :=
    comp_isk hC (ICtx.IsISK.appR t'.property ICtx.IsISK.hole)
  have step1 := ht (C.comp (.appL .hole u.val)) hCt
  have step2 := hu (C.comp (.appR t'.val .hole)) hCu
  rw [plug_comp, plug_comp] at step1
  rw [plug_comp, plug_comp] at step2
  exact Iff.trans step1 step2

/-- The observational layer: closed ISK terms modulo contextual equivalence. -/
def ObsLayer : Type := Quotient ctxEqSetoid

/-- Canonical projection of a closed ISK term into the observational layer. -/
def toObsLayer (t : ISKSubtype) : ObsLayer :=
  Quotient.mk ctxEqSetoid t

/-- Raw application descends to the observational layer.  NOTE the contrast
with `ExtLayer`: there `no_extLayer_raw_application` proves this descent
impossible for the one-level applicative quotient.  The observational layer is
the first layer in the collapse chain where the applicative structure itself
exists as quotient structure. -/
def ObsLayer.ap : ObsLayer → ObsLayer → ObsLayer :=
  @Quotient.lift₂ ISKSubtype ISKSubtype ObsLayer ctxEqSetoid ctxEqSetoid
    (fun t u => Quotient.mk ctxEqSetoid (app_raw t u))
    (fun _ _ _ _ ht hu => Quotient.sound (ctxEq_app_congr ht hu))

/-- Composition on representatives is literally two applications with the
fixed combinator `B`. -/
theorem composeISK_eq_app_app (f g : ISKSubtype) :
    composeISK f g = app_raw (app_raw compSKIisk f) g :=
  rfl

/-- Contextual equivalence is a congruence for composition — by pure
congruence through the two application positions, with no β-reduction. -/
theorem ctxEq_comp_congr {f f' g g' : ISKSubtype}
    (hf : CtxEq f f') (hg : CtxEq g g') :
    CtxEq (composeISK f g) (composeISK f' g') := by
  rw [composeISK_eq_app_app, composeISK_eq_app_app]
  exact ctxEq_app_congr (ctxEq_app_congr (CtxEq.refl compSKIisk) hf) hg

/-- Composition descends to the observational layer. -/
def ObsLayer.comp : ObsLayer → ObsLayer → ObsLayer :=
  @Quotient.lift₂ ISKSubtype ISKSubtype ObsLayer ctxEqSetoid ctxEqSetoid
    (fun f g => Quotient.mk ctxEqSetoid (composeISK f g))
    (fun _ _ _ _ hf hg => Quotient.sound (ctxEq_comp_congr hf hg))

/-- Identity in the observational layer. -/
def ObsLayer.id : ObsLayer :=
  toObsLayer iskI

/- =========================================================
   5. The collapse chain
   ========================================================= -/

/-- Operational joinability implies contextual equivalence: join the two
reductions in every context, where reduction is observationally silent. -/
theorem operEq_to_ctxEq {t u : ISKSubtype} (h : OperEq t u) : CtxEq t u := by
  intro C _
  match h with
  | ⟨v, htv, huv⟩ =>
      exact Iff.trans (converges_ired_congr (ired_plug C htv))
        (converges_ired_congr (ired_plug C huv)).symm

/-- The canonical collapse of the intensional invariant layer onto the
observational layer. -/
def obsCollapse : InvariantLayer → ObsLayer :=
  Quotient.lift toObsLayer (fun _ _ h => Quotient.sound (operEq_to_ctxEq h))

/-- The collapse commutes definitionally with both canonical projections. -/
theorem obsCollapse_toInvariantLayer (t : ISKSubtype) :
    obsCollapse (toInvariantLayer t) = toObsLayer t :=
  rfl

/-- Every observational class is the collapse of its operational class. -/
theorem obsCollapse_surjective : Function.Surjective obsCollapse := by
  intro q
  induction q using Quotient.ind with
  | _ t =>
      exact ⟨toInvariantLayer t, rfl⟩

end ISAR
