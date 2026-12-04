import ISAR.InvariantLayer

open Relation

namespace ISAR

/-!
# The applicative SKI category and the extensionality gap

Untyped closed SKI terms carry composition by the usual bracketing combinator
`B = S (K S) K`.  Under *applicative* equivalence — agreement on every
argument — identity, associativity, and congruence hold.  They do not hold for
the intensional joinability relation `OperEq` itself: `S K K` and `I` are
applicatively identical but distinct normal forms.  This file isolates that
gap without inventing coproducts or iteration structure for SKI.
-/

/-- Applicative equivalence: two closed fragment terms agree on every argument. -/
def AppEq (f g : ISKSubtype) : Prop :=
  ∀ x : ISKSubtype, OperEq (app_raw f x) (app_raw g x)

theorem AppEq.refl (f : ISKSubtype) : AppEq f f :=
  fun x => OperEq.refl (app_raw f x)

theorem AppEq.symm {f g : ISKSubtype} (h : AppEq f g) : AppEq g f :=
  fun x => OperEq.symm (h x)

theorem AppEq.trans {f g h : ISKSubtype} (hfg : AppEq f g) (hgh : AppEq g h) :
    AppEq f h :=
  fun x => OperEq.trans (hfg x) (hgh x)

/-- Applicative equivalence bundled as a setoid on closed ISK terms. -/
def appEqSetoid : Setoid ISKSubtype where
  r := AppEq
  iseqv := {
    refl := AppEq.refl
    symm := AppEq.symm
    trans := AppEq.trans
  }

/-- The composition combinator `B = S (K S) K`, written in the ISK fragment. -/
def compSKI : ITerm :=
  .app (.app .sₛ (.app .konst .sₛ)) .konst

theorem compSKI_isISKTerm : ISKTerm compSKI := by
  unfold compSKI
  exact ISKTerm.app (ISKTerm.app ISKTerm.sₛ (ISKTerm.app ISKTerm.konst ISKTerm.sₛ)) ISKTerm.konst

/-- `B` as a closed ISK term. -/
def compSKIisk : ISKSubtype :=
  ⟨compSKI, compSKI_isISKTerm⟩

/-- One partial application of `B` contracts in two steps to `S (K f)`. -/
theorem compSKI_stage (f : ITerm) :
    IRed (.app compSKI f) (.app .sₛ (.app .konst f)) := by
  unfold compSKI
  apply Relation.ReflTransGen.trans
  · exact Relation.ReflTransGen.single
      (IStep.sβ (.app .konst .sₛ) .konst f)
  · exact Relation.ReflTransGen.single
      (IStep.appL (IStep.konst_macro .sₛ f))

/-- The defining applicative behavior of composition:
`B f g x` reduces to `f (g x)`. -/
theorem compSKI_beta (f g x : ITerm) :
    IRed (.app (.app (.app compSKI f) g) x) (.app f (.app g x)) := by
  have hstage : IRed (.app compSKI f) (.app .sₛ (.app .konst f)) :=
    compSKI_stage f
  have hg : IRed (.app (.app compSKI f) g)
      (.app (.app .sₛ (.app .konst f)) g) :=
    IRed_app_left hstage
  have hx : IRed (.app (.app (.app compSKI f) g) x)
      (.app (.app (.app .sₛ (.app .konst f)) g) x) :=
    IRed_app_left hg
  apply Relation.ReflTransGen.trans hx
  apply Relation.ReflTransGen.trans
  · exact Relation.ReflTransGen.single (IStep.sβ (.app .konst f) g x)
  · exact Relation.ReflTransGen.single
      (IStep.appL (IStep.konst_macro f x))

/-- Composition of closed ISK terms, before applicative quotienting. -/
def composeISK (f g : ISKSubtype) : ISKSubtype :=
  ⟨.app (.app compSKI f.val) g.val,
   ISKTerm.app (ISKTerm.app compSKIisk.property f.property) g.property⟩

/-- Composition obeys the applicative β-law at the level of operational equivalence. -/
theorem composeISK_beta (f g x : ISKSubtype) :
    OperEq (app_raw (composeISK f g) x) (app_raw f (app_raw g x)) := by
  refine ⟨.app f.val (.app g.val x.val), ?_, Relation.ReflTransGen.refl⟩
  exact compSKI_beta f.val g.val x.val

/-- The identity combinator as a closed ISK term. -/
def iskI : ISKSubtype :=
  ⟨.norm, ISKTerm.norm⟩

theorem normalI_id : NormalI ITerm.norm :=
  fun _ h => by cases h

theorem appEq_comp_id_left (f : ISKSubtype) : AppEq (composeISK iskI f) f := by
  intro x
  refine ⟨.app f.val x.val, ?_, Relation.ReflTransGen.refl⟩
  apply Relation.ReflTransGen.trans
  · exact compSKI_beta iskI.val f.val x.val
  · exact Relation.ReflTransGen.single (IStep.normβ (.app f.val x.val))

theorem appEq_comp_id_right (f : ISKSubtype) : AppEq (composeISK f iskI) f := by
  intro x
  refine ⟨.app f.val x.val, ?_, Relation.ReflTransGen.refl⟩
  apply Relation.ReflTransGen.trans
  · exact compSKI_beta f.val iskI.val x.val
  · exact IRed_app_right (Relation.ReflTransGen.single (IStep.normβ x.val))

/-- Associativity of SKI composition under applicative equivalence. -/
theorem appEq_comp_assoc (f g h : ISKSubtype) :
    AppEq (composeISK (composeISK f g) h) (composeISK f (composeISK g h)) := by
  intro x
  let z : ITerm := .app f.val (.app g.val (.app h.val x.val))
  refine ⟨z, ?_, ?_⟩
  · apply Relation.ReflTransGen.trans
    · exact compSKI_beta (composeISK f g).val h.val x.val
    · exact compSKI_beta f.val g.val (.app h.val x.val)
  · apply Relation.ReflTransGen.trans
    · exact compSKI_beta f.val (composeISK g h).val x.val
    · exact IRed_app_right (compSKI_beta g.val h.val x.val)

/-- Congruence of composition for applicative equivalence. -/
theorem appEq_comp_congr {f f' g g' : ISKSubtype}
    (hf : AppEq f f') (hg : AppEq g g') :
    AppEq (composeISK f g) (composeISK f' g') := by
  intro x
  have hleft : OperEq (app_raw (composeISK f g) x)
      (app_raw f (app_raw g x)) :=
    composeISK_beta f g x
  have hright : OperEq (app_raw (composeISK f' g') x)
      (app_raw f' (app_raw g' x)) :=
    composeISK_beta f' g' x
  have hfun : OperEq (app_raw f (app_raw g x)) (app_raw f' (app_raw g x)) :=
    hf (app_raw g x)
  have harg : OperEq (app_raw f' (app_raw g x)) (app_raw f' (app_raw g' x)) :=
    app_congruence f' f' (app_raw g x) (app_raw g' x) (OperEq.refl f') (hg x)
  exact OperEq.trans hleft
    (OperEq.trans hfun
      (OperEq.trans harg (OperEq.symm hright)))

/-- Evidence bundle for the applicative category structure of closed SKI terms.
This is deliberately not a `GArrowFlow`: untyped SKI has no coproduct or
iteration interface here, and none is fabricated. -/
structure ISKCategoryEvidence where
  compose : ISKSubtype → ISKSubtype → ISKSubtype
  identity : ISKSubtype
  compose_beta : ∀ f g x, OperEq (app_raw (compose f g) x) (app_raw f (app_raw g x))
  id_left : ∀ f, AppEq (compose identity f) f
  id_right : ∀ f, AppEq (compose f identity) f
  assoc : ∀ f g h, AppEq (compose (compose f g) h) (compose f (compose g h))
  congr : ∀ {f f' g g'}, AppEq f f' → AppEq g g' → AppEq (compose f g) (compose f' g')

/-- The canonical evidence bundle for the SKI applicative category. -/
def iskCategoryEvidence : ISKCategoryEvidence where
  compose := composeISK
  identity := iskI
  compose_beta := composeISK_beta
  id_left := appEq_comp_id_left
  id_right := appEq_comp_id_right
  assoc := appEq_comp_assoc
  congr := appEq_comp_congr

/-- The normal form reached by `(B I) I`, namely `S (K I) I`. -/
def skiCompIdLeftNF : ITerm :=
  .app (.app .sₛ (.app .konst .norm)) .norm

theorem skiCompIdLeftNF_isISKTerm : ISKTerm skiCompIdLeftNF := by
  unfold skiCompIdLeftNF
  exact ISKTerm.app
    (ISKTerm.app ISKTerm.sₛ (ISKTerm.app ISKTerm.konst ISKTerm.norm))
    ISKTerm.norm

theorem normalI_skiCompIdLeftNF : NormalI skiCompIdLeftNF := by
  intro u hstep
  cases hstep with
  | appL hf =>
      cases hf with
      | appL hs => cases hs
      | appR hki =>
          cases hki with
          | appL hk => cases hk
          | appR hi => cases hi
  | appR hi => cases hi

/-- At `f = I`, the unquotiented composite `(B I) I` reduces to the normal
form `S (K I) I`. -/
theorem composeISK_id_left_id_reduces :
    IRed (composeISK iskI iskI).val skiCompIdLeftNF := by
  unfold skiCompIdLeftNF
  exact IRed_app_left (compSKI_stage iskI.val)

/-- `OperEq` cannot serve as the categorical `HomEq`: even at `f = I`,
`compose I f` and `f` have distinct normal forms and hence are not joinable. -/
theorem not_operEq_comp_id_left_at_id :
    ¬ OperEq (composeISK iskI iskI) iskI := by
  intro h
  rcases h with ⟨v, hcomp, hid⟩
  have hv : ITerm.norm = v := IRed_normal_eq normalI_id hid
  subst v
  have hnfs := isar_fragment_unique_normal_forms
    (composeISK iskI iskI).property
    composeISK_id_left_id_reduces normalI_skiCompIdLeftNF
    hcomp normalI_id
  cases hnfs

/-- The left-identity law of raw composition fails inside the `OperEq` quotient. -/
theorem operEq_comp_id_left_fails :
    ∃ f : ISKSubtype, ¬ OperEq (composeISK iskI f) f :=
  ⟨iskI, not_operEq_comp_id_left_at_id⟩

/-- `S K K`, the archetypal intensional implementation of identity. -/
def skkISK : ISKSubtype :=
  ⟨.app (.app .sₛ .konst) .konst,
   ISKTerm.app (ISKTerm.app ISKTerm.sₛ ISKTerm.konst) ISKTerm.konst⟩

/-- `S K K` is applicatively the identity: both applied sides reach the argument. -/
theorem appEq_skk_id : AppEq skkISK iskI := by
  intro x
  refine ⟨x.val, ?_, ?_⟩
  · apply Relation.ReflTransGen.trans
    · exact Relation.ReflTransGen.single (IStep.sβ .konst .konst x.val)
    · exact Relation.ReflTransGen.single (IStep.konst_macro x.val (.app .konst x.val))
  · exact Relation.ReflTransGen.single (IStep.normβ x.val)

/-- The unapplied term `S K K` is already normal: it is one argument short of
the `S` redex and contains no `I`/`K` redex. -/
theorem normalI_skk : NormalI skkISK.val := by
  intro u hstep
  cases hstep with
  | appL hf =>
      cases hf with
      | appL hs => cases hs
      | appR hk => cases hk
  | appR hk => cases hk

/-- Despite applicative identity, `S K K` and `I` are not joinable: both are
normal and syntactically distinct. -/
theorem not_operEq_skk_id : ¬ OperEq skkISK iskI := by
  intro h
  rcases h with ⟨v, hskk, hid⟩
  have e1 := IRed_normal_eq normalI_skk hskk
  have e2 := IRed_normal_eq normalI_id hid
  cases e1
  cases e2

/-- The extensionality gap: applicative equivalence is strictly coarser than
operational joinability on closed ISK terms. -/
theorem applicative_strictly_coarser :
    ∃ f g : ISKSubtype, AppEq f g ∧ ¬ OperEq f g :=
  ⟨skkISK, iskI, appEq_skk_id, not_operEq_skk_id⟩

end ISAR
