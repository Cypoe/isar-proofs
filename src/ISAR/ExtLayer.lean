import ISAR.GArrowISK

namespace ISAR

/-!
# The extensional invariant layer

`InvariantLayer` quotients closed SKI terms by operational joinability.  This
file forms the strictly coarser quotient by applicative equivalence: two terms
are identified when they agree on every closed argument.  Composition descends
to this quotient, so the applicative category laws proved in `GArrowISK.lean`
become actual equalities rather than merely `AppEq` witnesses.  Raw application
does not descend: the file proves a concrete `K`-counterexample to the required
congruence, so no application operator is fabricated.

The map `extCollapse` is the canonical collapse of the intensional layer onto
this extensional layer.  The `S K K`/`I` witness proves that the collapse is
strict: extensional equality is not just another presentation of the
operational quotient.
-/

/-- The extensional layer: closed ISK terms modulo applicative equivalence. -/
def ExtLayer : Type := Quotient appEqSetoid

/-- Canonical projection of a closed ISK term into the extensional layer. -/
def toExtLayer (t : ISKSubtype) : ExtLayer :=
  Quotient.mk _ t

/-- Identity in the extensional applicative category. -/
def ExtLayer.id : ExtLayer :=
  toExtLayer iskI

/-- The `K` combinator as a closed ISK term. -/
def iskK : ISKSubtype :=
  ⟨.konst, ISKTerm.konst⟩

/-- One step of the fused `K` macro on closed ISK terms. -/
theorem konst_app_red (g x : ISKSubtype) :
    IRed (app_raw (app_raw iskK g) x).val g.val :=
  Relation.ReflTransGen.single (IStep.konst_macro g.val x.val)

/-- Raw application is not a congruence for applicative equivalence: although
`S K K` and `I` agree on every argument, `K (S K K)` and `K I` do not.  When
either is applied to an argument, the `K` macro erases that argument and exposes
the original, operationally distinct implementation. -/
theorem not_appEq_konst_skk_id :
    ¬ AppEq (app_raw iskK skkISK) (app_raw iskK iskI) := by
  intro happ
  rcases happ iskI with ⟨v, hleft, hright⟩
  have hleft_to_skk : IRed (app_raw (app_raw iskK skkISK) iskI).val skkISK.val :=
    konst_app_red skkISK iskI
  have hright_to_id : IRed (app_raw (app_raw iskK iskI) iskI).val iskI.val :=
    konst_app_red iskI iskI
  have hleft_isISK : ISKTerm (app_raw (app_raw iskK skkISK) iskI).val :=
    (app_raw (app_raw iskK skkISK) iskI).property
  have hright_isISK : ISKTerm (app_raw (app_raw iskK iskI) iskI).val :=
    (app_raw (app_raw iskK iskI) iskI).property
  rcases isar_fragment_confluence hleft_isISK hleft_to_skk hleft with
    ⟨z, hskk_z, hv_z, _⟩
  have hz : skkISK.val = z := IRed_normal_eq normalI_skk hskk_z
  subst z
  rcases isar_fragment_confluence hright_isISK hright_to_id hright with
    ⟨w, hid_w, hv_w, _⟩
  have hw : iskI.val = w := IRed_normal_eq normalI_id hid_w
  subst w
  have hv_isISK : ISKTerm v := ISKTerm_IRed_preserved hleft_isISK hleft
  rcases isar_fragment_confluence hv_isISK hv_z hv_w with ⟨z, hskk_z, hid_z, _⟩
  exact not_operEq_skk_id ⟨z, hskk_z, hid_z⟩

/-- Explicit counterexample to congruence of raw application under `AppEq`.
Consequently raw application cannot descend to `ExtLayer`; only composition,
which uses its arguments applicatively, is quotiented here. -/
theorem appEq_app_congruence_fails :
    ∃ f f' g g' : ISKSubtype,
      AppEq f f' ∧ AppEq g g' ∧
        ¬ AppEq (app_raw f g) (app_raw f' g') :=
  ⟨iskK, iskK, skkISK, iskI,
   AppEq.refl iskK, appEq_skk_id, not_appEq_konst_skk_id⟩

/-- Therefore no operator on the extensional quotient can represent raw
application of representatives.  This is a proved refusal, not a missing
well-definedness proof. -/
theorem no_extLayer_raw_application :
    ¬ ∃ ap : ExtLayer → ExtLayer → ExtLayer,
      ∀ f g : ISKSubtype,
        ap (toExtLayer f) (toExtLayer g) = toExtLayer (app_raw f g) := by
  intro h
  rcases h with ⟨ap, hap⟩
  have hskk_id : toExtLayer skkISK = toExtLayer iskI :=
    Quotient.sound appEq_skk_id
  have hclasses :
      toExtLayer (app_raw iskK skkISK) = toExtLayer (app_raw iskK iskI) := by
    calc
      toExtLayer (app_raw iskK skkISK)
          = ap (toExtLayer iskK) (toExtLayer skkISK) := (hap iskK skkISK).symm
      _ = ap (toExtLayer iskK) (toExtLayer iskI) := by rw [hskk_id]
      _ = toExtLayer (app_raw iskK iskI) := hap iskK iskI
  have happ : AppEq (app_raw iskK skkISK) (app_raw iskK iskI) :=
    @Quotient.exact ISKSubtype appEqSetoid
      (app_raw iskK skkISK) (app_raw iskK iskI) hclasses
  exact not_appEq_konst_skk_id happ

/-- Composition descended to the extensional layer. -/
def ExtLayer.comp (f g : ExtLayer) : ExtLayer :=
  @Quotient.lift₂ ISKSubtype ISKSubtype ExtLayer appEqSetoid appEqSetoid
    (fun f g => Quotient.mk _ (composeISK f g))
    (fun _ _ _ _ hf hg => Quotient.sound (appEq_comp_congr hf hg)) f g

/-- Left identity holds as an equality in the extensional layer. -/
theorem ext_comp_id_left (f : ExtLayer) :
    ExtLayer.comp ExtLayer.id f = f := by
  refine Quotient.inductionOn f ?_
  intro f'
  exact Quotient.sound (appEq_comp_id_left f')

/-- Right identity holds as an equality in the extensional layer. -/
theorem ext_comp_id_right (f : ExtLayer) :
    ExtLayer.comp f ExtLayer.id = f := by
  refine Quotient.inductionOn f ?_
  intro f'
  exact Quotient.sound (appEq_comp_id_right f')

/-- Associativity holds as an equality in the extensional layer. -/
theorem ext_comp_assoc (f g h : ExtLayer) :
    ExtLayer.comp (ExtLayer.comp f g) h =
      ExtLayer.comp f (ExtLayer.comp g h) := by
  refine Quotient.inductionOn₃ f g h ?_
  intro f' g' h'
  exact Quotient.sound (appEq_comp_assoc f' g' h')

/-- Operational joinability implies applicative equivalence. -/
theorem operEq_to_appEq {f g : ISKSubtype} (h : OperEq f g) : AppEq f g := by
  intro x
  exact app_congruence f g x x h (OperEq.refl x)

/-- The canonical collapse of the intensional invariant layer onto the
extensional layer. -/
def extCollapse : InvariantLayer → ExtLayer :=
  Quotient.lift toExtLayer (fun _ _ h => Quotient.sound (operEq_to_appEq h))

/-- The collapse commutes definitionally with both canonical projections. -/
theorem extCollapse_toInvariantLayer (t : ISKSubtype) :
    extCollapse (toInvariantLayer t) = toExtLayer t :=
  rfl

/-- Every extensional class is the collapse of its operational class. -/
theorem extCollapse_surjective : Function.Surjective extCollapse := by
  intro q
  induction q using Quotient.ind with
  | _ t =>
      exact ⟨toInvariantLayer t, rfl⟩

/-- The collapse is strict: `S K K` and `I` have the same extensional image
but different operational classes. -/
theorem extCollapse_strict :
    extCollapse (toInvariantLayer skkISK) = extCollapse (toInvariantLayer iskI) ∧
      toInvariantLayer skkISK ≠ toInvariantLayer iskI := by
  constructor
  · calc
      extCollapse (toInvariantLayer skkISK) = toExtLayer skkISK := rfl
      _ = toExtLayer iskI := Quotient.sound appEq_skk_id
      _ = extCollapse (toInvariantLayer iskI) := rfl
  · intro hq
    have hmk : Quotient.mk operEqSetoid skkISK = Quotient.mk operEqSetoid iskI := hq
    have hop : OperEq skkISK iskI :=
      @Quotient.exact ISKSubtype operEqSetoid skkISK iskI hmk
    exact not_operEq_skk_id hop

/-- Consequently the intensional-to-extensional collapse is not injective. -/
theorem extCollapse_not_injective : ¬ Function.Injective extCollapse := by
  intro hinj
  rcases extCollapse_strict with ⟨hcollapse, hdistinct⟩
  exact hdistinct (hinj hcollapse)

end ISAR
