import ISAR.GArrowFlowCore

/-!
# GArrowFree — the free/initial generalized-arrow flow over a signature

This module separates syntax from denotation.  A signature supplies base object
names and leaf generators; the free chart contains exactly the wiring operations
of `GArrowFlow`, observed by exactly the `GArrowFlow` laws and their congruence
closure.  Unlike `C99Arrow`, equality is not inherited from a pre-chosen
denotational semantics.

The initial chart itself is the syntactic setoid object: its homs are syntax
trees and `HomEq` is law-equivalence.  Its exact quotient is obtained by the
chart-independent `GArrowFlow.quot` construction.  Keeping these two objects
distinct is essential in intensional type theory: a function out of a Lean
`Quotient` must respect propositional equality, while interpretation into an
arbitrary target only respects target `HomEq`.
-/

namespace ISAR

/-- A presentation of base objects and leaf generators for a free wiring chart.
    Leaves are indexed only by base objects; coproduct-indexed generators can be
    added as extra wiring if desired, but are not part of the initial data. -/
structure GArrowSig where
  ObjT : Type
  Leaf : ObjT → ObjT → Type

namespace GArrowFree

/-- Free object syntax: base objects closed under binary coproducts. -/
inductive FreeObj (S : GArrowSig) : Type where
  | base : S.ObjT → FreeObj S
  | coprod : FreeObj S → FreeObj S → FreeObj S

/-- Wiring syntax over a signature.  Every non-leaf constructor is exactly one
    `GArrowFlow` operation. -/
inductive FreeSyn (S : GArrowSig) : FreeObj S → FreeObj S → Type where
  | leaf : ∀ {a b}, S.Leaf a b → FreeSyn S (.base a) (.base b)
  | id : ∀ {a}, FreeSyn S a a
  | comp : ∀ {a b c}, FreeSyn S a b → FreeSyn S b c → FreeSyn S a c
  | inl : ∀ {a b}, FreeSyn S a (.coprod a b)
  | inr : ∀ {a b}, FreeSyn S b (.coprod a b)
  | fanin : ∀ {a b c}, FreeSyn S a c → FreeSyn S b c → FreeSyn S (.coprod a b) c
  | iter : ∀ {a b}, FreeSyn S a (.coprod b a) → FreeSyn S a b

/-- Law-equivalence of free wiring terms.  This is the least equivalence closed
    under all wiring congruences and containing exactly the `GArrowFlow` laws.
    In particular, no denotational or observational identifications are added. -/
inductive LawEq (S : GArrowSig) : ∀ {a b : FreeObj S},
    FreeSyn S a b → FreeSyn S a b → Prop where
  | refl : ∀ {a b} (f : FreeSyn S a b), LawEq S f f
  | symm : ∀ {a b} {f g : FreeSyn S a b},
      LawEq S f g → LawEq S g f
  | trans : ∀ {a b} {f g h : FreeSyn S a b},
      LawEq S f g → LawEq S g h → LawEq S f h
  | comp_congr : ∀ {a b c} {f₁ f₂ : FreeSyn S a b} {g₁ g₂ : FreeSyn S b c},
      LawEq S f₁ f₂ → LawEq S g₁ g₂ →
      LawEq S (.comp f₁ g₁) (.comp f₂ g₂)
  | fanin_congr : ∀ {a b c} {f₁ f₂ : FreeSyn S a c} {g₁ g₂ : FreeSyn S b c},
      LawEq S f₁ f₂ → LawEq S g₁ g₂ →
      LawEq S (.fanin f₁ g₁) (.fanin f₂ g₂)
  | iter_congr : ∀ {a b} {f g : FreeSyn S a (.coprod b a)},
      LawEq S f g → LawEq S (.iter f) (.iter g)
  | comp_id_left : ∀ {a b} (f : FreeSyn S a b),
      LawEq S (.comp .id f) f
  | comp_id_right : ∀ {a b} (f : FreeSyn S a b),
      LawEq S (.comp f .id) f
  | comp_assoc : ∀ {a b c d} (f : FreeSyn S a b) (g : FreeSyn S b c)
      (h : FreeSyn S c d),
      LawEq S (.comp (.comp f g) h) (.comp f (.comp g h))
  | fanin_inl : ∀ {a b c} (f : FreeSyn S a c) (g : FreeSyn S b c),
      LawEq S (.comp .inl (.fanin f g)) f
  | fanin_inr : ∀ {a b c} (f : FreeSyn S a c) (g : FreeSyn S b c),
      LawEq S (.comp .inr (.fanin f g)) g
  | fanin_eta : ∀ {a b c} (h : FreeSyn S (.coprod a b) c),
      LawEq S (.fanin (.comp .inl h) (.comp .inr h)) h
  | iter_unfold : ∀ {a b} (f : FreeSyn S a (.coprod b a)),
      LawEq S (.iter f) (.comp f (.fanin .id (.iter f)))
  | iter_natural : ∀ {a b c} (f : FreeSyn S a (.coprod b a))
      (g : FreeSyn S b c),
      LawEq S (.comp (.iter f) g)
        (.iter (.comp f (.fanin (.comp g .inl) .inr)))

/-- The hom-setoid at two free objects. -/
def freeSetoid (S : GArrowSig) (a b : FreeObj S) : Setoid (FreeSyn S a b) where
  r := LawEq S
  iseqv := ⟨fun f => LawEq.refl f,
            fun h => LawEq.symm h,
            fun h₁ h₂ => LawEq.trans h₁ h₂⟩

/-- One-universe object lift needed by the `GArrowFlow.Obj : Type 1` field. -/
abbrev FreeObj1 (S : GArrowSig) : Type 1 := ULift (FreeObj S)

/-- The free/initial `GArrowFlow` over a signature.  Homs are raw syntax and
    `HomEq` is exactly `LawEq`; nothing denotational is quotiented in. -/
def freeArrow (S : GArrowSig) : GArrowFlow where
  Obj := FreeObj1 S
  Hom := fun a b => FreeSyn S a.down b.down
  HomEq := fun f g => LawEq S f g
  is_equiv := fun {_ _} => ⟨fun f => LawEq.refl f,
    fun h => LawEq.symm h,
    fun h₁ h₂ => LawEq.trans h₁ h₂⟩
  id := fun {a} => FreeSyn.id (S := S) (a := a.down)
  comp := fun f g => FreeSyn.comp f g
  sum := fun a b => ULift.up (.coprod a.down b.down)
  inl := fun {a b} => FreeSyn.inl (S := S) (a := a.down) (b := b.down)
  inr := fun {a b} => FreeSyn.inr (S := S) (a := a.down) (b := b.down)
  fanin := fun f g => FreeSyn.fanin f g
  iter := fun f => FreeSyn.iter f
  comp_id_left := fun f => LawEq.comp_id_left f
  comp_id_right := fun f => LawEq.comp_id_right f
  comp_assoc := fun f g h => LawEq.comp_assoc f g h
  comp_congr := fun hf hg => LawEq.comp_congr hf hg
  fanin_inl := fun f g => LawEq.fanin_inl f g
  fanin_inr := fun f g => LawEq.fanin_inr f g
  fanin_congr := fun hf hg => LawEq.fanin_congr hf hg
  fanin_eta := fun h => LawEq.fanin_eta h
  iter_congr := fun h => LawEq.iter_congr h
  iter_unfold := fun f => LawEq.iter_unfold f
  iter_natural := fun f g => LawEq.iter_natural f g

/-- The exact form of the free chart, obtained by quotienting each hom-family by
    `LawEq`.  This is the initial wiring syntax reflected into the exact-chart
    fragment, not the object used for interpretation into non-exact targets. -/
def freeExactArrow (S : GArrowSig) : GArrowFlow := (freeArrow S).quot

/-- The exact free chart is exact by construction. -/
theorem freeExactArrow_exact (S : GArrowSig) : (freeExactArrow S).IsExact :=
  GArrowFlow.quot_exact (freeArrow S)

/-- The hom-family of the exact free chart is literally the `LawEq` quotient. -/
theorem freeExactArrow_hom (S : GArrowSig) (a b : FreeObj1 S) :
    (freeExactArrow S).Hom a b = Quotient (freeSetoid S a.down b.down) := rfl

/-- The law-equivalence quotient projection of the free syntactic chart. -/
def freeToExact (S : GArrowSig) : GArrowFlowHom (freeArrow S) (freeExactArrow S) :=
  GArrowFlow.toQuot (freeArrow S)

section Interpretation

variable {S : GArrowSig} {G : GArrowFlow}

/-- Object interpretation, recursively sending syntactic coproducts to the
    target coproduct operation.  This structural recursion is what makes the
    comparison isomorphism identity-shaped. -/
def interpObj (objI : S.ObjT → G.Obj) : FreeObj S → G.Obj
  | .base a => objI a
  | .coprod x y => G.sum (interpObj objI x) (interpObj objI y)

/-- Syntax interpretation.  Every wiring constructor is mapped to the matching
    target operation; object indices line up definitionally by `interpObj`. -/
def interpSyn (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b)) :
    ∀ {a b : FreeObj S}, FreeSyn S a b →
    G.Hom (interpObj objI a) (interpObj objI b)
  | _, _, .leaf l => leafI l
  | _, _, .id => G.id
  | _, _, .comp f g => G.comp (interpSyn objI leafI f) (interpSyn objI leafI g)
  | _, _, .inl => G.inl
  | _, _, .inr => G.inr
  | _, _, .fanin f g => G.fanin (interpSyn objI leafI f) (interpSyn objI leafI g)
  | _, _, .iter f => G.iter (interpSyn objI leafI f)

/-- The key initiality lemma: interpretation respects exactly the generating
    law-equivalence.  Every equivalence/congruence case is target equivalence or
    congruence; every primitive law is the corresponding target law. -/
theorem interpSyn_respects (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b)) :
    ∀ {a b : FreeObj S} {f g : FreeSyn S a b},
    LawEq S f g →
    G.HomEq (interpSyn objI leafI f) (interpSyn objI leafI g) := by
  intro a b f g h
  induction h with
  | refl f' =>
      exact G.is_equiv.refl _
  | symm _ ih =>
      exact G.is_equiv.symm ih
  | trans _ _ ih₁ ih₂ =>
      exact G.is_equiv.trans ih₁ ih₂
  | comp_congr _ _ ih₁ ih₂ =>
      exact G.comp_congr ih₁ ih₂
  | fanin_congr _ _ ih₁ ih₂ =>
      exact G.fanin_congr ih₁ ih₂
  | iter_congr _ ih =>
      exact G.iter_congr ih
  | comp_id_left f' =>
      exact G.comp_id_left (interpSyn objI leafI f')
  | comp_id_right f' =>
      exact G.comp_id_right (interpSyn objI leafI f')
  | comp_assoc f' g' h' =>
      exact G.comp_assoc (interpSyn objI leafI f') (interpSyn objI leafI g')
        (interpSyn objI leafI h')
  | fanin_inl f' g' =>
      exact G.fanin_inl (interpSyn objI leafI f') (interpSyn objI leafI g')
  | fanin_inr f' g' =>
      exact G.fanin_inr (interpSyn objI leafI f') (interpSyn objI leafI g')
  | fanin_eta h' =>
      exact G.fanin_eta (interpSyn objI leafI h')
  | iter_unfold f' =>
      exact G.iter_unfold (interpSyn objI leafI f')
  | iter_natural f' g' =>
      exact G.iter_natural (interpSyn objI leafI f') (interpSyn objI leafI g')

/-- The structure-preserving interpretation hom out of the free syntactic chart.
    Since objects interpret coproducts structurally, `sumInv` is literally the
    target identity rather than a nontrivial comparison map. -/
def freeInterp (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b)) :
    GArrowFlowHom (freeArrow S) G where
  mapObj := fun a => interpObj objI a.down
  mapHom := fun f => interpSyn objI leafI f
  map_congr := fun h => interpSyn_respects objI leafI h
  map_id := fun {_} => G.is_equiv.refl _
  map_comp := fun _ _ => G.is_equiv.refl _
  sumInv := fun _ _ => G.id
  sumInv_left := by
    intro a b
    exact G.is_equiv.trans (G.comp_id_left _) G.fanin_inl_inr
  sumInv_right := by
    intro a b
    exact G.is_equiv.trans (G.comp_id_right _) G.fanin_inl_inr
  map_iter := by
    intro a b f
    exact G.is_equiv.symm (G.iter_congr (G.comp_id_right (interpSyn objI leafI f)))

/-- The interpretation hom agrees with the object interpretation on base objects. -/
theorem freeInterp_obj_base (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b))
    (a : S.ObjT) :
    (freeInterp objI leafI).mapObj (ULift.up (.base a)) = objI a := rfl

/-- The interpretation hom strictly follows the recursive coproduct object
    interpretation. -/
theorem freeInterp_obj_coprod (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b))
    (x y : FreeObj S) :
    (freeInterp objI leafI).mapObj (ULift.up (.coprod x y)) =
      G.sum ((freeInterp objI leafI).mapObj (ULift.up x))
        ((freeInterp objI leafI).mapObj (ULift.up y)) := rfl

/-- The interpretation hom agrees with leaf interpretation on leaf generators. -/
theorem freeInterp_leaf (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b))
    {a b : S.ObjT} (l : S.Leaf a b) :
    (freeInterp objI leafI).mapHom (FreeSyn.leaf l) = leafI l := rfl

/-- Fixed-object uniqueness of interpretation.  Any section `k` of the same
    objectwise interpretation that preserves leaf generators and every wiring
    operation modulo target `HomEq` agrees with `interpSyn` on every syntactic
    hom, again modulo target `HomEq`.  This is the sharp intensional-type-theory
    form of uniqueness: it quantifies over interpretations at fixed objects,
    avoiding a false object-level strictness claim for weakly coproduct-preserving
    chart homomorphisms. -/
theorem interpSyn_unique (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b))
    (k : ∀ {a b : FreeObj S}, FreeSyn S a b →
      G.Hom (interpObj objI a) (interpObj objI b))
    (k_leaf : ∀ {a b : S.ObjT} (l : S.Leaf a b),
      G.HomEq (k (FreeSyn.leaf l)) (leafI l))
    (k_id : ∀ {a : FreeObj S},
      G.HomEq (k (FreeSyn.id (S := S) (a := a)))
        (@G.id (interpObj objI a)))
    (k_comp : ∀ {a b c : FreeObj S} (f : FreeSyn S a b) (g : FreeSyn S b c),
      G.HomEq (k (FreeSyn.comp f g)) (G.comp (k f) (k g)))
    (k_inl : ∀ {a b : FreeObj S},
      G.HomEq (k (FreeSyn.inl (S := S) (a := a) (b := b)))
        (@G.inl (interpObj objI a) (interpObj objI b)))
    (k_inr : ∀ {a b : FreeObj S},
      G.HomEq (k (FreeSyn.inr (S := S) (a := a) (b := b)))
        (@G.inr (interpObj objI a) (interpObj objI b)))
    (k_fanin : ∀ {a b c : FreeObj S} (f : FreeSyn S a c) (g : FreeSyn S b c),
      G.HomEq (k (FreeSyn.fanin f g)) (G.fanin (k f) (k g)))
    (k_iter : ∀ {a b : FreeObj S} (f : FreeSyn S a (.coprod b a)),
      G.HomEq (k (FreeSyn.iter f)) (G.iter (k f)))
    {a b : FreeObj S} (f : FreeSyn S a b) :
    G.HomEq (k f) (interpSyn objI leafI f) := by
  induction f with
  | leaf l =>
      exact k_leaf l
  | id =>
      exact k_id
  | comp f g ihf ihg =>
      exact G.is_equiv.trans (k_comp f g) (G.comp_congr ihf ihg)
  | inl =>
      exact k_inl
  | inr =>
      exact k_inr
  | fanin f g ihf ihg =>
      exact G.is_equiv.trans (k_fanin f g) (G.fanin_congr ihf ihg)
  | iter f ihf =>
      exact G.is_equiv.trans (k_iter f) (G.iter_congr ihf)

/-- Interpretation into an exact target descends further through the exact free
    chart by the chart-independent quotient factorization. -/
def freeExactInterp (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b))
    (hG : G.IsExact) : GArrowFlowHom (freeExactArrow S) G :=
  GArrowFlow.factorQuot (freeInterp objI leafI) hG

/-- The exact-target factorization commutes with the law quotient on syntax. -/
theorem freeExactInterp_comm (objI : S.ObjT → G.Obj)
    (leafI : ∀ {a b}, S.Leaf a b → G.Hom (objI a) (objI b))
    (hG : G.IsExact) {a b : FreeObj1 S} (f : (freeArrow S).Hom a b) :
    (freeExactInterp objI leafI hG).mapHom ((freeToExact S).mapHom f) =
      (freeInterp objI leafI).mapHom f :=
  GArrowFlow.factorQuot_comm (freeInterp objI leafI) hG f

end Interpretation

end GArrowFree

end ISAR
