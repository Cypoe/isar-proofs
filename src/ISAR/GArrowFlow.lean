import ISAR.FlowDialect

/-!
# GArrowFlow — Generalized Arrows with Choice and Elgot Iteration

Megacz's Generalized Arrows (multi-level languages without `arr : (a → b) → g a b`),
extended with coproduct choice (`fanin`, matching Koru `KArm` branch dispatch) and
Elgot feedback (`iter`, matching `KFlow.preLabel` / `KArmNode.jump`).

This module lifts `ObservationRegime P` (a setoid of closed terms) to a
setoid-enriched category of staged morphisms (`GArrowFlow`):

* `GArrowFlow` — guest category with composition, coproduct choice, and feedback,
  observed modulo `HomEq`. Deliberately omits `arr` so host functions cannot leak
  into guest dialects.
* `GArrowFlowHom` — structure-preserving realization between two `GArrowFlow`
  regimes (flattening / compilation that respects `id`, `comp`, `fanin`, `iter`).
* `FuelHom` & `koruSemanticArrow` — the semantic `GArrowFlow` instance backed by
  fuel-monotone partial transitions, directly reusing `runK_mono`.
* `denoteInvoke` & `denoteFlow` — compositional `FuelHom` denotations of
  `KGraph`/`KOracle` invocations and `KFlow`s, plus a single-step `iter` unfolding
  matching `runK ... (.loop ...)`.
-/

namespace ISAR

/-! ## Core Generalized Arrow with Choice + Elgot Iteration -/

/-- A staged / categorical observation regime: morphisms between typed ports,
    with coproduct choice (`tor` exits) and feedback (`#label` loops),
    observed modulo `HomEq`. No `arr` — host functions are not embedded.
    `Obj` sits a universe up (`Type 1`) so charts may take `Obj := Type`
    itself — every carrier's object space is `Type`-level. -/
structure GArrowFlow : Type 2 where
  Obj      : Type 1
  Hom      : Obj → Obj → Type
  HomEq    : ∀ {a b}, Hom a b → Hom a b → Prop
  is_equiv : ∀ {a b}, Equivalence (@HomEq a b)

  -- Category
  id   : ∀ {a}, Hom a a
  comp : ∀ {a b c}, Hom a b → Hom b c → Hom a c

  -- Coproduct choice (multi-exit routing)
  sum   : Obj → Obj → Obj
  inl   : ∀ {a b}, Hom a (sum a b)
  inr   : ∀ {a b}, Hom b (sum a b)
  fanin : ∀ {a b c}, Hom a c → Hom b c → Hom (sum a b) c

  -- Elgot iteration / feedback: `a → (b ⊕ a)` exits on `inl b`, loops on `inr a`
  iter : ∀ {a b}, Hom a (sum b a) → Hom a b

  -- Categorical laws modulo `HomEq`
  comp_id_left  : ∀ {a b} (f : Hom a b), HomEq (comp id f) f
  comp_id_right : ∀ {a b} (f : Hom a b), HomEq (comp f id) f
  comp_assoc    : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
      HomEq (comp (comp f g) h) (comp f (comp g h))
  comp_congr    : ∀ {a b c} {f1 f2 : Hom a b} {g1 g2 : Hom b c},
      HomEq f1 f2 → HomEq g1 g2 → HomEq (comp f1 g1) (comp f2 g2)

  -- Coproduct beta laws modulo `HomEq`
  fanin_inl : ∀ {a b c} (f : Hom a c) (g : Hom b c),
      HomEq (comp inl (fanin f g)) f
  fanin_inr : ∀ {a b c} (f : Hom a c) (g : Hom b c),
      HomEq (comp inr (fanin f g)) g

  -- Coproduct congruence & uniqueness (eta) modulo `HomEq`
  fanin_congr : ∀ {a b c} {f1 f2 : Hom a c} {g1 g2 : Hom b c},
      HomEq f1 f2 → HomEq g1 g2 → HomEq (fanin f1 g1) (fanin f2 g2)
  fanin_eta : ∀ {a b c} (h : Hom (sum a b) c),
      HomEq (fanin (comp inl h) (comp inr h)) h

  -- Elgot iteration laws modulo `HomEq` (prevents faking `iter`)
  iter_congr : ∀ {a b} {f g : Hom a (sum b a)},
      HomEq f g → HomEq (iter f) (iter g)
  iter_unfold : ∀ {a b} (f : Hom a (sum b a)),
      HomEq (iter f) (comp f (fanin id (iter f)))
  iter_natural : ∀ {a b c} (f : Hom a (sum b a)) (g : Hom b c),
      HomEq (comp (iter f) g) (iter (comp f (fanin (comp g inl) inr)))

/-- Surjective pairing for the coproduct, `fanin inl inr ≍ id` —
    derived from `fanin_eta` applied to `id`. -/
theorem GArrowFlow.fanin_inl_inr (G : GArrowFlow) {a b : G.Obj} :
    G.HomEq (G.fanin (@G.inl a b) (@G.inr a b)) (@G.id (G.sum a b)) :=
  G.is_equiv.trans
    (G.is_equiv.symm
      (G.fanin_congr (G.comp_id_right (@G.inl a b)) (G.comp_id_right (@G.inr a b))))
    (G.fanin_eta (@G.id (G.sum a b)))

/-- A structure-preserving realization functor between two `GArrowFlow` regimes
    (flattening / target emission that preserves wiring modulo target `HomEq`).
    Coproducts are preserved up to the canonical comparison isomorphism
    `sumFwd`/`sumInv`, so no object-level equalities are forced. -/
structure GArrowFlowHom (G1 G2 : GArrowFlow) : Type 2 where
  mapObj : G1.Obj → G2.Obj
  mapHom : ∀ {a b}, G1.Hom a b → G2.Hom (mapObj a) (mapObj b)
  map_congr : ∀ {a b} {f g : G1.Hom a b},
      G1.HomEq f g → G2.HomEq (mapHom f) (mapHom g)
  map_id : ∀ {a}, G2.HomEq (mapHom (@G1.id a)) (@G2.id (mapObj a))
  map_comp : ∀ {a b c} (f : G1.Hom a b) (g : G1.Hom b c),
      G2.HomEq (mapHom (G1.comp f g)) (G2.comp (mapHom f) (mapHom g))
  -- Coproduct preservation via inverse to `G2.fanin (mapHom G1.inl) (mapHom G1.inr)`
  sumInv : ∀ a b, G2.Hom (mapObj (G1.sum a b)) (G2.sum (mapObj a) (mapObj b))
  sumInv_left : ∀ a b,
      G2.HomEq (G2.comp (sumInv a b)
                  (G2.fanin (mapHom (@G1.inl a b)) (mapHom (@G1.inr a b))))
               (@G2.id (mapObj (G1.sum a b)))
  sumInv_right : ∀ a b,
      G2.HomEq (G2.comp (G2.fanin (mapHom (@G1.inl a b)) (mapHom (@G1.inr a b)))
                  (sumInv a b))
               (@G2.id (G2.sum (mapObj a) (mapObj b)))
  -- Elgot iteration preservation
  map_iter : ∀ {a b} (f : G1.Hom a (G1.sum b a)),
      G2.HomEq (mapHom (G1.iter f)) (G2.iter (G2.comp (mapHom f) (sumInv b a)))

/-- The canonical coproduct comparison `G2.sum (F a) (F b) → F (G1.sum a b)`. -/
def GArrowFlowHom.sumFwd {G1 G2 : GArrowFlow} (F : GArrowFlowHom G1 G2) (a b : G1.Obj) :
    G2.Hom (G2.sum (F.mapObj a) (F.mapObj b)) (F.mapObj (G1.sum a b)) :=
  G2.fanin (F.mapHom (@G1.inl a b)) (F.mapHom (@G1.inr a b))

/-- `mapHom` commutes with `inl` through `sumInv`. -/
theorem GArrowFlowHom.map_inl {G1 G2 : GArrowFlow} (F : GArrowFlowHom G1 G2) (a b : G1.Obj) :
    G2.HomEq (G2.comp (F.mapHom (@G1.inl a b)) (F.sumInv a b))
             (@G2.inl (F.mapObj a) (F.mapObj b)) := by
  have h1 : G2.HomEq (F.mapHom (@G1.inl a b))
      (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (F.sumFwd a b)) :=
    G2.is_equiv.symm (G2.fanin_inl (F.mapHom (@G1.inl a b)) (F.mapHom (@G1.inr a b)))
  have h2 : G2.HomEq
      (G2.comp (F.mapHom (@G1.inl a b)) (F.sumInv a b))
      (G2.comp (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (F.sumFwd a b)) (F.sumInv a b)) :=
    G2.comp_congr h1 (G2.is_equiv.refl _)
  have h3 : G2.HomEq
      (G2.comp (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (F.sumFwd a b)) (F.sumInv a b))
      (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (G2.comp (F.sumFwd a b) (F.sumInv a b))) :=
    G2.comp_assoc _ _ _
  have h4 : G2.HomEq
      (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (G2.comp (F.sumFwd a b) (F.sumInv a b)))
      (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (@G2.id (G2.sum (F.mapObj a) (F.mapObj b)))) :=
    G2.comp_congr (G2.is_equiv.refl _) (F.sumInv_right a b)
  have h5 : G2.HomEq
      (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (@G2.id (G2.sum (F.mapObj a) (F.mapObj b))))
      (@G2.inl (F.mapObj a) (F.mapObj b)) :=
    G2.comp_id_right _
  exact G2.is_equiv.trans h2 (G2.is_equiv.trans h3 (G2.is_equiv.trans h4 h5))

/-- `mapHom` commutes with `inr` through `sumInv`. -/
theorem GArrowFlowHom.map_inr {G1 G2 : GArrowFlow} (F : GArrowFlowHom G1 G2) (a b : G1.Obj) :
    G2.HomEq (G2.comp (F.mapHom (@G1.inr a b)) (F.sumInv a b))
             (@G2.inr (F.mapObj a) (F.mapObj b)) := by
  have h1 : G2.HomEq (F.mapHom (@G1.inr a b))
      (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (F.sumFwd a b)) :=
    G2.is_equiv.symm (G2.fanin_inr (F.mapHom (@G1.inl a b)) (F.mapHom (@G1.inr a b)))
  have h2 : G2.HomEq
      (G2.comp (F.mapHom (@G1.inr a b)) (F.sumInv a b))
      (G2.comp (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (F.sumFwd a b)) (F.sumInv a b)) :=
    G2.comp_congr h1 (G2.is_equiv.refl _)
  have h3 : G2.HomEq
      (G2.comp (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (F.sumFwd a b)) (F.sumInv a b))
      (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (G2.comp (F.sumFwd a b) (F.sumInv a b))) :=
    G2.comp_assoc _ _ _
  have h4 : G2.HomEq
      (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (G2.comp (F.sumFwd a b) (F.sumInv a b)))
      (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (@G2.id (G2.sum (F.mapObj a) (F.mapObj b)))) :=
    G2.comp_congr (G2.is_equiv.refl _) (F.sumInv_right a b)
  have h5 : G2.HomEq
      (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (@G2.id (G2.sum (F.mapObj a) (F.mapObj b))))
      (@G2.inr (F.mapObj a) (F.mapObj b)) :=
    G2.comp_id_right _
  exact G2.is_equiv.trans h2 (G2.is_equiv.trans h3 (G2.is_equiv.trans h4 h5))

/-- `mapHom` commutes with `fanin` through `sumInv` — the real coproduct
    preservation statement, recovered from `fanin_eta` uniqueness in `G2`. -/
theorem GArrowFlowHom.map_fanin {G1 G2 : GArrowFlow} (F : GArrowFlowHom G1 G2)
    {a b c : G1.Obj} (f : G1.Hom a c) (g : G1.Hom b c) :
    G2.HomEq (F.mapHom (G1.fanin f g))
             (G2.comp (F.sumInv a b) (G2.fanin (F.mapHom f) (F.mapHom g))) := by
  -- Injection calculation: `inl ; sumFwd ; mapHom (fanin f g) ≍ mapHom f`.
  have hinl : G2.HomEq
      (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b))
        (G2.comp (F.sumFwd a b) (F.mapHom (G1.fanin f g))))
      (F.mapHom f) := by
    have s1 : G2.HomEq
        (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b))
          (G2.comp (F.sumFwd a b) (F.mapHom (G1.fanin f g))))
        (G2.comp (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (F.sumFwd a b))
          (F.mapHom (G1.fanin f g))) :=
      G2.is_equiv.symm (G2.comp_assoc _ _ _)
    have s2 : G2.HomEq
        (G2.comp (G2.comp (@G2.inl (F.mapObj a) (F.mapObj b)) (F.sumFwd a b))
          (F.mapHom (G1.fanin f g)))
        (G2.comp (F.mapHom (@G1.inl a b)) (F.mapHom (G1.fanin f g))) :=
      G2.comp_congr (G2.fanin_inl _ _) (G2.is_equiv.refl _)
    have s3 : G2.HomEq
        (G2.comp (F.mapHom (@G1.inl a b)) (F.mapHom (G1.fanin f g)))
        (F.mapHom (G1.comp (@G1.inl a b) (G1.fanin f g))) :=
      G2.is_equiv.symm (F.map_comp _ _)
    have s4 : G2.HomEq
        (F.mapHom (G1.comp (@G1.inl a b) (G1.fanin f g))) (F.mapHom f) :=
      F.map_congr (G1.fanin_inl f g)
    exact G2.is_equiv.trans s1 (G2.is_equiv.trans s2 (G2.is_equiv.trans s3 s4))
  have hinr : G2.HomEq
      (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b))
        (G2.comp (F.sumFwd a b) (F.mapHom (G1.fanin f g))))
      (F.mapHom g) := by
    have s1 : G2.HomEq
        (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b))
          (G2.comp (F.sumFwd a b) (F.mapHom (G1.fanin f g))))
        (G2.comp (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (F.sumFwd a b))
          (F.mapHom (G1.fanin f g))) :=
      G2.is_equiv.symm (G2.comp_assoc _ _ _)
    have s2 : G2.HomEq
        (G2.comp (G2.comp (@G2.inr (F.mapObj a) (F.mapObj b)) (F.sumFwd a b))
          (F.mapHom (G1.fanin f g)))
        (G2.comp (F.mapHom (@G1.inr a b)) (F.mapHom (G1.fanin f g))) :=
      G2.comp_congr (G2.fanin_inr _ _) (G2.is_equiv.refl _)
    have s3 : G2.HomEq
        (G2.comp (F.mapHom (@G1.inr a b)) (F.mapHom (G1.fanin f g)))
        (F.mapHom (G1.comp (@G1.inr a b) (G1.fanin f g))) :=
      G2.is_equiv.symm (F.map_comp _ _)
    have s4 : G2.HomEq
        (F.mapHom (G1.comp (@G1.inr a b) (G1.fanin f g))) (F.mapHom g) :=
      F.map_congr (G1.fanin_inr f g)
    exact G2.is_equiv.trans s1 (G2.is_equiv.trans s2 (G2.is_equiv.trans s3 s4))
  -- `comp sumFwd (mapHom (fanin f g)) ≍ fanin (mapHom f) (mapHom g)` by eta.
  have hcomp : G2.HomEq
      (G2.comp (F.sumFwd a b) (F.mapHom (G1.fanin f g)))
      (G2.fanin (F.mapHom f) (F.mapHom g)) :=
    G2.is_equiv.trans
      (G2.is_equiv.symm (G2.fanin_eta (G2.comp (F.sumFwd a b) (F.mapHom (G1.fanin f g)))))
      (G2.fanin_congr hinl hinr)
  -- Cancel `sumFwd` on the left of `mapHom (fanin f g)` via `sumInv`.
  have e1 : G2.HomEq (F.mapHom (G1.fanin f g))
      (G2.comp (@G2.id (F.mapObj (G1.sum a b))) (F.mapHom (G1.fanin f g))) :=
    G2.is_equiv.symm (G2.comp_id_left _)
  have e2 : G2.HomEq
      (G2.comp (@G2.id (F.mapObj (G1.sum a b))) (F.mapHom (G1.fanin f g)))
      (G2.comp (G2.comp (F.sumInv a b) (F.sumFwd a b)) (F.mapHom (G1.fanin f g))) :=
    G2.comp_congr (G2.is_equiv.symm (F.sumInv_left a b)) (G2.is_equiv.refl _)
  have e3 : G2.HomEq
      (G2.comp (G2.comp (F.sumInv a b) (F.sumFwd a b)) (F.mapHom (G1.fanin f g)))
      (G2.comp (F.sumInv a b) (G2.comp (F.sumFwd a b) (F.mapHom (G1.fanin f g)))) :=
    G2.comp_assoc _ _ _
  have e4 : G2.HomEq
      (G2.comp (F.sumInv a b) (G2.comp (F.sumFwd a b) (F.mapHom (G1.fanin f g))))
      (G2.comp (F.sumInv a b) (G2.fanin (F.mapHom f) (F.mapHom g))) :=
    G2.comp_congr (G2.is_equiv.refl _) hcomp
  exact G2.is_equiv.trans e1 (G2.is_equiv.trans e2 (G2.is_equiv.trans e3 e4))

/-- Identity `GArrowFlow` homomorphism. -/
def GArrowFlowHom.id (G : GArrowFlow) : GArrowFlowHom G G where
  mapObj := fun a => a
  mapHom := fun f => f
  map_congr := fun h => h
  map_id := fun {a} => G.is_equiv.refl (@G.id a)
  map_comp := fun f g => G.is_equiv.refl (G.comp f g)
  sumInv := fun _ _ => G.id
  sumInv_left := fun a b =>
    G.is_equiv.trans (G.comp_id_left _) (G.fanin_inl_inr)
  sumInv_right := fun a b =>
    G.is_equiv.trans (G.comp_id_right _) (G.fanin_inl_inr)
  map_iter := fun f =>
    G.is_equiv.symm (G.iter_congr (G.comp_id_right f))

/-- Composition of `GArrowFlow` homomorphisms; coproduct comparison maps
    compose through `sumInv`. -/
def GArrowFlowHom.comp {G1 G2 G3 : GArrowFlow} (F : GArrowFlowHom G1 G2)
    (H : GArrowFlowHom G2 G3) : GArrowFlowHom G1 G3 where
  mapObj := fun a => H.mapObj (F.mapObj a)
  mapHom := fun f => H.mapHom (F.mapHom f)
  map_congr := fun h => H.map_congr (F.map_congr h)
  map_id := fun {a} =>
    G3.is_equiv.trans (H.map_congr F.map_id) H.map_id
  map_comp := fun f g =>
    G3.is_equiv.trans (H.map_congr (F.map_comp f g)) (H.map_comp _ _)
  sumInv := fun a b =>
    G3.comp (H.mapHom (F.sumInv a b)) (H.sumInv (F.mapObj a) (F.mapObj b))
  sumInv_left := by
    intro a b
    have h1 : G3.HomEq
        (G3.comp (G3.comp (H.mapHom (F.sumInv a b)) (H.sumInv (F.mapObj a) (F.mapObj b)))
                 (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b))) (H.mapHom (F.mapHom (@G1.inr a b)))))
        (G3.comp (H.mapHom (F.sumInv a b))
                 (G3.comp (H.sumInv (F.mapObj a) (F.mapObj b))
                          (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                   (H.mapHom (F.mapHom (@G1.inr a b)))))) :=
      G3.comp_assoc _ _ _
    have h2 : G3.HomEq
        (G3.comp (H.sumInv (F.mapObj a) (F.mapObj b))
                 (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b))) (H.mapHom (F.mapHom (@G1.inr a b)))))
        (H.mapHom (F.sumFwd a b)) :=
      G3.is_equiv.symm (H.map_fanin (F.mapHom (@G1.inl a b)) (F.mapHom (@G1.inr a b)))
    have h3 : G3.HomEq
        (G3.comp (H.mapHom (F.sumInv a b))
                 (G3.comp (H.sumInv (F.mapObj a) (F.mapObj b))
                          (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                   (H.mapHom (F.mapHom (@G1.inr a b))))))
        (G3.comp (H.mapHom (F.sumInv a b)) (H.mapHom (F.sumFwd a b))) :=
      G3.comp_congr (G3.is_equiv.refl _) h2
    have h4 : G3.HomEq
        (G3.comp (H.mapHom (F.sumInv a b)) (H.mapHom (F.sumFwd a b)))
        (H.mapHom (G2.comp (F.sumInv a b) (F.sumFwd a b))) :=
      G3.is_equiv.symm (H.map_comp _ _)
    have h5 : G3.HomEq
        (H.mapHom (G2.comp (F.sumInv a b) (F.sumFwd a b)))
        (H.mapHom (@G2.id (F.mapObj (G1.sum a b)))) :=
      H.map_congr (F.sumInv_left a b)
    have h6 : G3.HomEq
        (H.mapHom (@G2.id (F.mapObj (G1.sum a b))))
        (@G3.id (H.mapObj (F.mapObj (G1.sum a b)))) :=
      H.map_id
    exact G3.is_equiv.trans h1 (G3.is_equiv.trans h3 (G3.is_equiv.trans h4 (G3.is_equiv.trans h5 h6)))
  sumInv_right := by
    intro a b
    -- Injection calculation for `comp T3 (H.mapHom (F.sumInv a b))`.
    have hinl : G3.HomEq
        (G3.comp (@G3.inl (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))
                 (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                    (H.mapHom (F.mapHom (@G1.inr a b))))
                          (H.mapHom (F.sumInv a b))))
        (H.mapHom (@G2.inl (F.mapObj a) (F.mapObj b))) := by
      have s1 : G3.HomEq
          (G3.comp (@G3.inl (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))
                   (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                      (H.mapHom (F.mapHom (@G1.inr a b))))
                            (H.mapHom (F.sumInv a b))))
          (G3.comp (G3.comp (@G3.inl (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))
                            (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                      (H.mapHom (F.mapHom (@G1.inr a b)))))
                   (H.mapHom (F.sumInv a b))) :=
        G3.is_equiv.symm (G3.comp_assoc _ _ _)
      have s2 : G3.HomEq
          (G3.comp (G3.comp (@G3.inl (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))
                            (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                      (H.mapHom (F.mapHom (@G1.inr a b)))))
                   (H.mapHom (F.sumInv a b)))
          (G3.comp (H.mapHom (F.mapHom (@G1.inl a b))) (H.mapHom (F.sumInv a b))) :=
        G3.comp_congr (G3.fanin_inl _ _) (G3.is_equiv.refl _)
      have s3 : G3.HomEq
          (G3.comp (H.mapHom (F.mapHom (@G1.inl a b))) (H.mapHom (F.sumInv a b)))
          (H.mapHom (G2.comp (F.mapHom (@G1.inl a b)) (F.sumInv a b))) :=
        G3.is_equiv.symm (H.map_comp _ _)
      have s4 : G3.HomEq
          (H.mapHom (G2.comp (F.mapHom (@G1.inl a b)) (F.sumInv a b)))
          (H.mapHom (@G2.inl (F.mapObj a) (F.mapObj b))) :=
        H.map_congr (F.map_inl a b)
      exact G3.is_equiv.trans s1 (G3.is_equiv.trans s2 (G3.is_equiv.trans s3 s4))
    have hinr : G3.HomEq
        (G3.comp (@G3.inr (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))
                 (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                    (H.mapHom (F.mapHom (@G1.inr a b))))
                          (H.mapHom (F.sumInv a b))))
        (H.mapHom (@G2.inr (F.mapObj a) (F.mapObj b))) := by
      have s1 : G3.HomEq
          (G3.comp (@G3.inr (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))
                   (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                      (H.mapHom (F.mapHom (@G1.inr a b))))
                            (H.mapHom (F.sumInv a b))))
          (G3.comp (G3.comp (@G3.inr (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))
                            (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                      (H.mapHom (F.mapHom (@G1.inr a b)))))
                   (H.mapHom (F.sumInv a b))) :=
        G3.is_equiv.symm (G3.comp_assoc _ _ _)
      have s2 : G3.HomEq
          (G3.comp (G3.comp (@G3.inr (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))
                            (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                      (H.mapHom (F.mapHom (@G1.inr a b)))))
                   (H.mapHom (F.sumInv a b)))
          (G3.comp (H.mapHom (F.mapHom (@G1.inr a b))) (H.mapHom (F.sumInv a b))) :=
        G3.comp_congr (G3.fanin_inr _ _) (G3.is_equiv.refl _)
      have s3 : G3.HomEq
          (G3.comp (H.mapHom (F.mapHom (@G1.inr a b))) (H.mapHom (F.sumInv a b)))
          (H.mapHom (G2.comp (F.mapHom (@G1.inr a b)) (F.sumInv a b))) :=
        G3.is_equiv.symm (H.map_comp _ _)
      have s4 : G3.HomEq
          (H.mapHom (G2.comp (F.mapHom (@G1.inr a b)) (F.sumInv a b)))
          (H.mapHom (@G2.inr (F.mapObj a) (F.mapObj b))) :=
        H.map_congr (F.map_inr a b)
      exact G3.is_equiv.trans s1 (G3.is_equiv.trans s2 (G3.is_equiv.trans s3 s4))
    -- `comp T3 (H.mapHom (F.sumInv a b)) ≍ H.sumFwd (F a) (F b)` by eta in G3.
    have hX : G3.HomEq
        (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                           (H.mapHom (F.mapHom (@G1.inr a b))))
                 (H.mapHom (F.sumInv a b)))
        (H.sumFwd (F.mapObj a) (F.mapObj b)) :=
      G3.is_equiv.trans
        (G3.is_equiv.symm (G3.fanin_eta
          (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                             (H.mapHom (F.mapHom (@G1.inr a b))))
                   (H.mapHom (F.sumInv a b)))))
        (G3.fanin_congr hinl hinr)
    have e1 : G3.HomEq
        (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                           (H.mapHom (F.mapHom (@G1.inr a b))))
                 (G3.comp (H.mapHom (F.sumInv a b)) (H.sumInv (F.mapObj a) (F.mapObj b))))
        (G3.comp (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                    (H.mapHom (F.mapHom (@G1.inr a b))))
                          (H.mapHom (F.sumInv a b)))
                 (H.sumInv (F.mapObj a) (F.mapObj b))) :=
      G3.is_equiv.symm (G3.comp_assoc _ _ _)
    have e2 : G3.HomEq
        (G3.comp (G3.comp (G3.fanin (H.mapHom (F.mapHom (@G1.inl a b)))
                                    (H.mapHom (F.mapHom (@G1.inr a b))))
                          (H.mapHom (F.sumInv a b)))
                 (H.sumInv (F.mapObj a) (F.mapObj b)))
        (G3.comp (H.sumFwd (F.mapObj a) (F.mapObj b)) (H.sumInv (F.mapObj a) (F.mapObj b))) :=
      G3.comp_congr hX (G3.is_equiv.refl _)
    have e3 : G3.HomEq
        (G3.comp (H.sumFwd (F.mapObj a) (F.mapObj b)) (H.sumInv (F.mapObj a) (F.mapObj b)))
        (@G3.id (G3.sum (H.mapObj (F.mapObj a)) (H.mapObj (F.mapObj b)))) :=
      H.sumInv_right (F.mapObj a) (F.mapObj b)
    exact G3.is_equiv.trans e1 (G3.is_equiv.trans e2 e3)
  map_iter := by
    intro a b f
    have h1 : G3.HomEq (H.mapHom (F.mapHom (G1.iter f)))
        (H.mapHom (G2.iter (G2.comp (F.mapHom f) (F.sumInv b a)))) :=
      H.map_congr (F.map_iter f)
    have h2 : G3.HomEq (H.mapHom (G2.iter (G2.comp (F.mapHom f) (F.sumInv b a))))
        (G3.iter (G3.comp (H.mapHom (G2.comp (F.mapHom f) (F.sumInv b a)))
                          (H.sumInv (F.mapObj b) (F.mapObj a)))) :=
      H.map_iter _
    have h3 : G3.HomEq
        (G3.iter (G3.comp (H.mapHom (G2.comp (F.mapHom f) (F.sumInv b a)))
                          (H.sumInv (F.mapObj b) (F.mapObj a))))
        (G3.iter (G3.comp (G3.comp (H.mapHom (F.mapHom f)) (H.mapHom (F.sumInv b a)))
                          (H.sumInv (F.mapObj b) (F.mapObj a)))) :=
      G3.iter_congr (G3.comp_congr (H.map_comp _ _) (G3.is_equiv.refl _))
    have h4 : G3.HomEq
        (G3.iter (G3.comp (G3.comp (H.mapHom (F.mapHom f)) (H.mapHom (F.sumInv b a)))
                          (H.sumInv (F.mapObj b) (F.mapObj a))))
        (G3.iter (G3.comp (H.mapHom (F.mapHom f))
                          (G3.comp (H.mapHom (F.sumInv b a))
                                   (H.sumInv (F.mapObj b) (F.mapObj a))))) :=
      G3.iter_congr (G3.comp_assoc _ _ _)
    exact G3.is_equiv.trans h1 (G3.is_equiv.trans h2 (G3.is_equiv.trans h3 h4))

/-! ## Exactness and the `HomEq`-quotient

Every `GArrowFlow` admits an exact quotient `G.quot` obtained by quotienting
each hom-family by `HomEq`; it satisfies the universal property that maps into
an exact `GArrowFlow` factor uniquely through `toQuot`. -/

/-- The `HomEq`-setoid on each hom-family of a `GArrowFlow`. -/
def GArrowFlow.homSetoid (G : GArrowFlow) (a b : G.Obj) : Setoid (G.Hom a b) :=
  ⟨G.HomEq, G.is_equiv⟩

/-- A `GArrowFlow` is *exact* when `HomEq` is already `Eq`. -/
def GArrowFlow.IsExact (G : GArrowFlow) : Prop :=
  ∀ {a b} {f g : G.Hom a b}, G.HomEq f g → f = g

/-- The exact quotient: same objects, homs are `HomEq`-equivalence classes. -/
def GArrowFlow.quot (G : GArrowFlow) : GArrowFlow where
  Obj := G.Obj
  Hom := fun a b => Quotient (G.homSetoid a b)
  HomEq := fun f g => f = g
  is_equiv := fun {a b} => ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  id := fun {a} => Quotient.mk _ (@G.id a)
  comp := fun f g =>
    Quotient.lift₂ (fun f g => Quotient.mk _ (G.comp f g))
      (fun _ _ _ _ h1 h2 => Quotient.sound (G.comp_congr h1 h2)) f g
  sum := G.sum
  inl := fun {a b} => Quotient.mk _ (@G.inl a b)
  inr := fun {a b} => Quotient.mk _ (@G.inr a b)
  fanin := fun f g =>
    Quotient.lift₂ (fun f g => Quotient.mk _ (G.fanin f g))
      (fun _ _ _ _ h1 h2 => Quotient.sound (G.fanin_congr h1 h2)) f g
  iter := fun f =>
    Quotient.lift (fun f => Quotient.mk _ (G.iter f))
      (fun _ _ h => Quotient.sound (G.iter_congr h)) f
  comp_id_left := by
    intro a b f
    refine Quotient.inductionOn f ?_
    intro f'
    exact Quotient.sound (G.comp_id_left f')
  comp_id_right := by
    intro a b f
    refine Quotient.inductionOn f ?_
    intro f'
    exact Quotient.sound (G.comp_id_right f')
  comp_assoc := by
    intro a b c d f g h
    refine Quotient.inductionOn₃ f g h ?_
    intro f' g' h'
    exact Quotient.sound (G.comp_assoc f' g' h')
  comp_congr := by
    intro a b c f1 f2 g1 g2 h1 h2
    subst h1
    subst h2
    rfl
  fanin_inl := by
    intro a b c f g
    refine Quotient.inductionOn₂ f g ?_
    intro f' g'
    exact Quotient.sound (G.fanin_inl f' g')
  fanin_inr := by
    intro a b c f g
    refine Quotient.inductionOn₂ f g ?_
    intro f' g'
    exact Quotient.sound (G.fanin_inr f' g')
  fanin_congr := by
    intro a b c f1 f2 g1 g2 h1 h2
    subst h1
    subst h2
    rfl
  fanin_eta := by
    intro a b c h
    refine Quotient.inductionOn h ?_
    intro h'
    exact Quotient.sound (G.fanin_eta h')
  iter_congr := by
    intro a b f g h
    subst h
    rfl
  iter_unfold := by
    intro a b f
    refine Quotient.inductionOn f ?_
    intro f'
    exact Quotient.sound (G.iter_unfold f')
  iter_natural := by
    intro a b c f g
    refine Quotient.inductionOn₂ f g ?_
    intro f' g'
    exact Quotient.sound (G.iter_natural f' g')

/-- `G.quot` really is exact: its `HomEq` is `Eq`. -/
theorem GArrowFlow.quot_exact (G : GArrowFlow) : G.quot.IsExact := fun h => h

/-- The quotient projection `G → G.quot`. -/
def GArrowFlow.toQuot (G : GArrowFlow) : GArrowFlowHom G G.quot where
  mapObj := fun a => a
  mapHom := fun f => Quotient.mk _ f
  map_congr := fun h => Quotient.sound h
  map_id := fun {a} => rfl
  map_comp := fun f g => rfl
  sumInv := fun _ _ => Quotient.mk _ G.id
  sumInv_left := fun a b =>
    Quotient.sound (G.is_equiv.trans (G.comp_id_left _) (G.fanin_inl_inr))
  sumInv_right := fun a b =>
    Quotient.sound (G.is_equiv.trans (G.comp_id_right _) (G.fanin_inl_inr))
  map_iter := fun f =>
    Quotient.sound (G.is_equiv.symm (G.iter_congr (G.comp_id_right f)))

/-- Universal property: a homomorphism into an exact `GArrowFlow` factors
    through the quotient projection. -/
def GArrowFlow.factorQuot {G H : GArrowFlow} (F : GArrowFlowHom G H) (hH : H.IsExact) :
    GArrowFlowHom G.quot H where
  mapObj := F.mapObj
  mapHom := fun q => Quotient.lift F.mapHom (fun _ _ h => hH (F.map_congr h)) q
  map_congr := by
    intro a b f g h
    subst h
    exact H.is_equiv.refl _
  map_id := fun {a} => F.map_id
  map_comp := fun f g =>
    Quotient.inductionOn₂ f g (fun f' g' => F.map_comp f' g')
  sumInv := F.sumInv
  sumInv_left := fun a b => F.sumInv_left a b
  sumInv_right := fun a b => F.sumInv_right a b
  map_iter := fun f => Quotient.inductionOn f (fun f' => F.map_iter f')

/-- The factorization commutes: `factorQuot ∘ toQuot = F` on representatives. -/
theorem GArrowFlow.factorQuot_comm {G H : GArrowFlow} (F : GArrowFlowHom G H)
    (hH : H.IsExact) {a b : G.Obj} (f : G.Hom a b) :
    (G.factorQuot F hH).mapHom (G.toQuot.mapHom f) = F.mapHom f := rfl

/-- Uniqueness of the factorization on representatives. -/
theorem GArrowFlow.factorQuot_uniq {G H : GArrowFlow} (F : GArrowFlowHom G H)
    (hH : H.IsExact)
    (k : ∀ {a b : G.Obj}, G.quot.Hom a b → H.Hom (F.mapObj a) (F.mapObj b))
    (hk : ∀ {a b} (f : G.Hom a b), k (G.toQuot.mapHom f) = F.mapHom f)
    {a b : G.Obj} (q : G.quot.Hom a b) :
    k q = (G.factorQuot F hH).mapHom q := by
  refine Quotient.inductionOn q ?_
  intro f
  exact hk f

/-- The induced homomorphism on quotients `G1.quot → G2.quot`. -/
def GArrowFlowHom.mapQuot {G1 G2 : GArrowFlow} (F : GArrowFlowHom G1 G2) :
    GArrowFlowHom G1.quot G2.quot :=
  G1.factorQuot (F.comp G2.toQuot) G2.quot_exact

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
