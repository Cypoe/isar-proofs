/-!
# GArrowFlowCore — chart-independent generalized arrows

Megacz generalized arrows (multi-level languages without `arr`), extended with
coproduct choice and Elgot iteration.  This module is intentionally free of any
particular term, net, or flow chart: it contains only the wiring structure,
structure-preserving realizations, exactness, and the hom-quotient universal
property.  No concrete carrier or realization chart is defined here.

Concrete semantic carriers and realization machinery are downstream in the
`ISAR.GArrowFlow` module, which imports this core.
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

end ISAR
