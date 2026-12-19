/-!
# DistinctionIOB — Zero-Import Presuppositional Base (`Distinction -> Pair-of-Pairs -> IOB`)

This module is the bottom of the non-circular ISAR chain. It imports nothing:
no `Kernel`, no `ISKQuotient`, no `ITerm`, no `GArrowFlowCore`, and no Mathlib.

It formalizes:
1. `Distinction` — a minimal 2-point distinction (`void | mark`), the 1-bit base.
2. `Nibble` — a pair of distinctions (`Distinction × Distinction`), proved
   bijective to the 4-state carrier `Fin 4`.
3. `IOBBase` — the presuppositional Identity / Operator / Body triad on a
   carrier, deliberately free of any baked-in rewrite rule `R`.
4. `IOBClosure` — inductive closure of a base carrier under `I` and `O`,
   generating the discrete state space `S` before any dynamics `R` is chosen.

No rewrite relation `R`, no external Turing head, and no continuum appear here.
-/

namespace ISAR

/-- Minimal 1-bit distinction (`nothing | something`). -/
inductive Distinction : Type where
  | void : Distinction
  | mark : Distinction
deriving DecidableEq, Repr

/-- The negation / crossing involution on a single distinction. -/
def Distinction.flip : Distinction → Distinction
  | .void => .mark
  | .mark => .void

theorem Distinction.flip_flip (d : Distinction) : d.flip.flip = d := by
  cases d <;> rfl

/-- Pair of distinctions (`Distinction × Distinction`): the 4-state minimal
    pair-of-pairs carrier (the 2-bit nibble base). -/
abbrev Nibble : Type := Distinction × Distinction

/-- Explicit encoding `Nibble → Fin 4`. -/
def Nibble.toFin4 : Nibble → Fin 4
  | (.void, .void) => ⟨0, by decide⟩
  | (.void, .mark) => ⟨1, by decide⟩
  | (.mark, .void) => ⟨2, by decide⟩
  | (.mark, .mark) => ⟨3, by decide⟩

/-- Explicit decoding `Fin 4 → Nibble`. -/
def Nibble.ofFin4 : Fin 4 → Nibble
  | ⟨0, _⟩ => (.void, .void)
  | ⟨1, _⟩ => (.void, .mark)
  | ⟨2, _⟩ => (.mark, .void)
  | ⟨3, _⟩ => (.mark, .mark)

theorem Nibble.ofFin4_toFin4 (n : Nibble) : Nibble.ofFin4 (Nibble.toFin4 n) = n := by
  rcases n with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem Nibble.toFin4_ofFin4 (k : Fin 4) : Nibble.toFin4 (Nibble.ofFin4 k) = k := by
  rcases k with ⟨v, hv⟩
  match v, hv with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- Presuppositional `IOB` triad on a carrier `C`, without any rewrite relation `R`:
    - `I`: distinguished identity element;
    - `O`: binary composition / pairing operator;
    - `B`: body / structural projection endomorphism. -/
structure IOBBase (C : Type) where
  I : C
  O : C → C → C
  B : C → C

/-- Inductive state closure of an `IOBBase` starting from `I` under `O` and `B`.
    This generates the discrete state space `S` purely from `IOB` closure,
    prior to any choice of rewrite machine `R`. -/
inductive IOBClosure {C : Type} (iob : IOBBase C) : C → Prop where
  | base : IOBClosure iob iob.I
  | app {x y : C} : IOBClosure iob x → IOBClosure iob y → IOBClosure iob (iob.O x y)
  | body {x : C} : IOBClosure iob x → IOBClosure iob (iob.B x)

/-- Canonical `IOBBase` on the 4-state `Nibble` carrier:
    `I = (void, void)`, `O` = componentwise XOR-style distinction combining,
    `B` = pair swap (asymmetric reflection). -/
def Distinction.xor : Distinction → Distinction → Distinction
  | .void, d => d
  | .mark, d => d.flip

def Nibble.iob : IOBBase Nibble where
  I := (.void, .void)
  O := fun (a₁, b₁) (a₂, b₂) => (a₁.xor a₂, b₁.xor b₂)
  B := fun (a, b) => (b, a)

/-- The canonical 4-state nibble `IOBBase` is left- and right-unital at `I`. -/
theorem Nibble.iob_O_I_left (n : Nibble) : Nibble.iob.O Nibble.iob.I n = n := by
  rcases n with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem Nibble.iob_O_I_right (n : Nibble) : Nibble.iob.O n Nibble.iob.I = n := by
  rcases n with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- The body reflection `B` is an involution on `Nibble`. -/
theorem Nibble.iob_B_B (n : Nibble) : Nibble.iob.B (Nibble.iob.B n) = n := by
  rcases n with ⟨a, b⟩
  rfl

end ISAR
