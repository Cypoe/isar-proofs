import ISAR.GArrowFlow
import ISAR.KoruDialect

/-!
# C99Arrow — a fuel-based C99 statement chart

This module is a deliberately small C99 statement-semantics coordinate chart.
It is not CompCert-lite: integer expressions, scalar assignment, sequencing,
branching, while, and a main-shape return are modelled over one flat total
scalar store.

Two representation choices matter:

* Variables are natural-number scalar slots, rendered as `v0`, `v1`, … .
  The store is `Nat → Int`, with absent initialization meaning zero.  Slot `0`
  is the return-halt flag and slot `1` the main-shape return value; user variable
  `x` is slot `x + 2`.  Thus the state remains a flat scalar store, but return
  control does not collide with user data.
* Coproduct objects are not flattened back into the store.  `CObj.coprod`'s
  carrier is Lean's tagged `Sum`, so `inl`/`inr` states are tagged by
  construction.  This is the honest typed-object solution: no tag cell is
  invented, and `fanin_eta` is not restricted to a well-formed-tag fragment.

Division and modulo use `ktdiv`/`ktmod` directly.  They are total integer
functions; at zero divisor they therefore use the same zero-clamped totalized
values as those functions (division zero, modulo the dividend).  C itself makes
zero division undefined, so emitted C text is only semantically licensed on the
nonzero-divisor fragment; the expression agreement evidence below uses that
fragment.

Values are unbounded Lean `Int`s, following `runK`; C `int` overflow and width
are not modeled.  The emitter evidence is therefore arithmetic agreement inside
the non-overflowing machine-`int` range, not a bitwidth/overflow model.
-/

namespace ISAR

/-! ## Syntax and flat scalar state -/

inductive CBinOp where
  | add | sub | mul | div | mod
deriving Repr, BEq, DecidableEq

inductive CExpr where
  | lit : Int → CExpr
  | var : Nat → CExpr
  | bin : CBinOp → CExpr → CExpr → CExpr
  | neg : CExpr → CExpr
deriving Repr, BEq, DecidableEq

inductive CStmt where
  | skip : CStmt
  | assign : Nat → CExpr → CStmt
  | seq : CStmt → CStmt → CStmt
  | ifElse : CExpr → CStmt → CStmt → CStmt
  | while : CExpr → CStmt → CStmt
  | ret : CExpr → CStmt
deriving Repr, BEq, DecidableEq

/-- The flat scalar store.  Slots are integers; unmentioned slots are zero by
    virtue of the total-function representation. -/
abbrev CStore := Nat → Int

/-- ABI cell carrying the sticky return-halt flag. -/
def cRetFlagCell : Nat := 0

/-- ABI cell carrying the main-shape return value. -/
def cRetValueCell : Nat := 1

/-- User scalar slot `x` lives at `x + 2`, after the two ABI cells. -/
def cUserCell (x : Nat) : Nat := x + 2

/-- Update one scalar cell in the total-function store. -/
def cset (x : Nat) (v : Int) (s : CStore) : CStore :=
  fun y => if y = x then v else s y

/-- Has control already returned? -/
def cReturned (s : CStore) : Bool := s cRetFlagCell != 0

/-- Total expression evaluation.  Conditions use C truth: nonzero is true. -/
def evalCExpr (s : CStore) : CExpr → Int
  | .lit i => i
  | .var x => s (cUserCell x)
  | .bin op l r =>
      let lv := evalCExpr s l
      let rv := evalCExpr s r
      match op with
      | .add => lv + rv
      | .sub => lv - rv
      | .mul => lv * rv
      | .div => ktdiv lv rv
      | .mod => ktmod lv rv
  | .neg e => -evalCExpr s e

/-- A total, fuel-independent `FuelHom`. -/
def totalFuelHom {a b : Type} (f : a → b) : FuelHom a b where
  run := fun _ x => some (f x)
  mono := fun _ _ _ h => h

/-- Sequential composition of store transformers with C-style sticky return:
    once the return flag is set, the continuation is skipped. -/
def seqStoreHom (f g : FuelHom CStore CStore) : FuelHom CStore CStore where
  run := fun fuel s =>
    (f.run fuel s).bind fun s' =>
      if cReturned s' then some s' else g.run fuel s'
  mono := by
    intro fuel x z h
    cases hf : f.run fuel x with
    | none => simp [hf, Option.bind] at h
    | some y =>
      rw [hf] at h
      rw [f.mono fuel x y hf]
      by_cases hr : cReturned y = true
      · simp [hr, Option.bind] at h ⊢
        exact h
      · have hrfalse : cReturned y = false := by
          cases hy : cReturned y <;> simp [hy] at hr ⊢
        simp [hrfalse, Option.bind] at h ⊢
        exact g.mono fuel y z h

/-- Conditional store transformer.  The condition is total and consumes no
    iteration fuel; branch bodies use the same resource cap. -/
def ifStoreHom (cond : CExpr) (t e : FuelHom CStore CStore) : FuelHom CStore CStore where
  run := fun fuel s =>
    if cReturned s then some s
    else if evalCExpr s cond = 0 then e.run fuel s else t.run fuel s
  mono := by
    intro fuel x z h
    by_cases hr : cReturned x = true
    · simp [hr] at h ⊢
      exact h
    · have hrfalse : cReturned x = false := by
        cases hx : cReturned x <;> simp [hx] at hr ⊢
      simp [hrfalse] at h ⊢
      by_cases hc : evalCExpr x cond = 0
      · simp [hc] at h ⊢
        exact e.mono fuel x z h
      · simp [hc] at h ⊢
        exact t.mono fuel x z h

/-- One while-loop step as an Elgot body: exit (`inl`) on a false condition or
    a returned body; continue (`inr`) otherwise. -/
def whileStepHom (cond : CExpr) (body : FuelHom CStore CStore) :
    FuelHom CStore (Sum CStore CStore) where
  run := fun fuel s =>
    if cReturned s then some (.inl s)
    else if evalCExpr s cond = 0 then some (.inl s)
    else
      (body.run fuel s).map fun s' =>
        if cReturned s' then .inl s' else .inr s'
  mono := by
    intro fuel x z h
    by_cases hr : cReturned x = true
    · simp [hr] at h ⊢
      exact h
    · have hrfalse : cReturned x = false := by
        cases hx : cReturned x <;> simp [hx] at hr ⊢
      simp [hrfalse] at h ⊢
      by_cases hc : evalCExpr x cond = 0
      · simp [hc] at h ⊢
        exact h
      · simp [hc] at h ⊢
        cases hb : body.run fuel x with
        | none => simp [hb] at h
        | some y =>
          rw [hb] at h
          rw [body.mono fuel x y hb]
          exact h

/-- Fuel-monotone denotation of C statements.  Straight-line statements are
    zero-cost resource-wise; only `while` uses Elgot fuel, one iteration per
    fuel increment. -/
def denoteCStmt : CStmt → FuelHom CStore CStore
  | .skip => totalFuelHom id
  | .assign x e =>
      totalFuelHom fun s =>
        if cReturned s then s else cset (cUserCell x) (evalCExpr s e) s
  | .ret e =>
      totalFuelHom fun s =>
        if cReturned s then s
        else cset cRetFlagCell 1 (cset cRetValueCell (evalCExpr s e) s)
  | .seq p q => seqStoreHom (denoteCStmt p) (denoteCStmt q)
  | .ifElse c t e => ifStoreHom c (denoteCStmt t) (denoteCStmt e)
  | .while c b => koruSemanticArrow.iter (whileStepHom c (denoteCStmt b))

/-- The requested fuel-bounded partial execution function. -/
def execC (fuel : Nat) (stmt : CStmt) (s : CStore) : Option CStore :=
  (denoteCStmt stmt).run fuel s

/-- Object-level `while` is literally Elgot iteration of its one-step body:
    a false condition or sticky return exits (`inl`), otherwise the updated
    store loops (`inr`). -/
theorem execC_while_iter_shape (fuel : Nat) (cond : CExpr) (body : CStmt)
    (s : CStore) :
    execC fuel (.while cond body) s =
      fuelIterGo (whileStepHom cond (denoteCStmt body)) fuel s :=
  rfl

/-- Fuel monotonicity of statement execution, inherited from the denotational
    `FuelHom` construction. -/
theorem execC_mono (fuel : Nat) (stmt : CStmt) (s s' : CStore) :
    execC fuel stmt s = some s' → execC (fuel + 1) stmt s = some s' :=
  (denoteCStmt stmt).mono fuel s s'

/-- Fuel monotonicity at arbitrary larger fuel. -/
theorem execC_mono_le {k1 k2 : Nat} {stmt : CStmt} {s s' : CStore} :
    k1 ≤ k2 → execC k1 stmt s = some s' → execC k2 stmt s = some s' :=
  fun hle h => FuelHom.mono_le (denoteCStmt stmt) hle h

/-! ## Typed objects and the syntactic chart -/

/-- Objects of the C99 chart: one flat-store frame, closed under genuine
    coproducts. -/
inductive CObj where
  | store : CObj
  | coprod : CObj → CObj → CObj
deriving Repr, BEq, DecidableEq

/-- `GArrowFlow.Obj` is a `Type 1` field.  The finite object syntax itself is
    small, so the chart uses its canonical one-universe lift. -/
abbrev CObj1 : Type 1 := ULift CObj

/-- Carriers of chart objects.  Coproduct carriers are Lean `Sum`s, hence
    tagged by construction rather than encoded in a scalar tag cell. -/
def CObjCarrier : CObj → Type
  | .store => CStore
  | .coprod a b => Sum (CObjCarrier a) (CObjCarrier b)

/-- Typed C99 chart syntax.  Leaves are real C statements transforming the
    flat scalar store; the other constructors are wiring-level composition,
    coproduct routing, and Elgot feedback. -/
inductive CArrow : CObj → CObj → Type where
  | stmt : CStmt → CArrow .store .store
  | id : ∀ {a}, CArrow a a
  | comp : ∀ {a b c}, CArrow a b → CArrow b c → CArrow a c
  | inl : ∀ {a b}, CArrow a (.coprod a b)
  | inr : ∀ {a b}, CArrow b (.coprod a b)
  | fanin : ∀ {a b c}, CArrow a c → CArrow b c → CArrow (.coprod a b) c
  | iter : ∀ {a b}, CArrow a (.coprod b a) → CArrow a b

/-- Denotation of chart syntax into fuel-monotone partial functions.  The
    wiring cases are exactly the already-proved semantic generalized-arrow
    combinators; the leaf case is the C statement evaluator above. -/
def denoteCArrow : ∀ {a b : CObj}, CArrow a b →
    FuelHom (CObjCarrier a) (CObjCarrier b)
  | _, _, .stmt st => denoteCStmt st
  | _, _, .id => koruSemanticArrow.id
  | _, _, .comp f g => koruSemanticArrow.comp (denoteCArrow f) (denoteCArrow g)
  | _, _, .inl => koruSemanticArrow.inl
  | _, _, .inr => koruSemanticArrow.inr
  | _, _, .fanin f g => koruSemanticArrow.fanin (denoteCArrow f) (denoteCArrow g)
  | _, _, .iter f => koruSemanticArrow.iter (denoteCArrow f)

/-- Chart-level feedback is the same while-style fuel recursion: run the body,
    stop on `inl`, loop on `inr`. -/
theorem denoteCArrow_iter_shape {a b : CObj} (f : CArrow a (.coprod b a)) :
    (denoteCArrow (.iter f)).run = fuelIterGo (denoteCArrow f) :=
  rfl

/-- Observational equality of chart homs: eventual agreement of their
    fuel-monotone denotations. -/
def CArrowEq {a b : CObj} (f g : CArrow a b) : Prop :=
  FuelHom.equiv (denoteCArrow f) (denoteCArrow g)

/-- `CArrowEq`, reindexed along the one-universe object lift. -/
def CArrowEq1 {a b : CObj1} (f g : CArrow a.down b.down) : Prop :=
  CArrowEq f g

/-- The second genuine `GArrowFlow` inhabitant: C99 statements and typed
    feedback/coproduct wiring, observed modulo eventual fuel agreement. -/
def c99Arrow : GArrowFlow where
  Obj := CObj1
  Hom := fun a b => CArrow a.down b.down
  HomEq := @CArrowEq1
  is_equiv := by
    intro a b
    exact ⟨fun _ _ _ => Iff.rfl,
           fun h x y => (h x y).symm,
           fun h1 h2 x y => (h1 x y).trans (h2 x y)⟩
  id := .id
  comp := fun f g => .comp f g
  sum := fun a b => ULift.up (.coprod a.down b.down)
  inl := .inl
  inr := .inr
  fanin := fun f g => .fanin f g
  iter := fun f => .iter f
  comp_id_left := by
    intro a b f
    exact koruSemanticArrow.comp_id_left (denoteCArrow f)
  comp_id_right := by
    intro a b f
    exact koruSemanticArrow.comp_id_right (denoteCArrow f)
  comp_assoc := by
    intro a b c d f g h
    exact koruSemanticArrow.comp_assoc (denoteCArrow f) (denoteCArrow g) (denoteCArrow h)
  comp_congr := by
    intro a b c f1 f2 g1 g2 hf hg
    exact koruSemanticArrow.comp_congr hf hg
  fanin_inl := by
    intro a b c f g
    exact koruSemanticArrow.fanin_inl (denoteCArrow f) (denoteCArrow g)
  fanin_inr := by
    intro a b c f g
    exact koruSemanticArrow.fanin_inr (denoteCArrow f) (denoteCArrow g)
  fanin_congr := by
    intro a b c f1 f2 g1 g2 hf hg
    exact koruSemanticArrow.fanin_congr hf hg
  fanin_eta := by
    intro a b c h
    exact koruSemanticArrow.fanin_eta (denoteCArrow h)
  iter_congr := by
    intro a b f g h
    exact koruSemanticArrow.iter_congr h
  iter_unfold := by
    intro a b f
    exact koruSemanticArrow.iter_unfold (denoteCArrow f)
  iter_natural := by
    intro a b c f g
    exact koruSemanticArrow.iter_natural (denoteCArrow f) (denoteCArrow g)

/-! ## C99 rendering

The renderers live in `ISAR.C99` because `ISAR.renderC99` is already the
KoruEmit compiler-result extractor.  The C statement renderer is therefore
`ISAR.C99.renderC99`. -/

namespace C99

/-- Render a chart expression.  Every binary node is parenthesized, matching
    the `renderCExpr` contract. -/
def renderC99Expr : CExpr → String
  | .lit i => toString i
  | .var x => "v" ++ toString x
  | .bin op l r =>
      let sym := match op with
        | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
      "(" ++ renderC99Expr l ++ " " ++ sym ++ " " ++ renderC99Expr r ++ ")"
  | .neg e => "(-" ++ renderC99Expr e ++ ")"

/-- Render a statement fragment using only block-structured C99: no goto, no
    VLA, no `_Complex`, no widening beyond integer scalar operations.  The
    fragment assumes declarations `int v0; … int vN;` supplied by the enclosing
    translation unit for the finitely many variables occurring in the program. -/
def renderC99 : CStmt → String
  | .skip => ";"
  | .assign x e => "v" ++ toString x ++ " = " ++ renderC99Expr e ++ ";"
  | .seq p q => renderC99 p ++ " " ++ renderC99 q
  | .ifElse c t e =>
      "if (" ++ renderC99Expr c ++ ") { " ++ renderC99 t ++
      " } else { " ++ renderC99 e ++ " }"
  | .while c b =>
      "while (" ++ renderC99Expr c ++ ") { " ++ renderC99 b ++ " }"
  | .ret e => "return " ++ renderC99Expr e ++ ";"

/-- Highest user variable index occurring in an expression; zero is also the
    default when no variable occurs, which only makes the whole-program emitter
    declare one harmless zero-initialized scalar. -/
def maxCVarExpr : CExpr → Nat
  | .lit _ => 0
  | .var x => x
  | .bin _ l r => max (maxCVarExpr l) (maxCVarExpr r)
  | .neg e => maxCVarExpr e

/-- Highest user variable index occurring in a statement. -/
def maxCVarStmt : CStmt → Nat
  | .skip => 0
  | .assign x e => max x (maxCVarExpr e)
  | .seq p q => max (maxCVarStmt p) (maxCVarStmt q)
  | .ifElse c t e => max (maxCVarExpr c) (max (maxCVarStmt t) (maxCVarStmt e))
  | .while c b => max (maxCVarExpr c) (maxCVarStmt b)
  | .ret e => maxCVarExpr e

/-- Zero-initialized scalar declarations `int v0 = 0; … int vn = 0;`. -/
def renderC99Decls : Nat → String
  | 0 => "int v0 = 0; "
  | n + 1 =>
      renderC99Decls n ++ "int v" ++ toString (n + 1) ++ " = 0; "

/-- Render a complete freestanding `main` translation-unit body.  It uses only
    block-structured C99 integer code, initializes every declared scalar to the
    zero default of `CStore`, and remains inside the CompCert-accepted subset. -/
def renderC99Program (stmt : CStmt) : String :=
  "int main(void) { " ++ renderC99Decls (maxCVarStmt stmt) ++
    renderC99 stmt ++ " }"

end C99

/-! ## Emitter and arithmetic agreement evidence -/

/-- Translate the closed integer-arithmetic fragment of Koru expressions into
    chart expressions.  Variables are intentionally refused here: this bridge is
    for the already-declared closed `renderCExpr` subset. -/
def cexprOfKExpr : KExpr → Option CExpr
  | .lit (.int i) => some (.lit i)
  | .bin op l r =>
      let cop? : Option CBinOp := match op with
        | .add => some .add | .sub => some .sub | .mul => some .mul
        | .div => some .div | .mod => some .mod | _ => none
      match cop?, cexprOfKExpr l, cexprOfKExpr r with
      | some cop, some cl, some cr => some (.bin cop cl cr)
      | _, _, _ => none
  | .un .neg e => (cexprOfKExpr e).map .neg
  | _ => none
termination_by e => sizeOf e
decreasing_by
  all_goals (simp_wf <;> omega)

/-- Concrete shared arithmetic fixture with nonzero divisors. -/
def koruC99ArithFixture : KExpr :=
  .bin .add (.lit (.int 7))
    (.bin .mul (.lit (.int 3))
      (.bin .div (.lit (.int 19)) (.lit (.int 5))))

/-- The fixture translated to chart syntax. -/
def c99ArithFixture : CExpr :=
  .bin .add (.lit 7)
    (.bin .mul (.lit 3)
      (.bin .div (.lit 19) (.lit 5)))

/-- Translation succeeds on the fixture. -/
theorem cexprOfKExpr_fixture :
    cexprOfKExpr koruC99ArithFixture = some c99ArithFixture := by
  native_decide

/-- Expression adequacy on the shared nonzero-divisor arithmetic fragment:
    chart evaluation and `runK`'s integer arithmetic produce the same value. -/
theorem evalCExpr_runK_fixture :
    evalCExpr (fun _ => 0) c99ArithFixture = 16 ∧
    ((evalKE [] koruC99ArithFixture).bind fun
      | .int i => some i
      | _ => none) = some 16 := by
  native_decide

/-- The existing single-expression `emitC99` backend emits exactly the C text
    obtained by wrapping `renderC99` of the corresponding return statement for
    this fixture. -/
theorem renderC99_emitC99_bridge_fixture :
    emitC99 ⟨[("main", .bare koruC99ArithFixture)], "main", []⟩ =
      some ("int main(void) { " ++ C99.renderC99 (.ret c99ArithFixture) ++ " }") := by
  native_decide

/-- The freestanding renderer emits the expected declaration-bearing C99 main
    for the same arithmetic fixture. -/
theorem renderC99Program_fixture :
    C99.renderC99Program (.ret c99ArithFixture) =
      "int main(void) { int v0 = 0; return (7 + (3 * (19 / 5))); }" := by
  native_decide

/-- Concrete while-loop execution evidence: decrement `v0` from three to zero;
    execution terminates observing zero in the user cell and no return flag. -/
def cCountdownStmt : CStmt :=
  .while (.var 0) (.assign 0 (.bin .sub (.var 0) (.lit 1)))

theorem execC_countdown_fixture :
    (execC 8 cCountdownStmt
      (fun n => if n = cUserCell 0 then 3 else 0)).map
        (fun s => (s (cUserCell 0), s cRetFlagCell, s cRetValueCell)) =
      some (0, 0, 0) := by
  native_decide

end ISAR
