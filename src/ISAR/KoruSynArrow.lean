import ISAR.GArrowFlow

/-!
# KoruSynArrow — the syntactic Koru wiring chart

Stage 1 of the emitC99-as-`GArrowFlowHom` program: a `GArrowFlow` whose homs
are *inductive wiring syntax* (`KSyn`) rather than semantic fuel-monotone
functions.  This is the denotational pattern of `C99Arrow` — hom equality is
eventual fuel-observational agreement of denotations, and every law is
inherited from `koruSemanticArrow` — not the free/initial chart of
`GArrowFree`.

## The open design decision, resolved here: (b), honestly scoped

`KFlow` arm dispatch is a scan-ordered fallthrough chain: `dispatchTag` scans
only name-equal arms in order, `armTry` binds the payload and evaluates the
guard (`false` skips to the next arm, an erroring guard refuses), and the
first non-skip outcome wins.  Desugaring that chain into nested binary
coproducts (option (a)) is not a syntax reshuffle: each arm trial is itself a
*computing* sub-computation (nested `invoke` with continuation arms, guard
evaluation, payload binding), so a faithful binary-coproduct decomposition
amounts to reimplementing `dispatchTag`/`armTry`/`armWalk` as wiring and
reproving the kernel piecewise.  Faking it as a static case split on the
result tag would silently drop the scan order, the skip-fallthrough, and the
refusal behavior — exactly the semantics stage 1 exists to preserve.

Instead:

* **Every** `KFlow` is covered — as a *leaf*.  The leaf denotations are the
  already-proven `denoteInvoke`/`denoteFlow`/`denoteFlowStep` of
  `GArrowFlow.lean`, which are `runK` itself under `asKResult`.  Scan order,
  tagged-vs-bare dispatch, `.done`/`.skip`/refusal, nested continuation arms,
  and `preLabel` jump matching are preserved *exactly* because nothing is
  translated: the leaf is the kernel.
* The genuinely GArrow-shaped content is exposed *at the wiring level* where
  it actually is GArrow-shaped: the `#label` feedback loop.  `KSyn.flowLoop`
  is not a leaf — it is `iter` of the one-step leaf `flowStep`, and the
  already-proven pointwise adequacy theorem `denoteFlowLoop_eq` is literally
  the statement that this wiring-level `iter` *is* `runK`'s `.loop`.
* What is OUT at the wiring level: the interior of an arm chain.  No
  wiring-level rewriter can look inside an arm's scan position, guard, or
  continuation — that granularity is leaf semantics in stage 1.  Stage 2
  (the compile hom into `c99Arrow`) compiles leaves as units; opening the
  arm-chain interior into wiring is the (a)-shaped future work, and it is
  additive: leaves can be refined without changing the chart.

So the coverage statement is inverted from a fragment restriction: the chart
covers all of `KFlow` denotationally, and the *compositionality* — not the
coverage — is what is staged.

## Objects

Following `CObj`: two base objects — the Koru data packet
(`List (String × KVal)`, the call-args / loop-state carrier that
`denoteFlowLoop`'s `FuelHom` actually operates on) and the result packet
(`KResult`) — closed under genuine coproducts.  Coproduct carriers are Lean
`Sum`s, tagged by construction; no tag cell is invented.
-/

namespace ISAR

/-! ## Objects and carriers -/


/-- Objects of the Koru syntactic chart: the data packet and the result
    packet, closed under genuine coproducts. -/
inductive KSynObj where
  | packet : KSynObj
  | result : KSynObj
  | coprod : KSynObj → KSynObj → KSynObj
deriving Repr, BEq, DecidableEq

/-- `GArrowFlow.Obj` is a `Type 1` field; the finite object syntax is small,
    so the chart uses its canonical one-universe lift. -/
abbrev KSynObj1 : Type 1 := ULift KSynObj

/-- Carriers of chart objects.  `packet` is the call-args / loop-state
    carrier `denoteFlowLoop` operates on; `result` is `KResult`; coproduct
    carriers are Lean `Sum`s, tagged by construction. -/
def KSynCarrier : KSynObj → Type
  | .packet => List (String × KVal)
  | .result => KResult
  | .coprod a b => Sum (KSynCarrier a) (KSynCarrier b)

/-! ## The syntactic wiring chart -/

/-- Typed Koru wiring syntax.  Leaves are real Koru invocations — a named
    callable against a resolved graph and asserted-call oracle (`invoke`),
    a whole flow entry including head-argument evaluation (`flow`), and one
    loop iteration of a flow (`flowStep`) — each carrying exactly the data
    `KFlow.head`/`.loop` carry.  The remaining constructors are the GArrow
    wiring shape: identity, composition, coproduct injections and case
    elimination, Elgot feedback. -/
inductive KSyn : KSynObj → KSynObj → Type where
  | invoke : KGraph → KOracle → String → KSyn .packet .result
  | flow : KGraph → KOracle → KFlow → KSyn .packet .result
  | flowStep : KGraph → KOracle → (fl : KFlow) → KEnv →
      KSyn .packet (.coprod .result .packet)
  | id : ∀ {a}, KSyn a a
  | comp : ∀ {a b c}, KSyn a b → KSyn b c → KSyn a c
  | inl : ∀ {a b}, KSyn a (.coprod a b)
  | inr : ∀ {a b}, KSyn b (.coprod a b)
  | fanin : ∀ {a b c}, KSyn a c → KSyn b c → KSyn (.coprod a b) c
  | iter : ∀ {a b}, KSyn a (.coprod b a) → KSyn a b

/-- A `#label` feedback loop, wired as what it is: Elgot iteration of the
    one-step leaf.  `inl r` exits with the flow result, `inr jargs` re-enters
    with the jump's args — the exact `runK` `.loop` case shape. -/
def KSyn.flowLoop (g : KGraph) (o : KOracle) (fl : KFlow) (env : KEnv) :
    KSyn .packet .result :=
  .iter (.flowStep g o fl env)

/-- Denotation of wiring syntax into fuel-monotone partial functions.  Leaf
    cases are the already-proven `runK`-liftings of `GArrowFlow.lean`;
    wiring cases are exactly the semantic generalized-arrow combinators. -/
def denoteKSyn : ∀ {a b : KSynObj}, KSyn a b →
    FuelHom (KSynCarrier a) (KSynCarrier b)
  | _, _, .invoke g o n => denoteInvoke g o n
  | _, _, .flow g o fl => denoteFlow g o fl
  | _, _, .flowStep g o fl env => denoteFlowStep g o fl env
  | _, _, .id => koruSemanticArrow.id
  | _, _, .comp f g => koruSemanticArrow.comp (denoteKSyn f) (denoteKSyn g)
  | _, _, .inl => koruSemanticArrow.inl
  | _, _, .inr => koruSemanticArrow.inr
  | _, _, .fanin f g => koruSemanticArrow.fanin (denoteKSyn f) (denoteKSyn g)
  | _, _, .iter f => koruSemanticArrow.iter (denoteKSyn f)

/-- Observational equality of chart homs: eventual fuel agreement of their
    denotations — the `CArrowEq` pattern. -/
def KSynEq {a b : KSynObj} (f g : KSyn a b) : Prop :=
  FuelHom.equiv (denoteKSyn f) (denoteKSyn g)

/-- `KSynEq`, reindexed along the one-universe object lift. -/
def KSynEq1 {a b : KSynObj1} (f g : KSyn a.down b.down) : Prop :=
  KSynEq f g

/-- The syntactic Koru wiring chart: homs are inductive wiring syntax over
    real Koru invocation leaves, observed modulo eventual fuel agreement.
    All laws are inherited through the denotation from `koruSemanticArrow`,
    exactly as in `c99Arrow`. -/
def koruSynArrow : GArrowFlow where
  Obj := KSynObj1
  Hom := fun a b => KSyn a.down b.down
  HomEq := @KSynEq1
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
    exact koruSemanticArrow.comp_id_left (denoteKSyn f)
  comp_id_right := by
    intro a b f
    exact koruSemanticArrow.comp_id_right (denoteKSyn f)
  comp_assoc := by
    intro a b c d f g h
    exact koruSemanticArrow.comp_assoc (denoteKSyn f) (denoteKSyn g) (denoteKSyn h)
  comp_congr := by
    intro a b c f1 f2 g1 g2 hf hg
    exact koruSemanticArrow.comp_congr hf hg
  fanin_inl := by
    intro a b c f g
    exact koruSemanticArrow.fanin_inl (denoteKSyn f) (denoteKSyn g)
  fanin_inr := by
    intro a b c f g
    exact koruSemanticArrow.fanin_inr (denoteKSyn f) (denoteKSyn g)
  fanin_congr := by
    intro a b c f1 f2 g1 g2 hf hg
    exact koruSemanticArrow.fanin_congr hf hg
  fanin_eta := by
    intro a b c h
    exact koruSemanticArrow.fanin_eta (denoteKSyn h)
  iter_congr := by
    intro a b f g h
    exact koruSemanticArrow.iter_congr h
  iter_unfold := by
    intro a b f
    exact koruSemanticArrow.iter_unfold (denoteKSyn f)
  iter_natural := by
    intro a b c f g
    exact koruSemanticArrow.iter_natural (denoteKSyn f) (denoteKSyn g)

/-! ## Adequacy: the wiring-level `iter` is `runK`'s loop, pointwise -/

/-- **The stage-1 adequacy theorem.**  The denotation of the wiring-level
    loop `flowLoop` — which is `koruSemanticArrow.iter` of the one-step leaf
    by construction — agrees *pointwise* (not just eventual-fuel) with
    `runK`'s `.loop` task under `asKResult`.  The proof is a direct reuse of
    `denoteFlowLoop_eq`: no scan-order arm chain is translated, so no
    fallthrough fidelity is ever at stake. -/
theorem denoteKSyn_flowLoop_eq (g : KGraph) (o : KOracle) (fl : KFlow) (env : KEnv)
    (fuel : Nat) (hargs : List (String × KVal)) :
    (denoteKSyn (.flowLoop g o fl env)).run fuel hargs =
      asKResult (runK g o fuel (.loop fl env hargs)) :=
  denoteFlowLoop_eq g o fl env fuel hargs

/-- The whole-flow leaf is `runK`'s `.flow` task by construction — head
    argument evaluation included, nothing reimplemented. -/
theorem denoteKSyn_flow_eq (g : KGraph) (o : KOracle) (fl : KFlow)
    (fuel : Nat) (args : List (String × KVal)) :
    (denoteKSyn (.flow g o fl)).run fuel args =
      asKResult (runK g o fuel (.flow fl args)) :=
  rfl

/-- The invoke leaf is `runK`'s `.invoke` task by construction. -/
theorem denoteKSyn_invoke_eq (g : KGraph) (o : KOracle) (name : String)
    (fuel : Nat) (args : List (String × KVal)) :
    (denoteKSyn (.invoke g o name)).run fuel args =
      asKResult (runK g o fuel (.invoke name args)) :=
  rfl

/-! ## Boolean equality on the concrete carriers

Typeclass resolution does not unfold `KSynCarrier`, so the fixture
comparisons use these canonical instances — each is definitionally the
standard `BEq` of the unfolded carrier. -/

instance : BEq (KSynCarrier .result) := inferInstanceAs (BEq KResult)

instance : BEq (KSynCarrier .packet) :=
  inferInstanceAs (BEq (List (String × KVal)))

instance : BEq (KSynCarrier (.coprod .result .result)) :=
  inferInstanceAs (BEq (Sum KResult KResult))

instance : BEq (KSynCarrier (.coprod .packet .result)) :=
  inferInstanceAs (BEq (Sum (List (String × KVal)) KResult))

/-! ## Fixtures — the chart evaluated against the kernel

The count loop of `kCount` (a `#label` loop through the oracle) at the wiring
level: the inner `count` flow re-entered with `i`, once `next` then `stop`. -/

/-- The `count` subflow of the `kCount` fixture, as a standalone flow. -/
def kCountFl : KFlow := {
  preLabel := some "again"
  head := ("tick", [("i", .var "i")])
  arms := [ .mk "next" false none none
              (some (.jump "again" [("i", .lit (.int 1))])) []
          , .mk "stop" false (some "v") none
              (some (.produce (.var "v"))) [] ] }

/-- The loop-entry environment for `count` called with `i = 0`. -/
def kCountEnv0 : KEnv := [("i", .int 0)]

/-- **Feedback wiring evidence**: the wiring-level `iter` of the count-flow
    step, evaluated at fuel 64, decides the same integer the kernel does. -/
theorem ksyn_flowLoop_count_eval :
    (denoteKSyn (.flowLoop kCount.graph kCountO kCountFl kCountEnv0)).run 64
      [("i", .int 0)] == some { branch := none, payload := some (.int 7) } := by
  native_decide

/-- The kernel agrees — the two evaluations are the same observation. -/
theorem ksyn_flowLoop_count_runK_eval :
    asKResult (runK kCount.graph kCountO 64
      (.loop kCountFl kCountEnv0 [("i", .int 0)])) ==
      some { branch := none, payload := some (.int 7) } := by
  native_decide

/-- The `main` flow of `kArith`: untagged bare dispatch chains
    `add` → `mul` → produce, exercising continuation arms nested inside the
    leaf. -/
def kArithMainFl : KFlow := {
  preLabel := none
  head := ("add", [("a", .lit (.int 2)), ("b", .lit (.int 3))])
  arms := [ .mk "any" false (some "s") none
              (some (.invoke "mul" [("x", .var "s"), ("y", .lit (.int 4))]))
              [ .mk "t" false (some "t") none (some (.produce (.var "t"))) [] ] ] }

/-- **Whole-flow leaf evidence**: `add(2,3) = 5`, `mul(5,4) = 20` through the
    nested continuation chain. -/
theorem ksyn_flow_kArith_eval :
    (denoteKSyn (.flow kArith.graph [] kArithMainFl)).run 32 [] ==
      some { branch := none, payload := some (.int 20) } := by
  native_decide

/-- **Invoke leaf evidence**: the program-entry invocation of `kArith`
    through the wiring chart is literally `evalKProg`. -/
theorem ksyn_invoke_kArith :
    (denoteKSyn (.invoke kArith.graph [] "main")).run 32 [] =
      evalKProg kArith [] 32 :=
  rfl

/-- The `main` flow of `kWhen` — the scan-order fallthrough fixture: the
    first `go` arm's guard evaluates to false and SKIPS, the second fires. -/
def kWhenMainFl : KFlow := {
  preLabel := none
  head := ("inner", [])
  arms := [ .mk "go" false (some "v")
              (some (.bin .lt (.var "v") (.lit (.int 0))))
              (some (.produce (.lit (.int 99)))) []
          , .mk "go" false (some "v") none (some (.produce (.var "v"))) [] ] }

/-- **Fallthrough evidence**: guard-skip scan order inside the leaf — the
    first arm is tried and skipped, the second produces `5`, not `99`. -/
theorem ksyn_flow_when_skip_eval :
    (denoteKSyn (.flow kWhen.graph [] kWhenMainFl)).run 32 [] ==
      some { branch := none, payload := some (.int 5) } := by
  native_decide

/-- The `main` flow of `kNoMatch` — a tagged result no arm matches. -/
def kNoMatchMainFl : KFlow := {
  preLabel := none
  head := ("inner", [])
  arms := [ .mk "other" false none none
              (some (.produce (.lit (.int 9)))) [] ] }

/-- **Refusal evidence**: scan exhaustion is a refusal inside the leaf too —
    honesty means refusals are preserved, not just successes. -/
theorem ksyn_flow_nomatch_refuses :
    (denoteKSyn (.flow kNoMatch.graph [] kNoMatchMainFl)).run 32 [] == none := by
  native_decide

/-! ## Wiring-level evaluation evidence

The wiring constructors themselves evaluated on concrete inputs: composition,
coproduct elimination, injections. -/

/-- `comp` with the identity at the end of the loop wiring decides what the
    loop decides — concrete evidence for the composition constructor. -/
theorem ksyn_comp_wiring_eval :
    (denoteKSyn (.comp (.flowLoop kCount.graph kCountO kCountFl kCountEnv0) .id)).run 64
      [("i", .int 0)] == some { branch := none, payload := some (.int 7) } := by
  native_decide

/-- `fanin` over two identity wings collapses the coproduct — concrete
    evidence for the coproduct-elimination constructor. -/
theorem ksyn_fanin_wiring_eval :
    (denoteKSyn (.fanin .id .id : KSyn (.coprod .result .result) .result)).run 4
      (.inl { branch := none, payload := some (.int 3) }) ==
      some { branch := none, payload := some (.int 3) } := by
  native_decide

/-- `inl`/`inr` inject their payloads — concrete evidence for the
    coproduct-injection constructors. -/
theorem ksyn_inl_inr_wiring_eval :
    (denoteKSyn (.inl : KSyn .packet (.coprod .packet .result))).run 2 [("i", .int 0)] ==
      some (Sum.inl [("i", .int 0)]) ∧
    (denoteKSyn (.inr : KSyn .result (.coprod .packet .result))).run 2
      { branch := none, payload := none } ==
      some (Sum.inr { branch := none, payload := none }) := by
  native_decide

end ISAR
