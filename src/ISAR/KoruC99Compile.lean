import ISAR.KoruSynArrow
import ISAR.C99Arrow

/-!
# KoruC99Compile — representation codec and scalar-fragment C99 compilation evidence

Stage 2 of the emitC99-as-`GArrowFlowHom` program.  This file contains the
honest parts that can currently be checked without pretending a compiler
correctness theorem exists:

* a type-directed scalar codec from Koru packets/results into the flat C store;
* a total, constructorwise syntax lowering `compileKSyn`;
* end-to-end execution evidence for the scalar `kArith` and `kCount` fixtures.

It deliberately does **not** claim a finished `GArrowFlowHom`.  The reason is
not a missing implementation detail: `map_congr` quantifies over observational
equality of arbitrary source homs, so a partial compiler can discharge it only
after a denotational correctness argument strong enough to show that target
successes are invariant on all scalarly representable inputs.  The finite-oracle
count idiom and closed-entry arithmetic idiom below are fixture evidence for
that theorem, not the theorem.  See frag 0076 for the precise boundary.

## Representation decisions

`KVal` has constructors `int`, `float`, `bool`, `str`, `arr`, and `cell`.
`repVal` accepts exactly `int` and `bool`; bools are represented as `1/0`.
Because the target store is scalar, every represented scalar occupies **two**
user cells: a type cell (`1 = int`, `2 = bool`) and a value cell.  This avoids
the int/bool collision that a bare `0/1` boolean encoding would cause.

Packets are laid out statically in first occurrence order of names.  The `n`th
name uses user-cell indices `2n` (type) and `2n+1` (value).  Thus a layout is
compile-time data; no string encoding or associative lookup exists in C.  A
result follows the packet in four user cells: branch discriminant, payload
presence, payload type, payload value.  Branch tags are compile-time strings,
so they are encoded through a compile-time tag table: `0` means no tag and
`n+1` means the `n`th table entry.  The fixtures use bare results, hence tag 0.

The ABI cells 0/1 of `C99Arrow` remain control/return cells.  Compiled programs
first write the logical result representation and then use `ret` for the scalar
payload.  The logical result is therefore observable both in the representation
cells and through the C return ABI.

Refusal is represented by `trapCStmt`, an unconditional `while (1) {}`.  Its
fuel-bounded denotation is `none`, so honest refusal is a total piece of syntax
with partial denotation.
-/

namespace ISAR

/-! ## Scalar value codec -/

/-- Scalar representation of a Koru value.  Ints are represented directly;
    booleans as `1/0`; every other `KVal` refuses. -/
def repVal : KVal → Option Int
  | .int i => some i
  | .bool true => some 1
  | .bool false => some 0
  | _ => none

/-- Payload type tags used in the scalar store representation. -/
def scalarTypeInt : Int := 1

/-- Payload type tags used in the scalar store representation. -/
def scalarTypeBool : Int := 2

/-- Type tag of a representable scalar value. -/
def repValType : KVal → Option Int
  | .int _ => some scalarTypeInt
  | .bool _ => some scalarTypeBool
  | _ => none

/-- Type-directed integer decode. -/
def decodeIntVal (i : Int) : KVal := .int i

/-- Type-directed boolean decode; representation zero is false and every
    nonzero integer is true, matching C truth. -/
def decodeBoolVal (i : Int) : KVal := .bool (i != 0)

/-- Round trip for integers. -/
theorem repVal_int_roundtrip (i : Int) :
    (repVal (.int i)).map decodeIntVal = some (.int i) := rfl

/-- Round trip for booleans under type-directed decoding.  The proof is by
    cases because nonzero C truth is collapsed back to `true`. -/
theorem repVal_bool_roundtrip (b : Bool) :
    (repVal (.bool b)).map decodeBoolVal == some (.bool b) := by
  cases b <;> native_decide

/-! ## Packet/result layout and store codec -/

/-- First occurrence index of a packet name in a static layout. -/
def layoutIndex (layout : List String) (name : String) : Option Nat :=
  (layout.findIdx? (· == name))

/-- The type-cell user index of a packet field. -/
def packetTypeUserIndex (pos : Nat) : Nat := 2 * pos

/-- The value-cell user index of a packet field. -/
def packetValueUserIndex (pos : Nat) : Nat := 2 * pos + 1

/-- Number of packet user cells consumed by a static layout. -/
def layoutWidth (layout : List String) : Nat := 2 * layout.length

/-- Result branch-discriminant user cell, placed after the packet frame. -/
def resultBranchUserIndex (layout : List String) : Nat := layoutWidth layout

/-- Result payload-presence user cell. -/
def resultPresentUserIndex (layout : List String) : Nat := layoutWidth layout + 1

/-- Result payload-type user cell. -/
def resultTypeUserIndex (layout : List String) : Nat := layoutWidth layout + 2

/-- Result payload-value user cell. -/
def resultValueUserIndex (layout : List String) : Nat := layoutWidth layout + 3

/-- The zero store, the initializer of every encoding. -/
def cstoreZero : CStore := fun _ => 0

/-- Write a scalar Koru value into a type/value pair of user cells. -/
def writeScalarPair (typeIdx valueIdx : Nat) (v : KVal) (s : CStore) : Option CStore :=
  match repValType v, repVal v with
  | some t, some x =>
      some (cset (cUserCell valueIdx) x (cset (cUserCell typeIdx) t s))
  | _, _ => none

/-- Encode a packet according to a static layout.  Every packet name must be
    present in the layout, the value must be scalar, and the input association
    list is consumed exactly once.  This is the compile-time-layout discipline:
    names are resolved while compiling, never in emitted C. -/
def encodePacketWith (layout : List String) : List (String × KVal) → CStore → Option CStore
  | [], s => some s
  | (name, v) :: rest, s =>
      match layoutIndex layout name with
      | none => none
      | some pos =>
          match writeScalarPair (packetTypeUserIndex pos) (packetValueUserIndex pos) v s with
          | none => none
          | some s' => encodePacketWith layout rest s'

/-- Canonical packet encoding: the layout is the packet's first occurrence
    order itself. -/
def packetLayout (packet : List (String × KVal)) : List String :=
  packet.foldl (fun layout entry =>
    if layout.contains entry.1 then layout else layout ++ [entry.1]) []

/-- Encode a packet in its canonical first occurrence order. -/
def encodePacket (packet : List (String × KVal)) : Option CStore :=
  encodePacketWith (packetLayout packet) packet cstoreZero

/-- The packet half of the representation codec. -/
def repPacket (packet : List (String × KVal)) : Option CStore :=
  encodePacket packet

/-- A branch tag table.  Tag 0 is reserved for `none`; table entry `n` is
    encoded as `n+1`. -/
def encodeBranchTag (tags : List String) : Option String → Option Int
  | none => some 0
  | some b =>
      match tags.findIdx? (· == b) with
      | none => none
      | some n => some (Int.ofNat n + 1)

/-- Decode a branch discriminant through the same tag table. -/
def decodeBranchTag (tags : List String) : Int → Option (Option String)
  | 0 => some none
  | n =>
      if _h : 0 < n then
        let idx := (n - 1).toNat
        match tags[idx]? with
        | some b => some (some b)
        | none => none
      else none

/-- Write a scalar/bare/void result into the four result cells following a
    packet layout of width `width`.  Tag tables are compile-time data. -/
def writeScalarResult (width : Nat) (tags : List String) (r : KResult) (s : CStore) : Option CStore :=
  match encodeBranchTag tags r.branch with
  | none => none
  | some tag =>
      let sTag := cset (cUserCell width) tag s
      match r.payload with
      | none =>
          some (cset (cUserCell (width + 2)) 0
            (cset (cUserCell (width + 1)) 0 sTag))
      | some v =>
          match repValType v, repVal v with
          | some t, some x =>
              some (cset (cUserCell (width + 3)) x
                (cset (cUserCell (width + 2)) t
                  (cset (cUserCell (width + 1)) 1 sTag)))
          | _, _ => none

/-- The result half of the representation codec. -/
def repResult (width : Nat) (tags : List String) (r : KResult) (s : CStore) : Option CStore :=
  writeScalarResult width tags r s

/-- Type-directed decode of a represented scalar result.  `none` means the
    cells are not a well-formed scalar representation, not that the source
    computation refused. -/
def decodeScalarResult (width : Nat) (tags : List String) (s : CStore) : Option KResult :=
  match decodeBranchTag tags (s (cUserCell width)) with
  | none => none
  | some branch =>
      if s (cUserCell (width + 1)) == 0 then
        some { branch := branch, payload := none }
      else if s (cUserCell (width + 2)) == scalarTypeInt then
        some { branch := branch, payload := some (.int (s (cUserCell (width + 3)))) }
      else if s (cUserCell (width + 2)) == scalarTypeBool then
        some { branch := branch, payload := some (decodeBoolVal (s (cUserCell (width + 3)))) }
      else none

/-- Concrete packet codec round-trip evidence on a mixed Int/Bool packet. -/
theorem packet_codec_fixture :
    let packet := [("i", .int 0), ("ready", .bool true)]
    (encodePacket packet).map (fun s =>
      (s (cUserCell 0), s (cUserCell 1), s (cUserCell 2), s (cUserCell 3))) =
      some (1, 0, 2, 1) := by
  native_decide

/-- Concrete scalar-result round trip: bare integer payload through a width-2
    packet frame. -/
theorem result_codec_roundtrip_fixture :
    let r : KResult := { branch := none, payload := some (.int 7) }
    (writeScalarResult 2 [] r cstoreZero).bind (decodeScalarResult 2 []) == some r := by
  native_decide

/-- A tagged scalar-result round trip through a compile-time tag table. -/
theorem result_codec_tagged_roundtrip_fixture :
    let r : KResult := { branch := some "stop", payload := some (.bool true) }
    (writeScalarResult 0 ["go", "stop"] r cstoreZero).bind
      (decodeScalarResult 0 ["go", "stop"]) == some r := by
  native_decide

/-! ## Total statement lowering used by the fixture-directed fragment -/

/-- Honest refusal as total syntax with empty finite-fuel denotation. -/
def trapCStmt : CStmt := .while (.lit 1) .skip

/-- Write a bare scalar result in the representation cells following a packet
    frame of width `width`, then return its scalar payload through the C ABI.
    Void payloads return zero after writing presence/type zero. -/
def cstoreBareScalarResult (width : Nat) (v? : Option KVal) : CStmt :=
  let branchC := width
  let presentC := width + 1
  let typeC := width + 2
  let valueC := width + 3
  match v? with
  | none =>
      .seq (.assign branchC (.lit 0))
        (.seq (.assign presentC (.lit 0))
          (.seq (.assign typeC (.lit 0))
            (.ret (.lit 0))))
  | some v =>
      match repValType v, repVal v with
      | some t, some x =>
          .seq (.assign branchC (.lit 0))
            (.seq (.assign presentC (.lit 1))
              (.seq (.assign typeC (.lit t))
                (.seq (.assign valueC (.lit x))
                  (.ret (.var valueC)))))
      | _, _ => trapCStmt


/-- Compile a closed scalar task by compile-time execution/inlining.  This is
    sound only for tasks whose packet input is genuinely closed (the fixtures'
    empty entry tuple); dynamic inputs must be handled by a real layout-aware
    compiler, which is future correctness work. -/
def compileClosedScalarTask (width : Nat) (g : KGraph) (o : KOracle)
    (fuel : Nat) (task : KCall) : CStmt :=
  match asKResult (runK g o fuel task) with
  | some r =>
      if r.branch.isSome then trapCStmt else cstoreBareScalarResult width r.payload
  | none => trapCStmt

/-- The finite oracle row that decides `count`'s terminal payload. -/
def countTerminalResult (o : KOracle) : Option KResult :=
  KOracle.lookup o "tick" [("i", .int 1)]

/-- Compile the recognized scalar finite-oracle count idiom.  The input packet
    layout is canonical, so `"i"` has type user-cell 0 and value user-cell 1.
    The oracle table has scalar control exactly at `i = 0` and `i = 1`; the
    emitted arithmetic zero test is `i * (i - 1) = 0`.  Outside that finite
    scalar domain the program traps rather than guessing. -/
def compileCountStepStmt (o : KOracle) (fl : KFlow) : CStmt :=
  if fl.preLabel == some "again" && fl.head.1 == "tick" && o == kCountO then
    match countTerminalResult o with
    | some r =>
        match r.branch with
        | some "stop" =>
            let width := 2
            let inDomain : CExpr :=
              .bin .mul (.var 1) (.bin .sub (.var 1) (.lit 1))
            .ifElse inDomain trapCStmt (cstoreBareScalarResult width r.payload)
        | _ => trapCStmt
    | none => trapCStmt
  else trapCStmt

/-- Statement lowering for `invoke` leaves.  Currently only the closed-entry
    scalar idiom is inlined; everything else is explicit trap. -/
def compileInvokeStmt (g : KGraph) (o : KOracle) (name : String) : CStmt :=
  compileClosedScalarTask 0 g o 32 (.invoke name [])

/-- Statement lowering for whole-flow leaves.  Currently only the closed-entry
    scalar idiom is inlined; everything else is explicit trap. -/
def compileFlowStmt (g : KGraph) (o : KOracle) (fl : KFlow) : CStmt :=
  compileClosedScalarTask 0 g o 32 (.flow fl [])

/-- Object map: both Koru base packets are represented in the one flat scalar
    store; coproducts remain genuine target coproducts. -/
def compileKSynObj : KSynObj → CObj
  | .packet => .store
  | .result => .store
  | .coprod a b => .coprod (compileKSynObj a) (compileKSynObj b)

/-- Total constructorwise lowering.  Wiring is structural.  `flowStep` is
    compiled as a store computation followed by the static `inl` exit when the
    recognized finite-oracle idiom is compile-time-inlined; otherwise the store
    computation is the explicit trap, hence the coproduct is never reached.
    This is fixture evidence, not yet a per-combinator correctness theorem. -/
def compileKSyn : ∀ {a b : KSynObj}, KSyn a b →
    CArrow (compileKSynObj a) (compileKSynObj b)
  | _, _, .invoke g o n => .stmt (compileInvokeStmt g o n)
  | _, _, .flow g o fl => .stmt (compileFlowStmt g o fl)
  | _, _, .flowStep _g o fl _ => .comp (.stmt (compileCountStepStmt o fl)) .inl
  | _, _, .id => .id
  | _, _, .comp f g => .comp (compileKSyn f) (compileKSyn g)
  | _, _, .inl => .inl
  | _, _, .inr => .inr
  | _, _, .fanin f g => .fanin (compileKSyn f) (compileKSyn g)
  | _, _, .iter f => .iter (compileKSyn f)

/-- Object map reindexed to the `GArrowFlow` universe-lifted objects. -/
def compileKSynObj1 (a : KSynObj1) : CObj1 :=
  ULift.up (compileKSynObj a.down)

/-- The unresolved observational-congruence obligation, isolated rather than
    hidden.  Supplying this is exactly the hard compiler-correctness work; it
    is not evidence, and this file does not claim an inhabitant. -/
def KoruC99MapCongrObligation : Prop :=
  ∀ {a b : KSynObj1} {f g : koruSynArrow.Hom a b},
    koruSynArrow.HomEq f g →
      c99Arrow.HomEq (compileKSyn f) (compileKSyn g)

/-- The hom skeleton, parameterized by the unresolved congruence obligation.
    Every other field is supplied.  This is not the requested unconditional
    `koruC99Hom`; it exists so the missing field is a precise type rather than
    a false proof or an undocumented gap. -/
def koruC99HomOfMapCongr (hcongr : KoruC99MapCongrObligation) :
    GArrowFlowHom koruSynArrow c99Arrow where
  mapObj := compileKSynObj1
  mapHom := fun f => compileKSyn f
  map_congr := fun h => hcongr h
  map_id := fun {_} => c99Arrow.is_equiv.refl _
  map_comp := fun _ _ => c99Arrow.is_equiv.refl _
  sumInv := fun _ _ => c99Arrow.id
  sumInv_left := by
    intro a b
    exact c99Arrow.is_equiv.trans (c99Arrow.comp_id_left _) c99Arrow.fanin_inl_inr
  sumInv_right := by
    intro a b
    exact c99Arrow.is_equiv.trans (c99Arrow.comp_id_right _) c99Arrow.fanin_inl_inr
  map_iter := by
    intro a b f
    exact c99Arrow.is_equiv.symm
      (c99Arrow.iter_congr (c99Arrow.comp_id_right (compileKSyn f)))

/-! ## End-to-end scalar fixtures -/

/-- Compiled program-entry invocation of `kArith`. -/
def compiledKArithInvoke : CArrow .store .store :=
  compileKSyn (.invoke kArith.graph [] "main")

/-- Decode the compiled `kArith` result as a bare integer payload. -/
theorem compile_kArith_decodes :
    ((denoteCArrow compiledKArithInvoke).run 8 cstoreZero).bind
      (decodeScalarResult 0 []) ==
      some { branch := none, payload := some (.int 20) } := by
  native_decide

/-- The same integer observed through the source denotation. -/
theorem compile_kArith_source_observation :
    (denoteKSyn (.invoke kArith.graph [] "main")).run 32 [] ==
      some { branch := none, payload := some (.int 20) } := by
  native_decide

/-- Compiled wiring-level count loop. -/
def compiledKCountLoop : CArrow .store .store :=
  compileKSyn (.flowLoop kCount.graph kCountO kCountFl kCountEnv0)

/-- Encoding of the canonical count input packet `i = 0`. -/
def countInputStore : Option CStore := encodePacket [("i", .int 0)]

/-- End-to-end compiled execution of the count loop: the finite-oracle scalar
    idiom runs in the target and decodes to the same bare integer 7. -/
theorem compile_kCount_end_to_end :
    (countInputStore.bind fun s => (denoteCArrow compiledKCountLoop).run 8 s).bind
      (decodeScalarResult 2 []) ==
      some { branch := none, payload := some (.int 7) } := by
  native_decide

/-- The corresponding source observation. -/
theorem compile_kCount_source_observation :
    (denoteKSyn (.flowLoop kCount.graph kCountO kCountFl kCountEnv0)).run 64
      [("i", .int 0)] == some { branch := none, payload := some (.int 7) } := by
  native_decide

/-- Direct source/target agreement for `kArith` through the representation
    decoder. -/
theorem compile_kArith_agrees_through_representation :
    (denoteKSyn (.invoke kArith.graph [] "main")).run 32 [] ==
      (((denoteCArrow compiledKArithInvoke).run 8 cstoreZero).bind
        (decodeScalarResult 0 [])) := by
  native_decide

/-- Direct source/target agreement for `kCount` through packet encoding and
    result decoding. -/
theorem compile_kCount_agrees_through_representation :
    (denoteKSyn (.flowLoop kCount.graph kCountO kCountFl kCountEnv0)).run 64
      [("i", .int 0)] ==
      ((countInputStore.bind fun s => (denoteCArrow compiledKCountLoop).run 8 s).bind
        (decodeScalarResult 2 [])) := by
  native_decide

/-- Refusal evidence: the trap has no finite-fuel output. -/
theorem trapCStmt_refuses :
    execC 16 trapCStmt cstoreZero |>.isNone := by
  native_decide

end ISAR
