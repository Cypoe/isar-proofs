---
type: frag
id: 0076
provenance: devin-cli
ts: 2026-12-05
tags: [isar, garrowflow, koru, c99, representation-codec,
       scalar-fragment, compile-correctness, emitc99-stage-2,
       honest-incomplete-hom]
---

# 0076 — Koru→C99 scalar codec and compile evidence; the hom boundary is named, not faked

## What landed

`src/ISAR/KoruC99Compile.lean` (imported by `src/ISAR.lean`) contains:

* `repVal` / `repValType` — the scalar value codec;
* a static packet layout and store encoder (`packetLayout`, `encodePacketWith`,
  `encodePacket`);
* a compile-time branch-tag table codec (`encodeBranchTag` /
  `decodeBranchTag`);
* scalar result writes/reads (`writeScalarResult` / `decodeScalarResult`);
* total constructorwise syntax lowering `compileKSyn` into `CArrow`;
* a parameterized hom skeleton `koruC99HomOfMapCongr`, in which every
  `GArrowFlowHom` field except the hard observational-congruence field is
  already supplied;
* end-to-end execution evidence for the scalar `kArith` and `kCount` fixtures;
* explicit trap evidence.

`compileKSynObj` maps both Koru base objects (`packet` and `result`) to the
one flat C store object and maps source coproducts recursively to target
coproducts.  Object alignment is therefore structural and the intended
`sumInv` is identity-shaped, exactly as in `freeInterp`.

## Representation decisions

`KVal`'s actual constructors are `int`, `float`, `bool`, `str`, `arr`, and
`cell`.  `repVal` accepts exactly:

* `.int i ↦ i`;
* `.bool true ↦ 1`;
* `.bool false ↦ 0`.

Everything else refuses.  Because booleans as `0/1` collide with integers in
one bare scalar cell, the store representation is **type-directed and pairs
cells**: every packet scalar uses a type cell (`1 = int`, `2 = bool`) and a
value cell.  Thus there is no untyped bool/int round-trip claim; the proved
round trips are `repVal_int_roundtrip` and `repVal_bool_roundtrip` under the
intended type decoder.

Packets are `List (String × KVal)`.  The chosen layout discipline is static:
names are laid out in first occurrence order, and the `n`th name occupies user
cells `2n` (type) and `2n+1` (value).  This is the only layout currently
implemented.  In particular, emitted C never compares strings and never does
associative lookup; all name resolution is compile-time layout.  This is a
deliberate restriction, not an implicit claim that every packet has a canonical
order independent of its construction.

A result is placed after the packet frame in four user cells:

1. branch discriminant;
2. payload-present flag;
3. payload type;
4. payload value.

Branch tags are strings, so they are encoded through a compile-time tag table:
discriminant `0` is `none`; discriminant `n+1` is table entry `n`.  Unknown
tags refuse.  The fixtures produce bare results, so their discriminant is 0.
Tagged codec round-trip evidence exists (`result_codec_tagged_roundtrip_fixture`)
but tagged control-flow compilation is future work.

The two ABI cells of `C99Arrow` remain control cells: cell 0 is the sticky
return flag and cell 1 the return value.  Compiled fixture statements first
write the logical result representation and then execute `ret` with the scalar
payload, so both the representation cells and the C return ABI carry evidence.

## Trap semantics

Honest refusal is `trapCStmt := while (1) ;`.  It is total syntax whose every
finite-fuel denotation is `none` (`trapCStmt_refuses`).  Non-scalar values,
unknown tags, unimplemented leaf shapes, unrecognized control idioms, and out
of-domain finite-oracle inputs compile to this trap.  No partial `compileKSyn`
or silent default is used.

## Inlining discipline

No `CStmt` call mechanism was added.

The implemented leaf lowering is deliberately narrow:

* closed scalar `invoke` / `flow` leaves are compile-time executed/inlined at
  fuel 32 when they produce a bare scalar or void result;
* the `count` leaf is recognized as a finite-oracle scalar idiom.  Its oracle
  rows at `i = 0` and `i = 1` are inlined.  The valid finite domain is tested
  arithmetically by `i * (i - 1) = 0`; outside it the program traps.

The `count` lowering is a **fixture-directed whole-loop inline**.  It computes
the terminal scalar result and then statically injects `inl`.  It does not
preserve the one-step `inl`/`inr` behavior of an arbitrary `flowStep`.  This
is enough for wiring-level loop execution evidence because `iter` observes the
statically produced `inl` and exits.  It is explicitly not yet a correctness
proof for the `flowStep` combinator.

The acyclicity reasoning remains the right long-term discipline: scalar-fragment
loops are intended to loop through `iter`/`#label`, while non-loop invokes are
inlined only along an acyclic call graph.  Cyclic, unknown, oracle-missing, or
non-scalar invokes must trap.  The current implementation realizes that
discipline only for the two named fixture idioms.

## Evidence status — no blurring

### THEOREM (kernel-checked, but narrow)

* `repVal_int_roundtrip` — integer representation round trip.
* `repVal_bool_roundtrip` — boolean representation round trip under
  type-directed decoding.
* `packet_codec_fixture` — concrete mixed Int/Bool packet layout evidence.
* `result_codec_roundtrip_fixture` — concrete bare scalar result round trip.
* `result_codec_tagged_roundtrip_fixture` — concrete tagged scalar result
  round trip through a tag table.
* `compile_kArith_decodes` — compiled `kArith` executes in the C chart at
  fuel 8 and decodes to bare `int 20`.
* `compile_kArith_agrees_through_representation` — direct source/target
  agreement through the decoder for the `kArith` fixture.
* `compile_kArith_source_observation` — the source leaf observes bare `int 20`.
* `compile_kCount_end_to_end` — compiled wiring-level `kCount` loop executes
  from the encoded `i = 0` packet and decodes to bare `int 7`.
* `compile_kCount_agrees_through_representation` — direct source/target
  agreement through packet encoding/result decoding for the `kCount` fixture.
* `compile_kCount_source_observation` — the source wiring observes bare `int 7`.
* `trapCStmt_refuses` — finite-fuel refusal of the trap statement.

These are real `native_decide` kernel-checked theorems, but the compile ones
are concrete fixture equalities, not universal correctness theorems.

### FIXTURE

The exact fixture coverage is:

* `kArith`, closed empty input, arithmetic continuation chain, result `20`;
* `kCount`, canonical packet `[("i", .int 0)]`, finite oracle rows at `0/1`,
  result `7`.

Nothing broader is currently claimed.

### FUTURE (named, not discharged)

1. **Layout-aware expression compiler.** Compile scalar `KExpr` evaluation
   against the static packet layout, including comparisons and boolean logic,
   rather than constant-folding closed tasks.
2. **One-step `flowStep` compilation.** Dynamic coproduct routing must be
   represented honestly.  The current target `CArrow` has no primitive that
   inspects a scalar store cell and chooses `inl` versus `inr`; the fixture
   bypasses this by whole-loop inlining plus static `inl`.  Either a justified
   routing construction or a proven composition of existing wiring is required.
3. **Arm-chain scalar fragment.** Guards, payload binding, bare/tagged
   dispatch order, continuation arms, jumps, produces, and constructor returns
   need a compositional scalar fragment definition.
4. **Compile-time acyclicity check.** Invoke inlining must compute/factor a
   finite call graph and trap cyclic or unknown invokes.  Loop backedges must
   be exactly the `iter`/`#label` edges.
5. **Per-combinator correctness.** The needed theorem shape is denotational
   agreement modulo the representation relation on scalarly representable
   states, including refusal behavior.
6. **Unconditional `koruC99Hom : GArrowFlowHom koruSynArrow c99Arrow`.**
   Not constructed in this stage.  `koruC99HomOfMapCongr` is the conditional
   skeleton: it takes `KoruC99MapCongrObligation` explicitly as an argument.

## Why `koruC99Hom` is not claimed

The blocker is `map_congr`, and it is structural rather than bureaucratic.
The file makes that precise as the standalone proposition
`KoruC99MapCongrObligation`; `koruC99HomOfMapCongr` consumes exactly that
obligation and does typecheck with all other hom fields supplied.  This is a
useful skeleton, but it is not itself evidence toward the obligation.
`map_congr` quantifies over observational equality of arbitrary source homs.
A syntactic partial compiler cannot discharge it merely by being right on two
fixtures: two different leaf specifications can be observationally equal for
reasons invisible to the recognized syntactic idiom (for example semantically
irrelevant oracle rows or rewritten scalar arithmetic), while one is compiled
and the other traps.  Conversely, the current whole-loop count lowering is not
even one-step correct, so using it as evidence for a general congruence proof
would be a fake.

The fixed design — total compilation, partial correctness — is still viable,
but only after correctness is strong enough that target behavior depends on
source denotation on every scalarly representable store.  At that point
observational equality of sources implies observational equality of targets.
That proof is precisely the future per-combinator compiler-correctness work.
Supplying the record field without it would require an incomplete proof token, an extra logical assumption,
or a knowingly false proof; all three are rejected.

`map_id`, `map_comp`, `sumInv_left`, `sumInv_right`, and `map_iter` are
already implemented in `koruC99HomOfMapCongr`, because `compileKSyn` is
constructorwise and object coproduct alignment is structural.  They are not
evidence of completion by themselves: the hard field is exactly `map_congr`.

A sharper consequence: a cheap congruence-safe erasure hom may exist (erase
`invoke`/`flow` to refusal and `flowStep` to the pure `inr` identity), but it
is precisely useless as compiler evidence — the count loop would never produce
`7`.  Once leaves compile to their real scalar behavior, as the fixtures do,
congruence becomes genuine compiler correctness.  There is no cheap hom that is
both observationally faithful on the fixtures and independent of the missing
correctness theorem.

## Trade-off stated

The landed artifact chooses executable evidence and a clean codec over a
superficially complete hom record.  That is intentionally less convenient for
stage positioning, but it keeps the theorem/fixture/future boundary machine-
checkable and prevents the representation codec from inheriting a false
compiler-correctness assumption.

