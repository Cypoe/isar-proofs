import ISAR.InteractionNet

/-!
# Net-plugging congruence framework

This module develops the first composition layer for interaction nets:
embedding a net into a larger, disjoint context.  The context occupies the
low agent indices and the low free-port indices; the embedded subnet is
shifted out of the way.  Its wires are put before the context wires so a
redex inside the subnet remains the first redex after embedding.

The representation is intentionally explicit about this scheduling choice.
Interaction-net reduction is unordered in the mathematics, but the executable
`netStepRaw` picks the first principal pair in the wire list.  A congruence
proof for that executable relation therefore has to control wire order, not
merely the wire set.
-/

namespace ISAR

/-- Shift the two index namespaces of a port end.  Agent indices are shifted
    by `agentOff`; interface indices by `freeOff`. -/
def shiftEnd (agentOff freeOff : Nat) : PortEnd → PortEnd
  | .port a i => .port (a + agentOff) i
  | .free i => .free (i + freeOff)

/-- Shift both ends of a wire. -/
def shiftWire (agentOff freeOff : Nat) (w : PortEnd × PortEnd) :
    PortEnd × PortEnd :=
  (shiftEnd agentOff freeOff w.1, shiftEnd agentOff freeOff w.2)

/-- `shiftEnd` is injective: the two shifted namespaces are encoded
    additively, and addition of a fixed offset is injective. -/
theorem shiftEnd_injective {agentOff freeOff : Nat} :
    Function.Injective (shiftEnd agentOff freeOff) := by
  intro x y h
  cases x with
  | port a i =>
    cases y with
    | port b j =>
      simp only [shiftEnd, PortEnd.port.injEq] at h
      obtain ⟨hagent, hport⟩ := h
      have ha : a = b := by omega
      cases ha
      cases hport
      rfl
    | free j => simp [shiftEnd] at h
  | free i =>
    cases y with
    | port b j => simp [shiftEnd] at h
    | free j =>
      simp only [shiftEnd, PortEnd.free.injEq] at h
      have hi : i = j := by omega
      cases hi
      rfl

/-- Disjoint parallel embedding.  The context is the low-indexed part; the
    subnet's agent indices are displaced by `ctx.agents.size` and its free
    ports by `ctx.freeArity`.  Subnet wires precede context wires, making a
    subnet redex the first redex of the composite whenever it is present. -/
def Net.embed (ctx sub : Net) : Net where
  agents := ctx.agents ++ sub.agents
  wires := (sub.wires.map (shiftWire ctx.agents.size ctx.freeArity)) ++ ctx.wires
  freeArity := ctx.freeArity + sub.freeArity

/-- The embedding end-map determined by a context. -/
abbrev Net.embedEnd (ctx : Net) : PortEnd → PortEnd :=
  shiftEnd ctx.agents.size ctx.freeArity

/-- The embedding wire-map determined by a context. -/
abbrev Net.embedWire (ctx : Net) : PortEnd × PortEnd → PortEnd × PortEnd :=
  shiftWire ctx.agents.size ctx.freeArity

/-- The embedded interface size is the sum of the two independent
    interfaces. -/
theorem Net.embed_freeArity (ctx sub : Net) :
    (ctx.embed sub).freeArity = ctx.freeArity + sub.freeArity := rfl

/-- Agent-array size of an embedding. -/
theorem Net.embed_agents_size (ctx sub : Net) :
    (ctx.embed sub).agents.size = ctx.agents.size + sub.agents.size := by
  simp [Net.embed]

/-- The embedded wire list, expanded. -/
theorem Net.embed_wires (ctx sub : Net) :
    (ctx.embed sub).wires =
      (sub.wires.map (shiftWire ctx.agents.size ctx.freeArity)) ++ ctx.wires := rfl

/-- Agent-index boundedness of a wire end: port indices must not point
    beyond the context's agent array.  Interface ends impose no constraint. -/
def endAgentBounded (bound : Nat) : PortEnd → Prop
  | .port a _ => a < bound
  | .free _ => True

/-- Every port end occurring in a wire of `n` stays inside `n`'s agent-index
    range.  This is much weaker than `n.check`: it does not require liveness,
    coverage, uniqueness, or a bounded interface.  It is exactly the
    side condition needed for identity extension of a subnet relabeling. -/
def Net.wireAgentsBounded (n : Net) : Prop :=
  ∀ x y, (x, y) ∈ n.wires →
    endAgentBounded n.agents.size x ∧ endAgentBounded n.agents.size y

/-- Array lookup at an embedded subnet agent index is lookup in the subnet.
    This is the computational root of index-shift invariance. -/
theorem Net.embed_getElem?_shift (ctx sub : Net) (a : Nat) :
    (ctx.embed sub).agents[a + ctx.agents.size]? = sub.agents[a]? := by
  change (ctx.agents ++ sub.agents)[a + ctx.agents.size]? = sub.agents[a]?
  rw [Array.getElem?_append_right (Nat.le_add_left ctx.agents.size a)]
  have hsub : a + ctx.agents.size - ctx.agents.size = a := by omega
  rw [hsub]

/-- Principality is invariant under the embedding shift. -/
theorem Net.isPrincipalEnd_embed_shift (ctx sub : Net) (e : PortEnd) :
    (ctx.embed sub).isPrincipalEnd (ctx.embedEnd e) = sub.isPrincipalEnd e := by
  cases e with
  | port a i =>
    cases i with
    | zero =>
      simp [Net.isPrincipalEnd, Net.embedEnd, shiftEnd,
        Net.embed_getElem?_shift]
    | succ i =>
      simp [Net.isPrincipalEnd, Net.embedEnd, shiftEnd]
  | free i =>
    rfl

/-- Principality of a context-bounded end is unchanged by embedding. -/
theorem Net.isPrincipalEnd_embed_of_bounded (ctx sub : Net) {e : PortEnd}
    (h : endAgentBounded ctx.agents.size e) :
    (ctx.embed sub).isPrincipalEnd e = ctx.isPrincipalEnd e := by
  cases e with
  | port a i =>
    cases i with
    | zero =>
      change a < ctx.agents.size at h
      simp [Net.isPrincipalEnd, Net.embed]
      rw [Array.getElem?_append_left h]
    | succ i =>
      simp [Net.isPrincipalEnd]
  | free i =>
    rfl

/-- The principal-pair predicate is invariant on embedded subnet wires.
    This is the order-sensitive half of redex preservation: it shows that
    filtering the embedded subnet wires finds exactly the shifted subnet
    redexes, with no reordering or duplication. -/
theorem principalPairPred_embed_shift (ctx sub : Net) (x y : PortEnd) :
    ((ctx.embed sub).isPrincipalEnd (ctx.embedEnd x) &&
      (ctx.embed sub).isPrincipalEnd (ctx.embedEnd y) &&
      ((ctx.embedEnd x).agentOf ≠ (ctx.embedEnd y).agentOf)) =
    (sub.isPrincipalEnd x && sub.isPrincipalEnd y &&
      (x.agentOf ≠ y.agentOf)) := by
  rw [Net.isPrincipalEnd_embed_shift ctx sub x,
    Net.isPrincipalEnd_embed_shift ctx sub y]
  cases x <;> cases y <;>
    simp [PortEnd.agentOf, Net.embedEnd, shiftEnd, Net.isPrincipalEnd]

/-- The principal-pair predicate is invariant on context wires whose agent
    indices are bounded by the context array. -/
theorem principalPairPred_embed_context (ctx sub : Net) {x y : PortEnd}
    (hx : endAgentBounded ctx.agents.size x)
    (hy : endAgentBounded ctx.agents.size y) :
    ((ctx.embed sub).isPrincipalEnd x &&
      (ctx.embed sub).isPrincipalEnd y && (x.agentOf ≠ y.agentOf)) =
    (ctx.isPrincipalEnd x && ctx.isPrincipalEnd y &&
      (x.agentOf ≠ y.agentOf)) := by
  rw [Net.isPrincipalEnd_embed_of_bounded ctx sub hx,
    Net.isPrincipalEnd_embed_of_bounded ctx sub hy]

/-- Principal pairs decompose exactly under disjoint embedding.  Because the
    embedded subnet wires precede the context wires, the first principal pair
    of an embedded reducible subnet is also the first principal pair of the
    composite. -/
theorem Net.principalPairs_embed (ctx sub : Net)
    (hctx : ctx.wireAgentsBounded) :
    (ctx.embed sub).principalPairs =
      (sub.principalPairs.map (shiftWire ctx.agents.size ctx.freeArity)) ++
        ctx.principalPairs := by
  unfold Net.principalPairs
  rw [Net.embed_wires, List.filter_append]
  congr 1
  · rw [List.filter_map]
    have hpred : ∀ w ∈ sub.wires,
        ((fun w : PortEnd × PortEnd =>
          (ctx.embed sub).isPrincipalEnd w.1 &&
            (ctx.embed sub).isPrincipalEnd w.2 &&
            (w.1.agentOf ≠ w.2.agentOf)) ∘
          shiftWire ctx.agents.size ctx.freeArity) w =
        (sub.isPrincipalEnd w.1 && sub.isPrincipalEnd w.2 &&
          (w.1.agentOf ≠ w.2.agentOf)) := by
      intro w _
      rcases w with ⟨x, y⟩
      exact principalPairPred_embed_shift ctx sub x y
    rw [List.filter_congr hpred]
  · apply List.filter_congr
    intro w hw
    rcases w with ⟨x, y⟩
    obtain ⟨hx, hy⟩ := hctx x y hw
    exact principalPairPred_embed_context ctx sub hx hy

/-- Extend a subnet relabeling by the identity on the low `k` agent indices
    of a context. -/
def extendAgentMap (k : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  if x < k then x else f (x - k) + k

/-- Extension commutes with embedding a subnet end. -/
theorem mapEnd_extend_shift (k freeOff : Nat) (f : Nat → Nat) (e : PortEnd) :
    mapEnd (extendAgentMap k f) (shiftEnd k freeOff e) =
      shiftEnd k freeOff (mapEnd f e) := by
  cases e with
  | port a i =>
    simp [mapEnd, shiftEnd, extendAgentMap]
  | free i =>
    rfl

/-- The extension is the identity on context-bounded ends. -/
theorem mapEnd_extend_eq_of_bounded {k : Nat} {f : Nat → Nat} {e : PortEnd}
    (h : endAgentBounded k e) : mapEnd (extendAgentMap k f) e = e := by
  cases e with
  | port a i =>
    change a < k at h
    simp [mapEnd, extendAgentMap, h]
  | free i =>
    rfl

/-- A subnet isomorphism extends by the identity over a disjoint context,
    provided the context's wire ends do not point outside its own agent
    array.  The context itself is not required to be checked; index
    boundedness is sufficient for this relabeling lemma. -/
theorem netIso_embed {ctx a b : Net} (hctx : ctx.wireAgentsBounded)
    (h : NetIso a b) : NetIso (ctx.embed a) (ctx.embed b) := by
  obtain ⟨hfree, f, hafwd, hacover, hwfwd, hwbwd⟩ := h
  let k := ctx.agents.size
  refine ⟨by simp [Net.embed, hfree], extendAgentMap k f, ?_, ?_, ?_, ?_⟩
  · intro A ag hA
    by_cases hlt : A < k
    · have hlookup : ctx.agents[A]? = some (some ag) := by
        have h0 := hA
        change (ctx.agents ++ a.agents)[A]? = some (some ag) at h0
        rw [Array.getElem?_append_left hlt] at h0
        exact h0
      have hid : extendAgentMap k f A = A := by
        simp [extendAgentMap, hlt]
      rw [hid]
      change (ctx.agents ++ b.agents)[A]? = some (some ag)
      rw [Array.getElem?_append_left hlt]
      exact hlookup
    · have hle : k ≤ A := Nat.le_of_not_gt hlt
      have hlocal : a.agents[A - k]? = some (some ag) := by
        have h0 := hA
        change (ctx.agents ++ a.agents)[A]? = some (some ag) at h0
        rw [Array.getElem?_append_right hle] at h0
        exact h0
      have htarget := hafwd (A - k) ag hlocal
      have himage : extendAgentMap k f A = f (A - k) + k := by
        simp [extendAgentMap, hlt]
      rw [himage]
      change (ctx.agents ++ b.agents)[f (A - k) + k]? = some (some ag)
      rw [Array.getElem?_append_right (Nat.le_add_left k (f (A - k)))]
      have hsub : f (A - k) + k - k = f (A - k) := by omega
      rw [hsub]
      exact htarget
  · intro B ag hB
    by_cases hlt : B < k
    · refine ⟨B, ?_⟩
      simp [extendAgentMap, hlt]
    · have hle : k ≤ B := Nat.le_of_not_gt hlt
      have hlocal : b.agents[B - k]? = some (some ag) := by
        have h0 := hB
        change (ctx.agents ++ b.agents)[B]? = some (some ag) at h0
        rw [Array.getElem?_append_right hle] at h0
        exact h0
      obtain ⟨A0, hA0⟩ := hacover (B - k) ag hlocal
      refine ⟨A0 + k, ?_⟩
      have hnot : ¬ A0 + k < k := by omega
      have hbk : B - k + k = B := Nat.sub_add_cancel hle
      simp [extendAgentMap, hnot, hA0, hbk]
  · intro x y hxy
    rw [Net.embed_wires] at hxy
    rw [List.mem_append] at hxy
    rcases hxy with hsub | hctxmem
    · rw [List.mem_map] at hsub
      obtain ⟨w, hwmem, hwshift⟩ := hsub
      rcases w with ⟨x0, y0⟩
      have hx : x = shiftEnd k ctx.freeArity x0 := by
        have h1 := congrArg Prod.fst hwshift
        simp [shiftWire] at h1
        exact h1.symm
      have hy : y = shiftEnd k ctx.freeArity y0 := by
        have h1 := congrArg Prod.snd hwshift
        simp [shiftWire] at h1
        exact h1.symm
      subst hx
      subst hy
      have hrel := hwfwd x0 y0 hwmem
      rcases hrel with hfw | hfw
      · left
        rw [Net.embed_wires]
        rw [List.mem_append]
        left
        rw [List.mem_map]
        refine ⟨(mapEnd f x0, mapEnd f y0), hfw, ?_⟩
        rw [mapEnd_extend_shift, mapEnd_extend_shift]
        rfl
      · right
        rw [Net.embed_wires]
        rw [List.mem_append]
        left
        rw [List.mem_map]
        refine ⟨(mapEnd f y0, mapEnd f x0), hfw, ?_⟩
        rw [mapEnd_extend_shift, mapEnd_extend_shift]
        rfl
    · obtain ⟨hxb, hyb⟩ := hctx x y hctxmem
      have hxid := mapEnd_extend_eq_of_bounded (k := k) (f := f) hxb
      have hyid := mapEnd_extend_eq_of_bounded (k := k) (f := f) hyb
      left
      rw [hxid, hyid, Net.embed_wires, List.mem_append]
      exact Or.inr hctxmem
  · intro x y hxy
    rw [Net.embed_wires] at hxy
    rw [List.mem_append] at hxy
    rcases hxy with hsub | hctxmem
    · rw [List.mem_map] at hsub
      obtain ⟨w, hwmem, hwshift⟩ := hsub
      rcases w with ⟨x0, y0⟩
      have hx : x = shiftEnd k ctx.freeArity x0 := by
        have h1 := congrArg Prod.fst hwshift
        simp [shiftWire] at h1
        exact h1.symm
      have hy : y = shiftEnd k ctx.freeArity y0 := by
        have h1 := congrArg Prod.snd hwshift
        simp [shiftWire] at h1
        exact h1.symm
      subst hx
      subst hy
      obtain ⟨x1, y1, hmem1, horient⟩ := hwbwd x0 y0 hwmem
      refine ⟨shiftEnd k ctx.freeArity x1, shiftEnd k ctx.freeArity y1, ?_, ?_⟩
      · rw [Net.embed_wires]
        rw [List.mem_append]
        left
        rw [List.mem_map]
        refine ⟨(x1, y1), hmem1, ?_⟩
        rfl
      · rw [mapEnd_extend_shift, mapEnd_extend_shift]
        rcases horient with heq | heq
        · left
          exact congrArg
            (fun p : PortEnd × PortEnd =>
              (shiftEnd k ctx.freeArity p.1, shiftEnd k ctx.freeArity p.2)) heq
        · right
          exact congrArg
            (fun p : PortEnd × PortEnd =>
              (shiftEnd k ctx.freeArity p.1, shiftEnd k ctx.freeArity p.2)) heq
    · obtain ⟨hxb, hyb⟩ := hctx x y hctxmem
      refine ⟨x, y, ?_, ?_⟩
      · rw [Net.embed_wires]
        rw [List.mem_append]
        right
        exact hctxmem
      · rw [mapEnd_extend_eq_of_bounded (k := k) (f := f) hxb,
            mapEnd_extend_eq_of_bounded (k := k) (f := f) hyb]
        exact Or.inl rfl

/-! ### The exact validation split

`netStep` is two operations: compute the raw splice, then run the wiring
check on the candidate.  Consequently embedding preservation for validated
steps splits into two independent obligations.  Neither obligation is hidden
in this file: raw splice preservation is the list-recursive rewiring problem,
and check preservation is the disjoint-union coverage problem.
-/

/-- One successful raw splice, before boundary revalidation. -/
def NetRawStepRel (rt : RuleTable) (n n' : Net) : Prop :=
  netStepRaw rt n = some (some n')

/-- A validated step is in particular a raw step of the same endpoints. -/
theorem netStepRaw_of_netStep {rt : RuleTable} {n n' : Net}
    (h : netStep rt n = some (some n')) :
    netStepRaw rt n = some (some n') := by
  unfold netStep at h
  split at h
  · rename_i cand hraw
    split at h
    · next hcheck =>
      cases h
      exact hraw
    · simp at h
  · simp at h
  · simp at h

/-- The raw operational obligation for a fixed context. -/
def NetEmbedPreservesRawStep (rt : RuleTable) (ctx : Net) : Prop :=
  ∀ {a b}, NetRawStepRel rt a b →
    NetRawStepRel rt (ctx.embed a) (ctx.embed b)

/-- The validation obligation for a fixed context.  Disjoint union should
    satisfy this for well-formed contexts and subnets; proving it requires
    the exact-count algebra of `Net.check`, independent of the rewrite. -/
def NetEmbedPreservesCheck (ctx : Net) : Prop :=
  ∀ sub, ctx.check = true → sub.check = true →
    (ctx.embed sub).check = true

/-- Validated step preservation decomposes exactly into raw preservation plus
    check preservation.  This theorem performs no hidden simplification: the
    two hypotheses are the precise remaining operational lemmas. -/
theorem netStep_embed_of_rawStep_and_check {rt : RuleTable} {ctx : Net}
    (hraw : NetEmbedPreservesRawStep rt ctx)
    (hcheck : NetEmbedPreservesCheck ctx)
    (hctxcheck : ctx.check = true)
    {a b : Net} (h : NetStepRel rt a b) :
    NetStepRel rt (ctx.embed a) (ctx.embed b) := by
  have haraw : netStepRaw rt a = some (some b) :=
    netStepRaw_of_netStep h
  have hembedraw := hraw haraw
  have hbcheck : b.check = true := netStep_checked rt a b h
  have hembeddedcheck : (ctx.embed b).check = true :=
    hcheck b hctxcheck hbcheck
  unfold NetStepRel at h ⊢
  unfold netStep
  rw [hembedraw]
  simp [hembeddedcheck]

/-! ### Abstract plugging congruence

The following interface is the congruence kernel.  It separates the
equivalence-closure argument (which is representation-independent and proved
once here) from the operational embedding lemmas (which are representation
sensitive).  Stage 2 can reuse the same interface for a plugging operation
that identifies interface ports; the present disjoint embedding is the first
intended instance.
-/

/-- A net embedding compatible with the step and iso generators.  The step
    field is intentionally up to `NetEq`, not merely up to one syntactic
    `netStep`: array growth may permute agent positions in a context, and the
    correct operational preservation statement is often exact only modulo a
    relabeling.  Since `NetEq` already contains relabeling, this is the weak
    remainder sufficient for congruence without weakening its conclusion. -/
structure NetEmbedding (rt : RuleTable) where
  map : Net → Net
  step_congruent : ∀ {a b}, NetStepRel rt a b → NetEq rt (map a) (map b)
  iso_congruent : ∀ {a b}, NetIso a b → NetIso (map a) (map b)

/-- Every generator-compatible embedding is a `NetEq` congruence. -/
theorem NetEmbedding.netEq_congruent {rt : RuleTable} (E : NetEmbedding rt)
    {a b : Net} (h : NetEq rt a b) : NetEq rt (E.map a) (E.map b) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with hstep | hiso
    · exact E.step_congruent hstep
    · exact Relation.EqvGen.rel _ _ (Or.inr (E.iso_congruent hiso))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ihx ihy => exact Relation.EqvGen.trans _ _ _ ihx ihy

/-- The identity embedding.  This is the trivial baseline instance and a
    regression check on the abstraction itself. -/
def NetEmbedding.id (rt : RuleTable) : NetEmbedding rt where
  map := fun n => n
  step_congruent := fun h => Relation.EqvGen.rel _ _ (Or.inl h)
  iso_congruent := fun h => h

/-- The disjoint embedding, packaged once its one operational obligation is
    supplied.  The iso half is already proved by `netIso_embed`; the missing
    hypothesis is exactly step preservation for the concrete executable
    splice.  Keeping it as a named hypothesis rather than hiding it inside a
    theorem proof makes the remaining stage-2 obligation precise. -/
def NetEmbedding.embedOfStep (rt : RuleTable) (ctx : Net)
    (hctx : ctx.wireAgentsBounded)
    (hstep : ∀ {a b}, NetStepRel rt a b →
      NetStepRel rt (ctx.embed a) (ctx.embed b)) : NetEmbedding rt where
  map := ctx.embed
  step_congruent := fun h => Relation.EqvGen.rel _ _ (Or.inl (hstep h))
  iso_congruent := fun h => netIso_embed hctx h

/-- Conditional congruence for the concrete disjoint embedding.  Unlike the
    fully abstract theorem, this instance uses the proved iso-extension lemma
    for `Net.embed`; only step preservation remains as an explicit premise. -/
theorem netEq_embed_congruent_of_step {rt : RuleTable} (ctx : Net)
    (hctx : ctx.wireAgentsBounded)
    (hstep : ∀ {a b}, NetStepRel rt a b →
      NetStepRel rt (ctx.embed a) (ctx.embed b))
    {a b : Net} (h : NetEq rt a b) :
    NetEq rt (ctx.embed a) (ctx.embed b) :=
  (NetEmbedding.embedOfStep rt ctx hctx hstep).netEq_congruent h

/-- A context-indexed plugging operator compatible with the generators. -/
structure NetPlugging (rt : RuleTable) where
  plug : Net → Net → Net
  step_congruent : ∀ ctx {a b}, NetStepRel rt a b →
    NetEq rt (plug ctx a) (plug ctx b)
  iso_congruent : ∀ ctx {a b}, NetIso a b →
    NetIso (plug ctx a) (plug ctx b)

/-- Congruence in the embedded (right-hand) position for any compatible
    plugging operator. -/
theorem NetPlugging.netEq_congruent_sub {rt : RuleTable}
    (P : NetPlugging rt) (ctx : Net) {a b : Net} (h : NetEq rt a b) :
    NetEq rt (P.plug ctx a) (P.plug ctx b) := by
  exact (⟨P.plug ctx, P.step_congruent ctx, P.iso_congruent ctx⟩ :
    NetEmbedding rt).netEq_congruent h

/-- A two-sided compatible plugging operator gives symmetric congruence in
    the context position as well. -/
structure NetPluggingSymmetric (rt : RuleTable) extends NetPlugging rt where
  step_congruent_ctx : ∀ sub {ctx ctx'}, NetStepRel rt ctx ctx' →
    NetEq rt (plug ctx sub) (plug ctx' sub)
  iso_congruent_ctx : ∀ sub {ctx ctx'}, NetIso ctx ctx' →
    NetIso (plug ctx sub) (plug ctx' sub)

/-- Congruence in the context position. -/
theorem NetPluggingSymmetric.netEq_congruent_ctx {rt : RuleTable}
    (P : NetPluggingSymmetric rt) (sub : Net) {ctx ctx' : Net}
    (h : NetEq rt ctx ctx') :
    NetEq rt (P.plug ctx sub) (P.plug ctx' sub) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with hstep | hiso
    · exact P.step_congruent_ctx sub hstep
    · exact Relation.EqvGen.rel _ _ (Or.inr (P.iso_congruent_ctx sub hiso))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ihx ihy => exact Relation.EqvGen.trans _ _ _ ihx ihy

/-- Two-sided congruence for compatible plugging. -/
theorem NetPluggingSymmetric.netEq_congruent {rt : RuleTable}
    (P : NetPluggingSymmetric rt) {ctx ctx' sub sub' : Net}
    (hctx : NetEq rt ctx ctx') (hsub : NetEq rt sub sub') :
    NetEq rt (P.plug ctx sub) (P.plug ctx' sub') := by
  exact Relation.EqvGen.trans _ _ _
    (P.netEq_congruent_ctx sub hctx)
    (P.netEq_congruent_sub ctx' hsub)

end ISAR
