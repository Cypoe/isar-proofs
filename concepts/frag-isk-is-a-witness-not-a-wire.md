---
type: belief
id: frag-isk-is-a-witness-not-a-wire
provenance: isar-proofs — KernelCategory carrier analysis + Lars/CC trust-chain discussion, 2025-11
ts: 2025-11-18
tags: [isk, kernel, carrier, observation-regime, dialect, architecture]
---

**ISK is a proof-of-completeness witness, not a wire format.**
The ISK terms were never a privileged interchange choice — they
are a witness for proof mechanics, a minimal basis that makes
completeness theorems short to state. Baking `ISKSubtype` into
the `Kernel` interface — every view implementing
`view_of : ISKSubtype → Carrier` and `decode : Carrier →
ISKSubtype` — let the proof shorthand leak into the wire role,
turning it into the mandatory interchange for the whole stack.
The leak costs three ways: bracket abstraction destroys local
structure and inflates terms (worst case for a projectional
editor, where a small view edit becomes a large non-local
rewrite); `ISKSubtype` is a tree where the runtime wants a
shared composition graph, so `decode` drops sharing and layout
unless the view side-carries them (the `DegenerateKernel` `Bool`
tag gap is that leak made visible); and native domains
(registers, numbers, tensors) get double-encoded into combinator
trees just to cross the quotient and reconstructed on exit.

Universality and representation are different jobs and the
interface should not conflate them. `no_preferred_syntax` is
only *actually* symmetric once the anchor is gone — the README
scope note admits it: views are equidistant modulo the fixed
ISK anchor, not free of it.

Stage (a) landed: `Kernel` is parameterized by `(P, R :
ObservationRegime P)` with all coherence fields over `R.sim`;
`substrateKernel R` is the per-regime terminal object and
`ISAR_Kernel` is the ISK specialization — a peer kernel, no
longer the terminal object. `QuotientMap` generalizes to
arbitrary source/target regimes (`QuotientMapO` is the ISK
abbrev). `no_indiscrete_Kernel` generalizes to any
non-degenerate regime (`operEqRegime_nondegenerate` carries the
norm/konst witness). ISK remains for bootstrapping,
minimal-basis proofs, and canonical Gödel indexing — one
dialect among equals.

Decidability settled mechanically (probe: two regimes over a
shared-graph presentation — class-id `Obs` with decidable
`ObsEq`, and the presentation itself with a Prop relation —
both instantiate `substrateKernel`/`canonical_hom`/
`QuotientMap` with zero `Decidable` anywhere): the interface
never decides; decidability is a property of the chosen `Obs`
representation. `operEqRegime` already exploits this —
`InvariantLayer` IS the class-id. A third option beyond
Prop-vs-decidable: two regimes over one presentation
(semantic `ObsEq` + computational class-id `Obs`), related by
`QuotientMap`.

Open: the substrate pin `Dialect.encode : Object → ISKSubtype`
still routes composition through ISK — migrated through the
generalized `QuotientMap` layer when a dialect gets its own
regime; and whether the regime-parameterized `Kernel` is one
structure or two (a `UniversalKernel` witnessing completeness
vs a `CarrierKernel` doing representation work).

`observe` settled mechanically (probe `_scratch/inet_observe_probe.lean`
— hash vs equational-closure vs joinability discriminated on
annihilation, non-confluence, divergence): `sim` is joinability
(common reduct). Hash misses rewrite equivalence
(`F(G x)` vs `x`); equational theory over-identifies
(`B ~ C` provable across a non-confluent fork, no common
reduct); joinability matches execution truth and coincides
with equational theory exactly on the confluent fragment —
which is why Lafont's interaction rules, confluent by
construction, are the optimal-sharing substrate. Plain
nf-observe collapses all divergent terms to one ⊥ class
(probe: `nfs D = nfs (W D) = []`), so a total `observe`
needs a normalizability side-condition on the presentation —
the `Guard`/dead-live split pattern from `bendtt.lean`
(vendored `W:\src\bend`; bend2 has no HVM) is the model for
carrying it first-class rather than as a caveat.

Stage (b) landed (`src/ISAR/InteractionNet.lean`): `Net` — agents
plus wires as unordered end-pairs, sharing as datum not tree shape —
is the first non-ISK kernel carrier, instantiated against
`Kernel P R` with zero changes to the generic machinery.
`RuleTable` declares Lafont's annihilate/commute/erase as data
(`action : Nat → Nat → Option Action`, `none` names an unhandled
principal pair); `netStep` refuses on contract violation rather than
fabricate. `Obv` makes the ⊥/refusal split structural.
`inetKernel`/`inetCanonical`/`inetSelfMap` exercise substrate kernel,
canonical hom, and quotient map with no ISK anywhere. Optimal graph
sharing is the performance unlock this parameterization was staged
for.

Stage (b.2) landed (frag 0066): the λ-calculus now compiles to the
carrier (`src/ISAR/LambdaNet.lean`) — `@`'s principal is the
fun-seeker, so β is principal-principal annihilation, and shared
variables fan out through γ-dup trees on the binder's var-port. The
λ encoding forced the engine fix the γδε fragment let slide: dead
auxiliary ends are *resolved transitively* through a splice
substitution (`resolveEnd`/`rewire`), not refused — `(λx.x) y`'s
internal body-var wire collapses to the bare wire, and `loopNet` is
a genuine diverger. `netStep` = `netStepRaw` + boundary
re-validation, so `n'.check = true` on every adopted reduct is a
proved corollary (`netStep_checked`) — translation validation, not
construction discipline. Mechanical evidence: `(λx.x x) y` reduces
leaving γ on the *shared* argument — Lafont's optimal sharing,
evaluated in-file.

Stage (b.3) — the abstraction correction: the λ encoding had
leaked the same shorthand-into-wire sin at carrier scale — bespoke
`lam`/`app`/`dup`/`era` labels with a λ-specific `λ⋈@` rule. The
carrier is the interaction combinators in the abstract: `λ` and
`@` are *both* γ, told apart by which port faces the consumer
(Taelin's reading of Asperti: combinators = λ + superposition);
β is γγ-annihilation; the universal `γδε` table replaced
`lamRules`. Observation now goes through `InvariantLayer`, not a
bespoke residual-net `Obs`: `lambdaObs` =
`nfBounded → readback → compileISK → ⟦·⟧` lands in the *same*
`Quotient operEqSetoid` as ISK terms, so `(λx.x) y` and bare `y`
observe to the identical class — cross-carrier observational
equivalence, evaluated. `readback.isSome` is the degenerate
classifier: a δ or ε principal at a term slot is `.superposed`,
its own observation — no λ-denotation claimed, none smuggled.

Stage (b.4) — the residual privilege is semantic, not wire, and the
discharge is operational (frag 0067). Removing ISK from the
`Kernel` interface demoted it as *presentation*, but
`InvariantLayer := Quotient operEqSetoid` is still definitionally
the SKI quotient — SKI migrated from wire to currency. The
"solve it with a second-basis quotient iso" reflex (BCKW, Iota)
was rejected as a switcheroo: combinator-to-combinator iso leaves
`ISKSubtype` the definitional hub and proves nothing about
independence from combinatory logic itself. The honest route is a
different operational model landing in the same quotient —
`DegenerateNet / NetEq ≃ InvariantLayer`. First half landed:
`.superposed` is no longer a literal-Net fallback; it carries
`NetLayer rt` — classes of `EqvGen (step ∨ NetIso)`. Equational
closure rather than bare joinability because transitivity needs
confluence (Lafont's theorem — believed, not proven); the closure
is a setoid by construction and contains joinability
(`NetJoin.toNetEq`). `NetIso` is relabeling-equivalence — a net is
its wiring modulo agent indices; without it `nf (compile! redex)`
and `compile! reduct` split classes on index layout alone, which
would make the class-id semantically wrong. And the evidence is
*proved*, not just checked: `netIsoCheck_sound` lifts the
decidable candidate-witness check to `NetIso`, so the per-term
forward-simulation statements — `NetEq (compile! redex)
(compile! reduct)` for the dup/K/identity β-cases — are real
`EqvGen` proof terms (one `netStep`, one iso, one transitivity).
The uniform `LRed t u → NetEq (compile! t) (compile! u)` — subst
commuting with `compile` — is the named next step, not asserted.

Stage (b.5) — witness-not-currency is now theorem-backed, and the
intensional layer is disqualified twice (frags 0068–0070). The
handoff's naive fix — ISK as a "degenerate single-object GArrowFlow
chart" — is not unimplemented but *impossible*, and the impossibility
is formal: `operEq_comp_id_left_fails` (`(B I) I` normalizes to stuck
`S(KI) I`, unjoinable with `I`) proves joinability can never be a
categorical `HomEq`; `applicative_strictly_coarser` (`SKK`/`I`
applicatively equal, unjoinable) proves no extensional chart can
realize into the OperEq-quotient either; and coproducts cannot exist
in untyped SKI (single-object collapse; Church encodings fail
`fanin_eta` off-image) — the computation/control-flow split is real
structure, coproduct+iteration belongs to the Koru layer. The layer
ladder that replaces the naive plan: `ExtLayer` (one-level applicative
quotient — composition descends, application *provably* does not:
`no_extLayer_raw_application`, one-level testing is not a congruence)
and `ObsLayer` (contextual convergence equivalence — a congruence by
construction, so `ObsLayer.ap` descends exactly where ExtLayer
refuses). `ObsLayer` is representation-free *in form* — it quantifies
only over contexts and observations, the `ObservationRegime` shape —
but still instantiated over ISK: a witness on purpose now, no longer
by accident. The discharge path is unchanged and sharper: the second
inhabitant (`DegenerateNet` landing in the same observational
convergence shape) is what makes representation-freeness a fact.
Named conjectures, no sorry: the observational category laws and
`SKK ~ctx I` are η-like facts in CIU/fundamental-lemma territory.

Stage (b.6) — the demotion is executed; the wall was information
(frag 0072). The forward-simulation program hit its wall in the
wire-list rewrite engine: proving `DegenerateNet → ObsLayer` required
accumulator-simulation locality for `rewire.go`/`resolveEnd` — an
implementation artifact of one concrete R-machine, irrelevant to
representation-freeness, and aimed at a target (`ObsLayer`, untyped
single-exit λ-convergence) that cannot even express `tor` exits or
`#label` loops. Stopped, not grinded. The realization that reorganized
everything: the representation-free invariant layer was not a
construction project but a naming project — `GArrowFlow.quot` already
WAS the machinery (homs modulo `HomEq`, operations descending,
factorization universality, functoriality in realizations). The tree
now has the honest cut: `GArrowFlowCore` (zero imports — the I+S+A
wiring structure and its quotient universal property, no carrier),
`GArrowInvariant` (`GArrowFlow.InvariantLayer` — the invariant layer is
the exact hom-quotient of a chart; representation-freeness lives in
the universal property, not in a privileged type), and `ISKQuotient`
(the file formerly known as `InvariantLayer.lean` — the SKI coordinate
chart, honestly named, all confluence machinery intact as theorems
about that chart). No compatibility alias: the bare name no longer
means SKI anywhere in the tree. The wire-list congruence framework
(NetCongruence, frag 0071) stays green but parked — iso extension and
redex scheduling proved, the accumulator simulation correctly
identified as the crux and correctly abandoned as a means to this end.

Stage (b.7) — the universal property has a second inhabitant (frag
0073). `c99Arrow` lands: C99 statement leaves plus typed wiring,
observed modulo eventual fuel-agreement of denotations. The design
decision that mattered: coproducts are genuine type-level `Sum`s in
the object carriers, NOT tag cells in a flat store — a tag cell can
only satisfy `fanin_eta` under a well-formedness restriction, the
same eta failure as Church encodings one level up; real `Sum` makes
coproduct states tagged by construction and full-strength eta holds
for every hom. A notable convergence: since chart equality is
denotational, all wiring laws inherit from `koruSemanticArrow`'s
already-proved laws — the syntactic chart over leaves modulo
observational equality is close kin to the free/initial construction,
which now has two independent targets. Honestly open: coproduct/iter
wiring trees are not yet single flat C statements — compiling wiring
into flat C99 (fanin → if/switch, iter → while) is the emitC99-as-
GArrowFlowHom increment, and it needs a SYNTACTIC Koru chart because
koruSemanticArrow's homs are semantic functions.

Stage (b.8) — the August square is closed (frag 0074). `GArrowFree`:
the free/initial `GArrowFlow` over a signature. The construction's
spine: `HomEq` is `LawEq` — exactly the equational theory of the laws
and nothing more (denotational equality would quotient in more than
the laws force — that is what "free" means, mechanically: every
`GArrowFlow` field discharges by its own `LawEq` constructor). The
type-theoretic subtlety found and handled honestly: `Quotient.lift`
needs propositional equality of targets, so interpretation into a
non-exact chart cannot descend through the quotient — hence two
charts: `freeArrow` (raw syntax, `HomEq := LawEq`, initial in the
weak setting) and `freeExactArrow` (its exact quotient, for exact
targets via `factorQuot`). `freeInterp`'s `sumInv` is identity-shaped
because object coproduct alignment is definitional by recursion.
Uniqueness in the sharp intensional form: fixed-object, modulo target
`HomEq` — full pseudo-uniqueness for weakly coproduct-preserving homs
named as future work, not faked. Both sides of the square now exist:
initial wiring syntax (`freeArrow`) and terminal observation quotient
(`GArrowInvariant`), with `koruSemanticArrow` and `c99Arrow` as two
independent receiving charts.
