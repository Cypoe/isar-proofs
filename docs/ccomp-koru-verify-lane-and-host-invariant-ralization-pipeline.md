Verification done. I cloned `Cypoe/koru@quantity-numbers` (HEAD 7bb88ac, 2026-11-04) and `Cypoe/isar-proofs` (master plus the `host-invariant-realization-pipeline` branch, where the newer Lean files live). Here is how each of my earlier claims held up.

## Confirmed

**1. Certificates carry no initial conditions — confirmed, at both levels.** The Lean side defines `IsHolonomic f := ∃ c, satisfiesODE c f` with `HolonomicCertificate` holding only `order`, `coeffs`, and `leading_ne` ([Holonomic.lean](https://github.com/Cypoe/isar-proofs/blob/master/src/ISAR/Holonomic.lean)). On the koru side `cert-reg-seed` takes only `body` polynomials, and `sym.rel.kz` registers names and derivative laws with no value-at-a-point field. One exception I was too harsh on: `cert-series` does seed with "the expression's ACTUAL first R coefficients" from `serFromNode`, so it names a function. But those seeds come from the series evaluator, which therefore sits in the trusted base for the "theorem-correct" claim. The `rel-derive` point stands exactly as written: `0e0` proves \(\sin^2+\cos^2\) is constant, not that it equals 1.

**3. "Theorem-grade" overreaches — confirmed, and worse than I said.** The blog claims `cert-sum`/`cert-prod` do general companion-basis elimination and "HolonomicClosure.lean checks the same statement." The Lean file proves three things: `integral_closure_shift` (general), `product_holonomic_orderOne` (only for \(f' = a f\), order-1 multiplicative), and `sum_holonomic_const_rates` (only for constant rates \(a, b \in \mathbb{R}\)). The isar-proofs session doc itself lists it as "integral_closure_shift; order-1 product; constant-rate sum." The Zig `certClosure` handles arbitrary orders \(m, n\) via Gauss-Jordan over \(\mathbb{Q}(x)\). That general case is not in Lean. Plus a domain mismatch: Lean works on \(\mathbb{R}\to\mathbb{R}\) with \(\mathbb{R}[X]\) coefficients and analytic derivatives; the Zig code and the bridge work on \(\mathbb{Q}\) formal series. No theorem connects `satisfiesODE` to `dfiniteResidual`.

Also an internal inconsistency: `certcomp.kz:727` says certClosure gives the "minimal-order ODE," while `concepts/frag-a-companion-basis-elimination-can-emit-a-nonminimal-ode.md` documents a measured counterexample (`cert-of(1 - x)` gives order 2 where order 1 holds). The comment is stale.

**5. `rel` normalizes relative to declared axioms — confirmed, plus a false "iff".** `sym.rel.kz:26` says "two expressions provably-equal under the laws iff their canonical texts match." Soundness (equal text ⇒ equal) is fine; completeness (the reverse) is false. `sin²+cos²` and `1` are equal under the laws and normalize differently.

**6. Blog points.** The "Zeilberger's name" attribution stands as a quibble. The rel code sample's nesting is flattened in the rendered post.

## Refuted or already handled

**2. "Theorem upgrade rests on the unproven bridge" — wrong, and the blog is wrong in the other direction.** `HolonomicBridge.lean` exists (290 lines, no `sorry`, committed 2026-10-03) on the `host-invariant-realization-pipeline` branch. It proves `satisfiesRecurrence_of_dfinite`: the D-finite ⇒ P-recursive direction, coefficientwise, with the `h0 : (q (Fin.last m)).coeff 0 ≠ 0` hypothesis that the Zig `det=1` flag mirrors exactly. That is the direction `cert-series` needs. The blog's "pending" is stale. The real gap is that the file is not on master, so anyone following the blog's links will not find it.

**4. Kovacic one-directionality — already handled correctly.** `decide-ode` returns `liouvillian` only for constant \(r\) (solved outright). If necessary conditions survive, it returns `unclassifiable` with `open-cases=…:case-algorithms-not-run`. Pole orders use squarefree decomposition via `gcd(c, c')`, so no root-finding is needed. The Airy case lands in `holonomic-special` with `proven-no-liouvillian-solution`, which is correct. One naming mismatch: the blog says the arm is `non-Liouvillian`; the code arm is `holonomic-special`.

**6. Dim overflow — already handled.** `qty:mul`/`div`/`pow` all refuse with `dimension exponent overflow`.

## New finding: QuantityKernel.lean proves nothing about Dim as a group

The blog calls `Dim = [7]i32` "the same object QuantityKernel.lean proves things about." In the Lean file, `DimExpr` is a syntax tree (`DimUnit | DimBase | DimMul | DimInv`) with the docstring "forming a free abelian group." There is no normalization to exponent vectors, no associativity/commutativity/inverse theorem, and `addQ` takes `q1.dim = q2.dim` as syntactic tree equality, so `DimMul (DimBase L 1) DimUnit ≠ DimBase L 1`. The Lean model is stricter than the Zig vector and proves no group law. The theorems the file does prove (`quantity_addition_invariant`) are about the Nat-encoding quotient, not about dimensions. The `quantity.kz` header repeats the same claim.

## Net for the blog

Three edits would make it accurate: label `cert-sum`/`cert-prod` as "general over ℚ(x) in Zig; Lean covers order-1 product and constant-rate sum"; replace "pending" with "proven on branch X, not yet on master" and link the file; drop the `Dim` group claim or write the normalization theorem. The fix for all of it is the one I suggested before: have `certClosure` re-verify its output by substitution and emit the residual-check as the receipt, so the "theorem-grade" stamp points at a check that ran, not at a Lean file that proves a smaller statement.

Here's the holistic read, grounded in the three trees as they stand today (Cypoe/koru `ccomp` @e454379 2026-10-28, `quantity-numbers` @7bb88ac 2026-11-04, isar-proofs `master` @b953437 2026-09-28 and `host-invariant-realization-pipeline` 120 commits ahead of it).

## The shape of what exists

Three layers, in three places, with one shared discipline:

| Layer | Where | What's actually proven |
|---|---|---|
| Substrate | isar-proofs: ISK/HF encoding, OperEq quotient, ISKQuotient, Futamura/JGS PE, ObservationRegime, CoGen/FASM | Confluence, unique NFs, codec round-trips, Jones-optimality criterion; named axioms (`ISAR_UAT`, `exp_exp_not_holonomic`, `quantityToNat`); no `sorry` |
| Dialect story | isar-proofs branch: `FlowView` → `FlowDialect` → `KoruDialect` → `KoruProgEmit`, `kLow` | Encoding injective (`decProg_encProg`), grammar well-formedness decidable, C99 emission with declared deltas. Not proven: `FlowEvalCongruent` (deferred), substrate reduction agreeing with `eval` ("the compiler-correctness half, deferred by design"), `KSurface` parses nothing |
| Checkers over wire | koru `ccomp/verify/`: FlowKernel, FlowCheck, ClaimsCheck, HoldsCheck, WitnessCheck (5,612 lines, 0 `sorry`) plus golden/forged/drift corpora | Per-artifact decisions: claim lines, holds logs, witness marks, dead-strip pre-images. This is the K1–K4 pyramid, running |
| Std surfaces | koru: refine.*, realize, spec.*, witness, emit/target (ccomp); num, quantity, sym.* (quantity-numbers, 12k lines) | Refusal lanes, taint, admission matrix; math semantics live in Zig-in-`.kz` text |

The discipline that's consistent across all of it, and the thing most worth protecting: named refusals, named axioms, "declared-not-realized" layers that totally refuse, and in-file honesty about what is not claimed. Every Lean file I opened states its own gap. That is rare.

## What's wrong, in priority order

**1. Branch topology is the biggest risk, not any single proof.** `ccomp` and `quantity-numbers` diverged on 2026-10-25; qn is 201 commits behind ccomp and has none of `verify/`, `realize`, `spec.*`, or the refine fragments. So the num/sym "theorem-grade" stamps are code comments with no gate behind them, while the gate machinery sits on the sibling branch. Upstream `korulang/koru` main is 119 ahead of ccomp and 104 ahead of qn, and only the challenge PRs (#3, #6–#12, merged 2026-10-31) have gone upstream. isar-proofs master is 120 commits behind its own working branch; the blog links master paths that don't contain `HolonomicBridge.lean`, and `STATUS.md` is dated 2026-08-16. Nothing here is hard; all of it compounds weekly.

**2. The same gap pattern recurs: Zig general, Lean special-case, comment says "proven in Lean."** `certClosure` (arbitrary order) vs `HolonomicClosure.lean` (order-1 product, constant-rate sum). `Dim = [7]i32` vs `DimExpr` syntax tree with no group theorem. `FlowView` proves the codec, not that reduction matches `eval`. `FlowDialect` ports `FlowKernel` "faithfully" but `FlowEvalCongruent` is deferred. The files are honest; the headers one level up (blog, `.kz` comments, `quantity.kz:6`) are not. The fix isn't more theorems, it's making stamps point at checkers that ran on the artifact.

**3. One kernel, two repos, hand-synced.** `FlowKernel.lean` lives in koru `verify/semantics/` and is re-typed as `FlowDialect.runK` in isar-proofs with a path comment (`w:/src/koru/verify/...`) as the only link. Either repo can drift silently. Make isar-proofs a lake dependency of koru's `verify/`, or vendor by hash with a drift row in the invariant gate.

**4. Three trichotomies, three vocabularies.** `refine` (decidable → refuse / data-dependent → `?!violated` / undeclared → doc), `witness` verdicts (`lossless` / `deferred` / `rounds`), and `ClaimsCheck` (`registeredAtoms := ["terminates","honors"]`, with linear rows and substitution already implemented). The linear atom I argued for exists, in claims, not in refine. Factor one discharge type.

**5. quantity-numbers moves against the ccomp direction.** 12k lines of semantics in host-string Zig, while ccomp is hoisting `c_emitter` to data. The saving grace: the cert blobs (`ode(k=,d=)|p0=…`, `rec(…,det=)`, `cser(…)`) are already a wire format. That makes them the natural K2 lane, as `verify/certs/CertCheck.lean` re-verifying each emitted certificate by residual substitution over ℚ[x]. Per-instance checking closes the general-closure gap without proving the general theorem, and turns `via=sum` from prose into a receipt.

## Where "proven when typed" actually stands

Decidable fragments are discharged at typecheck for resource lifetimes, taint, dims, exactness, refine bounds, and witness numerics. Certificates are checked on the Lean side per corpus line, not per compile. The one genuinely hard open theorem across all three repos is the same one: semantic preservation from flow semantics to emitted target (`FlowEvalCongruent`, reduction≡eval, `emission` correctness). Everything else is plumbing. The CompCert-oracle differential path remains the right interim, and `KoruProgEmit`'s declared deltas (int64 overflow refusal, thunk→oracle) are the correct way to scope it.

## What I'd do this month

1. Fast-forward isar-proofs master (branch is 0 behind), regenerate `STATUS.md`, fix blog paths.
2. Rebase qn onto ccomp so num/sym stamps land behind the gate; add `CertCheck.lean` over cert blobs.
3. Pin one `FlowKernel` source.
4. Slice upstream PRs that are self-contained: `std/refine`, `std/spec`, `std/realize` each stand alone; the verify corpora can follow.
5. Stop writing "proven in Lean" in `.kz` headers; write "checked by `verify/X` on corpus Y" or nothing.

The bet is sound and the epistemics are better than most verified-systems projects. The risk is entirely integration debt: three honest lines that haven't been made to agree with each other.