# 5UP–MUR–Space — Living Goldbach Theorem Registry R005

**Phase:** Native Lean replay readiness and exact signed physical-carrier reconciliation.

**Parent R004 SHA256:** `b81ed84bffd9e81fac4a64066eb510816b5763310eb53910afb4a41d0d04151f`. **R005 SHA256:** `a0959d48da0a030ae7b6a67e77c8d0bcf5d2da3da922ee52ef7ba4ff6bc74a45`.

**Count:** 120 immutable predecessor records + 21 new = 141. Sources: 33 unchanged + 7 = 40.

## Principal new exact bridge

Let `F(M)={r:0≤r≤M−2}` and `O(M)={r∈F:Odd(M−r)}`. The excluded rows are `X(M)=F(M)\O(M)`. Let `h(r)` be the native nonnegative *proper paired-prime obstruction multiplicity*, and define `I(T)=Σ_T h(r)` and `R(T)=Σ_T(h(r)−1)`, where subtraction is natural and truncated. For `M≥3`, all `r∈X(M)` have positive obstruction multiplicity, and hence `|X|+R(X)=I(X)`.

Thus the correctly typed identities are

\[|F|+R(F)-I(F)=|O|+R(O)-I(O)=|\operatorname{goldbachSet}(M)|\]

where subtraction on the displayed equality is interpreted over **integers**. In particular, the native strict-surplus criterion and the odd-only strict-surplus criterion are equivalent; their raw incidence and redundancy terms generally are NOT equal. The proof uses exact disjoint partition, even-source composite endpoint, and native zero-multiplicity iff prime-pair.

## Evidence and acceptance boundary

- The generic signed cancellation is universal elementary finite arithmetic.
- Its application to named `goldbachObstructionMultiplicity` uses the exact source-reported `GoldbachMultiplicity` and `IncidenceIdentity` modules.
- **No new Lean host compilation has been performed:** no `lean` or `lake` executable is available in this runtime. The R004 standalone adapter is still draft.
- KernelReview S02-08G1: 257/541 source paths, 100/145 Track A; static byte review only.
- V71 C12 ProofFix1: accepted isolated staged host checkpoint, 214 core plus 5 consumer axiom reports; uninstalled. C13 ProofFix1: source-prepared, awaiting host.
- No universal strict margin or Goldbach resolution is claimed.

## R005 registered statements

### GBC-R005-0001 — Native all-offset row carrier

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** F(M)={r∈ℕ:0≤r≤M−2}. For M≥2, |F(M)|=M−1.

**Argument / pending proof:** Cardinality of [0,M−2] is M−1.

**Dependencies:** GBC-MATH-0002, GBC-REL-0033

**Sources:** KR-D3, KR-G1

### GBC-R005-0002 — Odd-source subcarrier and complement

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** O(M)={r∈F(M): Odd(M−r)}; X(M)=F(M)\O(M). F=O ⊔ X.

**Argument / pending proof:** A decidable parity predicate partitions the finite offset frame.

**Dependencies:** GBC-R005-0001, GBC-REL-0033

**Sources:** KR-D2, KR-F4

### GBC-R005-0003 — Odd-source cardinal and omitted-row count

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For M≥3, |O(M)|=⌊(M−1)/2⌋ and |X(M)|=(M−1)−⌊(M−1)/2⌋.

**Argument / pending proof:** Map r ↦ M−r bijectively from F onto [2,M]; odds there are 3,5,…,M.

**Dependencies:** GBC-R005-0002, GBC-MATH-0002

**Sources:** KR-D2

### GBC-R005-0004 — Every excluded row has an even nonprime endpoint

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For M≥3 and r∈X(M), a=M−r and b=M+r are even, 2≤a≤M and b≥M. At least one of a,b is an even integer ≥4 and therefore composite.

**Argument / pending proof:** If a≥4 take a. If a=2 then b=2M−2≥4. An even n≥4 is not prime.

**Dependencies:** GBC-R005-0002, GBC-MATH-0003

**Sources:** KR-D2, KR-F4

### GBC-R005-0005 — Excluded rows have positive proper paired obstruction multiplicity

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For M≥3, r∈X(M) implies goldbachObstructionMultiplicity(M,r)>0, provided this native multiplicity is the count of proper prime-factor obstructions as in GoldbachMultiplicity.lean.

**Argument / pending proof:** Native D2 theorem: multiplicity zero iff both endpoints prime, under r+2≤M. Both cannot be prime by R005-0004. Naturals not zero are positive.

**Dependencies:** GBC-R005-0004, GBC-REL-0033

**Sources:** KR-D2, KR-F4

### GBC-R005-0006 — General positive-multiplicity row cancellation

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For finite X and h:X→ℕ with h(x)≥1 for every x, |X|+Σ_X(h(x)−1)=Σ_X h(x).

**Argument / pending proof:** Pointwise identity 1+(h−1)=h at h≥1; sum over X.

**Dependencies:** GBC-R005-0005

**Sources:** KR-D3

### GBC-R005-0007 — Full-frame incidence partition

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For any h:F→ℕ, I(F)=I(O)+I(X), where I(T)=Σ_{r∈T}h(r).

**Argument / pending proof:** Disjoint finite union and sum partition.

**Dependencies:** GBC-R005-0002

**Sources:** KR-D3

### GBC-R005-0008 — Full-frame redundancy partition

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For h:F→ℕ, R(F)=R(O)+R(X), R(T)=Σ_{r∈T}(h(r)−1).

**Argument / pending proof:** Apply disjoint sum partition to truncated Nat subtraction pointwise.

**Dependencies:** GBC-R005-0002

**Sources:** KR-D3

### GBC-R005-0009 — Exact omitted-row cancellation in native offset frame

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** With native h=goldbachObstructionMultiplicity(M,·) and M≥3, |X(M)|+R(X(M))=I(X(M)).

**Argument / pending proof:** R005-0005 gives strict positivity on every excluded even-source row, and R005-0006 supplies exact cancellation.

**Dependencies:** GBC-R005-0005, GBC-R005-0006

**Sources:** KR-D2, KR-D3

### GBC-R005-0010 — Signed surplus invariant under odd-source restriction

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For M≥3, |F|+R(F)−I(F)=|O|+R(O)−I(O) as integers (cast exact nonnegative naturals to ℤ).

**Argument / pending proof:** Expand full incidence/cardinality/redundancy into O and X; use |X|+R(X)=I(X), so signed contribution of X is exactly zero.

**Dependencies:** GBC-R005-0002, GBC-R005-0007, GBC-R005-0008, GBC-R005-0009

**Sources:** KR-D3

### GBC-R005-0011 — Strict native capacity criterion stable under restricted carrier

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For M≥3, I(F)<|F|+R(F) iff I(O)<|O|+R(O). (I,R use exactly the same multiplicity h.)

**Argument / pending proof:** I(F)=I(O)+I(X); |F|+R(F)=|O|+R(O)+I(X). Cancel identical nonnegative additive term, preserving strict inequality.

**Dependencies:** GBC-R005-0009, GBC-R005-0010

**Sources:** KR-D2, KR-D3

### GBC-R005-0012 — Zero-obstruction set contains no excluded even-source rows

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** Z(F)={r∈F:h(r)=0}. For M≥3 and native paired obstruction h, Z(F)=Z(O), with Z(O)={r∈O:h(r)=0}.

**Argument / pending proof:** Excluded rows have positive multiplicity, hence zero set restricted to O equals full zero set.

**Dependencies:** GBC-R005-0002, GBC-R005-0005

**Sources:** KR-D2

### GBC-R005-0013 — Restricted native reflection cardinality

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For M≥3, |Z(O)|=|goldbachSet M| and r↦M−r maps Z(O) bijectively to odd lower-prime witness sources.

**Argument / pending proof:** D2 proves full zero-multiplicity set card equals native goldbachSet; R005-0012 shows all such rows belong to O.

**Dependencies:** GBC-R005-0012, GBC-REL-0031

**Sources:** KR-D2, V71-C9

### GBC-R005-0014 — Registered strict deficit reinterpretation

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For M≥3, no Goldbach witness iff I(O)=|O|+R(O) iff I(F)=|F|+R(F), using native h. Each equality is exact bookkeeping, not a new independent inequality.

**Argument / pending proof:** Source incidence identity: |F|+R(F)=|Z(F)|+I(F). Nonnegative cardinal zero iff equality. Restriction preserves signed deficit.

**Dependencies:** GBC-R005-0010, GBC-R005-0011, GBC-R005-0013, GBC-MATH-0007

**Sources:** KR-D2, KR-D3

### GBC-R005-0015 — Safe mathematical adapter to the R004 countercase sets

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** For M≥3, M∈Cmid iff every r∈O(M) has h(r)>0; 2M∈Cfull iff that same statement; E=4 is excluded by 2+2.

**Argument / pending proof:** Countercase iff zero witness finite set is empty; native multiplicity zero iff both endpoints prime; C9 midpoint image identifies 2M with even target.

**Dependencies:** GBC-R005-0012, GBC-R005-0013, GBC-FIN-0008, GBC-MATH-0011

**Sources:** KR-D2, V71-C9-ACCEPTED

### GBC-R005-0016 — Full-frame/raw-incidence cannot be replaced termwise by odd-only sums

**Kind:** UNIVERSAL_EXACT | **Status:** MATH_DERIVED_NOT_NEW_LEAN_COMPILED

**Statement:** Generally I(F)≠I(O), R(F)≠R(O), and |F|≠|O|. The correct native bridge is the signed cancellation of R005-0010, not raw cardinality equality.

**Argument / pending proof:** For M=3, F has two offsets while O has one. Thus raw carriers differ, although signed deficit is preserved.

**Dependencies:** GBC-R005-0003, GBC-R005-0007, GBC-R005-0008, GBC-R005-0010

**Sources:** KR-D3

### GBC-R005-0017 — R004 Set/Finset adapter signatures require actual Lean replay

**Kind:** FORMALIZATION_GATE | **Status:** STAGED_NOT_COMPILED

**Statement:** A standalone Mathlib-only R004Draft typecheck, native C9 imported declarations, and compiling consumers are three separate validation gates; neither a source-text review nor a bounded Python oracle certifies any of these as Lean accepted.

**Argument / pending proof:** Stage guarded import/replay commands and demand exact compiler logs and axiom reports. No executable lean/lake present in this environment.

**Dependencies:** GBC-FIN-0023, GBC-FIN-0029

**Sources:** KR-E1, V71-C12-ACCEPTED

### GBC-R005-0018 — C12 native restored floor is accepted but no automatic positivity

**Kind:** SOURCE_REPORTED_HOST_ACCEPTED_CONDITIONAL | **Status:** HOST_ACCEPTED_ISOLATED_STAGING_FOR_NAMED_SOURCE_ONLY

**Statement:** V71 C12 proves CarrierFloor12=CarrierFloor11+BoundaryFloor+PrimeRecovery and lower-bounds the actual aligned native carrier, but does not discharge the explicit all-midpoint strict-margin condition.

**Argument / pending proof:** Preserve host-accepted C12 receipts (214 core, five consumer), inherited cutoff/physical carrier hypotheses, and uninstalled baseline. No universal margin in receipt.

**Dependencies:** GBC-FIN-0027, GBC-MATH-0018

**Sources:** V71-C12-ACCEPTED

### GBC-R005-0019 — C13 disjoint credit partition is pending host replay

**Kind:** FORMALIZATION_GATE | **Status:** SOURCE_PREPARED_HOST_PENDING

**Statement:** C13 proposed disjoint owner-label credit aggregation and four square/mixed species partition; ProofFix1 repairs a failed proof step and still requires a 234-core/six-consumer host receipt. Not an accepted theorem at this point.

**Argument / pending proof:** Do not merge pending C13 credit floor with accepted C12 count in a claimed compiled all-target inequality.

**Dependencies:** GBC-R005-0018, GBC-FIN-0027

**Sources:** V71-C13-FIXPENDING, V71-C13-PLAN

### GBC-R005-0020 — Wave-Shear and translated CRT bridge remains conditional

**Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_PHYSICAL_BRIDGE

**Statement:** KernelReview G1 derives local exact cancellation and period replication but retained anchorwise inequality h_bridge: finalSurvivorsTelescope≤card(goldbachSet M) at fixed midpoint. Wave/Shear phase algebra alone does not remove this bridge.

**Argument / pending proof:** Inspect physical fixed-target versus shifted phase target, preserve h_bridge until a source-independent proof is supplied.

**Dependencies:** GBC-OP-0012, GBC-FIN-0031, GBC-MATH-0020

**Sources:** KR-G1

### GBC-R005-0021 — Independent strict-margin closure is not supplied by the R005 signed cancellation

**Kind:** OPEN_PROOF_OBLIGATION | **Status:** OPEN_UNIFORM_STRICT_MARGIN

**Statement:** R005-0010 and R005-0014 rewrite exact nonnegative Goldbach cardinality. Universal strict positivity needs a separately established lower/upper bound with matched physical carriers, or a certified counterexample.

**Argument / pending proof:** The identity equals the witness count and cannot furnish a lower bound >0 without additional independent input.

**Dependencies:** GBC-R005-0014, GBC-FIN-0031

**Sources:** PR-V69, V71-C12-ACCEPTED

## New source inventory

- **KR-G1** — [KernelReview S02-08G1 TrackA telescope capstone](https://drive.google.com/file/d/1TGQpAzW2tBq7IuejSRyWITgyhhQdPhIb/view); source reviewed; no replay; physical anchorwise bridge remains explicit.
- **KR-F4** — [KernelReview S02-08F4 paired first-owner/slice](https://drive.google.com/file/d/1I73t6eu_jPD9F7ku0JLRnxXbnqfnP14N/view); source reviewed; exact paired first-owner, prime-self correction.
- **KR-E1** — [KernelReview S02-08E1 Track A integration entrypoint](https://drive.google.com/file/d/1Zy0ecgX32CTxj7JrjqRdWDzsctsaFxdt/view); read-only import interface review.
- **V71-C12-ACCEPTED** — [C12 ProofFix1 host acceptance](https://drive.google.com/file/d/11V7-w0Fswl9ST061-Hc2DECJYwDVlHx6/view); host accepted isolated staged 214 core + five consumer; installed=false.
- **V71-C13-FIXPENDING** — [C13 ProofFix1 repair notes](https://drive.google.com/file/d/1IGbnaUHlU-ej8z_7lKafUYMeE3COHJmN/view); source prepared, awaiting host compile, cannot promote to accepted.
- **V71-C13-PLAN** — [C12 accepted to C13 disjoint credit plan](https://drive.google.com/file/d/1cQO4kMF3DIn7RRFFceLS3oUOqCGMI4kT/view); mathematical C13 plan not universal positivity.
- **KR-G1-LEDGER** — [S02-08G1 JSON source inventory](https://drive.google.com/file/d/1tBSgXJpMgrVj7134IE8h5m80dpeFVvje/view); original V67 V69 V70 source fingerprints and declarations.

## Next R006 acceptance gate

R006 must verify the exact `R005.json` SHA-256, preserve all 141 statements verbatim, refresh KernelReview and C13 host receipt, and prioritize an independent fixed-midpoint Wave/Flicker or physical owner bound for the strict surplus. All new Lean modules remain staged until compiled under the actual registered library path with downstream consumer and axiom audit.

## Independent arithmetic and integrity validation

- **1,271,095** checks in 14 named audit categories, all passed. The audit includes every offset for M=2..900 and selected larger midpoints through M=4801; proper owner counting is independently recomputed from prime factorization with the native generator horizon `p≤⌊√(2M)⌋`.
- Parent registry hash, 120/120 prior theorem records, 33/33 prior source records and 300 dependency links checked. Five intentional registry-tamper cases were rejected.
- Only the generic mathematical `positive_rows_cancel` lemma is written in staged `Mathlib` Lean source. This environment has no Lean/Lake compiler, so **no new Lean theorem acceptance** is asserted. The named native bridge remains a developer proof obligation.
