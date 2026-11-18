# 5UP–MUR–Space — Batch 078 Verified Arithmetic Ledger

**Archive:** `ProjectReview/InitialTesting_UnorganizedDownloads_Review`
**Date:** 2026-10-15 · **Record namespace:** `PR-078-001` onward
**Intake:** 9 independently retrieved source files from `Initial Testing/MetaData-OldREsults-Certificates and such`, with source files held read-only.
**Evidence:** Full-row checks, independent direct proper-divisor re-enumeration, 64-bit primality verification of recorded samples, exact certificate-domain accounting and SHA-256 source custody.

## Principal results

**Cubic first-owner and species accounting:** 99,996 total/interior records satisfy T=G+C and C=PS+SP+SS. Direct reconstruction of 2,498 even targets through 5,000 confirms all seven sector counts on 1,561,250 physical candidate checks. The cube-root roughness argument has an exact, universal proof for every E.

**Fine-grained CRT proxy:** All 776,669 owner records satisfy their listed raw/sieved incidence and geometric inequalities. Their 28,860 nonempty target groups reconcile exactly against the owner-proxy target table reviewed in Batch 077.

**Historical certificate audit:** 107 receipt occurrences resolve to 25 distinct complete 0.72 windows, 27 distinct partial 0.72 windows, plus one original 0.525 receipt. All 58,521 high-range witness samples pass independent primality and sum verification; three selected block files supply 1,354 further independently checked samples.

**Boundary and coverage accuracy:** The 50 completed receipt occurrences form 25 duplicate pairs. The 56 partial receipts use a `targets` count one smaller than `verified`, and maintain `complete=false`. Among the 25 distinct completed windows, 10 gaps occur between adjacent finished window receipts. The independent wide sweep reports 500,049,998 even-target checks in 120 contiguous blocks.

**Source transfer scope:** The 432,246,180-byte mixed-owner load source is recorded for future split-chunk transfer. The nine acquired sources total 151,568,383 bytes, and all audited original files remain unchanged.

## Source and SHA-256 register

| ID | Source / location | Size | Use |
|---|---|---:|---|
| S01 | [crt_owner_proxy_by_owner.csv](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) · `Initial Testing/MetaData-OldREsults` | 61,623,892 | Placed raw/sieved CRT owner incidence rows |
| S02 | [cube_depth_capacity_targets.csv](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) · `Initial Testing/MetaData-OldREsults` | 39,262,563 | All-target total/interior cubic species and gap table |
| S03 | [cube_depth_owner_capacity.csv](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) · `Initial Testing/MetaData-OldREsults` | 39,657,363 | Component and unique first-owner sector count |
| S04 | [cube_depth_exclusive_coverage.csv](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) · `Initial Testing/MetaData-OldREsults` | 9,153,997 | Small-prime exclusive strikes and angular weights |
| S05 | [certificates.jsonl.bin](https://drive.google.com/file/d/1BTGXVfSsV7JFUFd6X15IpPoK4e0Kr4pd/view) · `Initial Testing/MetaData-OldREsults` | 1,803,841 | Append-only full/partial 0.525 and 0.72 window summaries |
| S06 | [goldbach_1e9.jsonl.bin](https://drive.google.com/file/d/1p9ZhgRogiAcqaAH7eQqAyclw9szyLkPL/view) · `Initial Testing/MetaData-OldREsults` | 10,028 | 120-block wide contiguous finite sweep through 10^9 |
| S07 | [certificates.jsonl.1165934737_original_0p72.blocks.jsonl.bin](https://drive.google.com/file/d/1u1UgaH7yc0-Oc09mfAJw9BM3z8-xcN0F/view) · `Initial Testing/MetaData-OldREsults` | 13,492 | 16 selected high-range source blocks |
| S08 | [certificates.jsonl.1162568835_original_0p72.blocks.jsonl.bin](https://drive.google.com/file/d/1JV5OJuEgagMORto3fGo9CsC_AEMFwVqp/view) · `Initial Testing/MetaData-OldREsults` | 21,744 | 26 source block records and an odd upper boundary |
| S09 | [certificates.jsonl.1036674545_original_0p72.blocks.jsonl.bin](https://drive.google.com/file/d/1EbEKVAUGCk5sh2-YvqUHffrGDG2tyXKD/view) · `Initial Testing/MetaData-OldREsults` | 21,463 | 24 source block records |

SHA-256 for all nine files is in `Batch_078_Primary_Audit.json`.

## Evidence categories and universal scope

- **Exact universal arithmetic:** algebraic identities and conditional propositions with stated hypotheses, valid for every admissible integer (to infinity).
- **Finite independent arithmetic:** source-wide integer and numerical checks, deterministic fixed-base primality checks of stored samples, and direct finite set reconstruction.
- **Historical source receipts:** source-declared `covered`, `complete`, `targets` and `verified` each preserve their distinct definitions; duplicate runs retain provenance while unique windows give coverage.
- **Research integration:** source-proposed next theorem and the already-defined V69 compensated capacity interface.

## Proofs and relationships

### 1. Cubic roughness and the PP/PS/SP/SS partition — universal
Let E≥6 be even, z=⌈∛E⌉, and 2≤x<E. Assume every prime p≤z which divides x satisfies p=x (the proper-prime exemption). If x is composite, each prime factor of x is strictly larger than z. Three such factors would yield x≥(z+1)³>z³≥E, contrary to x<E. Therefore a composite survivor has exactly two prime factors p,q>z. Applying this independently to L and U produces four disjoint pair sectors PP, PS, SP, SS and exact identities

\[T=PP+PS+SP+SS,\qquad G=PP,\qquad C=PS+SP+SS,\qquad C_m=PS+SP.\]

The full source table and 2,498-target independent reconstruction validate the physical implementation of this universal theorem. Tracks C/F and V69 inherit this exact species namespace when carrier and cutoff hypotheses agree.

### 2. Phase-sensitive owner proxy and overlap corrections
For target E and declared source carrier, let U_p(E) be the `sieved_owner_incidence` in the row labelled by owner prime p, and U0_p(E) be `raw_owner_incidence`. Then by definition of the aggregated table,

\[U(E)=\sum_p U_p(E),\qquad U_0(E)=\sum_p U_{0,p}(E).\]

Every one of the 28,860 nonempty owner groups matches the parent target table exactly. `U` and `U0` are source-labelled proxy quantities; the separate physical strict-capacity theorem requires an independently bounded same-carrier obstruction budget. Rowwise `U_p≤U0_p` is confirmed throughout the 776,669-row file.

### 3. Geometric factor weights
For any prime p≥3, α_p=arctan(1/p) is the owner-ray inclination and θ_p=π/2−α_p its complementary angle. The source saves √E/p, 1/p and each exclusive population multiplied by α_p. These exactly encode the 5UP ray geometry and the scalar weighting used in cubic and CRT owner datasets. The calculations are valid for every p>0, with finite source values checked at their reported precision.

### 4. Exact finite window arithmetic and duplicates
If a is even and b≥a, the half-open interval [a,b) contains exactly ⌈(b−a)/2⌉ even targets. This formula correctly handles the historical odd final exclusive upper bound 1,165,934,737 in the selected block archive. The 0.72 partial receipts with N odd and hi even record verified=targets+1; the `verified` field matches the inclusive upper even endpoint count. Independent primality checks apply to all stored sample witnesses.

### 5. V69 final-closure consumer
For a common physical carrier, the V69C bilateral compensation identity reads

\[G+H+B^*=|Q^*|+J.\]

An independently proved q_floor≤|Q*|, j_floor≤J, H+B*≤b_cap and q_floor+j_floor≥b_cap+1 yields G≥1. The owner-proxy and cubic sector tables provide empirical calibrations of candidate bounds. The unbounded cubic species theorem and sum-by-owner identity supply exact mathematical lemmas for Lean.

## Numbered source-linked mathematical findings

### PR-078-001 — Odd physical MUR candidate domain

**Classification:** Universal exact identity.

**Statement:** For E=2M≥6, each unordered odd pair L+U=E, 3≤L≤U is represented exactly once by an odd L∈[3,M]; radius R=M−L determines U=M+R.

**Proof/derivation or audit method:** The involution L↦E−L interchanges ordered pairs and the lower-half restriction chooses one representative.

**Project relationship:** Tracks A/BC/V69 same-carrier partition.

**Scope:** All even E≥6.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-002 — Cubic-cutoff roughness implies prime/semiprime

**Classification:** Universal exact theorem.

**Statement:** Let z=⌈E^(1/3)⌉. For 2≤x<E, if x has no proper prime divisor p≤z, then x is prime or x=pq with primes p,q>z.

**Proof/derivation or audit method:** Every composite with at least three prime factors counted with multiplicity has x≥(z+1)^3>z^3≥E; with exactly two prime factors, both exceed z by the proper-strike condition.

**Project relationship:** Track F cubic species and V69 mixed-sector support, valid to infinity.

**Scope:** Every E≥6, every 2≤x<E.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-003 — Cubic species partition

**Classification:** Universal exact identity.

**Statement:** On the cubic proper-sieve survivor carrier, T=PP+PS+SP+SS, G=PP, C=PS+SP+SS, Cm=PS+SP and T=G+C.

**Proof/derivation or audit method:** Classify each endpoint independently into the prime or semiprime species under cubic roughness; four mutually disjoint combinations exhaust the surviving pairs.

**Project relationship:** Track F Exact Species; V69 PP, SP and SS bilateral accounting.

**Scope:** Every E≥6 with the stated proper cubic survivor carrier.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-004 — Total and interior physical carriers

**Classification:** Universal exact identity.

**Statement:** The source distinguishes total carrier L≥3 from interior carrier L>z, each with U=E−L and L≤U. The interior survivor set is the total survivor set restricted to L>z.

**Proof/derivation or audit method:** Restricting the lower-endpoint index produces a set intersection. All total/interior capacity comparisons preserve this guard.

**Project relationship:** V69 shield restriction and certificate domain consistency.

**Scope:** All admissible E and their cubic z.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-005 — Full 99,996-row cubic species scan

**Classification:** Independently verified finite arithmetic.

**Statement:** Every row of the 49,998 total and 49,998 interior source populations satisfies T=G+C and C=Cm+SS with Cm=PS+SP.

**Proof/derivation or audit method:** Vectorized integer equalities over the full 99,996-row CSV; all predicates passed.

**Project relationship:** Direct Track F / Track C census acceptance.

**Scope:** E even, 6≤E≤100,000, total and interior.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-006 — Direct cubic species reconstruction on 2,498 even targets

**Classification:** Independently verified finite arithmetic.

**Statement:** For every even E from 6 through 5,000, direct trial-primality and proper-divisor enumeration agrees with all seven source sector populations in both total and interior.

**Proof/derivation or audit method:** 1,561,250 physical pairs examined independently; 34,972 source-cell comparisons passed.

**Project relationship:** Independent comparison against V69 owner sectors with correct prime self-division handling.

**Scope:** E even, 6≤E≤5,000.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-007 — Weighted mixed-sector owner load

**Classification:** Exact source definition.

**Statement:** The cube-depth source records W as mixed_weight_W_alpha_half and defines the critical gap D=G−W together with Q=W/G.

**Proof/derivation or audit method:** Source column definitions and independently verified row arithmetic.

**Project relationship:** Track F mixed-sector weighting; bridge to strict capacity envelopes.

**Scope:** Source numeric rows, with G>0.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-008 — Weighted mixed-gap positivity

**Classification:** Universal conditional theorem.

**Statement:** For a nonnegative sector weight W on a physical cubic carrier, the independent inequality W<G yields D=G−W>0.

**Proof/derivation or audit method:** Subtract the strict weight bound from the identity D=G−W. The theorem is universal under its displayed inequality.

**Project relationship:** Alternative positive reserve criterion for V69D when W receives an independent uniform upper estimate.

**Scope:** All admissible E satisfying W<G.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-009 — Source gap and normalized-load identities

**Classification:** Independently verified finite arithmetic.

**Statement:** All 99,996 source rows match D=G−W, Q=W/G, D/G=1−Q, and the recorded strict-positive flags.

**Proof/derivation or audit method:** Vectorized float cross-checks with explicit tolerance and exact integer G; all 49,998 even targets have G>0.

**Project relationship:** Cubic weighted capacity calibration for V69E.

**Scope:** E even 6≤E≤100,000, total/interior.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-010 — First-owner unique/component accounting

**Classification:** Universal exact identity.

**Statement:** Within one owner row, unique_total=unique_left+unique_right when the unique left- and right-component owner sets are disjoint by construction.

**Proof/derivation or audit method:** Cardinality of a disjoint union equals the sum of component cardinalities; each component’s candidate incidence dominates its unique part.

**Project relationship:** Track C LPF-first-owner sectors and V69B/V69C credit ledger.

**Scope:** Any carrier with the declared disjoint side-labelled owner convention.

**Sources:** [S03](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view).

### PR-078-011 — 269,238 cubic owner records validated

**Classification:** Independently verified finite arithmetic.

**Statement:** Every source owner row satisfies unique_left+unique_right=unique_total, component incidence capacity and owner_prime>z.

**Proof/derivation or audit method:** Full-row integer and coordinate checks over all 269,238 rows from 14,414 target values.

**Project relationship:** Track C/BC semiprime owner diagnostics.

**Scope:** Recorded 269,238 owner rows.

**Sources:** [S03](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view).

### PR-078-012 — Owner ray angle and complementary inclination

**Classification:** Universal exact identity.

**Statement:** For prime owner p>0, α_p=arctan(1/p), θ_p=π/2−α_p, density weight=1/p, η_p=√E/p.

**Proof/derivation or audit method:** Direct trigonometric and arithmetic definitions.

**Project relationship:** 5UP secant/Abelian orientation, owner-ray geometry and normalized capacity.

**Scope:** Every positive p and admissible E.

**Sources:** [S03](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view).

### PR-078-013 — Cubic owner geometric checks

**Classification:** Independently verified finite arithmetic.

**Statement:** All 269,238 owner rows reproduce α_p, θ_p, 1/p, and √E/p within the recorded floating-point precision.

**Proof/derivation or audit method:** Independent numpy trigonometry on source rows.

**Project relationship:** Track A geometric coefficient source audit.

**Scope:** 269,238 source rows.

**Sources:** [S03](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view).

### PR-078-014 — Exclusive coverage weighted angle

**Classification:** Universal exact identity.

**Statement:** For a stage prime p, weighted exclusive coverage is exclusive_coverage(p)·arctan(1/p).

**Proof/derivation or audit method:** Weight each integer-count first-owner exclusion by its ray angle and sum when aggregation is required.

**Project relationship:** 5UP ray-geometry relation to Bonferroni/overlap removal.

**Scope:** Every finite stage with the source angular weight.

**Sources:** [S04](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view).

### PR-078-015 — 107,969 exclusive coverage records

**Classification:** Independently verified finite arithmetic.

**Statement:** All source rows satisfy p≤z and reproduce α_p and weighted exclusive_coverage from the raw prime and integer count.

**Proof/derivation or audit method:** Full-row independent coordinate evaluation.

**Project relationship:** Track C early-prime Shield exclusive coverage.

**Scope:** 107,969 records from 14,419 targets.

**Sources:** [S04](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view).

### PR-078-016 — Owner-refined CRT proxy telescope

**Classification:** Universal exact identity.

**Statement:** If U(E) is defined as the sum of sieved incidences across recorded owner primes, then U(E)=Σ_p U_p(E); similarly the raw owner envelope U0(E)=Σ_p U0_p(E).

**Proof/derivation or audit method:** Partition the owner-labelled finite incidence ledger by the owner coordinate p and sum its rows.

**Project relationship:** V69E independent candidate owner upper-envelope input.

**Scope:** Every finite owner-labelled ledger on the same target carrier.

**Sources:** [S01](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view).

### PR-078-017 — CRT proxy sums match target ledger

**Classification:** Independently verified finite arithmetic.

**Statement:** The 776,669 by-owner entries aggregate into 28,860 targets with nonempty owner records. Every target sum equals the existing Batch 077 target-level U and U0 fields.

**Proof/derivation or audit method:** Full-row streaming groupby aggregation, exact integer comparison; 28,872 target-level rows cross-match the cubic sectors.

**Project relationship:** Direct Track B/BC owner proxy ↔ V69 capacity reconciliation.

**Scope:** Finite recorded CRT interior targets.

**Sources:** [S01](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view), [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view).

### PR-078-018 — CRT owner incidence monotonicity

**Classification:** Independently verified finite arithmetic.

**Statement:** All 776,669 source rows have 0≤sieved_owner_incidence≤raw_owner_incidence and p>z; angular ratios p/z and √E/p match source decimals.

**Proof/derivation or audit method:** Full-row exact inequalities and independent coordinate recalculation.

**Project relationship:** V69 independent upper envelope candidate and geometric phase-normalization.

**Scope:** Recorded source rows.

**Sources:** [S01](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view).

### PR-078-019 — Half-open even block cardinality

**Classification:** Universal exact theorem.

**Statement:** For an even integer a≤b, #{t:a≤t<b, t even}=ceil((b−a)/2). The formula includes an odd exclusive upper bound.

**Proof/derivation or audit method:** Even members are a,a+2,…,a+2(k−1)<b, so k=ceil((b−a)/2).

**Project relationship:** Correct interval receipt boundary for ET10 target transport and finite base.

**Scope:** All integer interval endpoints with a even.

**Sources:** [S07](https://drive.google.com/file/d/1u1UgaH7yc0-Oc09mfAJw9BM3z8-xcN0F/view), [S08](https://drive.google.com/file/d/1JV5OJuEgagMORto3fGo9CsC_AEMFwVqp/view), [S09](https://drive.google.com/file/d/1EbEKVAUGCk5sh2-YvqUHffrGDG2tyXKD/view).

### PR-078-020 — 66 selected block receipts audited

**Classification:** Independently verified finite arithmetic.

**Statement:** The three selected block files contain 16, 26 and 24 sequential blocks, respectively; block lengths, empty failure arrays and 1,354 sampled Goldbach witnesses pass independent checks.

**Proof/derivation or audit method:** Direct half-open interval arithmetic; deterministic seven-base 64-bit Miller–Rabin on every source sample.

**Project relationship:** Lean finite certificate ingestion and V69D eventual-plus-finite gate.

**Scope:** Selected 66 source blocks.

**Sources:** [S07](https://drive.google.com/file/d/1u1UgaH7yc0-Oc09mfAJw9BM3z8-xcN0F/view), [S08](https://drive.google.com/file/d/1JV5OJuEgagMORto3fGo9CsC_AEMFwVqp/view), [S09](https://drive.google.com/file/d/1EbEKVAUGCk5sh2-YvqUHffrGDG2tyXKD/view).

### PR-078-021 — Finite certified-window union

**Classification:** Universal exact theorem.

**Statement:** A finite family of windows with valid primality witnesses for every covered even target proves Goldbach for the union of those finite windows. Adjacent or overlapping windows combine into interval coverage.

**Proof/derivation or audit method:** Set union of certified target populations retains the existential prime-pair predicate pointwise.

**Project relationship:** ET10 target-to-target witness transport and V69D finite base.

**Scope:** Every finite family of fully verified windows.

**Sources:** [S05](https://drive.google.com/file/d/1BTGXVfSsV7JFUFd6X15IpPoK4e0Kr4pd/view), [S06](https://drive.google.com/file/d/1p9ZhgRogiAcqaAH7eQqAyclw9szyLkPL/view).

### PR-078-022 — 107 receipt classification

**Classification:** Independently verified finite arithmetic.

**Statement:** The combined archive contains one initial unmarked 0.525 record, 50 complete receipt occurrences (25 distinct windows, each repeated), and 56 partial receipt occurrences (27 distinct windows).

**Proof/derivation or audit method:** Group source JSONL records by claim/complete flag and canonical (N,hi) target window.

**Project relationship:** Provenance deduplication before finite coverage reporting.

**Scope:** 107 source receipt occurrences.

**Sources:** [S05](https://drive.google.com/file/d/1BTGXVfSsV7JFUFd6X15IpPoK4e0Kr4pd/view).

### PR-078-023 — Completion and partial-target arithmetic

**Classification:** Independently verified finite arithmetic.

**Statement:** All 50 complete 0.72 receipts have verified=targets. All 56 partial 0.72 receipts have verified=targets+1. All 25 distinct completed windows have positive finite witness-sample results.

**Proof/derivation or audit method:** Source fields retained; integer half-open/inclusive counting exposes the one-count partial field convention.

**Project relationship:** Correct count and run-status mapping for the V69D certificate consumer.

**Scope:** Source 0.72 certificates.

**Sources:** [S05](https://drive.google.com/file/d/1BTGXVfSsV7JFUFd6X15IpPoK4e0Kr4pd/view).

### PR-078-024 — Complete receipt target coverage accounting

**Classification:** Independently verified finite arithmetic.

**Statement:** The 25 distinct completed windows report 39,933,184 checked even targets in total, separated by ten gaps between distinct complete windows. The 27 distinct partial windows remain separately labelled.

**Proof/derivation or audit method:** Deduplicate identical complete window intervals and count adjacency relations between adjacent distinct intervals.

**Project relationship:** ET10 finite-band provenance and minimal-gap tracking.

**Scope:** 25 distinct completed 0.72 windows.

**Sources:** [S05](https://drive.google.com/file/d/1BTGXVfSsV7JFUFd6X15IpPoK4e0Kr4pd/view).

### PR-078-025 — 58,521 high-range witness samples independently verified

**Classification:** Independently verified finite arithmetic.

**Statement:** Every stored source witness sample from all 107 receipt occurrences satisfies p+q=E and passes a separate deterministic 64-bit primality test on both endpoints.

**Proof/derivation or audit method:** Independent fixed-base Miller–Rabin with bases 2,325,9375,28178,450775,9780504,1795265022.

**Project relationship:** Certificate evidence for V69D with source-level full/partial distinction.

**Scope:** 58,521 stored witness sample occurrences.

**Sources:** [S05](https://drive.google.com/file/d/1BTGXVfSsV7JFUFd6X15IpPoK4e0Kr4pd/view).

### PR-078-026 — 120-block one-billion sweep metadata

**Classification:** Independently verified finite arithmetic.

**Statement:** The source sweep contains 120 contiguous half-open blocks, covering 500,049,998 reported even targets in [6,1,000,100,001), with every stored block failure list empty.

**Proof/derivation or audit method:** Verified target count against explicit even half-open arithmetic, adjacent block boundaries and recorded failure fields.

**Project relationship:** Large finite verification receipt and independent sample-validation scheduling.

**Scope:** 120 block metadata records.

**Sources:** [S06](https://drive.google.com/file/d/1p9ZhgRogiAcqaAH7eQqAyclw9szyLkPL/view).

### PR-078-027 — 60,667 certificate checks passed

**Classification:** Independently verified finite arithmetic.

**Statement:** All 60,667 independent finite checks passed, covering sample primality, source window arithmetic, block boundary conventions and archive order.

**Proof/derivation or audit method:** A second auditor reads source JSONL files rather than reusing historical search code.

**Project relationship:** Target-window certificates and source integrity validation.

**Scope:** Specified source archives.

**Sources:** [S05](https://drive.google.com/file/d/1BTGXVfSsV7JFUFd6X15IpPoK4e0Kr4pd/view), [S06](https://drive.google.com/file/d/1p9ZhgRogiAcqaAH7eQqAyclw9szyLkPL/view), [S07](https://drive.google.com/file/d/1u1UgaH7yc0-Oc09mfAJw9BM3z8-xcN0F/view), [S08](https://drive.google.com/file/d/1JV5OJuEgagMORto3fGo9CsC_AEMFwVqp/view), [S09](https://drive.google.com/file/d/1EbEKVAUGCk5sh2-YvqUHffrGDG2tyXKD/view).

### PR-078-028 — Bilateral strict compensated capacity gate

**Classification:** Universal conditional theorem.

**Statement:** For a common V69 physical carrier with exact identity G+H+B*=|Q*|+J, any independently established q_floor≤|Q*|, j_floor≤J, H+B*≤b_cap and q_floor+j_floor≥b_cap+1 yields G≥1.

**Proof/derivation or audit method:** Substitute lower bounds in the exact identity and compare with the upper obstruction budget.

**Project relationship:** V69D closure consumer; cubic carrier T, first-owner U and signed CRT residues supply candidate independent components.

**Scope:** Every M,z satisfying the common-carrier hypotheses and strict margin.

**Sources:** [S01](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view), [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view), [S03](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view), [S04](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view).

### PR-078-029 — Owner-sensitive bound from cubic capacity records

**Classification:** Research integration target.

**Statement:** Use the source U_p, U0_p, unique_left/right and angular weights to derive a phase-sensitive b_cap whose comparison with q_floor+j_floor is uniform in E.

**Proof/derivation or audit method:** Combine exact per-prime owner sums, overlap corrections, CRT phase placements and conditional strict-margin theorem, retaining calibration exceptions from Batch 077.

**Project relationship:** Recommended V69E first-owner physical placement closure route.

**Scope:** All admissible even E; mathematical target.

**Sources:** [S01](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view), [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view), [S03](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view), [S04](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view).

### PR-078-030 — Reconcile generated mixed-owner load raw data

**Classification:** Research integration target.

**Statement:** The 432,246,180-byte cube_depth_mixed_owner_loads.csv belongs to the same source directory and is indexed by Drive ID 1q1U_RAVdxa_St07B8YgfF4-0YEYr2V7P. Review via locally split chunks or a provider-supported streaming/export route.

**Proof/derivation or audit method:** The Drive connector’s 268,435,456-byte single-file transfer ceiling guides the external data-ingest plan; the companion owner and capacity tables receive complete present-pass verification.

**Project relationship:** Deferred raw mixed-owner proof calibration without altering upstream data.

**Scope:** Pending large-file byte access.

**Sources:** [S02](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view), [S03](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view).

## Independent audit ledger

| Check set | Passed | Verified domain |
|---|---:|---|
| Capacity source primary | 6,061,427 / 6,061,427 | Four complete CSV files; 6,061,427 row-level and cross-file conditions |
| Historical certificate audit | 60,667 / 60,667 | Five JSONL files; witness samples and block domains |
| Direct reconstructed physical species | 34,972 / 34,972 | 2,498 targets, 1,561,250 candidate pairs |
| **Total independent checks** | **6,157,066** | **Zero mismatches across included checked predicates** |

The 1,561,250 physical pairs enumerated in the secondary audit are search-population sizes; the 34,972 sector-cell comparisons are counted in the audit total. Source-reported 1e9 sweep success is preserved as historical metadata with explicit independent block-structure validation.

## Next intake and Lean implementation

1. Export/split the 432 MB `cube_depth_mixed_owner_loads.csv` into read-only numbered chunks and verify SHA-256/manifest joins; the Drive connector transfer currently caps a single raw file at 256 MiB.
2. Align owner-proxy U_p and cubic unique-owner populations with the actual V69 Q*, H, J and B* carrier declarations, including diagonal and resonance cases.
3. Formalize the universal cubic roughness and partition in the existing Track F/BC spine with exact same-carrier requirements.
4. Upgrade the certified finite windows into an accepted finite-base Lean data interface, resolving partial/full receipt status and preserving deduplicated coverage boundaries.
5. Pursue the independent V69E bounds q_floor, j_floor, b_cap and universal strict margin, with historical capacity tables as finite regression calibrations.

## Chain of custody

Source folder: `Initial Testing/MetaData-OldREsults-Certificates and such` under the original user Drive. All reads were read-only. Report, registry and audits are new versioned output artifacts in the separate `ProjectReview/InitialTesting_UnorganizedDownloads_Review` archive. Original byte hashes are recorded for exact traceability.
