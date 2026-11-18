# ES12C4 — Rigorous numerical research plan and Lean-developer handoff

**Date:** 2026-10-09  
**Research owner:** Python numerical research; proof owner: Lean ES12C4 developer  
**Primary source:** `ES12C4_Research_Goals_and_Python_Handoff_2026-10-09.md` (developer's October 9 handoff)  
**Reference implementation:** `ES12C4_RealScale_Research_v1/real_scale.py`  
**Native verification:** accepted `FiberSpace-Oct9_CMB_API_0_4_6` (`NativeLeanHPC` v0.4.6)

## 0. Nonnegotiable research protocol

The objective is to **answer RG1–RG4**, or locate the precise arithmetic obstruction to an answer, with RG5 only if the direct estimates do not close. A high count of tested values, an average slope, a favorable minimum, or a large ZIP is not a research conclusion. Do not describe an exploratory survey as a completed mathematical handoff.

1. Maintain three evidence labels: **proved identity/algebraic deduction**, **exact computation on a stated domain**, and **unproved proposed estimate**. Report them separately. No generic warnings inside success status strings.
2. Predetermine every target-selection and cutoff rule **before** inspecting the corresponding results. Analyze *all* failures; never remove an unfavorable target or choose its witness policy retrospectively.
3. Separate **full physical MUR shell**, **paired Prefix-safe sources**, **ambient ES12C3 semiprimes**, **retained composite-source wheel**, and **actual prime-source owners**. Do not use one population's cardinality for another.
4. Use exact integer operations. Python is the main numerical engine. Use the installed Lean API, within its documented bounds, as an **independent comparison**; no silent arithmetic fallback when a native check fails.
5. Every theorem candidate must specify its domain, quantifiers, integer-rounding conventions, exceptional branches, and proof mechanism. A numerical fit is a conjecture, not a bound.
6. Respect **6 worker processes**, **12,000,000,000 bytes RSS**, and **4 hours per session**. Preserve checkpoint/restart and report the exact completed target set. Do not promise a target-count until a benchmark supports the budget.

## 1. Reconcile prior evidence and code before launching another campaign

The October 9 campaign contained **213 distinct midpoints** from 10,000 to 10,000,000, **639 (M,B) configurations**, and 0 reported accounting alerts. Its three cutoff choices are *not* independent samples. The minimum observed `L_api-C` was `130` at `M=10201,N=B=27`. The dataset contains 3,092,961 cell records; its raw cell/stage CSVs together occupy about 432 MB, ZIP approximately 74 MB. This is a prior exploratory dataset and regression corpus, not coverage of the intervening integers.

Prior checks that can be reused: the proposed RG1 bijection, `C=T+Sigma`, `rawcap=C+K_eff`, monotonicity of C with larger complete witness support, and the identity `V_N=number of realized cells` on tested configurations. **Important distinction:** `V_N` uses complete prime-divisor clearance and is an exact *reconstruction*; it does not alone give a useful independent upper estimate.

### Mandatory implementation audit

- Read developer's current accepted ES12C3/ES12C4 interfaces, v0.4.6 API guide, `TrackC_GPFFiberCount`, `TrackC_GPFSquareWindow`, `TrackC_ProperFactorWheelCredit`, `TrackC_ResidualSlackDecomposition` and paired-source definitions.
- Document the correspondence of `L_api` (prime lower entries in paired Prefix population) to `L_base=|(baseSafeSources M N)|` and retain this as an explicit **Lean bridge** until proved.
- Preserve the **stage support** criterion even for physically empty stages: `r` prime, `r>N`, `M<=r²`, `(N+1)r<=2M`. Its physical multiplier range is `max(N+1,ceil(M/r)) <= q <= min(r,floor((2M-2)/r))`. A supported stage may have no valid `q`.
- Retain source `p=2`, source `p=M`, prime equality/self-zero exceptions, resonance `r|2M`, and both square endpoint types.
- Keep source-witness policy exactly `S_B={primes <= B}` with `B>=N`. Do **not** identify old Python horizon B with the API's arbitrary witness set S without serializing S.
- Check cutoff `N(M)=max(2,floor(cuberoot(2M)))` with **integer comparisons** and strict `2M<(N+1)^3`.
- Fix the prior result-export deficiency: `phase_worst_pairs.csv` from the 213-case archive was empty; the subsequently sampled phase examples were separate. New runs must retain the true global worst (a,r) phase fixtures across *all* tested cases, not only top rows from a selection.
- Validate independent oracle paths; if both computations share a common prime-factor table, recognize that an agreement alone is not independent verification. Use trial division/alternate sieve or native API on a stratified set.

### Calibration gate

Measure actual worker-level times and RSS for **summary-only RG1/RG2** and separately **full RG3 phase analysis** at target scales `M=10^4,10^5,10^6,10^7` and, if feasible, `2*10^7`. Measure peak bytes of every output mode. Establish throughput before fixing a campaign's workload. The existing arithmetic-only reference calls on the present runtime measured about 0.007 s (10k), 0.034 s (50k), 0.067 s (100k), and 0.728 s (1m); these are **not** host promises and exclude full phase enumeration.

## 2. Exact domain and equations

For midpoint `M>=3`, `E=2M`, set `N=max(2,floor(cuberoot(E)))`, choose a **predeclared** source-witness cutoff `B>=N`, and `kappa=max(N,B)`. Use full wheel depth `D=N`.

For canonical realized reflected cells:

\[
 E=ab+qr,\quad 2\le ab\le M,\quad
 a,b,q,r\text{ prime},\quad \kappa<a\le b,\quad N<q\le r,
\]

with `r` in the kernel's canonical GPF support. `p=ab`, `E-p=qr`, `a=LPF(p)`, `r=GPF(E-p)`. Ordered cell species are **mixed/mixed, square/mixed, mixed/square, square/square**. A cell is *not* an actual Goldbach owner: it is a composite-source contribution to residual wheel capacity.

For each supported `r`, denote the raw and retained wheel cardinalities `w_r,k_r`, the actual prime-source owner count `t_r`, the raw cap `u_r`, and the retained capacity `c_r`. Exactly:

\[
 u_r=\begin{cases}\min(w_r,1)&r\mid E\\w_r&r\nmid E\end{cases},\quad
 c_r=\begin{cases}\min(k_r,1)&r\mid E\\k_r&r\nmid E\end{cases},
\]
\[
 K_{\mathrm{eff},r}=u_r-c_r,\qquad
 \sigma_r=c_r-t_r,\qquad C=\sum_r c_r=T+\Sigma.
\]

Keep raw exclusions, effective credit, and slack as **different** quantities. In a nonresonant stage, `sigma_r` equals the retained reflected composite cell count; in resonant stages `sigma_r=1_{k_r>0}-t_r`, which can differ from the raw count of composite cells.

## 3. Immediate algebraic reductions for RG3 (investigate/prove, not fit)

### 3.1 The `a=r` branch is isolated

Because `a<=b` and `ab<=M`, one has `a²<=M`. Because `r` is in stage support, `M<=r²`. Hence `a<=r`. If `a=r`, equality forces

\[
 M=r^2,\quad a=b=q=r,\quad p=M= r^2.
\]

Proof: `r²<=ab<=M<=r²` gives `ab=M=r²`, hence `b=r`; then `qr=2M-ab=r²` and `q=r`. Thus **every other realized cell has `a<r`**, giving a coprime, invertible phase `a^{-1} mod r`. Explicitly isolate and count the single diagonal square/square cell when `M=r²`, `r` prime, and cutoff/witness hypotheses admit it. This removes a general non-coprime phase branch from the bulk estimate.

### 3.2 Exact one- or two-residue local obstruction law

For `a<r`, solve `ab=E (mod r)` and parameterize the clipped integral interval by

\[
 b=b_0+rt,\qquad q=q_0-at,
\]

where the affine `t` interval is computed exactly from `kappa<a<=b`, `ab<=M`, and `N<q<=r`. For every prime `ell<=D<=N`, both `a` and `r` are invertible modulo `ell`. The two forbidden conditions `ell|b` and `ell|q` each give one residue class for `t mod ell`; they coincide iff `ell|E`. Therefore

\[
 \nu_\ell(E)=\begin{cases}1&\ell\mid E\\2&\ell\nmid E.\end{cases}
\]

Since `b>=a>N` and `q>N`, no self-prime equality exception is needed **inside this restricted phase interval** when sieving primes `ell<=N`. This simplification does *not* erase equality exceptions in the larger physical-source or raw-wheel definitions.

An independent preliminary integer check on the present runtime found **5,997** consistent prime-phase local `(M,N,a,r,ell)` cases for `20<=M<=400`, and six diagonal `a=r` cases (`M=25,49,121,169,289,361`). Those are initial checks of the deduction, not the proposed coverage campaign.

For a finite set `P_D={ell prime: ell<=D}`, define

\[
 Q_D=\prod_{\ell\in P_D}\ell,\qquad
 A_D(E)=\prod_{\ell\in P_D}(\ell-\nu_\ell(E)).
\]

`A_D(E)` is the exact number of admissible `t` residue classes modulo `Q_D` for **the fixed (a,r) phase pair**, excluding the diagonal branch. Local-count structure depends on `E`; residue *locations* also depend on `(a,r)` and must be retained to bound a short clipped interval. **Do not substitute a density `A_D/Q_D` for a pointwise upper bound without an explicit discrepancy term.**

### 3.3 A proof-bearing bound candidate, with limitations explicit

For a specific `(a,r)` with integer phase interval `t_min..t_max` of length `T`, the exact `D`-sieved count is

\[
 V_{D,a,r}=\sum_{z\in \mathcal A_D(a,r,E)}
 \max\Big(0,1+\Big\lfloor\frac{t_{max}-z}{Q_D}\Big\rfloor
             -\Big\lceil\frac{t_{min}-z}{Q_D}\Big\rceil\Big),
\]

where `A_D` is the admissible residue set modulo `Q_D`, represented with the appropriate integer-residue convention. [Implementation must verify this floor/ceiling form against direct enumeration; alternatively reindex the interval to `t=0..T-1` before counting.] A coarse certified upper bound is

\[
 V_{D,a,r}\le \Big\lfloor\frac{T}{Q_D}\Big\rfloor A_D(E)
                    +\min(A_D(E),T\bmod Q_D).
\]

**This bound may be useless when `Q_D >> T`**. Its merit must be tested against the actual interval bounds. If ineffective, test **small-prime CRT blocks and even-order Bonferroni upper truncations** with exact floor counts and explicit edge discrepancies. Any proposed replacement must come with a deterministic inequality rather than a fitted average.

At `D=N` the mask is square-root complete for the possible `b,q` under the cube frontier; its equality with exact cell count is useful as a correctness/Lean equivalence, but a *new upper estimate* must avoid defining the bound using that final prime classification.

## 4. Research program: four questions, separate accept/reject criteria

### RG1 — Reflected-cell correspondence (exact structural question)

**What to produce:** a complete, bijective accounting by canonical `(a,b,q,r)`; stage support with zero-count entries; all four square/mixed classes; `p=M`, resonance, shared/disjoint support, and source/complement equality branches. Independently enumerate ambient semiprimes and test which are reflected/admitted by physical clipping and exact `S_B` policy.

**Gate:** 0 discrepancies across the *declared complete test domain*. On first discrepancy save minimal full fixture `(M,N,B,S,p,a,b,q,r,stage,lo,hi)`, actual set membership on both sides, and all relevant native responses. A discrepancy stops claim promotion; continue collecting unaffected cases as diagnostic evidence.

**Lean target:** exact membership equivalence and canonical uniqueness; `a=r` isolated-square lemma; four-case disjoint union. The two counts being equal on tested points is evidence about the implementation; it is not a substitute for the set equivalence proof.

### RG2 — Per-stage and global capacity (exact bookkeeping question)

**What to produce:** for each stage `raw, excluded, retained, rawcap, cost, K_eff, owner, sigma`, with `r|E` flag and interval endpoints. Verify `raw=excluded+retained`, `rawcap=cost+credit`, `cost=owner+sigma`, and their totals. Compare separate actual prime-owner population to GPF-stage owner totals; witness increases must not change owners.

**Gate:** zero exact accounting discrepancies, including on resonant and empty stages. Distinguish the number of retained composite cells from stage slack whenever cap=1.

**Lean target:** nonresonant cell/slack equality and explicit resonant correction identity; exact sum over stages. Do not count all raw exclusions as effective credit.

### RG3 — Quantitative clipped-phase bound (principal discovery task)

**Question:** can a **formula requiring fewer or weaker tests than exact primality of `b,q`** bound the reflected cells sharply enough for the capacity argument?

**Experiments:** for each sampled midpoint, retain every active `(a,r)`'s `T`, admissible residues and exact phase count, full-`N` count, local CRT parameters, and candidate upper values with signed `U_pair - actual_pair`. Compute candidate sums at nonresonant stages, and handle resonant stages by the cap equation. Compare: (A) unmasked progression; (B) `D=2,3,5,7,11,...` truncated local mask; (C) block CRT upper with explicit interval remainder; (D) Bonferroni/effective overlap bounds on a fixed finite prime prefix. Prespecify cutoffs and truncation orders.

**Gate:** return either a derivable formula with **no** violated sampled inequalities and an explicit proof sketch, **or** minimal counterexamples and measured worst positive errors showing exactly why each proposed bound fails/is too loose. Do not reject valid but weak bounds silently. Assess worst *per-pair* and worst *per-target summed* errors, not just means.

**Lean target:** exact phase-fiber coordinate map and an explicit integer-counting upper inequality (with `a=r` isolated). The final formula must name what it bounds: raw composite count, capped slack, total capacity, etc. A formula for cells does not by itself bound `C` without the RG2 bridge.

### RG4 — Independent strict separation (decisive theorem-candidate task)

Freeze `N(M)` and `B(M)` before evaluation. Investigate **at least** `B=N`, `B=nextPrime(N)`, `B=2N` as distinct policy branches, and explicitly store `S_B` and `kappa`. Let `L_api` be the measured paired-prefix prime source population, with a named bridge to `L_base`; `C` is the independently constructed capped wheel capacity.

Seek functions satisfying the accepted proof interface:

\[
 L_*(M)\le L_{base}(M,N(M)),\quad C(M,N(M),N(M),S_B)\le U_*(M),\quad U_*(M)<L_*(M).
\]

Or use the accepted credit variant `resonanceCappedCapacity<=U_*`, `K_*<=K_eff`, `U_*<K_*+L_*`. The formulas must have explicit rounding, error terms, domain partitions, and arithmetic derivations; **neither L_* nor U_* may be defined from observed Goldbach pair outcomes**. The proof source for a lower prime-source bound must be stated, not assumed from empirical density. If no usable `L_*` exists, record that as the exact missing lemma rather than saying the capacity question is solved.

**Gate:** for every formula version, output signed three-way margins `L_base-L_*`, `U_*-C`, and `L_*-U_*` (or analogous credit inequalities) on all tested targets; preserve failures and minimal fixtures. An experimental positive `L_api-C` is a diagnostic, not a substitute for these certificates.

**Lean target:** specific candidate theorem with hypotheses plus mechanism for all `M>=3`, or a precise, demonstrated obstruction to the chosen estimate/policy. Initial small-range cases require an explicit finite-check plan if the general estimate begins above a threshold.

### RG5 — Conditional transfer fallback (only when RG4 gives a reason)

If the direct inequalities fail on identifiable regimes, investigate certified-seed transfers with candidate change `a`, owner rises `I`, falls `J` and independently justified seed `g`; sufficient condition `I<a+J+g`. Include cutoff changes and zero-extended support. Keep GPF stage ownership distinct from Flicker LPF ownership. Do not start a general Flicker campaign as a substitute for a failed direct estimate.

## 5. Coverage design: exhaustive where tractable, structured elsewhere

There is **no magic sample-size threshold** at which numerical observations become a universal bound. Coverage is about arithmetic regimes and the exact claims being tested. Use four complementary datasets, each declared and frozen **before running it**:

**A. Contiguous exhaustive base band** — target `M=3..100000`, all consecutive values, `B=N`, full exact RG1/RG2 assertions; use summary output per M and on-demand full row reconstruction. Include `B=nextPrime(N),2N` on a predeclared subband or every target if throughput permits. This tests the actual earliest boundary/cutoff regimes and establishes a complete statement *on that finite interval*. Benchmark first and split into resumable ranges if a single session cannot complete.

**B. High-scale contiguous windows** — target 24 blocks of 256 consecutive midpoints (**6,144 distinct M**) covering bands `10^5..10^6`, `10^6..10^7`, and `10^7..2*10^7`, with block starts fixed by an output manifest. At each band include locations near `N(M)` transitions, prime-square boundaries `M=r²`, and fixed residue classes of `E` modulo small primorials. Two blocks per band should be frozen uniform-random selections, independent of observed margins. The stated 6,144 is an experimental *coverage target*, not an assertion that it fits one run; benchmark and distribute it across multiple ≤4-hour sessions without deleting targets.

**C. Exact boundary neighborhoods** — identify all cube-cutoff transitions and prime-square landing sites in the declared domain, then publish a deterministically stratified list of boundary anchors **before** evaluating outcomes. Test `M0-64..M0+64` near selected cutoffs; include `r|2M` resonant stages and nonresonant neighbors. If the arithmetic-only engine is fast enough, enumerate every cutoff in a fixed band. Track which anchors were covered, uncovered, and why. These neighborhoods may overlap dataset B; deduplicate by M and retain all regime labels.

**D. Purpose-built RG3 phase-fiber dataset** — choose at least 512 distinct high-range midpoints (from A/B/C plus independent predeclared held-out targets) for complete `(a,r)` interval analysis. Collect all phase pairs for those M, not only the top 25; prioritize the mathematical regimes `a=r`, `r|E`, `a<r` and `ell|E` vs `ell∤E`. Extract worst discrepancy witnesses. This is a *different experiment* from global RG4 margin scanning and need not enumerate all cells for every high-range M.

**Range growth:** After the 20-million design has been reconciled, extending to 50 or 100 million requires a benchmarked segmented/shared prime-factor engine and new resource analysis; the existing `real_scale.py` explicitly caps `M<=20,000,000`. Do not merely change that bound in the current code.

**Minimum completeness standard:** for each data layer report `requested/completed/failed/skipped`, union and intersections between A/B/C/D, all parameter policies and full target manifest hashes. Do not describe its coverage as “exhaustive” unless every integer in its explicitly stated band was completed.

## 6. Computation architecture and time/resource gates

The existing reference implementation rebuilds an SPF table up to `2M` for every target and writes every reflected cell for each B. That is acceptable for sparse controls, but wasteful for dense ranges.

New runner design:

1. Separate **fast summary counting** (H,L,C,T,Sigma,K_eff, four cell totals, phase-bound margin) from **targeted detailed evidence** (all stage and cell rows). Do not emit millions of redundant cell rows for every consecutive midpoint.
2. Reuse SPF/prime flags across target blocks where safe; verify equivalence against the old one-target implementation on independently selected fixtures. Stream results rather than holding entire case histories in RAM.
3. Use integer arithmetic and deterministic chunk manifests; each chunk is atomic/restartable. Write progress and checksum per chunk, record errors, and merge results only after verifying no omitted/duplicate M.
4. Measure time/RSS on the user host at representative high and boundary midpoints for both fast and phase modes. Set the number of chunks per ≤4-hour session from measured throughput, with a reserve for merging and diagnostics. If a phase mode exceeds budget, resume later; preserve the full requested manifest.
5. Prioritize **finding the formula and its first counterexample** over writing massive CSVs. Always keep exact rows for minimal failures and global worst-phase fixtures; make full per-cell export opt-in for specific targets.

## 7. Native API as verification, not the main scale engine

On an accepted v0.4.6 host, run read-only native controls at:

- Small detailed `M<=4096`: `trackc_capacity`, `source_pair_page`, `arithmetic_signature`, `semiprime_witness`, `trackc_stage_cost`, each with identical cutoff and exact witness list. Include M=49,60,139 and a deterministic stratified set of additional boundary targets.
- `M<=65536`: `trackc_capacity_summary` and `signed_owner_spectrum_summary` for capacity/transfer total checks; no claim that they return the missing detailed high stage ledger.
- `M<=1,000,000`: paginated `source_window_summary`, `source_window_page`, `source_window_count_cached` and `scan_source_summary` on controlled physical windows, checking paired-population semantics. A source-window result is not a full high-capacity receipt.

Record `health`, accepted receipt fingerprint, API version, exact `S_B`, request and response, and both sides of every comparison. API 0.4.6's `external_es12c_imported=false` is not evidence that externally accepted ES12C3 was compiled into the host; preserve that distinction. **Do not use the API as a reason to limit the independent Python research to small targets.**

## 8. Predeclared outputs that answer the developer's questions

Provide a *single* result directory with separate files (filenames are proposed output contracts, not existing API endpoints):

| Artifact | Required evidence |
|---|---|
| `RUN_MANIFEST.json` | Frozen mathematical target set, policy definitions, random seeds, band/window labels, checksums, resource and engine versions |
| `COVERAGE.json` | Requested/completed/failed/skipped for each layer, parameter combination and M range, exact missing intervals |
| `RG1_CELLS_AND_EXCEPTIONS.csv` | Exact realized quadruples or compact per-target/stage counts plus full minimal boundary fixtures; square types; excluded ambient sources |
| `RG2_CAPACITY.csv` | Raw/retained/capped counts and signed identities, resonance and empty-stage controls |
| `RG3_INTERVAL_BOUNDS.csv` | All active `(a,r)` for designated phase targets, t-bounds, local residue counts, proposed bound terms, **signed error** and worst fixtures |
| `RG4_CERTIFICATE_TESTS.csv` | Observed L_api,C plus independent L_*,U_*,K_* candidate terms and all three signed certificate inequalities |
| `COUNTEREXAMPLES.jsonl` | One complete, minimal reproduction for every failed exact equality or candidate inequality; no suppression |
| `NATIVE_V046_COMPARISONS.json` | Host health/receipt, exact crosschecked inputs, matching and mismatching native outputs |
| `MATHEMATICAL_FINDINGS.md` | Exact validated identities, candidate theorems, which formulas failed, minimal witnesses, what remains unanswered |
| `ES12C4_DEVELOPER_HANDOFF.md` | Explicit proposed Lean names/statements; assumptions/rounding; proof idea and imports; supporting reproducible fixtures |

### Promotion criteria

- **Structural identity ready:** a clearly stated exact bijection/identity with proof sketch and boundary list; computation and native tests show zero discrepancies. Lean developer then proves it.
- **Quantitative estimate ready:** an explicit, independently constructed **upper/lower integer inequality** with worst-case terms and a plausible derivation; no sampled counterexample; no claim that lack of counterexamples proves it.
- **Strict-gap bridge ready:** formula-level `L_*<=L_base`, `C<=U_*`, `U_*<L_*` with all domain exceptions addressed. If this is absent, report **which specific estimate remains missing** rather than treating measured L-C positivity as closure.
- **Research failure:** any exact mismatch, a false proposed bound, or incomplete prescribed coverage is reported immediately and precisely; it is informative data, not hidden.

## 9. Execution order / go–no-go decisions

**Gate 0:** Audit current v1 code, result definitions and output completeness. Freeze a corrected experiment manifest.  
**Gate 1:** Prove on paper and verify small controls for `a=r` diagonal and `nu_ell(E)` local-residue law. Give these independently to the Lean developer as early theorem targets.  
**Gate 2:** Benchmark fast summary and full phase runs; estimate total CPU/output volume, allocate ≤4-hour resumable sessions.  
**Gate 3:** Execute the contiguous base band and structured high-scale blocks; publish complete coverage and exact failures.  
**Gate 4:** Investigate **specific candidate phase/counting bounds** on full `(a,r)` data; reject ineffective formulas with minimal fixtures.  
**Gate 5:** Attempt RG4 independent strict-gap certificates, including `L_api→L_base`. If a certificate is missing, identify the one or more precise missing inequalities, return them as the next mathematical research questions.  
**Gate 6:** Return the substantive ES12C4 handoff; pursue RG5 transfer only if it targets a specifically identified coverage gap.

### Success is an answer, not a sample count

We will regard the research as successful when it produces **a theorem candidate with a derivation**, **a decisive counterexample to a candidate**, **an exact structural identity with the necessary exception handling**, or **a sharply identified missing inequality** that lets the Lean developer choose the next module. Running a large campaign with all positive measured margins is useful corroboration but does not, by itself, satisfy RG4.
