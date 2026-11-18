# ES12C4 research goals and Python → Lean handoff

**Reconciled checkpoint: October 9, 2026.** Scope: the Goldbach decomposition continuation through ES12C3, the uploaded `FiberSpace-Oct9_CMB_API_0_4_6` kernel, and the information needed for the next Lean module.

## What I need from the Python research

The next module is **ES12C4: exact reflected semiprime cells and their capacity contribution**. We already have the bounded semiprime count. We now need to sharpen it using the actual reflection equation, physical intervals, and canonical owner stages.

The useful handoff is:

1. An exact native ledger of realized cells `2*M = a*b + q*r`, including both square cases and the unique complement GPF stage.
2. The stage counts **before and after resonance capping**, so raw exclusions, effective credit, and residual slack remain distinct.
3. A proposed phase/interval bound, with its exact hypotheses and boundary terms, that can be stated and proved in Lean.
4. For the final capacity step, independently defined lower/upper estimates and a cutoff policy that yield a strict gap for every target in the stated domain.

**I can develop ES12C4's finite-set definitions, canonical-coordinate equivalences, and counting identities from the accepted theory now.** Those identities require no fitted experimental constant. Your Python work should validate the intended correspondence and identify the quantitative estimate to prove next. The remaining universal estimate is a mathematical research obligation; a larger numerical table alone does not specify it.

## 1. Where we actually are

| Component | Current status | Meaning for continuation |
| --- | --- | --- |
| Imported ES12A/ES12B baseline | Accepted; 298 foundation reports | Existing species/owner/capacity bridge |
| ES12C1 + ES12C2 | Accepted in `5UP_TrackF_ES12C2_v0_12_2`; 314 reports | Conditional strict-gap interfaces and exact wheel-support normalization |
| ES12C3 | **Accepted** in `5UP_TrackF_ES12C3_v0_12_1`; 335 reports | 21 additional bounded semiprime/source-count lemmas |
| ES12C4 | Proposed; no accepted module yet | Refine ambient counts to realized reflected cells and phase counts |
| Native API v0.4.6 | Uploaded receipt PASS; 31 operations, 27 axiom reports, 1,883 live checks | Current native measurement surface |

ES12C3's accepted run is `20261009T051304556186Z`, with source SHA-256:

```text
b3815e1770c75cd3726ea25775bb348944bde8b00c94a57934f6d94229c92d86
```

Its uploaded evidence has zero compiler errors, recovery placeholders, panic, unsafe, recursion, or heartbeat failures. The earlier v0.12.0 rejection was repaired; it is historical evidence, not our current checkpoint. The package's pre-run notes saying “acceptance pending” are superseded by the accepted receipt and checkpoint review.

**Acceptance and installation are separate.** ES12C3 was compiled externally against the working kernel; its receipt says it was not installed. API v0.4.6's species response explicitly reports `external_es12c_imported=false`. Its 27 API audits and ES12C3's 335 proof reports are separate audit lists. The service's older `..._C4_ES12A` checkpoint label refers to the HPC/API integration; that `C4` is not the next Track F module `ES12C4`.

The current upload's `lakefile.toml` and `lean-toolchain` hashes match the accepted ES12C3 guards. The toolchain is `leanprover/lean4:v4.35.0-rc3`. The reviewed proper-factor credit, residual-slack, and wheel-aggregation sources also match their earlier reviewed bytes. This is source/receipt review, not a new Lean build or live API run here.

## 2. Fix the populations before comparing counts

Use the physical domain `M ≥ 3`, `E = 2*M`, and `2 ≤ p ≤ M`. Keep source 2 in the physical enumeration and record its native admission/rejection result. Retain prime-equality exceptions, source squares, complement squares, and `p=M`.

This continues the existing disjoint arithmetic-species branch. The oriented radius is `R=M-p`, with endpoints `(M-R,M+R)`. Preserve each endpoint's canonical Geometric Procession state `Y=LPF(n)`, `Z=n/Y`, `W=2*(Y+Z)` and exponent signature when those coordinates are used. The semiprime specialization refines that framework; it does not replace the complete species partition with overlapping labels.

| Symbol | Exact meaning |
| --- | --- |
| `N` | Base cutoff, with `N ≥ 2` and strict `2*M < (N+1)^3` |
| `B` | Additional source-witness cutoff |
| `S_B` | Exactly the full set `sourceWheelPrimes B`, unless explicitly labeled otherwise |
| `κ` | `max(N,B)` |
| `H` | Cardinality of the API's **paired** prefix population: both `p` and `E-p` pass `sourceSmallPrimeClear N` |
| `L_api` | Prime lower endpoints within that paired API population |
| `L_base` | `(baseSafeSources M N).card`, the lower population used by the accepted capacity theorem |
| `T` | `(freshTailBlocked M N).card`; actual prime-source losses, counted by canonical GPF stages |
| `C` | `factorCappedCapacity M N N S_B`, the independently defined capped wheel capacity |
| `K_eff` | `factorEffectiveCredit M N N S_B`, credit after the cap |
| `Σ` | `factorResidualSlack M N N S_B`, so the accepted identity is `C = T + Σ` |

The first interface task is to make the equality between `L_api` and `L_base` explicit under the applicable kernel hypotheses. The API already proves its paired-prefix selection equivalent to the canonical paired filter. The continuation must also connect the prime part of that filter to `baseSafeSources`; record any necessary conditions. **Do not substitute `H` for `L_base`.**

Keep three different sets separate: the ambient ES12C3 semiprimes, the API paired-prefix survivors, and the retained composite sources in complement owner stages. Their cardinalities answer different questions.

### What ES12C3 already supplies

For

\[
\mathcal S(H_0,\kappa)=\{p:2\le p\le H_0,\ p=ab,\ a,b\text{ prime},\ \kappa<a\le b\},
\]

ES12C3 proves the mixed/square partition and exact finite identity

\[
|\mathcal S(H_0,\kappa)|=
|R(H_0,\kappa)|+\sum_{a\in R(H_0,\kappa)}|P(H_0,a)|,
\]

where `R` contains prime roots with `κ<a` and `a*a≤H₀`, and `P` contains prime partners with `a<b` and `a*b≤H₀`. Here `H₀` is a height parameter, not the API count `H`.

At `H₀=M`, this bounds the total raw retained composite-source population under complete witness support. The existing kernel also has `mem_source_overcount_iff_two_semiprimes` and owner uniqueness. ES12C4 should reuse those facts, then add the precise retained-witness restriction and canonical cell count.

## 3. Priority research questions

### RG1 — Which reflected cells are actually realized? First handoff priority

For fixed `M,N,B`, define the proposed cell set by

\[
\begin{aligned}
E&=ab+qr, &2\le ab&\le M,\\
\kappa<a&\le b, &N<q&\le r,
\end{aligned}
\]

with all four factors prime and `r` in the accepted complement GPF-stage support.

**Question:** with full cutoff `D=N` and exactly `S=S_B`, is this cell set in bijection with the composite-source part of the retained wheel, through `p=ab=E-qr`? Establish both directions, not only containment.

ES12C3 accepts the weaker support hypothesis `sourceWheelPrimes B ⊆ S`. Additional witnesses can remove cells, so that hypothesis alone supports an upper bound. For arbitrary larger `S`, retain the explicit “no proper-factor witness in either coordinate” condition in the cell definition.

**Native measurements:** use `trackc_capacity` for its stage list and `retained_multipliers`; use `arithmetic_signature(p)` for canonical source factors and `semiprime_witness(M,N,p)` for complement factors. Cross-check with fully paginated `source_pair_page` rows. At small targets all physical endpoint signatures are within the current `8192` limit.

Return canonical `a=minFac(p)`, `b=p/a`, `q=minFac(E-p)`, `r=(E-p)/q`, and test:

- The row identity, cutoff inequalities, physical clipping, and exact stage membership.
- One `(a,b,q,r)` representation and one complement owner stage per retained source.
- Four disjoint types: mixed/mixed, square/mixed, mixed/square, square/square.
- Separate flags for `p=M`, `r|E`, shared factors, and prime-equality exceptions.
- Ambient semiprimes rejected by reflection, rejected by cutoff/witness policy, and admitted into the realized cells.

The API's `semiprime_witness` returns arithmetic factors, but explicitly leaves `ownership_checked` and `fresh_tail_membership_checked` false. The retained-stage correspondence must supply those assertions where applicable. Composite-source cells are overcount cells, not genuine prime-source owners.

**Lean use:** precise retained-cell membership equivalence, canonical-coordinate uniqueness, square partitions, and an exact sum of cell cardinalities over GPF stages. Any mismatch should be returned as one complete minimal native fixture.

### RG2 — How much realized population contributes after the cap?

For each stage `r`, let `w_r` be raw wheel cardinality and `k_r` retained cardinality. The actual cost is

\[
c_r=\begin{cases}\min(k_r,1)&r\mid E,\\k_r&r\nmid E.\end{cases}
\]

**Question:** how do the RG1 cells split into raw composite overcount and the effective capped slack?

Record the native fields `raw`, `excluded`, `retained`, `raw_capped`, `cost`, `effective_credit`, and `actual_owner`. Verify

\[
\text{effective_credit}_r=\text{raw_capped}_r-c_r,
\qquad \sigma_r=c_r-\text{actual_owner}_r.
\]

Use Python signed integers for differences and margins. Check the nonnegativity expected by the accepted owner bound. Sum the stages and reconcile `C=T+Σ`, the total effective credit, and the native capacity result.

At full cutoff below the cube frontier, the cofactor is prime; further proper-factor credit acts through the reflected source. At nonresonant stages, composite retained entries account for raw slack. At resonant stages, slack is at most one and is one precisely when the retained set is nonempty but the actual owner fiber is empty. Removing many raw entries can therefore give zero effective credit if a capped slot remains.

**Lean use:** a cell-count refinement that respects the existing cap, plus a usable lower bound on effective credit. Raw exclusions must not be credited as though every exclusion lowered capacity by one.

### RG3 — What exact phase/interval estimate sharpens the count?

Fix canonical source factor `a` and complement stage `r`. Reflection requires

\[
ab\equiv E\pmod r,\qquad q=(E-ab)/r,
\]

with `a≤b`, `ab≤M`, and `N<q≤r`. When `a≠r`, primality gives coprimality and a single native inverse phase for `b`. When `a=r`, treat the divisibility/resonance branch separately.

**Question:** can native phase counts and the clipped partner intervals give a bound substantially smaller than the ambient ES12C3 count, with an explicit uniform remainder?

Use `bezout`, `inverse_phase`, `wave_fiber`, `affine_bounds`, and native quotient/remainder as applicable. Preserve exact integer endpoints, strict versus weak inequalities, empty intervals, and the square endpoint `b=a`. A raw progression count is an upper bound; the prime-partner and prime-complement restrictions are additional conditions requiring their own justification.

Return a proposed formula `V(M,N,B)` and, for every sampled case, its terms, the native realized count, and the signed difference `V-count`. State whether the formula bounds a cell count, total raw overcount, capped slack, or the full capacity. Specify all exceptions and the proposed bound on the remainder; an average density or fitted slope is insufficient to determine the Lean statement.

Keep shared-prime-support and disjoint-prime-support branches explicit. Equal-depth cancellation is allowed by the accepted arithmetic; matching endpoint depths alone cannot supply exclusion credit. The proposed mechanism must control the reflected joint configuration.

**Lean use:** an exact phase/fiber identity followed by a quantified upper bound. A useful handoff includes the derivation or injection behind the bound, not just a plot.

### RG4 — Which independent estimates deliver the final strict gap?

The direct accepted interface is:

\[
L_*\le L_{\rm base},\qquad C\le U_*,\qquad U_*<L_*.
\]

The alternative effective-credit interface is:

\[
L_*\le L_{\rm base},\quad
\text{resonanceCappedCapacity}\le U_*,\quad
K_*\le K_{\rm eff},\quad U_*<K_*+L_*.
\]

**Question:** what explicit policy `N(M), B(M)` and independently defined formulas `L_*,U_*,K_*` can satisfy one of these interfaces throughout a stated domain?

Supply exact formulas, integer rounding, all hypotheses, and the intended proof mechanism. Specify a finite initial range and how the estimates cover all larger `M`, including resonant and square-frontier cases. Evaluate the proposed estimates on the native sample set and report the smallest signed margin and every failed case.

Measured `L_base` and `C` are useful for finite diagnostics. For a uniform theorem, we need a proof of their proposed bounds. Actual owner counts and observed Goldbach counts may label diagnostics; defining the upper estimate from known survivors would leave the strict-gap problem unresolved.

Full square-root source sieving is a valuable control: the accepted saturation theorem turns the relaxed source population into genuine owners. The research estimate should explain what independent advantage remains before that saturation, or identify a different structural argument. Keep this control separately labeled.

**Lean use:** construct the certificate hypotheses already accepted in `occupation_gap_of_factor_capacity_estimate` or `occupation_gap_of_effective_factor_credit`. The overlap-credit route is also available if the proposed mechanism instead bounds `freshTailFirstMoment` and supplies a lower bound on `filteredTailT2`.

### RG5 — If direct estimates leave gaps, can certified transfers cover them?

This is a secondary branch, to pursue when RG4 identifies uncovered cases.

For a transition `(M,N) → (M',N')`, return the union of GPF stages with zero extension, owner rise `I`, owner fall `J`, signed candidate change, and an explicit seed bound `g`. The accepted transfer interface needs certified bounds satisfying

\[
I<a+J+g,
\]

where `a` is a lower bound on `L_base(M',N')-L_base(M,N)`, `I` is an upper bound on rise, and `J` is a lower bound on fall. Identify the seeds, transition policy, and proof that every remaining target is reached.

Use `signed_owner_spectrum` or its summary. Preserve `net=rise-fall` and `distance=rise+fall` as distinct measurements. **GPF stage ownership is different from Flicker's LPF/first proper obstruction ownership.** Any transfer from a Flicker argument needs an explicit bridge.

## 4. What API v0.4.6 already supports

The API is built. Start with the accepted installation; research does not require rebuilding it merely to expose existing operations.

| Research task | Native surface | Current range / limitation |
| --- | --- | --- |
| Health and provenance | `health()` | Expect v0.4.6; record advertised operations and limits |
| Small paired population and species | `source_prefix_card`, `source_species_counts`, `source_pair_page` | `3≤M≤4096`; `2≤N≤1024`; strict cube cutoff |
| Exact retained stage cells / capped costs | `trackc_capacity`, `trackc_stage_cost` | Small targets; `D≤N`; stage `r≤8192`; witness list at most 128 entries |
| Endpoint factor profiles | `arithmetic_signature` | `n≤8192`; native exponent profile and species |
| Complement factor witnesses | `semiprime_witness` | Small targets and `2≤p≤M`; ownership flags require a separate bridge |
| High paired source windows | `source_window_summary`, `source_window_page`, `source_window_count_cached` | `M≤1,000,000`; half-open windows `[lo,hi)` of width at most 4096 |
| High capacity / transfer totals | `trackc_capacity_summary`, `signed_owner_spectrum_summary` | `M≤65536`; no detailed stage ledger |
| Phase and prefix windows | `wave_fiber`, `prefix_wave_mask`, `prefix_wave_window_count` | Inclusive intervals; span at most 4096; fiber modulus at most 4096; prefix cutoff at most 1024 |

Build and retain the exact native witness list. For example, `prefix_wave_mask` returns its native `primes` list for the requested cutoff. Record `S` itself, not merely the label “B=…”, and keep its size within the accepted request bound.

For each source window check `summary['H'] == count_cached['H'] == page['total']`. Follow `next_offset` until complete, deduplicate sources, then reconcile the aggregate. Summary species classify the lower endpoint; pages expose both endpoint species. Under the cube hypothesis, check `H=L_api+mixed_semiprime+prime_square` and zero counts for higher-factor lower species.

High pages supply endpoint classifications, **not factor tuples**. Current detailed signatures/witnesses do not supply high-range canonical quadruples. Also, clearing through `N` is not automatically applying an additional `B>N` witness policy. If high-range factor tuples or additional witness decisions become essential, specify that bounded native extension precisely after completing the small-target handoff.

Reuse a persistent `NativeLeanHPC` session. Python should orchestrate requests, aggregate native rows, compare identities, and write signed count ledgers. Keep primality, species, and phase decisions on the native surface. Record rejected or failed requests without substituting an independent Python oracle. Current API resource limits are six CPUs, 12,000,000,000 bytes aggregate RSS, and four hours; the older accepted ES12C3 gate's 8 GB receipt remains historical build evidence.

## 5. First research batch and return files

Start with a bounded pilot, then expand after the identities reconcile. A useful first batch is **24–64 explicitly listed small targets**, including the fixtures below, targets on both sides of square frontiers, resonant stages, and varied valid cutoffs. Compare `B=N` with one or two additional complete native witness policies. Fix those policies before evaluating margins and retain all failed cases.

| Fixture | Purpose |
| --- | --- |
| `M=3,N=2` and the first few valid targets | Physical source 2, clipping, prime-equality and small-stage behavior |
| `M=139,N=6,B=6`, `p=91=7*13`, `E-p=187=11*17` | Mixed/mixed reflected cell |
| `M=49,N=4,B=4`, `p=49=7²`, `E-p=49=7²` | Both squares, midpoint equality, resonant stage `r=7` |
| `M=48→49,N=4` | Signed transfer and a square landing within an existing GPF stage |
| `M=60,N=4,B=6`, source `25` with complement `95=5*19` | Missing witness 5 versus complete support; retain the differing `S` lists |
| `M=31,N=2` | Invalid cube-cutoff control: native target rejection is expected |

Return one folder with these **proposed research outputs**; they are output schemas to create, not existing API endpoints:

| File | Required content |
| --- | --- |
| `research_receipt.json` | API version/health, kernel and receipt identity, exact target/cutoff/witness policies, completed windows, failed requests, elapsed time and resource observations |
| `reflected_cells.csv` | `M,N,B,p,E-p,a,b,q,r`; native factor evidence; retained/support status; shared/disjoint prime support; source/complement square flags; resonance, midpoint, and equality flags |
| `stage_capacity.csv` | `M,N,B,r,S` identity; physical bounds; raw/excluded/retained counts; raw cap/cost/effective credit; actual owner; signed slack |
| `population_bounds.csv` | Paired `H,L_api`, ambient and realized composite counts, four cell types, `C,T,Σ,K_eff`; proposed bound terms and signed margins |
| `candidate_lemma.md` | Exact conjectured bound or identity, quantifiers, hypotheses, derivation, rounding/boundary terms, observed failures, and the intended Lean interface |

Preserve representative native request/response pairs, especially every mismatch and boundary fixture. A summary without the exact `S`, interval endpoints, and native provenance is insufficient to reproduce the correspondence.

**The first usable handoff is RG1 + RG2 + a precise RG3 candidate lemma.** RG4 is the subsequent universal closure target. RG5 is needed only if the chosen proof strategy uses transfer.

## 6. How this becomes Lean code

Proposed ES12C4 responsibilities are:

1. Define canonical reflected cells over finite physical intervals.
2. Prove the retained composite-source equivalence under explicit witness hypotheses.
3. Prove canonical coordinates, owner uniqueness, and the disjoint four-case square partition, reusing accepted lemmas.
4. Establish exact per-stage and global cell counts, with the resonance correction kept explicit.
5. State and prove the phase/interval refinement supported by the research derivation, if that derivation is ready.

After that, the final Goldbach continuation needs a proved uniform certificate family for every `M≥3`, or a proved seed/transfer coverage mechanism. The accepted strict-gap bridge then yields a nonempty Goldbach set. If the final statement starts at even target 4, attach the explicit `2+2` base case.

My responsibility is the Lean definitions, theorem statements, proofs, imports, and acceptance package. Your Python responsibility is the native experiment ledger, boundary counterexamples, and proposed quantitative mechanism. The final package must preserve the accepted parent, compile against the guarded kernel, and audit every new declaration with the established foundations (`propext`, `Classical.choice`/`choice`, `Quot.sound`), without custom axioms, `sorry`/`admit`, general `decide`/`native_decide`, or unsafe proof replacements.

## 7. Related research: only where it helps this handoff

- **Finite species counts:** ES12C3 handles the immediate semiprime regime forced by the cube cutoff. General exponent signatures can remain a later extension.
- **PrimeEX:** the public QR projection is two quotient/remainder steps, not full exponent certification. It is not a blocker for the existing native semiprime measurements.
- **Wave/Flicker:** use it if it supplies an RG3/RG4 estimate. Compare identical full Prefix slots `u=cW+a` across adjacent physical waves; record loss/recovery, turnover, and signed drift separately. `shear_transport` preserves a physical coordinate, so it is not that adjacent-wave move. A next-prime return controls that layer, while the full obstruction mask can contain further layers.
- **Geometric semiprime witnesses:** useful row identities and regression fixtures; retain the additional capacity or injection argument if geometry is proposed as the estimate mechanism.

The earlier Python mirror at `M=1,000,000,N=125,B=127` reported `H=23,454`, `L=16,020`, `U=9,100`, actual loss `6,300`, and residual `2,800` (2,778 mixed plus 22 squares). Treat these as historical regression targets with their original population definitions. Current high source windows can revisit the population classifications; current capacity endpoints stop at `M=65,536`, so a native reproduction of the million-target capacity needs a separately specified route or extension.

## 8. Reviewed references and authority

- [Current uploaded kernel: FiberSpace-Oct9_CMB_API_0_4_6](https://drive.google.com/drive/folders/1UEoUAFJzqlAFs_jopFOofTpRar-CmMKd).
- [Native service and exact response fields](https://drive.google.com/file/d/1opI-JFDw2th_q2ZbNJsqFN2SlbYScMPU/view).
- [Native arithmetic and canonical equivalence proofs](https://drive.google.com/file/d/1qkmeaxEuAuxU9Jj8wl3nVJpRVtFhXvax/view).
- [Current API v0.4.6 acceptance receipt](https://drive.google.com/file/d/1fUqxd3_ir74Y7Cbz5TEYLV5LqYJN8iVH/view).
- [Proper-factor wheel credit](https://drive.google.com/file/d/1yEQ4Oxv0kQjzqtSzuYX25ycSYDfwLvx9/view) and [residual-slack decomposition](https://drive.google.com/file/d/1c1KYHD-_YLgr9a9HC5Rg2jY8TfAEt3RU/view).
- `5UP_FiberSpace_Native_API_Guide_v0_4_6_2026-10-09(1).md`, reviewed in full, for actual wrapper signatures, native ownership conventions, and bounds.
- `ES12C3_ACCEPTED_CHECKPOINT.md`, original accepted source/manifest, and uploaded build/prerequisite/summary evidence; these supersede the module's pre-run “pending” text.
- Prior decisions retrieved from “Exact Goldbach Decomposition” and “Continue Goldbach Decomposition”, cross-checked against the accepted checkpoint and current API contracts.
- [Earlier ES12C native-testing research folder](https://drive.google.com/drive/folders/1PmO_r5Gdu7xlvWA_jMW-Tn2sNuVS4u2Q) and [October 8 results](https://drive.google.com/file/d/10BcKKWO3hAYBgAvg0WQB4v_jLewSYrRw/view), for explicitly labeled historical Python mirrors.

This brief replaces the ambiguous research handoff. New results should identify which RG question they answer, which exact kernel population they measure, and which Lean statement they support.
