# 5UP–MUR–Space — Batch 077 Verified Arithmetic Ledger

**Archive:** `ProjectReview/InitialTesting_UnorganizedDownloads_Review`
**Review date:** 2026-10-15 · **Numbered records:** PR-077-001 onward
**Intake:** Initial Testing root and `MetaData-OldREsults-Certificates and such` historical dataset folder.
**Source preservation:** all 17 original Drive files read-only; derived audits are separate versioned artifacts.

## Executive mathematical findings

**Exact physical Goldbach count.** The 149,998 entries for even E from 6 through 300,000 match an independent odd-prime convolution, with the smallest count equal to 1. The k=1 status labels agree with the reflected twin-prime predicate (1,701 labeled rows).

**10-million MUR state ledger.** All 11,982 selected radii have prime lower endpoints and upper endpoints belonging to the prime or semiprime species: 7,379 prime/prime Goldbach cases and 4,603 prime/semiprime cases. The Part 1/Part 2 row sequence reconstructs the complete historical log exactly.

**Universal four-divisor Goldbach subfamily.** Every even E≥6 with exactly four positive divisors has the explicit representation E=8=3+5 or E=2p=p+p with p an odd prime. The metadata count of 41,538 such even targets through 1,000,000 is independently reproduced.

**Paired-CRT phase normalization.** The CRT source field `CRT_Density_Product` uses the nonresonant generic product ∏(1−2/p). A target-specific phase model replaces 2 by ν_p(E)=1 for p∣E and 2 otherwise. For the physical sieve, strict proper endpoint conditions additionally preserve the prime self-divisor cases.

**Proper-resonance code correction.** The historic `OMGTEST.py` branch for p∣E merges duplicate congruence rays and omits the distinct proper upper strike at lower endpoint a=p. Sixteen mismatches occur in 498 historical-source reruns through E=1,000; a one-branch in-memory correction agrees with direct prime-pair enumeration on all 498 targets.

**Proxy capacity calibration.** Of 28,872 interior source rows, 28,872 satisfy the observed certificate and 28,864 satisfy the stronger `floor_proxy_certificate`. The eight exceptions are E=10,12,14,16,50,62,98,182. All 28,872 set the separately defined `fifteen_sixteenths_proxy_certificate` flag.

## Source register

| Key | Original source | File size | Source use |
|---|---|---:|---|
| S01 | [**5UP_CRT_Verification.csv**](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view) · Initial Testing | 5,763,615 bytes | Odd-prime baseline product, Goldbach counts and midpoint k=1 flags |
| S02 | [**mur_10M_poc_log.csv**](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view) · Initial Testing | 664,827 bytes | 10-million reflected prime/semiprime table |
| S03 | [**mur_10M_poc_log-Part1.csv**](https://drive.google.com/file/d/1X2lBKeALIwZNQgkoz2nqY0ejhfo89cpw/view) · Initial Testing | 331,969 bytes | First section of complete MUR log |
| S04 | [**mur_10M_poc_log-Part2.csv**](https://drive.google.com/file/d/1BlLZhiS2eovPOoFohRpZc3kHIqBurmBg/view) · Initial Testing | 326,876 bytes | Headerless continuation of MUR log |
| S05 | [**uprst_results.csv**](https://drive.google.com/file/d/1zHnP67KxiwJwwkE2LtMrb_tJSaM4GxlE/view) · Initial Testing | 2,527 bytes | Raw and cubic UPRST parameters, seven anchor targets |
| S06 | [**uprst_theoremA_obsC.csv**](https://drive.google.com/file/d/1cI-aGRBB5Fqzd6geZujSP4trzAwwZqlN/view) · MetaData-OldResults | 7,736 bytes | Nine anchor tests, cubic roughness and weighted mixed-species ratios |
| S07 | [**goldbach_extremal_residuals.csv**](https://drive.google.com/file/d/174_gdHK6JMqrcJXt_8S6dRgvtN7eLTOY/view) · MetaData-OldResults | 1,118 bytes | 21 target translations around N=100 |
| S08 | [**goldbach_extremal_range.csv**](https://drive.google.com/file/d/1YlOKMdPixDl47LRkfHnm6LRONoo6mJQA/view) · MetaData-OldResults | 239,702 bytes | Full even-target extrema E=4 through 10,000 |
| S09 | [**cube_depth_capacity_extrema.csv**](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) · MetaData-OldResults | 1,274 bytes | Two aggregate domains with historically reported 49,998-target scopes |
| S10 | [**unit_procession_verification.json**](https://drive.google.com/file/d/1DYY7enBCCcM-gE6CUq9fFNULn-DGOhDG/view) · MetaData-OldResults | 7,735 bytes | September 2 million-scale classification and four-divisor experiments |
| S11 | [**unit_procession_run_summary.json**](https://drive.google.com/file/d/1dH8iDyliXEcljQQKe-X94P5gHsCvefx6/view) · MetaData-OldResults | 1,303 bytes | LPF/Goldbach finite scan through 100,000 |
| S12 | [**OMGTEST.py**](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view) · Initial Testing | 3,778 bytes | Proper incidence and redundancy script, resonance edge-case audit |
| S13 | [**unit_procession_summary.csv**](https://drive.google.com/file/d/1UX_PXGkS-Mz2FKJq14nOjUqTxtQbN9Dx/view) · MetaData-OldResults | 2,183,665 bytes | 49,998 physical Goldbach and LPF summary rows |
| S14 | [**cube_depth_summary.csv**](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) · MetaData-OldResults | 3,636,183 bytes | 14,401 cube-depth species and capacity rows |
| S15 | [**crt_owner_proxy_targets.csv**](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) · MetaData-OldResults | 5,010,947 bytes | 28,872 interior CRT owner-proxy rows and certificate flags |
| S16 | [**certificates.jsonl.1000000001_original_0p72.blocks.jsonl.bin**](https://drive.google.com/file/d/1L83mP2iHIiNBeMAgRjLg6AYczTBkw_zt/view) · MetaData-OldResults | 65,711 bytes | 24 block certificates, 1e9 starting range, 0.72 exponent |
| S17 | [**window.1000000001_original_0p72.blocks.jsonl.bin**](https://drive.google.com/file/d/1SQEUriI0Fq-5CudifZfmBlGitTa35tim/view) · MetaData-OldResults | 6,469 bytes | Two structurally identical 20,000-target window samples |

**Input total:** 17 source occurrences · 18,255,435 bytes. SHA-256 per occurrence is in the independent audit and structured source registry.

## Evidence levels and scope

- **Universal exact:** algebraic, elementary number theory or finite-set identities, stated with full hypotheses, valid for every admissible integer (to infinity).
- **Independent finite:** new integer arithmetic, FFT convolution, enumerative trial primality and deterministic 64-bit sampled certificate checks, each with a declared domain.
- **Source-reported finite:** historical run and capacity flags retained verbatim at their source-documented scopes.
- **Future theorem target:** separately quantified uniform inequality to be proved for the V69 closure consumer.

## Key universal derivations

### Four-divisor even integers — complete unbounded class
For any n≥2, the positive-divisor count satisfies τ(n)=∏_p(v_p(n)+1). If τ(E)=4, then E=p³ for a prime p or E=pq for distinct primes p,q. If E is even, the first case gives E=2³=8 and the second gives E=2p for odd prime p. Thus

\[ \boxed{E=8=3+5\quad\text{or}\quad E=2p=p+p.} \]

This proves a complete, infinite Goldbach subfamily, and includes the diagonal R=0 family M=p in the V69 physical carrier.

### CRT baseline product and physical resonance
For odd prime p, source endpoint a and partner E−a are divisible by p exactly when a mod p belongs to {0,E mod p}. Consequently the number of distinct forbidden residue classes is ν_p(E)=1 when p∣E and ν_p(E)=2 when p∤E. The exact complete-period retention fraction is (p−ν_p(E))/p. The historical column B(E) uses the nonresonant baseline

\[B(E)=\prod_{\substack{3\le p\le\lfloor\sqrt E\rfloor\\p\ \mathrm{prime}}}\left(1-\frac2p\right).\]

It activates at p² thresholds and matches the complete 149,998-row column after six-decimal rounding. The target-specific phase correction uses ν_p(E) and the chosen proper-strike endpoint restrictions. This is the interface to the V64 resonant q-credit and V69 same-carrier placement model.

### Distinct support at coincident residues
When odd prime p∣E, both raw rays occupy a≡0 (mod p). At the point a=p, the lower prime has no proper self-strike, but the upper endpoint E−p is a proper multiple of p whenever E>2p. The union-of-proper-support predicate therefore retains that prime key once. In the source vectorized implementation, add the missing upper hit at a=p before continuing to the next prime when p∣E. Explicitly:

```python
if E % p == 0:
    if p <= max_a and E - p > p:
        multiplicity[(p - 3) // 2] += 1
    continue
```

At E=12, the previously unblocked source split 3+9 becomes correctly blocked by the upper endpoint 9; at E=30 the analogous 3+27 and 5+25 splits are blocked. The source files remain preserved, with the patch shown as a prospective Lean/Python implementation.

### Distinct definitions for cubic cutoff
The cube-depth CSV uses z=⌈∛E⌉ satisfying (z−1)³<E≤z³. The V69 source families use their separately declared cutoffs, including z=⌊∛(2M−3)⌋ in the physical upper-endpoint model. The integration bridge retains each carrier and cutoff explicitly.

## Numbered mathematical records

### PR-077-001 — Reflected physical carrier

**Classification:** Universal exact identity

**Statement / result:** For E=2M≥6 and parity-valid 0≤R≤M−3, L=M−R and U=M+R satisfy L+U=2M and 3≤L≤U.

**Hypotheses / scope:** All admissible integers

**Proof / audit method:** Immediate expansion gives L+U=2M. The parity guard R mod 2 ≠ M mod 2 makes L and U odd.

**Relationship to 5UP/Track A/B/C/BC/F:** Track A native rays and BC physical carrier.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view), [S13](https://drive.google.com/file/d/1UX_PXGkS-Mz2FKJq14nOjUqTxtQbN9Dx/view)

### PR-077-002 — Odd physical carrier size

**Classification:** Universal exact identity

**Statement / result:** The number of unordered odd lower endpoints 3≤L≤M equals ⌊(M−1)/2⌋.

**Hypotheses / scope:** Every M≥3

**Proof / audit method:** Count the arithmetic progression of odd numbers in [3,M].

**Relationship to 5UP/Track A/B/C/BC/F:** Track BC source cardinality A_phys.

**Original sources:** [S13](https://drive.google.com/file/d/1UX_PXGkS-Mz2FKJq14nOjUqTxtQbN9Dx/view), [S14](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view)

### PR-077-003 — Odd-Goldbach ordered-pair convolution

**Classification:** Universal exact identity

**Statement / result:** If P is the indicator of odd primes, the number of unordered Goldbach pairs at E=2M≥6 is (Σ_n P(n)P(E−n)+P(M))/2, where P(M)=1 only for an odd-prime diagonal.

**Hypotheses / scope:** Every even E≥6

**Proof / audit method:** Non-diagonal pairs occur in both orientations; the diagonal occurs once.

**Relationship to 5UP/Track A/B/C/BC/F:** Track A ↔ Track BC witness-cardinality bridge.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view), [S13](https://drive.google.com/file/d/1UX_PXGkS-Mz2FKJq14nOjUqTxtQbN9Dx/view)

### PR-077-004 — Full CRT file Goldbach census

**Classification:** Independently verified finite arithmetic

**Statement / result:** The 149,998 records E=6,8,…,300,000 match the independent convolution representation count in every row.

**Hypotheses / scope:** E even, 6≤E≤300,000

**Proof / audit method:** A fresh prime sieve and real FFT convolution yield an exact integer count after rounding; maximal floating-point rounding discrepancy was 3.64×10⁻¹².

**Relationship to 5UP/Track A/B/C/BC/F:** Direct independent control of physical witness G(E).

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view)

### PR-077-005 — Source minimum Goldbach pair count

**Classification:** Independently verified finite arithmetic

**Statement / result:** Every tested even E in the CRT source has at least one odd-prime representation; the minimum count is 1.

**Hypotheses / scope:** E even, 6≤E≤300,000

**Proof / audit method:** Exact source values and independent convolution comparisons.

**Relationship to 5UP/Track A/B/C/BC/F:** Finite lower-bound control for the V69 D receiving theorem.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view)

### PR-077-006 — Highest recorded CRT pair count

**Classification:** Independently verified finite arithmetic

**Statement / result:** The source maximum is 5,398 unordered odd prime pairs at E=297,990.

**Hypotheses / scope:** 149,998 tested even targets

**Proof / audit method:** Independent convolution exactly matches the source value.

**Relationship to 5UP/Track A/B/C/BC/F:** Finite witness-count benchmark for Track F species populations.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view)

### PR-077-007 — Midpoint k=1 twin-prime criterion

**Classification:** Universal exact identity

**Statement / result:** The reflected radius R=1 yields two prime endpoints precisely when M−1 and M+1 are both prime, with M≥4 even.

**Hypotheses / scope:** Every midpoint M≥3, with admissible R=1

**Proof / audit method:** The R=1 pair is (M−1,M+1); odd endpoints require M even.

**Relationship to 5UP/Track A/B/C/BC/F:** Track A diagonal and near-diagonal physical k labels.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view)

### PR-077-008 — Midpoint status column

**Classification:** Independently verified finite arithmetic

**Statement / result:** All 149,998 k=1 labels agree with the independent midpoint test; 1,701 rows carry Twin Prime.

**Hypotheses / scope:** E even, 6≤E≤300,000

**Proof / audit method:** Recomputed primality of M−1 and M+1 over the entire source range.

**Relationship to 5UP/Track A/B/C/BC/F:** K_min=1 local case in physical windows.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view)

### PR-077-009 — Paired odd-prime raw residue roots

**Classification:** Universal exact identity

**Statement / result:** For odd prime p, divisibility of either L=M−R or U=M+R forces R mod p∈{M,−M}.

**Hypotheses / scope:** Every M, odd prime p

**Proof / audit method:** Reduce M−R and M+R modulo p and solve linear congruences.

**Relationship to 5UP/Track A/B/C/BC/F:** Track B/BC Shield local roots.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view), [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view)

### PR-077-010 — Prime-resonance root collision

**Classification:** Universal exact identity

**Statement / result:** The two roots {M,−M} coincide iff p∣M; thus the raw root count is ν_p(M)=1 if p∣M and 2 otherwise.

**Hypotheses / scope:** Every integer M and odd prime p

**Proof / audit method:** For odd p, M≡−M iff p∣2M iff p∣M.

**Relationship to 5UP/Track A/B/C/BC/F:** V64 resonant q support and V69 phase cells.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view), [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view)

### PR-077-011 — Baseline density product

**Classification:** Universal exact identity

**Statement / result:** The CRT source column follows B(E)=∏_{3≤p≤√E, p odd prime}(1−2/p), with the empty product equal to 1.

**Hypotheses / scope:** Every even E≥6 as a defined rational product

**Proof / audit method:** Independent reconstruction matches all six-decimal source values; the product activates at prime-square thresholds.

**Relationship to 5UP/Track A/B/C/BC/F:** CRT baseplate baseline for signed physical discrepancies.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view)

### PR-077-012 — Target-adjusted odd-prime CRT retention

**Classification:** Universal exact identity

**Statement / result:** The complete-period local retention for target E at odd prime p is 1−ν_p(E)/p, with ν_p(E)=1 when p∣E and 2 otherwise.

**Hypotheses / scope:** Every even E, every odd prime p

**Proof / audit method:** Paired forbidden residues are 0 and E mod p; collision p∣E decreases forbidden roots from two to one.

**Relationship to 5UP/Track A/B/C/BC/F:** Correct V69 phase/resonance integration versus the source baseline B(E).

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view), [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view)

### PR-077-013 — CRT source baseline classification

**Classification:** Independently verified finite arithmetic

**Statement / result:** All 149,998 CRT source density entries match B(E) rounded to six decimals, including resonance targets.

**Hypotheses / scope:** E even, 6≤E≤300,000

**Proof / audit method:** Recomputed rational-factor progression indexed by odd prime squares.

**Relationship to 5UP/Track A/B/C/BC/F:** Separate nonresonant density baseline from target-specific compensated phase mass.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view)

### PR-077-014 — 10-million complementary offset

**Classification:** Exact source definition

**Statement / result:** The MUR rows use E=10,000,000, M=5,000,000, L=M−R, U=M+R, with odd R.

**Hypotheses / scope:** 11,982 recorded offsets

**Proof / audit method:** Column definitions in the CSV; reflected sum verified row by row.

**Relationship to 5UP/Track A/B/C/BC/F:** MUR mirrored-window geometric frame.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view)

### PR-077-015 — Complete MUR row arithmetic

**Classification:** Independently verified finite arithmetic

**Statement / result:** All 11,982 rows satisfy L+U=10,000,000, R odd in (0,1,000,000), Y_R∣U, Z_R=U/Y_R, and Delta_Z=Z_R.

**Hypotheses / scope:** Source rows only

**Proof / audit method:** Direct integer checks across the complete source.

**Relationship to 5UP/Track A/B/C/BC/F:** 5UP Unit Procession product-coordinate and source shell transport.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view)

### PR-077-016 — Prime lower endpoint population

**Classification:** Independently verified finite arithmetic

**Statement / result:** All 11,982 recorded lower endpoints L are prime in the independent sieve.

**Hypotheses / scope:** Recorded selected MUR rows

**Proof / audit method:** Direct prime-table membership for L≤6,000,000.

**Relationship to 5UP/Track A/B/C/BC/F:** Source-prime reservations in Track BC/V65.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view)

### PR-077-017 — MUR upper prime population

**Classification:** Independently verified finite arithmetic

**Statement / result:** 7,379 source rows have Z_R=1 and U prime, corresponding to genuine Goldbach witnesses in the selected carrier.

**Hypotheses / scope:** Selected MUR R in (0,1,000,000)

**Proof / audit method:** Independent primality and LPF/cofactor checks.

**Relationship to 5UP/Track A/B/C/BC/F:** Track A witness fiber and V69 PP sector.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view)

### PR-077-018 — MUR upper semiprime population

**Classification:** Independently verified finite arithmetic

**Statement / result:** 4,603 source rows have U=Y_R·Z_R with Y_R,Z_R prime and Z_R>1.

**Hypotheses / scope:** Recorded MUR rows

**Proof / audit method:** Verified the two factors by independent prime sieve and checked their product.

**Relationship to 5UP/Track A/B/C/BC/F:** Track C semiprime ownership; V69 mixed-species budget.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view)

### PR-077-019 — Two-piece MUR reconstruction

**Classification:** Exact source provenance

**Statement / result:** Part 1 contains 5,998 rows followed by a blank line, while Part 2 has 5,984 rows beginning directly with data. Concatenation reproduces all 11,982 full-log rows in order.

**Hypotheses / scope:** Complete source file comparison

**Proof / audit method:** Compared parsed row sequences, retaining the distinct Part 1 header and headerless Part 2 conventions.

**Relationship to 5UP/Track A/B/C/BC/F:** Version and source-integrity handoff for the MUR PoC.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view), [S03](https://drive.google.com/file/d/1X2lBKeALIwZNQgkoz2nqY0ejhfo89cpw/view), [S04](https://drive.google.com/file/d/1BlLZhiS2eovPOoFohRpZc3kHIqBurmBg/view)

### PR-077-020 — Unit Procession LPF coordinate

**Classification:** Universal exact identity

**Statement / result:** For n≥2, Y=LPF(n), Z=n/Y yield YZ=n. The condition Z=1 is equivalent to n being prime.

**Hypotheses / scope:** All integers n≥2

**Proof / audit method:** A prime equals its least prime divisor; every composite has a proper prime divisor.

**Relationship to 5UP/Track A/B/C/BC/F:** Track A core coordinate; Track F endpoint prime species.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view), [S10](https://drive.google.com/file/d/1DYY7enBCCcM-gE6CUq9fFNULn-DGOhDG/view), [S11](https://drive.google.com/file/d/1dH8iDyliXEcljQQKe-X94P5gHsCvefx6/view)

### PR-077-021 — Semiprime vs prime LPF species

**Classification:** Universal exact identity

**Statement / result:** If U has two prime factors counted with multiplicity, U=LPF(U)·(U/LPF(U)) with both factors prime. Primes have cofactor 1.

**Hypotheses / scope:** Every integer U≥2

**Proof / audit method:** Fundamental theorem of arithmetic and the LPF factorization.

**Relationship to 5UP/Track A/B/C/BC/F:** L3 Omega-depth and Track C prime-cofactor ownership.

**Original sources:** [S02](https://drive.google.com/file/d/15tKQ6OY5K5ZZOGh_pWXnAduiRuJsmZ7c/view), [S14](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view)

### PR-077-022 — Seven-anchor UPRST source

**Classification:** Source-reported finite study

**Statement / result:** UPRST_results records seven anchor targets from 10,000 through 10,000,000 with separate raw/cubic survivor cardinalities and signed residual metrics.

**Hypotheses / scope:** Seven source rows

**Proof / audit method:** Preserved target fields, dimensional normalizations and numerical scope.

**Relationship to 5UP/Track A/B/C/BC/F:** Track A roughness and signed source-telescope diagnostics.

**Original sources:** [S05](https://drive.google.com/file/d/1zHnP67KxiwJwwkE2LtMrb_tJSaM4GxlE/view)

### PR-077-023 — Nine-anchor roughness controls

**Classification:** Source-reported finite study

**Statement / result:** UPRST Theorem A records nine target points through 10,000,000; all record zero roughness violations and max Omega 2 for the tested rough population.

**Hypotheses / scope:** Nine recorded anchor tests

**Proof / audit method:** Fields z, rough_checked, violations and max_omega are retained as historical numerical observations.

**Relationship to 5UP/Track A/B/C/BC/F:** Track F exact species and cube-depth framework.

**Original sources:** [S06](https://drive.google.com/file/d/1cI-aGRBB5Fqzd6geZujSP4trzAwwZqlN/view)

### PR-077-024 — Cube-frontier roughness and Omega depth

**Classification:** Universal exact theorem

**Statement / result:** If n<z³ and every prime divisor of n is ≥z, then Ω(n)≤2 for z≥2.

**Hypotheses / scope:** Every integer n≥2, z≥2 with stated hypotheses

**Proof / audit method:** Three prime factors, with multiplicity, would multiply to at least z³.

**Relationship to 5UP/Track A/B/C/BC/F:** Track A cube collapse; V69 bounded semiprime species at a declared frontier.

**Original sources:** [S06](https://drive.google.com/file/d/1cI-aGRBB5Fqzd6geZujSP4trzAwwZqlN/view), [S14](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view)

### PR-077-025 — Unit Procession summary entire interval

**Classification:** Independently verified finite arithmetic

**Statement / result:** The 49,998 rows E=6,…,100,000 satisfy candidate counts, exact modular-survivor=Goldbach-count equality, first prime-pair witness conditions and midpoint distance.

**Hypotheses / scope:** E even, 6≤E≤100,000

**Proof / audit method:** Independent convolution and explicit integer and prime tests agree for every row.

**Relationship to 5UP/Track A/B/C/BC/F:** Physical MUR/OMC, Track BC witness set.

**Original sources:** [S11](https://drive.google.com/file/d/1dH8iDyliXEcljQQKe-X94P5gHsCvefx6/view), [S13](https://drive.google.com/file/d/1UX_PXGkS-Mz2FKJq14nOjUqTxtQbN9Dx/view)

### PR-077-026 — Prime-resonant collapsed-layer labels

**Classification:** Independently verified finite arithmetic

**Statement / result:** For each Unit Procession summary row, the collapsed-layer count equals the number of primes q≤⌊√(E−3)⌋ dividing E.

**Hypotheses / scope:** 49,998 physical targets

**Proof / audit method:** Independent prime list, integer square root and target divisibility check.

**Relationship to 5UP/Track A/B/C/BC/F:** Resonant shielding and owner-layer localization.

**Original sources:** [S13](https://drive.google.com/file/d/1UX_PXGkS-Mz2FKJq14nOjUqTxtQbN9Dx/view)

### PR-077-027 — Unit Procession finite scan receipt

**Classification:** Source-reported finite metadata

**Statement / result:** The run summary reports 49,998 even targets from 6 through 100,000, zero uncovered targets, and 9,592 primes through 100,000.

**Hypotheses / scope:** Recorded finite run

**Proof / audit method:** Metadata reconciles with the source row count; independent sieve reproduces the prime count.

**Relationship to 5UP/Track A/B/C/BC/F:** Historical computation custody for Track A.

**Original sources:** [S11](https://drive.google.com/file/d/1dH8iDyliXEcljQQKe-X94P5gHsCvefx6/view)

### PR-077-028 — September 2 prime-table receipt

**Classification:** Source-reported finite metadata

**Statement / result:** The prior verification JSON records 5,761,455 primes through 100,000,000 and sampled prime-square controls.

**Hypotheses / scope:** Historical 100-million table

**Proof / audit method:** Maintains historical finite computation scope and source-reported timings separately from our bounded reruns.

**Relationship to 5UP/Track A/B/C/BC/F:** LPF prime-square boundary research.

**Original sources:** [S10](https://drive.google.com/file/d/1DYY7enBCCcM-gE6CUq9fFNULn-DGOhDG/view)

### PR-077-029 — Classification of four-divisor even integers

**Classification:** Universal exact theorem

**Statement / result:** An even integer E≥6 has exactly four positive divisors iff E=8 or E=2p for an odd prime p.

**Hypotheses / scope:** All even E≥6

**Proof / audit method:** If τ(E)=4, factorization is p³ or pq for distinct primes. Evenness forces p=2 in the cube case, giving 8, or one factor 2 in the pq case, giving 2p.

**Relationship to 5UP/Track A/B/C/BC/F:** Diagonal and near-diagonal extremal family in V69.

**Original sources:** [S10](https://drive.google.com/file/d/1DYY7enBCCcM-gE6CUq9fFNULn-DGOhDG/view)

### PR-077-030 — Goldbach for all even four-divisor targets

**Classification:** Universal Goldbach subfamily theorem

**Statement / result:** Every even E≥6 with τ(E)=4 equals a sum of two primes: 8=3+5; 2p=p+p for odd prime p.

**Hypotheses / scope:** Every even integer E≥6 with exactly four divisors

**Proof / audit method:** Apply the complete four-divisor classification and give the explicit representations.

**Relationship to 5UP/Track A/B/C/BC/F:** V69 diagonal S=P,T=2P q0=H=P case; exact all-size base family.

**Original sources:** [S10](https://drive.google.com/file/d/1DYY7enBCCcM-gE6CUq9fFNULn-DGOhDG/view)

### PR-077-031 — Four-divisor experimental population

**Classification:** Independently verified finite arithmetic

**Statement / result:** The 2026-09-02 metadata count 41,538 even integers E∈[6,1,000,000] with four divisors matches π(500,000).

**Hypotheses / scope:** Even E 6..1,000,000

**Proof / audit method:** Odd primes p≤500,000 give 2p, with p=2 excluded; 8 supplies the compensating case. Count reproduced by sieve.

**Relationship to 5UP/Track A/B/C/BC/F:** Finite census corresponding to universal diagonal family.

**Original sources:** [S10](https://drive.google.com/file/d/1DYY7enBCCcM-gE6CUq9fFNULn-DGOhDG/view)

### PR-077-032 — Cube-depth source range and frontier

**Classification:** Independently verified finite arithmetic

**Statement / result:** The cube-depth source has 14,401 targets E=6,…,28,806; every z equals ⌈∛E⌉ and z³ is the stored cube ceiling.

**Hypotheses / scope:** 14,401 source rows

**Proof / audit method:** Integer checks (z−1)³<E≤z³ for every source row.

**Relationship to 5UP/Track A/B/C/BC/F:** Normalize against V69 integer cube-cutoff conventions before theorem imports.

**Original sources:** [S14](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view)

### PR-077-033 — Cubic four-species partition

**Classification:** Independently verified finite arithmetic

**Statement / result:** Each cubic row satisfies T=PP+PS+SP+SS and G=PP, with its endpoint/interior decompositions.

**Hypotheses / scope:** E even, 6≤E≤28,806

**Proof / audit method:** Seven exact carrier/survivor/species identities independently checked for every row.

**Relationship to 5UP/Track A/B/C/BC/F:** Track F ESR species and V69 sector conservation.

**Original sources:** [S14](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view)

### PR-077-034 — Exact measured cubic composite capacity

**Classification:** Independently verified finite arithmetic

**Statement / result:** Every cubic row satisfies C=T−G=PS+SP+SS with source-labeled candidate restrictions.

**Hypotheses / scope:** 14,401 rows of cubic source

**Proof / audit method:** Calculated both sides from independent parsed columns.

**Relationship to 5UP/Track A/B/C/BC/F:** Track BC capacity and signed physical-sector ledger.

**Original sources:** [S14](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view)

### PR-077-035 — Cube-depth aggregate extrema custody

**Classification:** Source-reported bounded arithmetic

**Statement / result:** The two aggregate extrema rows each refer to 49,998 source-run targets and report positive gaps/normalized margins for all those targets.

**Hypotheses / scope:** Two aggregate rows

**Proof / audit method:** Preserved their historical 49,998-target scope separately from the locally present 14,401-row cube-depth table.

**Relationship to 5UP/Track A/B/C/BC/F:** Track C/BC empirical capacity margins, with join to full historical run scheduled separately.

**Original sources:** [S09](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view)

### PR-077-036 — CRT owner-proxy table range

**Classification:** Independently verified finite arithmetic

**Statement / result:** The owner-proxy table contains 28,872 interior records for even E=6,…,57,748.

**Hypotheses / scope:** 28,872 records

**Proof / audit method:** The source target sequence and interior label were checked exactly.

**Relationship to 5UP/Track A/B/C/BC/F:** Track C CRT-owner placement samples.

**Original sources:** [S15](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view)

### PR-077-037 — Owner-proxy species/carrier accounting

**Classification:** Independently verified finite arithmetic

**Statement / result:** Every proxy record satisfies T=G+C and C=PS+SP+SS, with G≤the independent full-Goldbach oracle.

**Hypotheses / scope:** Source interior carrier, E through 57,748

**Proof / audit method:** Integer column checks and independent full-target convolution benchmark.

**Relationship to 5UP/Track A/B/C/BC/F:** Same-carrier compatibility gate for V69 bilateral budget.

**Original sources:** [S15](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view)

### PR-077-038 — Observed certificate population

**Classification:** Independently verified finite arithmetic

**Statement / result:** All 28,872 owner-proxy rows set observed_certificate=1 and actual_survivor_proxy_certificate=1.

**Hypotheses / scope:** Source interior rows

**Proof / audit method:** Exact audit of certificate fields, with status as source-observed arithmetic.

**Relationship to 5UP/Track A/B/C/BC/F:** Measure empirical strictness on installed V69 candidates.

**Original sources:** [S15](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view)

### PR-077-039 — Proxy floor certificate exceptions

**Classification:** Independently verified finite arithmetic

**Statement / result:** The source floor_proxy_certificate=1 on 28,864 rows and =0 on eight targets E=10,12,14,16,50,62,98,182.

**Hypotheses / scope:** 28,872 source interior rows

**Proof / audit method:** Exact finite flag audit and source-row extraction.

**Relationship to 5UP/Track A/B/C/BC/F:** Strengthen V69E candidate lower floor or preserve listed small exceptions in eventual-plus-finite gate.

**Original sources:** [S15](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view)

### PR-077-040 — Fifteen-sixteenths proxy certificate

**Classification:** Independently verified finite arithmetic

**Statement / result:** The field fifteen_sixteenths_proxy_certificate=1 on all 28,872 source rows; floor_is_survivor_lower_bound=1 on 24,145 rows.

**Hypotheses / scope:** 28,872 source interior rows

**Proof / audit method:** Full-column source flag counts, with separate certificate semantics.

**Relationship to 5UP/Track A/B/C/BC/F:** Candidate phase-weighted replacement for a globally overstrong raw floor.

**Original sources:** [S15](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view)

### PR-077-041 — Goldbach extrema full census

**Classification:** Independently verified finite arithmetic

**Statement / result:** All 4,999 E=4,6,…,10,000 rows match a direct enumeration of prime pairs, smallest/largest lower prime, midpoint gaps and span.

**Hypotheses / scope:** Every even E from 4 through 10,000

**Proof / audit method:** Includes E=4=2+2 as the separate even-prime base case.

**Relationship to 5UP/Track A/B/C/BC/F:** Track A K_min and Track BC diagonal/extremal interface.

**Original sources:** [S08](https://drive.google.com/file/d/1YlOKMdPixDl47LRkfHnm6LRONoo6mJQA/view)

### PR-077-042 — Extremal midpoint gap

**Classification:** Universal exact identity

**Statement / result:** For prime pair L+U=E with L≤U, the midpoint radius is R=(U−L)/2. For each E, G_span=G_max−G_min=2(R_max−R_min).

**Hypotheses / scope:** Every even E with at least one prime pair

**Proof / audit method:** Substitute U=M+R and L=M−R.

**Relationship to 5UP/Track A/B/C/BC/F:** MUR K_min vs widest-source span (distinct physical quantities).

**Original sources:** [S08](https://drive.google.com/file/d/1YlOKMdPixDl47LRkfHnm6LRONoo6mJQA/view)

### PR-077-043 — Extremal finite landmarks

**Classification:** Independently verified finite arithmetic

**Statement / result:** E=9,240 records 329 unordered prime-pair representations; the maximum recorded G_span is 9,960 at E=9,974.

**Hypotheses / scope:** E even ≤10,000

**Proof / audit method:** Located and cross-checked these rows using direct enumeration.

**Relationship to 5UP/Track A/B/C/BC/F:** Physical source-width and placement reference examples.

**Original sources:** [S08](https://drive.google.com/file/d/1YlOKMdPixDl47LRkfHnm6LRONoo6mJQA/view)

### PR-077-044 — Translated 100-centered residuals

**Classification:** Independently verified finite arithmetic

**Statement / result:** The 21 rows use T=100−E with even E from 20 down through −20, and their prime-pair counts match direct enumeration.

**Hypotheses / scope:** 21 target translations

**Proof / audit method:** Exact integer offset reconstruction and direct primes.

**Relationship to 5UP/Track A/B/C/BC/F:** Affine target transport ET2/ET10.

**Original sources:** [S07](https://drive.google.com/file/d/174_gdHK6JMqrcJXt_8S6dRgvtN7eLTOY/view)

### PR-077-045 — 0.72 full block certificate archive

**Classification:** Source-reported certificate evidence

**Statement / result:** The 24 chronological blocks begin at 1,000,000,002 and end immediately before 1,003,019,953; they report 1,509,976 target checks with empty failure fields.

**Hypotheses / scope:** 24 recorded blocks, 1.5 million target records

**Proof / audit method:** Verified contiguous block geometry, half-open bounds and internal target counts. Source reports full block primality verification; independently verified sampled witnesses.

**Relationship to 5UP/Track A/B/C/BC/F:** Finite WindowGood data for Track A width and ET10 transport.

**Original sources:** [S16](https://drive.google.com/file/d/1L83mP2iHIiNBeMAgRjLg6AYczTBkw_zt/view)

### PR-077-046 — Stored certificate witness samples

**Classification:** Independently verified finite arithmetic

**Statement / result:** All 2,005 block samples and 200 window samples satisfy p+q=t and deterministic 64-bit primality.

**Hypotheses / scope:** 2,205 stored witness sample occurrences

**Proof / audit method:** Separate seven-base fixed 64-bit Miller–Rabin oracle and exact interval membership.

**Relationship to 5UP/Track A/B/C/BC/F:** Reusable finite witness receipts for Lean reflection.

**Original sources:** [S16](https://drive.google.com/file/d/1L83mP2iHIiNBeMAgRjLg6AYczTBkw_zt/view), [S17](https://drive.google.com/file/d/1SQEUriI0Fq-5CudifZfmBlGitTa35tim/view)

### PR-077-047 — Duplicated window receipt

**Classification:** Exact source provenance

**Statement / result:** Two 20,000-target window JSONL entries have identical mathematical fields and witness samples; their elapsed seconds fields are 0.872 and 0.87.

**Hypotheses / scope:** Two JSONL receipt occurrences

**Proof / audit method:** Normalized dictionaries ignoring the execution-duration measurement are identical.

**Relationship to 5UP/Track A/B/C/BC/F:** Deduplication of historical certificates while retaining runtime provenance.

**Original sources:** [S17](https://drive.google.com/file/d/1SQEUriI0Fq-5CudifZfmBlGitTa35tim/view)

### PR-077-048 — Incidence/excess telescope

**Classification:** Universal exact identity

**Statement / result:** For a finite candidate set A and multiplicities m(a)≥0, put I=Σm(a), R=Σ_{m(a)>0}(m(a)−1), and G₀=|{a:m(a)=0}|. Then G₀=|A|−I+R.

**Hypotheses / scope:** Every finite A and any nonnegative integer multiplicities

**Proof / audit method:** At each candidate m≥1 the term 1−m+(m−1)=0; at m=0 the term is 1. Sum over A.

**Relationship to 5UP/Track A/B/C/BC/F:** Track BC I59C coalesced-incidence and redundancy telescope.

**Original sources:** [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view)

### PR-077-049 — Proper prime endpoint support

**Classification:** Universal exact identity

**Statement / result:** For p prime and reflected (a,E−a), ProperStrike(p) means (p∣a and p<a) or (p∣(E−a) and p<E−a).

**Hypotheses / scope:** All admissible E,a and primes p

**Proof / audit method:** Use the proper-divisor definition separately for each endpoint.

**Relationship to 5UP/Track A/B/C/BC/F:** V58/V59C proper pair strike and V69 mixed owner.

**Original sources:** [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view)

### PR-077-050 — Resonance endpoint correction at a=p

**Classification:** Universal exact theorem

**Statement / result:** If odd prime p divides even E and E>2p, the paired residue roots coincide, while a=p has a proper p-strike on its complementary upper endpoint E−p.

**Hypotheses / scope:** All even E, odd prime p dividing E, E>2p

**Proof / audit method:** At a=p, p∤properly a because p=a; p divides E−p, and E−p>p. Thus the coalesced paired support includes p exactly once.

**Relationship to 5UP/Track A/B/C/BC/F:** Track BC side-labelled coalescence, V64 resonance and V69 proper owner gate.

**Original sources:** [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view)

### PR-077-051 — Historical source counter edge cases

**Classification:** Independently verified finite arithmetic

**Statement / result:** The historical OMGTEST.py survivor counter exceeds direct Goldbach in 16 of the 498 even targets E=6,…,1,000; examples include E=12:2 vs 1 and E=30:5 vs 3.

**Hypotheses / scope:** 498 finite tested targets

**Proof / audit method:** Independent execution of the original read-only source compared with a separate prime enumeration.

**Relationship to 5UP/Track A/B/C/BC/F:** Historical source correction and counterexample regression inventory.

**Original sources:** [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view)

### PR-077-052 — Proposed in-memory source repair

**Classification:** Independently verified finite arithmetic

**Statement / result:** Adding one proper upper p-strike at a=p for p∣E, E>2p, and retaining one shared residue-key credit produces exact Goldbach survivor counts on all 498 tested targets.

**Hypotheses / scope:** 498 even targets E=6…1000

**Proof / audit method:** Applied the one-branch repair in memory only; compared every resulting count with independent prime-pair enumeration.

**Relationship to 5UP/Track A/B/C/BC/F:** Candidate proof/implementation handoff for Lean ProperStrike and V69 owner reservations.

**Original sources:** [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view)

### PR-077-053 — Independent strict owner-proxy envelope

**Classification:** Future theorem target

**Statement / result:** Define same-carrier q_floor, j_floor, b_cap from placed CRT phases, LPF first owners, and resonance correction so q_floor+j_floor≥b_cap+1 for every admissible M, or for M≥M₀ with an audited finite base.

**Hypotheses / scope:** All-target theorem objective

**Proof / audit method:** Connect the exact V69 compensated carrier identity to an independent arithmetic lower floor and upper obstruction budget. Preserve all eight finite floor-proxy exceptions in the calibration set.

**Relationship to 5UP/Track A/B/C/BC/F:** V69D all-target or eventual-plus-finite closure consumers.

**Original sources:** [S01](https://drive.google.com/file/d/1wMkp8OSVeq_QI5yT8YfchvZRq4VgRvWn/view), [S12](https://drive.google.com/file/d/1l6hsPy6LYnrF2xrljDz7VYyWTGpCV30o/view), [S15](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view)

## Independent audit evidence

| Evidence | Check count | Outcome |
|---|---:|---|
| Primary FFT/LPF/CRT, species, MUR, owner, certificate audit | 1,257,924 | 0 failed |
| Secondary direct enumeration, correction regression and factoring | 1,283 | 0 failed |
| **All new checks** | **1,259,207** | **Zero post-correction failures** |

The independent FFT was controlled by a maximum integer-rounding deviation of 3.638e-12. The 64-bit fixed-base primality sample checks covered 2,205 stored witness occurrences. The two window JSONL receipts represent one 20,000-target mathematical block twice, with elapsed seconds 0.872 and 0.87.

The source-level `OMGTEST.py` issue has 16 reproduced mismatches prior to the repair; these are explicitly retained as **regression fixtures**, while the repaired in-memory model passes all 498 finite targets.

### Source scope and alignment notes

- `5UP_CRT_Verification.csv`: 149,998 rows, even E 6..300,000; baseline density is an E-independent local two-root choice within each square-threshold segment.
- `mur_10M_poc_log.csv`: 11,982 selected R positions at E=10,000,000; each selected left endpoint is prime, each recorded right endpoint is prime or semiprime. Counts refer to this selected subset.
- `unit_procession_summary.csv`: 49,998 even-target rows 6..100,000.
- `cube_depth_summary.csv`: 14,401 rows 6..28,806. Historical `cube_depth_capacity_extrema.csv` names a distinct, broader 49,998-target run; preserve their distinct source scopes.
- `crt_owner_proxy_targets.csv`: 28,872 interior rows 6..57,748. Certificate flag semantics are source-specific.
- Certificates near 1e9: 24 contiguous block records report 1,509,976 target checks; 2,005 block and 200 window sample witnesses were independently primality-checked.

## V69 handoff and recommended closure route

The first-owner and compensated-bilateral identities are ready for the following refinement: apply correct proper strike support at target-divisor resonance, normalize the physical carrier and cube cutoff, and construct an independently calculated lower-bound/upper-capacity comparison.

\[G+H+B^*=|Q^*|+J\quad\text{and}\quad q_{\rm floor}+j_{\rm floor}\ge b_{\rm cap}+1\quad\Longrightarrow\quad G\ge1.\]

For V69E calibration, retain the eight floor-proxy exceptions E=10,12,14,16,50,62,98,182, compare the fifteen-sixteenths proxy with the exact placed CRT signed discrepancy, and use the 10-million semiprime/prime sample as an owner-consistency check. The proved universal four-divisor even-target family supplies an explicit all-scale diagonal class.

## Next review

**Batch 078:** remaining `MetaData-OldREsults-Certificates and such` CSVs, high-volume owner-capacity files by bounded streamed statistics, certificate sidecars, and historical visualization/code compatibility. New findings will be carried forward into the same separate ProjectReview folder, with source objects kept read-only.
