# Batch 076 — Initial Testing: Goldbach Stepper, LPF Geometry, and Certificate-Source Audit
**Date:** 2026-10-15  
**Project:** 5UP–MUR–Space  
**Archive:** `ProjectReview/InitialTesting_UnorganizedDownloads_Review/`  
**Original source folder:** [Initial Testing](https://drive.google.com/drive/folders/1Sv_T4r-evlK8jVSn9V9Jy7S0lqgJBEaw)  
**Record namespace:** `PR-076-*`

## 1. Purpose and scope

The new review branch is separate from the earlier `ProjectReview/Batches` archive. The first pass covers 18 code/TXT source occurrences (15 distinct byte digests), taking 305,515 original bytes. Full PDFs, CSV/JSONL measurement archives, development ZIPs, visualizations, chatlog transcripts and the `Unorganized Downloads` branch remain assigned to subsequent batches. The source files are inspected read-only. Static Python parsing and independently authored lightweight arithmetic verifications form the validation methods; the historical high-range programs retain their original unexecuted run status.

## 2. Original source register

| Key | Preserved original | Bytes | Lines | SHA-256 | Source |
|---|---|---:|---:|---|---|
| S01 | `GoldbachStepper1.py` | 2,563 | 83 | `c9f315ba82092d7b…` | [Drive](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view) |
| S02 | `GBStep-one-to-ten9.py` | 6,363 | 188 | `e7afb80b4c334f5a…` | [Drive](https://drive.google.com/file/d/12AyoH_lu0sJdo0VkGYwadEphO3MVNc4h/view) |
| S03 | `GBStep-BitPacked-ten-7to9.py` | 7,346 | 216 | `5430e35faeefd760…` | [Drive](https://drive.google.com/file/d/1hlsIKulXk_amBMKQ39qXcKl_R1LWELIn/view) |
| S04 | `GBStep-Miller–Rabin-ten-9to18.py` | 7,861 | 229 | `7a0d62d94f9aad66…` | [Drive](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view) |
| S05 | `GBStep-Miller–Rabin + gmpy2-ten-18toGoldbach.py` | 8,533 | 256 | `50ef8b63e98d3ba8…` | [Drive](https://drive.google.com/file/d/1zxReAz5tXU6OhPlwDIWmyjgk0gV1T21R/view) |
| S06 | `GBStepCertifier.py` | 12,507 | 406 | `b724eb5f7d5920af…` | [Drive](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view) |
| S07 | `PrimeSteppingBignCertifyer.py` | 22,270 | 662 | `3b4c1097688f530b…` | [Drive](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view) |
| S08 | `GBnewSevenPointTwo.py` | 29,698 | 864 | `1bca3ddd0a1f0f15…` | [Drive](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view) |
| S09 | `GB-Gemini-version2.py` | 20,001 | 614 | `cff7e0e8af8268f0…` | [Drive](https://drive.google.com/file/d/1iCrLKl8KhgsXWyUDGW0HCE29iDnR5a6h/view) |
| S10 | `GB-NewTests.py` | 25,339 | 963 | `03d1a3bcd1bbe362…` | [Drive](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view) |
| S11 | `GB-NewTests_py.txt` | 25,339 | 963 | `03d1a3bcd1bbe362…` | [Drive](https://drive.google.com/file/d/1ZF2U_oJdCdT5PTaiXS8oq6PAkYfovm6T/view) |
| S12 | `GB-ChatGPT-attempt.txt` | 25,339 | 963 | `03d1a3bcd1bbe362…` | [Drive](https://drive.google.com/file/d/1WRg4p5WHNZwlA2AVREdQHjOGVDeL6lpf/view) |
| S13 | `unit_procession_mk2.py` | 15,640 | 549 | `a7642044131a739e…` | [Drive](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view) |
| S14 | `unit_procession_plots.py` | 9,204 | 241 | `0e0bf1899b4cc90c…` | [Drive](https://drive.google.com/file/d/1o8Im5pBJMR-BnYPeVUdG4q2nft9eImHa/view) |
| S15 | `unit_procession_plots.txt` | 9,204 | 241 | `0e0bf1899b4cc90c…` | [Drive](https://drive.google.com/file/d/1o5YTxkwIjA0RP8iyY_qvdyfswqZuZha-/view) |
| S16 | `GBSTEP-BigUlti-Opti.py` | 26,103 | 764 | `b8831b0503089603…` | [Drive](https://drive.google.com/file/d/13C8E9eRTIUvL28qRbw4yL-fengl10Xwf/view) |
| S17 | `GBSTEP-BigUlti-Opti_py.txt` | 26,103 | 764 | `e3833589ab88d814…` | [Drive](https://drive.google.com/file/d/1q8IjqFHyNAW0cFQN8jxkFx7ESNIBz6yy/view) |
| S18 | `GBSTEP-BigUlti-Opti.txt` | 26,102 | 764 | `0f333a66c7bf131d…` | [Drive](https://drive.google.com/file/d/1KDBV4LCoPUUyWSi91Judz5DOXefTvVLD/view) |

**Exact-byte identical source groups:** S10, S11, S12; S14, S15. Different configuration alternatives retain their distinct source hashes and individual Drive IDs.

## 3. Distinct implementation lineages

**Window stepper → high-range certifier.** S01–S09 and S16–S18 encode finite even-target search, odd-prime probes, bit-packed/sieve and Miller–Rabin backends, worker blocks, resumable runs, certificate samples, hash commitments, and finite Lean witness exports. Source-configured exponents include `0.525=21/40` and `0.72=18/25`, and a same-filename family contains benchmark-versus-filter-tuning entry points. Exact mathematical floor boundaries can be constructed with integer b-th roots of N^a.

**Unit/LPF geometric line.** S10–S15 encode the Unit Procession, cofactor defect, prime-square boundary, divisor tracks and 3D plots. S13–S15 use Y/Z plotting axes in a transposed order relative to canonical `(X,Y,Z)=(n,LPF(n),n/LPF(n))`; a bijective coordinate swap reconciles them.

**Primality and replay provenance.** Historical high-range code paths select pure Python or gmpy2 primality by environment. S06’s `certify_prime` conditional reduces algebraically to the same pure Python routine in both backend cases; on pure Python installations the search-time and check-time primality predicates share implementation. Later staged source paths use independent backend selection when gmpy2 is present, and checked samples plus block replay commitments. S01 invokes a sample display at file top level. Each of these facts is documented to guide reproducible reruns and Lean checking.

## 4. Exact mathematical conclusions valid to infinity

The arithmetic statements below are universal under their displayed domains. Their project bridges are explicit: (i) LPF/canonical Unit coordinates, (ii) parity-clipped MUR mirror, (iii) proper first-owner zero fibers, (iv) paired prime-ray CRT, (v) Exact Species realization, and (vi) finite source-window certificates.

Let E=2M≥6, L odd in [3,M], U=E−L, R=M−L, and λ(n)=LPF(n). Then

\[|\{L:3\le L\le M,\;L\equiv1\pmod 2\}|=\left\lfloor\frac{M-1}{2}\right\rfloor,\qquad L+U=E.\]

\[d(n)=\frac{n}{\lambda(n)}-1\ge0,\qquad d(n)=0\iff n\text{ is prime}.\]

\[D_E(L)=d(L)+d(U),\qquad D_E(L)=0\iff L,U\text{ are prime}.\]

Thus the exact count of odd-unordered Goldbach representations equals the zero-fiber cardinality of D on this carrier.

For odd prime p, paired radius obstruction residues are R≡±M (mod p), so their number is 1 precisely when p divides M and otherwise 2. Proper strikes use p<x, retaining prime self-division. For composite n with λ(n)=p, n≥p². These identities follow directly from divisibility, unique prime factorization, and modular reduction.

For rational θ=a/b>0, a mathematically exact finite window boundary is N+floor(N^θ), where floor(N^θ) is the greatest k with k^b≤N^a. This provides a purely integer Lean bridge for both 0.525 and 0.72.

## 5. Individually numbered source-anchored mathematical and evidence records

### PR-076-001 — Source preservation

**Classification:** Provenance.  
**Statement:** All 18 retrieved source occurrences are recorded by original Drive ID, SHA-256, exact raw byte length, syntax result and declared function list.  
**Hypotheses / scope:** 18 source occurrences; batch 076.  
**Method and project relationship:** Direct raw-byte and Python AST inspection.  
**Original sources:** [S01 — GoldbachStepper1.py](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view), [S18 — GBSTEP-BigUlti-Opti.txt](https://drive.google.com/file/d/1KDBV4LCoPUUyWSi91Judz5DOXefTvVLD/view).

### PR-076-002 — Source syntax

**Classification:** Source-verified static result.  
**Statement:** The 18 historical Python/TXT source variants parse using Python AST syntax.  
**Hypotheses / scope:** 18 source occurrences.  
**Method and project relationship:** Parse each downloaded byte-preserved source as UTF-8 Python.  
**Original sources:** [S01 — GoldbachStepper1.py](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view), [S18 — GBSTEP-BigUlti-Opti.txt](https://drive.google.com/file/d/1KDBV4LCoPUUyWSi91Judz5DOXefTvVLD/view).

### PR-076-003 — Identical NewTests family

**Classification:** Source-verified byte identity.  
**Statement:** `GB-NewTests.py`, `GB-NewTests_py.txt`, and `GB-ChatGPT-attempt.txt` have exactly equal SHA-256 digests and bytes.  
**Hypotheses / scope:** Three source occurrences, one bytewise text.  
**Method and project relationship:** Exact digest and byte comparison; retain three separate Drive IDs.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S11 — GB-NewTests_py.txt](https://drive.google.com/file/d/1ZF2U_oJdCdT5PTaiXS8oq6PAkYfovm6T/view), [S12 — GB-ChatGPT-attempt.txt](https://drive.google.com/file/d/1WRg4p5WHNZwlA2AVREdQHjOGVDeL6lpf/view).

### PR-076-004 — Identical plotting family

**Classification:** Source-verified byte identity.  
**Statement:** `unit_procession_plots.py` and `unit_procession_plots.txt` contain the same raw bytes.  
**Hypotheses / scope:** Two source occurrences.  
**Method and project relationship:** Exact source bytes and SHA-256.  
**Original sources:** [S14 — unit_procession_plots.py](https://drive.google.com/file/d/1o8Im5pBJMR-BnYPeVUdG4q2nft9eImHa/view), [S15 — unit_procession_plots.txt](https://drive.google.com/file/d/1o5YTxkwIjA0RP8iyY_qvdyfswqZuZha-/view).

### PR-076-005 — High-range configuration alternatives

**Classification:** Source-verified variant.  
**Statement:** `GBSTEP-BigUlti-Opti.py` sets EXPONENT to `0.525` and selects filter tuning in its main entry point. The `_py.txt` copy selects benchmarking; the `.txt` copy sets EXPONENT `0.72` and selects benchmarking.  
**Hypotheses / scope:** These three files are distinct byte revisions.  
**Method and project relationship:** Unified textual comparison isolates the changed configuration and entry-point lines.  
**Original sources:** [S16 — GBSTEP-BigUlti-Opti.py](https://drive.google.com/file/d/13C8E9eRTIUvL28qRbw4yL-fengl10Xwf/view), [S17 — GBSTEP-BigUlti-Opti_py.txt](https://drive.google.com/file/d/1q8IjqFHyNAW0cFQN8jxkFx7ESNIBz6yy/view), [S18 — GBSTEP-BigUlti-Opti.txt](https://drive.google.com/file/d/1KDBV4LCoPUUyWSi91Judz5DOXefTvVLD/view).

### PR-076-006 — Safe static evaluation

**Classification:** Source-level execution observation.  
**Statement:** `GoldbachStepper1.py` invokes `display_window(101101)` at top level.  
**Hypotheses / scope:** On direct Python import/execute of that source.  
**Method and project relationship:** Top-level AST call inventory provides a reproducible execution side-effect locator.  
**Original sources:** [S01 — GoldbachStepper1.py](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view).

### PR-076-007 — Odd-prime sieve

**Classification:** Source-verified algorithm.  
**Statement:** `build_tables` initializes primality flags and removes the values 0, 1, 2 to enumerate source primes above 2.  
**Hypotheses / scope:** Finite integer sieve bounded by allocated limit.  
**Method and project relationship:** Inspect sieve assignment and zeroing stages.  
**Original sources:** [S01 — GoldbachStepper1.py](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view).

### PR-076-008 — Prime pair first-match

**Classification:** Universal exact conditional theorem.  
**Statement:** For even E≥6, a returned ordered `(p,E−p)` with both entries prime and 3≤p≤E/2 is an unordered odd-prime Goldbach witness.  
**Hypotheses / scope:** Every integer E satisfying the statement.  
**Method and project relationship:** Arithmetic verifies p+(E−p)=E and sorted p≤E−p.  
**Original sources:** [S01 — GoldbachStepper1.py](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view), [S03 — GBStep-BitPacked-ten-7to9.py](https://drive.google.com/file/d/1hlsIKulXk_amBMKQ39qXcKl_R1LWELIn/view).

### PR-076-009 — First-match deterministic ordering

**Classification:** Source-verified algorithm.  
**Statement:** The search scans candidate primes p in increasing order and returns the first p with prime complement E−p.  
**Hypotheses / scope:** Targets covered by the exact probe list and primality table/backend.  
**Method and project relationship:** Inspect `first_match` loops and probe ordering.  
**Original sources:** [S01 — GoldbachStepper1.py](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view), [S03 — GBStep-BitPacked-ten-7to9.py](https://drive.google.com/file/d/1hlsIKulXk_amBMKQ39qXcKl_R1LWELIn/view), [S04 — GBStep-Miller–Rabin-ten-9to18.py](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view).

### PR-076-010 — Parity-clipped half-carrier

**Classification:** Universal exact arithmetic.  
**Statement:** For E=2M≥6, odd integers L∈[3,M] correspond bijectively to R=M−L≥0 with opposite parity to M, and the set has floor((M−1)/2) elements.  
**Hypotheses / scope:** All M≥3.  
**Method and project relationship:** Inverse maps L=M−R and R=M−L and parity enumeration.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S13 — unit_procession_mk2.py](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view).

### PR-076-011 — LPF coordinate

**Classification:** Universal exact arithmetic.  
**Statement:** For n≥2, setting P=LPF(n), Z=n/P gives n=PZ; n is prime exactly when Z=1.  
**Hypotheses / scope:** All n≥2.  
**Method and project relationship:** Least prime factor divides n; factorization and composite definition.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S13 — unit_procession_mk2.py](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view).

### PR-076-012 — Shape defect

**Classification:** Universal exact arithmetic.  
**Statement:** `shape_defect(n)=n/LPF(n)−1` is a nonnegative integer and equals zero exactly at prime n.  
**Hypotheses / scope:** All n≥2.  
**Method and project relationship:** Apply LPF factorization to prime/composite cases.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-013 — Paired shape defect

**Classification:** Universal exact arithmetic.  
**Statement:** For odd L,U≥3 with E=L+U, D=(L/LPF(L)−1)+(U/LPF(U)−1) is nonnegative and is zero exactly when L and U are both prime.  
**Hypotheses / scope:** All odd endpoints L,U≥3.  
**Method and project relationship:** Sum of two nonnegative integral defects vanishes exactly when each summand vanishes.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-014 — Goldbach witness count from defect

**Classification:** Universal exact arithmetic.  
**Statement:** The number of unordered odd-prime representations of E≥6 equals the number of odd L∈[3,E/2] with D_E(L)=0.  
**Hypotheses / scope:** Every even E≥6.  
**Method and project relationship:** Source’s `analyze_even_target` direct mask test and the defect equivalence.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-015 — Proper obstruction

**Classification:** Universal exact arithmetic.  
**Statement:** An endpoint x≥3 is composite exactly when it has a prime divisor p<x.  
**Hypotheses / scope:** All x≥3.  
**Method and project relationship:** Choose LPF(x); every composite has a proper prime divisor.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-016 — Paired obstruction union

**Classification:** Universal exact arithmetic.  
**Statement:** On the physical carrier C(E), the Goldbach witness set is the complement of rows with a proper-prime divisor of either endpoint.  
**Hypotheses / scope:** Every even E≥6.  
**Method and project relationship:** Finite partition according to proper composite obstruction.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-017 — First composite strike

**Classification:** Universal exact arithmetic.  
**Statement:** If n is composite and LPF(n)=p, then n≥p²; equality occurs at n=p².  
**Hypotheses / scope:** Every composite n≥4.  
**Method and project relationship:** Write n=pm with prime factors of m≥p.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S13 — unit_procession_mk2.py](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view).

### PR-076-018 — Prime square ceiling

**Classification:** Universal exact arithmetic.  
**Statement:** For composite n, LPF(n)≤floor(sqrt(n)); if p is largest prime ≤sqrt(n), LPF(n)≤p.  
**Hypotheses / scope:** Every composite n≥4.  
**Method and project relationship:** Smaller factor of a nontrivial product cannot exceed its square root.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-019 — Gradient geometry

**Classification:** Universal exact arithmetic.  
**Statement:** For a prime-ray coordinate n=pz in the X–Z projection, slope Z/X=1/p and angle atan(1/p) relative to X axis.  
**Hypotheses / scope:** Every prime p and z>0.  
**Method and project relationship:** Direct ratio Z/(pZ) for z>0.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-020 — Visualization axis bijection

**Classification:** Universal exact arithmetic.  
**Statement:** The early plotting convention `(X,Y,Z)=(n,n/LPF(n),LPF(n))` is obtained from canonical `(n,LPF(n),n/LPF(n))` by swapping Y and Z.  
**Hypotheses / scope:** Every n≥2.  
**Method and project relationship:** Coordinate permutation σ(x,y,z)=(x,z,y), σ²=id.  
**Original sources:** [S13 — unit_procession_mk2.py](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view), [S14 — unit_procession_plots.py](https://drive.google.com/file/d/1o8Im5pBJMR-BnYPeVUdG4q2nft9eImHa/view).

### PR-076-021 — Window type

**Classification:** Exact arithmetic definition.  
**Statement:** For odd N and θ>0, the half-open window `(N,N+N^θ]` contains even targets N+1,N+3,… through floor(N+N^θ).  
**Hypotheses / scope:** N odd and positive.  
**Method and project relationship:** The next even integer after odd N is N+1 and spacing is 2.  
**Original sources:** [S02 — GBStep-one-to-ten9.py](https://drive.google.com/file/d/12AyoH_lu0sJdo0VkGYwadEphO3MVNc4h/view), [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view).

### PR-076-022 — Rational window floor

**Classification:** Universal exact arithmetic.  
**Statement:** For positive N and integers a,b≥1, floor(N^(a/b)) is the largest k≥0 satisfying k^b≤N^a.  
**Hypotheses / scope:** All N≥1, a,b≥1.  
**Method and project relationship:** Exponentiation is order-preserving on nonnegative integers; integer b-th root of N^a gives exact boundary.  
**Original sources:** [S04 — GBStep-Miller–Rabin-ten-9to18.py](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view), [S18 — GBSTEP-BigUlti-Opti.txt](https://drive.google.com/file/d/1KDBV4LCoPUUyWSi91Judz5DOXefTvVLD/view).

### PR-076-023 — 0.525 and 0.72 exact exponent notation

**Classification:** Universal exact arithmetic.  
**Statement:** The decimal values 0.525 and 0.72 equal rational exponents 21/40 and 18/25; exact integer cutoffs are floor((N^21)^(1/40)) and floor((N^18)^(1/25)).  
**Hypotheses / scope:** Every integer N≥1.  
**Method and project relationship:** Reduce 525/1000 and 72/100.  
**Original sources:** [S04 — GBStep-Miller–Rabin-ten-9to18.py](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view), [S18 — GBSTEP-BigUlti-Opti.txt](https://drive.google.com/file/d/1KDBV4LCoPUUyWSi91Judz5DOXefTvVLD/view).

### PR-076-024 — Finite decimal implementation

**Classification:** Source-verified implementation.  
**Statement:** The high-range programs evaluate Decimal(N)**Decimal(str(exponent)) with configured decimal precision, then cast to int.  
**Hypotheses / scope:** Finite-precision numerical implementation.  
**Method and project relationship:** Static evaluation of `window_bound` and context precision 60 or 80.  
**Original sources:** [S04 — GBStep-Miller–Rabin-ten-9to18.py](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view), [S05 — GBStep-Miller–Rabin + gmpy2-ten-18toGoldbach.py](https://drive.google.com/file/d/1zxReAz5tXU6OhPlwDIWmyjgk0gV1T21R/view), [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view), [S16 — GBSTEP-BigUlti-Opti.py](https://drive.google.com/file/d/13C8E9eRTIUvL28qRbw4yL-fengl10Xwf/view).

### PR-076-025 — Miller–Rabin witnesses

**Classification:** Source-verified implementation.  
**Statement:** Source uses twelve small prime witness bases `(2,3,5,7,11,13,17,19,23,29,31,37)` and a small-prime trial prefilter.  
**Hypotheses / scope:** Integer arguments within source-declared primality backend scope.  
**Method and project relationship:** Inspect `WITNESSES`, `SMALL`/`_TINY`, and strong probable-prime loop.  
**Original sources:** [S04 — GBStep-Miller–Rabin-ten-9to18.py](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view), [S05 — GBStep-Miller–Rabin + gmpy2-ten-18toGoldbach.py](https://drive.google.com/file/d/1zxReAz5tXU6OhPlwDIWmyjgk0gV1T21R/view), [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view), [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view).

### PR-076-026 — MR regression compositeness

**Classification:** Independently verified finite arithmetic.  
**Statement:** 4033=37×109 and 4681=31×151, so both are composite.  
**Hypotheses / scope:** Two specifically named finite regression integers.  
**Method and project relationship:** Independent integer multiplication and trial-divisor primality.  
**Original sources:** [S04 — GBStep-Miller–Rabin-ten-9to18.py](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view), [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view).

### PR-076-027 — Optional GMP backend

**Classification:** Source-verified method.  
**Statement:** Several high-range variants select gmpy2 primality when available and a pure-Python Miller–Rabin fallback otherwise.  
**Hypotheses / scope:** Environment-dependent source route.  
**Method and project relationship:** Inspect backend assignment and initialization.  
**Original sources:** [S05 — GBStep-Miller–Rabin + gmpy2-ten-18toGoldbach.py](https://drive.google.com/file/d/1zxReAz5tXU6OhPlwDIWmyjgk0gV1T21R/view), [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view), [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view).

### PR-076-028 — Certifier second path

**Classification:** Source-verified implementation finding.  
**Statement:** The `certify_prime` conditional expression in GBStepCertifier.py reduces to `_mr_python(n)` for either Boolean value of HAVE_GMPY2. On installations using pure-Python search, recheck uses the same implementation.  
**Hypotheses / scope:** Specific function implementation.  
**Method and project relationship:** Evaluate the nested conditional expression for both values of HAVE_GMPY2.  
**Original sources:** [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view).

### PR-076-029 — High-range checkpointing

**Classification:** Source-verified method.  
**Statement:** Later high-range certifiers split windows into blocks, record hashes/samples, and expose restart/resume workflows.  
**Hypotheses / scope:** Finite scheduled runs and their metadata.  
**Method and project relationship:** Compare `certify_window`, `_finish_block`, `resume_from`, and `check_certificate` declarations.  
**Original sources:** [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view), [S09 — GB-Gemini-version2.py](https://drive.google.com/file/d/1iCrLKl8KhgsXWyUDGW0HCE29iDnR5a6h/view), [S16 — GBSTEP-BigUlti-Opti.py](https://drive.google.com/file/d/13C8E9eRTIUvL28qRbw4yL-fengl10Xwf/view).

### PR-076-030 — Sample certificate distinction

**Classification:** Source-verified method.  
**Statement:** Certificate payloads retain a sample of witnesses and a per-block commitment or summary; full individual witness replay uses the corresponding block recomputation path.  
**Hypotheses / scope:** Finite certifier output according to run settings.  
**Method and project relationship:** Inspect fields and recheck methods in certifier functions.  
**Original sources:** [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view), [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view).

### PR-076-031 — Lean output interface

**Classification:** Source-verified method.  
**Statement:** Certifier scripts expose `export_lean` to emit finite `(target,source-prime)` witness lists as Lean data.  
**Hypotheses / scope:** Finite enumerated targets.  
**Method and project relationship:** Static inspection of export declarations and output template.  
**Original sources:** [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view), [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view).

### PR-076-032 — Lean verification criterion

**Classification:** Universal exact conditional theorem.  
**Statement:** A finite list of targets with a verified prime p and verified prime t−p for each target certifies Goldbach representations for exactly the listed even targets.  
**Hypotheses / scope:** Every finite list meeting exact primality checks.  
**Method and project relationship:** For each entry construct a witness; use finite-set membership induction.  
**Original sources:** [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view), [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view).

### PR-076-033 — Probe budget interpretation

**Classification:** Source-verified domain observation.  
**Statement:** The first-match and bounded-window scripts scan a finite configured source-prime probe list; witness completeness for an input follows when every tested target receives a verified pair.  
**Hypotheses / scope:** Finite certified scan.  
**Method and project relationship:** Inspect `PROBES`, `_PROBES`, max count and successful-exhaustion conditions.  
**Original sources:** [S04 — GBStep-Miller–Rabin-ten-9to18.py](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view), [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view).

### PR-076-034 — Hardy–Littlewood series as search heuristic

**Classification:** Source-verified research method.  
**Statement:** The certifiers use a singular-series multiplier of the form 2*C2*∏_{p|t,p>2}(p−1)/(p−2) to select search radii.  
**Hypotheses / scope:** Finite algorithmic heuristic.  
**Method and project relationship:** Inspect `singular_series`, `band_delta`, and `rho`; use independent witness verification for certificate status.  
**Original sources:** [S06 — GBStepCertifier.py](https://drive.google.com/file/d/11_cxVbD8jA17Rowpd4I8-urNDkAH_oJA/view), [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view).

### PR-076-035 — Independent exhaustive finite Goldbach audit

**Classification:** Independently verified finite arithmetic.  
**Statement:** Every even E=6,8,…,4000 was checked by two independent methods (LPF cofactor and trial primality); every pair count and first witness agreed.  
**Hypotheses / scope:** 1,998 even targets; bounded arithmetic.  
**Method and project relationship:** For each E enumerate all odd L from 3 through E/2; compare LPF primality to trial divisor oracle.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S01 — GoldbachStepper1.py](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view).

### PR-076-036 — Independent LPF audit

**Classification:** Independently verified finite arithmetic.  
**Statement:** LPF computed by ascending-prime sieve agrees with independent trial division for n=2,…,10,000.  
**Hypotheses / scope:** 9,999 integers; bounded arithmetic.  
**Method and project relationship:** Cross-compare two independently written arithmetic procedures.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S13 — unit_procession_mk2.py](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view).

### PR-076-037 — Independently audited local paired rays

**Classification:** Independently verified finite arithmetic.  
**Statement:** For E=6,8,…,3000, odd p∈{3,5,7,11,13,17,19,23}, forbidden radius residues are ±E/2 modulo p, with cardinality one if p divides E/2 and two otherwise.  
**Hypotheses / scope:** Selected primes and finite targets.  
**Method and project relationship:** Direct modular comparisons for 1,498 targets and 8 prime stages.  
**Original sources:** [S04 — GBStep-Miller–Rabin-ten-9to18.py](https://drive.google.com/file/d/1OMb2LZNVbNfni2XNBYJXpBglzhpQUbYu/view), [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-038 — Universal minimal first-owner decomposition

**Classification:** Universal exact arithmetic.  
**Statement:** For each composite n≥4, the LPF first-owner p partitions the composite integers into disjoint p-owner fibers.  
**Hypotheses / scope:** All composite n≥4 and every finite restriction.  
**Method and project relationship:** Unique prime factorization yields unique smallest prime divisor.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S13 — unit_procession_mk2.py](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view).

### PR-076-039 — Goldbach witness transport relation

**Classification:** Universal exact arithmetic.  
**Statement:** For any two even targets E,E′, letting G(E) count odd unordered prime pairs, G(E′)−G(E)=new(E→E′)−lost(E→E′) under a common source identity map.  
**Hypotheses / scope:** Every pair of even E,E′≥6.  
**Method and project relationship:** Finite set difference identity |B|−|A|=|B\A|−|A\B| after embedding into common integer-source universe.  
**Original sources:** [S02 — GBStep-one-to-ten9.py](https://drive.google.com/file/d/12AyoH_lu0sJdo0VkGYwadEphO3MVNc4h/view), [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-040 — Project bridge: MUR/OMC

**Classification:** Proposed integration interface.  
**Statement:** Map `shape_defect(L)+shape_defect(U)` to physical ProperHit/first-owner/zero-fiber classifications and retain each exact E,L and partner U.  
**Hypotheses / scope:** Lean bridge with explicit physical carrier.  
**Method and project relationship:** Use the already derived defect-zero/prime-pair equivalence and endpoint-owner uniqueness.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S13 — unit_procession_mk2.py](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view).

### PR-076-041 — Project bridge: Track A and ET10

**Classification:** Proposed integration interface.  
**Statement:** Use finite window-certifier first witnesses as benchmark inputs to exact signed transport, retained-source turnover, and K_min scans.  
**Hypotheses / scope:** Finite certified witness populations and future analytic bound.  
**Method and project relationship:** Convert each recorded pair to (M,R), and match unit-coordinates and source orientation.  
**Original sources:** [S01 — GoldbachStepper1.py](https://drive.google.com/file/d/1VK8zG8Iiri6Gl1AXjlcRES7fGwgv8t6f/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view), [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-042 — Project bridge: Track B/C/BC

**Classification:** Proposed integration interface.  
**Statement:** Use lower LPF first owner, proper composite check and CRT paired residues to reconcile per-target capacity with the V69/V70 aligned Q* and shield populations.  
**Hypotheses / scope:** Exact set interface for new formal source.  
**Method and project relationship:** Join on physical (E,R,p,side) keys and preserve resonant and self-divisor cases.  
**Original sources:** [S07 — PrimeSteppingBignCertifyer.py](https://drive.google.com/file/d/1kdlYuaStYdjD--8396ggevRrBhZ0X2VQ/view), [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view).

### PR-076-043 — Project bridge: Track F

**Classification:** Proposed integration interface.  
**Statement:** Export exact source (LPF,cofactor,exponent depth) and compare against source-realized Exact Species and ESR signature placements.  
**Hypotheses / scope:** Universal definitions and finite test fixtures.  
**Method and project relationship:** Factorization reconstruction and typed record conversion.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S13 — unit_procession_mk2.py](https://drive.google.com/file/d/1KK8_G-xzOnH8UQ9Udv9VgdLk-fiyexF1/view).

### PR-076-044 — Dependency gate

**Classification:** Explicit mathematical objective.  
**Statement:** For Goldbach closure, derive an independent universally quantified positive lower margin on an actual physical carrier, and pass the inequality to the V69D strict-capacity consumer.  
**Hypotheses / scope:** All M≥3 after independent arithmetic certificate.  
**Method and project relationship:** Combine source-preserving geometric floors, prime-owner ceilings and signed CRT placement.  
**Original sources:** [S10 — GB-NewTests.py](https://drive.google.com/file/d/1plFvxLUcwP7SV1DPEvfuiZ11Y5THjdBj/view), [S08 — GBnewSevenPointTwo.py](https://drive.google.com/file/d/1UUKhmM0Vi2U5NpvaiAn4k7G-t_z0mQ6p/view).

## 6. Independent finite arithmetic audit

**Method:** A fresh pure-Python LPF sieve and an independently coded trial-division LPF/primality checker. Paired candidates are enumerated on every even target 6–4000; two paths agree on per-target witness counts and first representations. Local paired CRT rays are separately compared through E=3000 for eight odd prime stages. The Unit coordinate axis permutation, rational-power integer-root characterization, and named 4033/4681 composite regressions have their own checks. All high-range source scripts remain static inputs to this review.

| Check class | Exact independent checks |
|---|---:|
| `lpf_agreement` | 9,999 |
| `prime_cofactor_equivalence` | 9,999 |
| `composite_square_first_strike` | 8,770 |
| `composite_cofactor_lower_bound` | 8,770 |
| `pair_cofactor_trial_consistency` | 999,000 |
| `zero_defect_equivalence` | 999,000 |
| `nonnegative_defect` | 999,000 |
| `target_representation_count` | 1,998 |
| `first_witness_agreement` | 1,998 |
| `physical_carrier_size` | 1,998 |
| `paired_ray_collision_count` | 11,984 |
| `paired_modular_ray` | 59,920 |
| `exact_rational_power_floor` | 994 |
| `regression_composite_numbers` | 2 |
| `regression_composite_factors` | 2 |
| `plot_axis_permutation` | 2,999 |
| **TOTAL** | **3,116,433** |

**Failures:** 0. Details are in `Batch_076_Arithmetic_Audit.json`.

## 7. Recommended continuation batches

**Batch 077:** the five initial CRT/Goldbach CSVs, early numerical figures, versioned certifier evidence and 73-file historical metadata/JSONL group (manifest-first: group by dataset and streaming row schema, without loading hundreds of megabytes into RAM).

**Batch 078:** Initial Testing chatlog records, LPF/3D visualization provenance, and development ZIP manifest. Review quoted mathematical claims against direct source code and original data.

**Batch 079 onward:** Unorganized Downloads historical PDF/TXT/Lean, including copied research transcripts, early Lean postulates, formula changes, adversarial corrections and theorem-extraction; duplicate-crossmatch against LedgerLog and LedgerLog2 source hashes.

**Closure integration:** use exact LPF defect-zero and prime-square first-owner identities as Track F/BC bridges; use finite stepper witnesses as ET10/Track A transport regression fixtures; preserve finite certificates as auditable bounded numerical evidence. The independent V69 strict physical capacity margin remains the quantified arithmetic objective for all admissible M.

## 8. Custody and reproducibility

All source files remain read-only. This newly generated report, source registry, arithmetic audit and optional audit script are versioned project outputs. Record identifiers, original Drive links, byte counts, hashes and machine-readable source names are preserved. The source evaluation uses Python syntax parsing and arithmetic execution only within the independently authored local verifier. No research high-range script, Lean build, or source installation was invoked.
