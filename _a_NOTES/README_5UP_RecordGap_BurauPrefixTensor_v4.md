# 5UP Prime Gaps — Burau / PrefixCoset Species Tensor v4

**Checkpoint:** November 7, 2026  
**Scope:** prime-gap generator, its P/SQ/C Exact Species populations, local finite caps, TDM/Burau timing and a proposed higher-dimensional PrefixCoset coordinate tensor.  
**Source policy:** v3 is retained byte-for-byte as a separate file; v4 adds an importable companion and CLI. No Google Drive source has been modified. Python standard library only (3.10+).

## 0. Critical provenance correction

**Existing project mathematics:** quotient/residue PrefixCoset / modular waves and wave segments; TDM channel phases; `Step34_TDMBurauOperatorAndPairedPrefixWave_v1.lean` (`modularShear`, `weightedCyclicOperator_*`, `prefix_wave_shift_invariant`); `BurauMultiStrandBraidAndEnergy_v1.lean` (`burauAt`, `burauBraidWord`, Yang–Baxter and energy identities); `Step17_TDMBurauFlickerAndEnergyBridge_v1.lean`; `ArithmeticPulsePrimeSquareGenerator.lean`, `PrimeSquareGeneratingFunction_SQA.lean`, `CanonicalRS2C3.lean`, `ExactSpeciesGlobalFactorization.lean` and `Step57B_TDMBurauTimingAndImmediateGapBirth_v1.lean`.

**New proposal introduced in this conversation:** interpreting a major completed Prefix/Coset grid as an **n-adic tensor**, with tensor axes `(wave segment, physical offset, prime source, prime-power depth)` and transitions between factorial, primorial, Squariorial and Cubeorial anchors. Here *n-adic tensor* is a **proposed project name/data model**; it has not been declared as a kernel-established mathematical category or compiled theorem. The script implements a sparse finite version and proves several checks in Python; the relation to an eventual Lean type is a further formalization task.

The existing **Burau operator** and the proposed **PrefixCoset tensor** are kept distinct. A literal Kronecker product of the local Burau matrix with the 3-channel identity is also supplied and tested.

## 1. Mathematical objects and exact identities

Let `n` be an odd candidate coordinate and `B` a finite physical endpoint. Write its full prime factorization as `∏ p^{e_p}`. Canonical RSC uses

\[
n=R(n)S(n)^2C(n)^3,\qquad
\Omega(n)=\Omega(R)+2\Omega(S)+3\Omega(C).
\]

The **six nonzero local labels** in Lean are `PA` (`e=1`), `SQA` (`e=2`), `SQB` (even `e>=4`), `CA` (`e=3`), `SQA_CA` (`e=5`) and `SQB_CA` (odd `e>=7`). `ZERO` marks the absent source. The 13 **global** families are:

`PA, PB, SQA, SQB, SQSQ, CA, SQA_CA, SQB_CA, CC, P_SQ, P_C, SQ_C, P_SQ_C`.

The global label uses the disjoint **source-type family** of each local prime exponent. A single `p^5` is one cube-bearing local source with one **absorbed square depth** in canonical RSC; it does not create an independent SQ-type prime source. For instance, `3^5*5` is `P_C` globally and has indexed RSC with `P_k=1,SQ_j=1,C_l=1,shared_s=1`. The two classifications are recorded separately. This choice reproduces the previously verified `E=30030` species split.

For every interval `I=[A,B]` on odd coordinates, exact global counts satisfy

\[
|I_{\mathrm{odd}}|=N_{PA}(I)+\sum_{\sigma\ne PA}N_\sigma(I).
\]

### 1.1 Hard species minima (odd carrier)

| Species | Minimum possible odd integer |
|---|---:|
| PB | `3*5 = 15` |
| SQA | `3^2 = 9` |
| SQB | `3^4 = 81` |
| SQSQ | `3^2*5^2 = 225` |
| CA | `3^3 = 27` |
| SQA_CA | `3^5 = 243` |
| SQB_CA | `3^7 = 2187` |
| CC | `3^3*5^3 = 3375` |
| P_SQ | `3^2*5 = 45` |
| P_C | `3^3*5 = 135` |
| SQ_C | `3^3*5^2 = 675` |
| P_SQ_C | `3^3*5^2*7 = 4725` |

Every nonunit `n<B` must satisfy `p^e<=n<B` for each individual generator, and `Ω(n)<=⌊log_3(B-1)⌋` for odd `n`.

For pure `P-k` (exactly `k` distinct exponent-one roots):

\[
m_{P-k}^{\mathrm{odd}}=3\cdot 5\cdots p_{k+1}.
\]

At most one distinct prime divisor of any `n` exceeds `√n`. Hence a **necessary condition** for `P-k`, `k>=2`, is at least `k-1` distinct small prime-divisor roots `q<=√n`, plus **no prime square divisor**. Counting this predicate on physical slots gives the implemented rigorous upper bound `U_{P-k}`. When `B<m_{P-k}`, it yields exactly zero. This is a finite-root sieve bound, independent of a full remaining-cofactor factorization.

### 1.2 Exact local SQ/C caps using prime-power pulses

At physical coordinate `n`, read the local exponent of every prime `q<=√B` for which `q²<=n`. This sees all potential repeated-root sources. Define masks `S_even`, `C_odd`, `SS`, `CC`, `SC` for the predicates:

- at least one **even exponent >=2** at an odd prime;
- at least one **odd exponent >=3** at an odd prime;
- at least two distinct even-exponent sources;
- at least two distinct odd-exponent >=3 sources;
- at least one source of each of the preceding types, with distinct primes.

Together with the hard species minima, these produce upper counts:

\[
N_{SQSQ}\le|SS|,\quad N_{CC}\le|CC|,\quad
N_{P/SQ}\le|S_{even}|,\quad N_{P/C}\le|C_{odd}|,
\]
\[
N_{SQ/C}\le|SC|,\quad N_{P/SQ/C}\le|SC|.
\]

Pure odd prime-square and prime-cube source positions are **exactly** enumerable from `p^2` and `p^3`. The narrower SQB, shared fifth-power and odd >=7 pure-power populations are likewise exact generator enumerations. Different class upper bounds can overlap; they are individually rigorous but their sum need not be tight. No composite is counted twice in the *exact* 13-species partition.

**Computational scope:** the finite necessary-condition scan visits prime roots through `√B`. It is a valid exact finite algorithm, and the resulting cap may be as strong as complete primality screening on the interval. It is not yet a uniform number-theoretic bound on prime gaps at arbitrary scale that avoids such screening.

## 2. Species-resolved maximal-gap budget

At initial cutoff `Q`, let `R_Q(I)` be the odd physical coordinates in `I` which survive the **proper** small-root tests `q<=Q`. For every larger prime root `q>Q`, let `H_q(I)` be the positions in `R_Q` where `q|n` and `q^2<=n`. The finite raw future-strike upper count is

\[
T_Q(I)=\sum_{q>Q}|H_q(I)|,\qquad
B_Q(I)=\big|\bigcup_{q>Q}H_q(I)\big|\le T_Q(I).
\]

The exact finite identity after the full square-root horizon is

\[
N_{PA}(R_Q)=|R_Q|-B_Q\ \ge\ |R_Q|-T_Q.
\]

When `|R_Q|>T_Q`, the remaining interval contains a prime. The code reports the exact eventual union **for audit** and separately reports the raw `T_Q` valid without prime testing at candidate coordinates. It preserves every prime-self endpoint by requiring `q^2<=n` for an allowed composite-owner hit. In a known gap interior `R_Q=B_Q` and raw `T_Q>=R_Q`; this is a consistent, useful negative test.

For MUR target `E=2M`, each odd lower coordinate `L<M` maps to upper `U=E-L`. Let `Ubit` and `Lbit` be the exact prime bits. Their AND count is

\[
\#PP=\operatorname{popcount}(Ubit\ \&\ Lbit).
\]

After restricting to `Ubit=1`, the lower species partition gives

\[
\#U=\#PP+\sum_{\sigma\ne PA}N_{\sigma\mid U\text{ prime}}.
\]

This is the bitwise matching relation. `R_Q/T_Q` on the upper-prime filtered carrier supplies an independent *finite sufficient* one-pair certificate.

## 3. PrefixCoset major tensor: proposed model

For each chosen integer anchor period `A`, the physical coordinate is

\[
n=jA+r,\qquad 0\le r<A.
\]

The proposed **sparse tensor** has indices

\[
\mathscr T_{j,i,q,e}=[q^e\mid n_i],\quad e=1,2,3,4,5,
\]

where `i` indexes actual odd physical positions. This is **not** a new independently additive sieve: the `q^3` mask is nested inside `q^2`, itself inside `q`. Species and first-owner ledgers retain distinct roots and eliminate overlap in their own disjoint partitions.

`v3.pseudo_prime_products(N,N)` supplies these numeric-cutoff anchor conventions:

\[
\begin{aligned}
A_P(N)&=\prod_{p\le N}p,\\
A_{SQ}(N)&=A_P(N)\prod_{p^2\le N}p^2,\\
A_C(N)&=A_{SQ}(N)\prod_{p^3\le N}p^3.
\end{aligned}
\]

`A_F(N)=N!` and the least-common-prime-power period are additional modes. **At numeric stage 10:** `primorial=210`, `squariorial=7560`, `cubeorial=60480`.

A source `q^e` is locked across adjacent full wave segments if `q^e|A`. More generally the exact universal phase-return period in segment index `j` is

\[
\boxed{P_{q,e}(A)=\frac{q^e}{\gcd(q^e,A)}.}
\]

This gives a precise interpretation of the **higher rough flicker**: roots with `q^e∤A` rotate through phase as `j` advances. A fixed prime root `q` coprime to `A` has raw first-depth cycle length `q` wave segments; its square and cube channels have lengths `q²` and `q³`, respectively. The code reports carried quotient/residue states and a per-root return-period table. Its inter-segment flicker comparator only compares identical physical residue coordinates observed in both segments.

The tensor is a **coordinate and state data structure**. To establish further kernel theorems about tensor operators, source independence, and the next-P(n+1) boundary, those assertions require their own statements and Lean proofs.

## 4. Exact Burau action and its tensor extension

The existing Lean `BurauMultiStrandBraidAndEnergy_v1.lean` local action on step triple `(a,b,c)` is

\[
\beta_t(a,b,c)=(a+b,-tb,tb+c),\quad
B_t=\begin{pmatrix}1&1&0\\0&-t&0\\0&t&1\end{pmatrix}.
\]

It preserves `a+b+c`. The v4 script implements this exact integer-evaluated local transformation and arbitrary braid words of adjacent triple moves. The new channel extension is the literal Kronecker product `B_t\otimes I_3` for channel labels `P,SQ,C`. Its matrix is recorded in the output. With `t!=0` it is invertible over `ℚ`, and the tested local braid relation holds for several integer `t` values. It acts linearly on gap-step signals. The nonlinear Boolean union/intersection of root strikes is held in the **separate occupancy tensor**; those two representations are not conflated.

The code also computes the quadratic energy `Σd_i²` before and after any specified word. A general braid word can change this energy in either direction; sign/monotonicity statements require the explicit geometric crossing hypotheses of the relevant Lean energy theorem. A transformed signed step is not automatically the gap between consecutive primes.

## 5. Generating functions

**Prime-source generating function:** a *multiplicative* marked Dirichlet polynomial, truncated at `n<=B`:

\[
\mathcal D_B(s,\mathbf u)=\left.\prod_{p\le B}
\left(1+u_{P,p}p^{-s}+u_{SQ-A,p}p^{-2s}+u_{SQ-B,p}\sum_{b\ge2}p^{-2bs}
+u_{C-A,p}p^{-3s}+u_{SC-A,p}p^{-5s}+u_{SC-B,p}\sum_{b\ge2}p^{-(2b+3)s}\right)\right|_{n\le B}.
\]

All source terms carry their *prime-local* marker. Multiplication uses `[p^e][q^f]=[p^e q^f]`; **it is not** the additive operation `z^(p^e)*z^(q^f)=z^(p^e+q^f)`. The unique term indexed by integer `n` yields its exact global class and indexed RSC coefficient. `--gf-limit 300` materializes the entire odd Dirichlet polynomial up to 300 and validates one coefficient per odd integer including 1.

**Physical-position species polynomial:** on an odd lattice `n_i=A_odd+2i`,

\[
\mathcal S_I(z;\mathbf u)=\sum_i z^i\sum_{\sigma\in\mathrm{13}}u_\sigma\mathbf1_{\sigma(n_i)},
\qquad\mathcal P_I(z)=\sum_{i:\ n_i\text{ prime}}z^i.
\]

Its coefficients are stored as sparse exponent arrays per species, preserving location rather than only total count. The *consecutive-prime gap* polynomial is

\[
\mathcal G_I(y)=\sum_{a,b\in I,\ \mathrm{consecutive\ primes}}y^{b-a},
\]

and the odd-interior zero-run polynomial is

\[
\mathcal Z_I(w)=\sum_{a,b\in I,\ \mathrm{consecutive\ odd\ primes}}w^{(b-a)/2-1}.
\]

These are distinct from the multiplicative species Dirichlet series. They are the bridge from occupancy to timing and from timing to Burau step vectors.

## 6. Verified finite examples

**Gap 52**: `19609 -> 19661`. Both endpoints included in the analysis `--window-start 19609 --window-length 53`: `G_I(y)=y^52`, `Z_I(w)=w^25`. The prime-11 finite union-bound count gives `R_11=10`, `T_11=8`, and a certified minimum of 2 primes in that closed interval (the two endpoints).

**Gap 282**: `436273009 -> 436273291`. Its interior consists of **140 odd composites**, classified into 112 pure P-B, 23 P/SQ, and 5 P/C. In the record-interior sample from the one-billion scan, cutoff 37 gives `R_37=43`, raw `T_37=52`, and exact 43 distinct future composite positions. Thus all 43 initial survivors are ultimately owned; the proposed gap's interior remains composite throughout.

**MUR E=30030**: 7,506 aligned odd slots per half, 1,754 lower primes, 1,492 reflected upper primes, **905** matching pairs. The upper-prime-conditioned lower ledger has 905 PA, 563 PB, 13 SQA, 2 CA, and 9 P/SQ; these total 1,492. On this aligned upper-prime carrier `R_7=1492`, raw `T_7=606`, certifying at least **886** pairs; the exact future union is 587, yielding 905. All global 13-class counts agree with the established E=30030 ledger.

The regression suite includes 11 tests and validates the 13-class partition, source-sharing, finite caps, recorded prime gaps, MUR conservation, finite Dirichlet coefficients, major-grid quotient/remainder, phase-clock transport, literal tensor matrix action and the adjacent Burau braid relation.

## 7. Local installation

Keep **both** Python files side by side:

```bash
python3 test_5UP_RecordGap_BurauPrefixTensor_v4.py
python3 test_5UP_RecordGap_SpeciesMUR_v3.py
```

No extra Python libraries are required. The v3 CLI remains available separately.

### A. Reuse the existing one-billion results without resieving

From the directory containing `gap_phase_1b_37/`:

```bash
python3 5UP_RecordGap_BurauPrefixTensor_v4.py \
  --from-scan-dir gap_phase_1b_37 \
  --event-limit 5 \
  --cutoff 37 --stage 10 --anchor cubeorial \
  --gf-limit 300 \
  --output-dir gap_1b_burau_tensor_v4
```

The event mode checks the **five latest new-record interiors** in the known scan. The five exact audits run within the standard unsigned-64-bit range and do not redo the 1,000,000,000 segmented sieve. `--event-limit` changes the number of recorded events to analyze.

### B. Run the actual P(n+1) generator with the new timing output

```bash
python3 5UP_RecordGap_BurauPrefixTensor_v4.py \
  --next-prime-from 19609 \
  --next-prime-from 31397 \
  --next-prime-from 436273009 \
  --search-max-offset 1000 \
  --stage 10 --anchor cubeorial \
  --output-dir gap_nextprime_burau_v4
```

### C. Compare full lower/upper species, matched bits and R_Q/T_Q

```bash
python3 5UP_RecordGap_BurauPrefixTensor_v4.py \
  --even 30030 --cutoff 7 \
  --output-dir gap_mur_species_v4
```

### D. Physical gap timing and tensor crossings

```bash
python3 5UP_RecordGap_BurauPrefixTensor_v4.py \
  --window-start 19609 --window-length 53 \
  --cutoff 11 --stage 10 --anchor primorial \
  --gf-limit 300 --full-phase \
  --output-dir gap52_tensor_v4
```

### E. Anchor choices

Use `--anchor primorial|squariorial|cubeorial|factorial|lcm_power`; change `--stage` (numeric range 2–15). `--phase-cutoff` controls roots shown in the **sparse** tensor; `--cutoff` controls early owner rows in the certified `R_Q/T_Q` finite budget. The cap generator independently uses the **full finite square-root horizon**, which should not be confused with the tensor's small feature cutoff.

**Guardrails:** `--window-start` requires `--window-length`; the exact finite source scan rejects endpoints beyond the supplied `--max-factor-root` (`sqrt(B)`), and exact primality in v3 is restricted to unsigned 64-bit integers. The proposed tensor limits materialized odd positions to `--max-tensor-slots` (default 4000). Large factorial, Squariorial and Cubeorial anchors are stored as arbitrary-precision integer periods without expanding all their residues. No new uniform prime-gap upper bound or universal MUR intersection theorem is asserted by a finite run.

## 8. Files and next Lean handoff

- `5UP_RecordGap_BurauPrefixTensor_v4.py`: extended executable, local caps, generated functions, phase-period tensor and Burau operator.
- `5UP_RecordGap_SpeciesMUR_Integrated_v3.py`: original backward-compatible gap generator.
- `test_5UP_RecordGap_BurauPrefixTensor_v4.py`: new regression tests.
- `5UP_BurauSpecies_Functions_and_Generators_v4.json`: machine-readable function and formula specification.
- `5UP_BurauPrefixTensor_v4_demo/`: bounded reproducible result files.

Lean integration targets: a new data structure `MajorPrefixCosetState` (new proposal), an exact quotient/remainder transport compatibility lemma with Step34, finite species-capacity inclusion theorems, `P_{q,e}(A)` phase period, a source-indexed Boolean occupancy/first-owner conservation lemma, and a separate compatibility bridge from the new channel tensor to the existing reduced Burau braid action. Preserve existing kernel modules and compile each new statement independently without `sorry`, `decide`, `native_decide` or new axioms.
