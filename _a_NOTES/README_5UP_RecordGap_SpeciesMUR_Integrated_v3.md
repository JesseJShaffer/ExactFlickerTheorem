# 5UP maximal prime-gap generator v3 — P/SQ/C, RSC horizons, and MUR bitwise matching

**Date:** 2026-11-07  
**Delivery:** `5UP_RecordGap_SpeciesMUR_Integrated_v3.py` (Python 3.10+, standard library) and `test_5UP_RecordGap_SpeciesMUR_v3.py`.

## 1. Scope and relationship to the Lean kernels

v3 preserves the **85 strict prime-gap records, 22 historical repetitions, segmented scan, sampled ordinary controls, low-prime phase scores, and Catalan weights** from `5UP_RecordGap_PhaseSelector_Study_v1.py`. The v1 program is incorporated directly: no separate import or file dependency is required. v3 adds a distinct source-indexed RSC / prime-power timing analysis, a forward next-prime generator, exact local gap counts, and a physically synchronized MUR Boolean operation.

Source concepts directly inspected in the NewKernel `ES_Zeros` Lean files include:

- `ArithmeticPulsePrimeSquareGenerator.lean`: P(n+1) first-survivor pulses; `SQA` generator; general pure-exponent generator; canonical `PA`, `SQA`, `CA`, `SQB`, `SQA_CA`, `SQB_CA` local species.
- `PrimeSquareGeneratingFunction_SQA.lean`: SQ-A prime-square backbone; prime-square generator and exponent structure.
- `ExactSpeciesGlobalFactorization.lean`, `CanonicalRS2C3.lean`: canonical indexed global `R S² C³` decomposition.
- `Step17_TDMBurauFlickerAndEnergyBridge_v1.lean`, `Step23_ExactSpeciesAndGapBridge_v1.lean`, `Step34_TDMBurauOperatorAndPairedPrefixWave_v1.lean`: species/gap and timing bridge context.

The local program does not modify the Lean kernel or claim a Lean build.

## 2. Equations implemented

For a positive integer x and distinct prime sources q, the unique valuation profile e_q defines

\[
x=R(x)S(x)^2C(x)^3,\qquad
\Omega(x)=k+2D+3\ell,
\]

where `k=P_k` counts exponent-1 prime sources, `j=SQ_j` counts sources contributing a square power, `ell=C_l` counts sources contributing a cube, and `D=square_depth` sums the *square backbone exponents*. Distinct source sharing is recorded as `s`. Therefore `D` (rather than simply `j`) is necessary for SQ-B exponent depths. For example `p^4` contributes `SQ_j=1` and `D=2`; `p^5` contributes `SQ_j=1`, `C_l=1`, `s=1`, `D=1`.

For every `x<=B`, each prime source q with q^e | x satisfies q^e<=B. For odd x, `Omega(x)<= floor(log_3 B)`; generally `Omega(x)<=floor(log_2 B)`. All integer powers and roots are computed exactly, avoiding float rounding. For a local indexed family `(k,j,ell,s)` its minimum feasible odd integer with distinct source contributors is computed from the minimum exponent multiset

\[
\{5\}^s \cup \{3\}^{\ell-s}\cup\{2\}^{j-s}\cup\{1\}^k,
\]

assigned in descending order to the increasing sequence of odd primes, starting 3,5,7,... . An observed integer in that family is at least this universal minimum. **A necessary species onset and an exact finite species count are different quantities.** The script supplies both, with the count obtained from exact factorization of the finite carrier.

### Three generator chains

On the same finite integer interval, raw divisor masks for q, q², q³, q⁴, q⁵ are computed separately. The raw masks are nested, and a divisibility hit in q² is *already* a hit in q. The script also reports the canonical *local exponent* populations independently:

- `SQA`: exact valuation e_q=2;
- `CA`: exact valuation e_q=3;
- `SQB`: even valuation e_q>=4;
- `SQA_CA` / `SQB_CA`: odd valuation e_q>=5, sharing a source.

Different q can contribute simultaneously to an integer; its canonical global RSC label retains that information. Raw prime-power masks refine timing/valuation and never cause additional distinct first-owner subtractions.

A separate optional `--pseudo-products-up-to B` reports the **explicit numeric-cutoff convention**

\[
P(B)=\prod_{q\le B}q,\quad
SQ(B)=P(B)\prod_{q^2\le B}q^2,\quad
C(B)=SQ(B)\prod_{q^3\le B}q^3,
\]

subject to `q<=--root-cutoff`; source truncation is marked in the output. For B=10 and root-cutoff>=7, `P=210`, `SQ=7560`, `C=60480`. This is a parameterized research convention matching the user's requested products, rather than a statement that the Lean kernel defines these names in exactly this way.

### Exact MUR gap matching

Let E=2M and choose a physical odd lower-complement window `3<=L<M`. The reflected upper position is `U=E-L>M`. Construct two bitsets on the **same L coordinates**:

\[
\mathsf{Upper}[L]=[U\text{ is prime}],\qquad
\mathsf{Lower}[L]=[L\text{ is prime}].
\]

A valid Goldbach pair is *exactly* an aligned 1-bit in

\[
\mathsf{Match}=\mathsf{Upper}\ \&\ \mathsf{Lower}.
\]

The four Boolean cells `PP`, `PC`, `CP`, `CC` form an exact partition. The upper-prime budget is

\[
|\mathsf{Upper}| = |\mathsf{Upper}\&\neg\mathsf{Lower}|+|\mathsf{Match}|.
\]

**The required one-bit condition is one upper prime whose *reflected complement is also prime*.** An upper prime alone can have a composite complement.

### Finite owner-tail capacity certificate (requires no lower primality testing)

Let `R_Q` be upper-prime bit positions whose lower complements are clear of **proper** prime-divisor strikes through q<=Q. For future prime owners q>Q, define

\[
T_Q = \sum_{\substack{q>Q\\ q\text{ prime}\\q^2\le L_{\max}}}
\#\{L\in R_Q: q\mid L,\ q^2\le L\}.
\]

If a lower complement remains composite after screening through Q, its least prime factor q is greater than Q and satisfies q²<=L; hence its position contributes to this *raw union bound*. Thus

\[
\boxed{\#\text{valid matched pairs}\ \ge\ \max(0,|R_Q|-T_Q).}
\]

In particular, `|R_Q|>T_Q` is an exact sufficient one-bit certificate. The bound uses known **upper-prime bits** plus modular divisibility of lower integers; no lower-primality mask is an input to the capacity calculation. The program also separately checks the actual lower-prime mask to audit the certificate. This is a finite carrier theorem, not a uniform bound across all E.

#### Verified finite examples

| Even E | Full upper P | Actual blocked P/C | Actual pairs P/P | Stage | R_Q | Raw future owner upper cap | Guaranteed minimum pairs |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2688 | 172 | 84 | 88 | 3 | 172 | 97 | 75 |
| 2688 | 172 | 84 | 88 | 5 | 127 | 39 | 88 |
| 30030 | 1492 | 587 | 905 | 3 | 1492 | 606 | 886 |
| 30030 | 1492 | 587 | 905 | 19 | 1328 | 423 | 905 |

For the *known* consecutive-prime gap `436273009 -> 436273291`, choose E=872546300 and the lower physical window around the first prime with half-width 250. The script finds three aligned prime pairs. At prime cutoff Q=7, the owner cap reads `|R_7|=7`, `T_7=6`, and certifies at least **one pair** without lower-primality tests. This known-gap-to-even mapping is a calibration example; it starts from a known pair of primes.

## 3. Commands for your ES_Zeros Python workspace

Put the `.py` files together, for example at

`~/Github/Lean/ES_Zeros/Python/5UP_RecordGap_PhaseSelector_LocalStudy_v1/`

Run regressions:

```bash
python3 test_5UP_RecordGap_SpeciesMUR_v3.py
```

### A. Reuse your existing 1-billion scan (recommended first)

Replace the path after `--from-scan-dir` if you placed the billion scan elsewhere. It must contain `scan_analysis.json` and `scan_matched_controls.csv`.

```bash
python3 5UP_RecordGap_SpeciesMUR_Integrated_v3.py \
  --from-scan-dir gap_phase_1b_37 \
  --control-samples 100 \
  --root-cutoff 97 \
  --output-dir gap_phase_1b_species_P_SQ_C
```

The program reads the saved 1-billion **event list and control sample**. It does not redo 50,847,534 prime enumerations. The `--root-cutoff` pertains to the *new timing-chain audit* and can exceed the cutoff used in the original scan; the original scan's own cutoff remains recorded.

### B. Exact next-prime generator, record-gap species and window

```bash
python3 5UP_RecordGap_SpeciesMUR_Integrated_v3.py \
  --next-prime-from 19609 \
  --next-prime-from 31397 \
  --next-prime-from 436273009 \
  --search-max-offset 1000 \
  --prior-record 250 \
  --window-start 436272000 \
  --window-length 2000 \
  --root-cutoff 97 \
  --output-dir gap_gapgenerator_species_3
```

The forward prime generator uses deterministic Miller–Rabin for unsigned 64-bit integers. The strict record verdict uses the provided `--prior-record` and the actual first-survivor offset. If no prime is found inside the supplied search window, the result is marked `complete_at_requested_horizon=false`; the composite window is still checked.

### C. Exact MUR bitwise test, full lower carrier

```bash
python3 5UP_RecordGap_SpeciesMUR_Integrated_v3.py \
  --even 2688 \
  --even 30030 \
  --root-cutoff 97 \
  --include-masks \
  --output-dir mur_bitwise_full_examples
```

Outputs `mur_bitwise_matches.json`, including Boolean bitmasks in hexadecimal, four-way cardinality partition, blocked-lower Exact Species and first-owner counts, and independent owner-tail capacities.

### D. MUR at a large even target, restricted physical carrier

```bash
python3 5UP_RecordGap_SpeciesMUR_Integrated_v3.py \
  --even 872546300 \
  --mur-lower-start 436272759 \
  --mur-lower-max 436273149 \
  --root-cutoff 97 \
  --output-dir mur_record_282_gap
```

For arbitrary E near 10^9, always limit the lower physical carrier; an unrestricted half-interval would have hundreds of millions of candidate slots. The script refuses a carrier exceeding `--mur-max-slots` (default 100,000) instead of allocating it.

### E. Known record-gap endpoints as paired MUR examples

```bash
python3 5UP_RecordGap_SpeciesMUR_Integrated_v3.py \
  --record-mur \
  --record-mur-max-start 1000000000 \
  --record-mur-limit 5 \
  --record-mur-width 250 \
  --root-cutoff 97 \
  --output-dir mur_record_gap_bridge
```

This uses E=2p+g for known consecutive primes p and p+g, and checks the reflected Boolean intersection near L=p.

### F. Finite pseudo-prime products, numeric cutoff 10

```bash
python3 5UP_RecordGap_SpeciesMUR_Integrated_v3.py \
  --pseudo-products-up-to 10 \
  --root-cutoff 97 \
  --output-dir three_source_products
```

### G. Historical records together with new source-depth audit

```bash
python3 5UP_RecordGap_SpeciesMUR_Integrated_v3.py \
  --records \
  --root-cutoff 97 \
  --output-dir records_85_pseudo_timing
```

Historical records much larger than 64-bit retain exact modular-power timing masks and mathematical onset ceilings; complete integer factorization is marked as unavailable for those events. Set `--max-factor-root` according to your local budget; no code creates a proof from an unverified factorization.

## 4. Output schema and scope

- `published_records_species_three_chains.json/csv`, `new_scan_species_three_chains.json/csv`, `imported_scan_species_three_chains.json/csv`: canonical local species, LPF first-owner counts, odd interior coordinate count, power2/3 raw masks and exact local valuation species.
- `pn1_forward_species_generator.json`: generated next primes, gap sizes and interior RSC audit.
- `exact_local_gap_species_window.json`: *actual* prime count, finite internal maximal gap and witnesses, local species count, rough survivor count, rough composite count, and the exact `rough=prime+composite` partition.
- `mur_bitwise_matches.json`: physical Boolean upper/lower reflection, unique lower owners, and finite owner cap sufficient certificates.
- `record_gap_mur_matches.json`: retrofitted known gap endpoints in MUR midpoint geometry.
- `three_pseudo_prime_generator_products.json`: finite stage product conventions.
- `summary.json`: mode inventory and execution summaries.

**Research distinction.** The strict constraints `q^e<=B`, profile minimum births, SQ/C valuations and exact finite counts remove impossible local species and measure actual gap structure. A uniform prime-gap upper bound additionally requires an inequality forcing a prime survivor in *every* interval of the proposed length. Likewise, for arbitrary E, a uniform MUR closure needs an independently established inequality `|R_Q|>T_Q` or a stronger species-based owner cap. v3 exposes the exact Boolean target and finite certificates to support that work.

## 5. Regression status

The local test suite completed 8 tests successfully, including canonical RSC for every integer 2..999, nested pseudo-prime powers, pure stage products, P(n+1) 52/72/282, finite local window gap 282, and exact MUR counts for E=2688/30030. The imported 1-billion cutoff-37 dataset also completed as a smoke test: 42 events, full exact factorization of all 42, plus a sampled ordinary-control audit.
