from pathlib import Path
import csv,collections,statistics,math,json,hashlib,zipfile
D=Path(__file__).resolve().parent

def load(name):
 with (D/name).open(newline='',encoding='utf-8') as f:return list(csv.DictReader(f))
def get(rows,q,j,fam='POOLED'):return next(r for r in rows if r['family']==fam and int(r['q'])==q and r['fraction']==f'{j}/{q}')
glob=load('global_fraction_capacity_summary.csv')
heter=load('residual_phase_effect_summary.csv')
res=load('resonance_capacity_normalization.csv')
shadow=load('selected_11_13_shadow_examples.csv')

header='''# 5UP / Exact PA–PA — mod-210/420 capacity-matched fractional-angle test

**Research checkpoint:** November 23, 2026. **Domain:** all E02 and E08 even families with 1,000,000 < E <= 10,000,000. **Prime contract:** both endpoints actually prime; no Chen-2, no partial-screen survivors. **Kernel changes:** none.

## What was actually tested

The experiment contains 1,500,000 distinct even targets (750,000 E02 and 750,000 E08). For every E=2M we used the four 5th fractions `jM/5` (j=1..4) and the six 7th fractions `jM/7` (j=1..6) on the physical lower prime p. The corresponding radius is `r=M-p`. Each comparison was reconstructed from the earlier exact prime-first-hit surveys and independently screened with an ordinary full prime bitmap. The corrected physical window computation was performed directly, not inferred from first-hit ranks.

Holding `E mod 210` fixed gives 35 relevant lanes (E mod 6 = 2); retaining the E02/E08 distinction gives 70 `E mod 420` classes. The first result is a 700-row family/phase/fraction comparison. However `E mod 420` alone **does not fix a fractional landmark's position relative to the mod-210 grid**.

Let the 210-period grid coordinate be `p`, and set `x_{q,j}(E)=jM/q`. Under `E -> E+420`, M grows by 210 and x grows by 210j/q: a shift of 42j for fifths, or 30j for sevenths. The return period in E is therefore `420q`: 2100 for fifths and 2940 for sevenths. Both phases return together at 14700. The lifted 4340-row register retains all five or seven fractional subphases. These are exact integer modular statements.

Three distinct statistical lenses are reported in separate columns:
1. Fixed physical windows of +/-25 or +/-50 lower-prime integer positions: actual PA–PA hits, mod-210 eligible positions, and prime lower sources, with different denominators retained.
2. **Exactly eight and sixteen nearest mod-210-eligible positions** in each window: number of true PA–PA pairs and the proportion of targets with at least one. Every fractional point gets exactly the same number of permitted positions.
3. First successful PA–PA pair: physical distance, exact candidate-prime rank, and rank among mod-210-eligible positions. The first-hit rank is not interchangeable with all-pair occupancy.

## Main results

### Resonance is mostly an admissible-capacity effect

At the first fractional positions:

| Condition | PA–PA hits per target, +/-25 | mod-210 eligible positions | PA–PA per eligible position |
|---|---:|---:|---:|
'''

for q in (5,7):
 for flag in (1,0):
  r=next(x for x in res if int(x['q'])==q and x['fraction']==f'1/{q}' and int(x['q_divides_E'])==flag)
  header+=f"| {q}{' divides' if flag else ' does not divide'} E | {float(r['mean_hits_pm25']):.4f} | {float(r['mean_eligible_pm25']):.4f} | {float(r['PA_PA_per_mod210_eligible_pct']):.3f}% |\n"
header+='''
Those normalized rates are close. The raw increase in Goldbach hits in resonance classes is principally driven by having more permitted places in the clipped physical interval. A mod-210 phase can *reallocate* the positions even while leaving the first-prime-pair success density approximately unchanged.

### Equal-modular-capacity comparison

The following is the percentage of targets that have **at least one true PA–PA pair among the eight nearest mod-210-eligible slots**, without scanning additional slots:

| q and fraction | E02 | E08 | Both pooled |
|---|---:|---:|---:|
'''
for q in (5,7):
 for j in range(1,q):
  a,b,c=(get(glob,q,j,fam) for fam in ('E02','E08','POOLED'))
  header+=f"| {j}/{q} | {float(a['any_PA_PA_among_first8_eligible_pct']):.3f}% | {float(b['any_PA_PA_among_first8_eligible_pct']):.3f}% | {float(c['any_PA_PA_among_first8_eligible_pct']):.3f}% |\n"
header+='''
The smaller lower-prime fractions have a consistent first-eight-eligible-slot advantage. Across 70 fixed E-mod-420 cells, `1/5` is the best of four fifths in **all 70** by this criterion. Among the sevenths, `1/7` is best in 52 cells, `2/7` in 7, `3/7` in 11. This is not a contradiction with the earlier prime-source-trial study, where fractions nearer the midpoint generally need fewer *prime-source* trials: one measure holds the number of modularly eligible integer positions fixed, the other holds the prime-source search population fixed.

### Additional seventh-fraction shadow: 13 and 11

The striking residual-phase variation is specific to `1/7` and `3/7`, **not** all sevenths. For the q=7 fractional-ray return `E -> E+2940`, with M -> M+1470, retain a fixed offset by translating the lower integer address p -> p+210j. Then its complementary upper endpoint moves by

`(E+2940)-(p+210j) - (E-p) = 210(14-j)`.

For j=1, the increment is 2730, divisible by 13. For j=3, the increment is 2310, divisible by 11. Thus upper-endpoint residues modulo 13 and 11, respectively, are exactly **frozen** along these rays. A slot with upper endpoint divisible by the frozen prime is never PA–PA at these scales. In the fifths, the analogous factor is `10-j`, where j=1..4; all its primes already lie in {2,3,5,7}, so this specific *new-prime* shadow does not arise.

To test the explanation, an independent second program removed from each +/-25 window exactly the slots with upper endpoint divisible by 13 (at `1/7`) or by 11 (at `3/7`), while preserving the observed PA–PA hits unchanged. At these scales such slots always have composite upper endpoints.

| Fraction | Mean across 70 cells: phase heterogeneity chi-square / df before correction | After exact upper-strike correction | Strongly flagged cells after correction |
|---|---:|---:|---:|
'''
for j in (1,3):
 h=next(x for x in heter if int(x['q'])==7 and x['fraction']==f'{j}/7')
 header+=f"| {j}/7 | {float(h['mean_raw_window_chi_square_per_df']):.3f} | {float(h['mean_corrected_window_chi_square_per_df']):.3f} | {h['corrected_global_Bonferroni_flag_count']} |\n"
header+='''
The contrast is very strong: the apparent residual preference largely vanishes when the frozen 11/13 upper strikes are counted as inadmissible. This supports a specific **arithmetic obstruction mechanism**, not an unexplained extra concentration of primes at a Cayley angle. The chi-square values are descriptive dispersion diagnostics under a binomial independence approximation; arithmetic targets are deterministic and may be correlated, so the p-values are not a proof of statistical independence or a universal result.

One concrete E08 example: for E mod 420 = 164 and the `3/7` ray, seven subphases have raw +/-25 PA–PA rates per mod-210 position ranging from about **4.82% to 10.75%**. Once upper 11-struck positions are excluded, the rates range roughly **9.64% to 11.70%**. See `selected_11_13_shadow_examples.csv` for every integer count and phase.

### The generalized residual-shadow test

For a general denominator q (with anchor W=210), the return step E -> E+2Wq and a fixed fractional offset have

- lower translation: `p -> p + Wj`;
- upper translation: `U -> U + W(2q-j)`.

A prime ell dividing `2q-j` but not W produces a **frozen upper-arm ell-strike** in the rational-ray coordinate. Similarly, a prime dividing j but not W produces a frozen lower-arm strike. This makes `prime factors of j` and `prime factors of 2q-j` the natural predicted list of additional small-prime shadow channels for future denominator tests. The modular identity is unconditional; the observed survivor rates remain finite measurements.

## Verification and boundaries

- Both independent source datasets have 1,666,665 E02/E08 records, exactly joined by E, M, and family.
- The high-range pass contains 1,500,000 distinct targets and 15,000,000 prime-pair fractional comparisons.
- The producer directly checks each recorded lower prime and upper complement against its own independently constructed ordinary prime sieve; it also checks the reflection radius and scaled distance numerator.
- It directly enumerates every true PA–PA hit in +/-25 and +/-50 windows, and verifies equivalence with first-hit proximity for all 15 million comparisons.
- It independently enumerates exactly 8 and 16 mod-210-eligible slots by increasing distance, verifying that their first-hit existence agrees with the integer slot-rank reconstruction for all 15 million comparisons.
- The second pass lifts to the 5- or 7-cycle and exactly reconciles all 700 parent group aggregates with their 4340 phase children.
- The 980 corrected 11/13 shadow groups are independently recounted and their uncorrected slot counts are checked against the original first-pass data. No old files or Lean kernels were modified.

**Scope:** This is an exhaustive arithmetic survey over the stated finite domain, not a proof that a uniformly bounded fractional witness exists at every scale. A finite chi-square pattern does not establish an unconditional prime-pair placement theorem.

## Output guide

- `mod420_family_fraction_capacity_detail.csv`: 700 family x E-mod-420 x fraction cells.
- `mod210_lifted_rayphase_capacity_detail.csv`: 4340 finer E-mod-2100/2940 phase cells.
- `mod210_shadow_11_13_corrected_capacity.csv`: 980 subphase 11/13 shadow corrections.
- `global_fraction_capacity_summary.csv`: 30 E02, E08, pooled summaries.
- `mod210_35_lane_fraction_paired.csv`: all 350 pooled mod-210 lane/fraction comparisons, with E02 versus E08 difference.
- `resonance_capacity_normalization.csv`: q divides E versus not, for every fraction.
- `preferred_fractions_at_fixed_mod210.csv`: 140 best-fraction comparisons, separately for eligible slots, prime-source ranks, and physical distance.
- `residual_phase_effect_summary.csv` and `residual_phase_heterogeneity_diagnostics.csv`: original and corrected phase spread diagnostics.
- `selected_11_13_shadow_examples.csv`: immediately legible cases.
- Source producers and verification scripts are included, along with SHA-256 digests. Original 207MB + 114MB source files are referenced by path and digest but not duplicated in this compact output.
'''
(D/'README_Mod210_Cayley_Fraction_Shadow_Test.md').write_text(header,encoding='utf-8')

names=[
 'analysis_mod210_capacity_v1.cpp','analysis_mod210_rayphase_v2.cpp',
 'phase_extra_prime_11_13.cpp','summarize_and_verify.py','build_report.py',
 'mod420_family_fraction_capacity_detail.csv','mod210_lifted_rayphase_capacity_detail.csv',
 'mod210_shadow_11_13_corrected_capacity.csv','global_fraction_capacity_summary.csv',
 'mod210_35_lane_fraction_paired.csv','resonance_capacity_normalization.csv',
 'preferred_fractions_at_fixed_mod210.csv','residual_phase_effect_summary.csv',
 'residual_phase_heterogeneity_diagnostics.csv','selected_11_13_shadow_examples.csv',
 'verification.json','README_Mod210_Cayley_Fraction_Shadow_Test.md',
 'run.log','phase_run.log','shadow_run.log'
]
files={name:{'bytes':(D/name).stat().st_size,'sha256':hashlib.sha256((D/name).read_bytes()).hexdigest()} for name in names}
sources={str(f):{'bytes':f.stat().st_size,'sha256':hashlib.sha256(f.read_bytes()).hexdigest()} for f in [Path('/mnt/data/5UP_Mod30_PA_PA_Fifths_10M.csv'),Path('/mnt/data/5UP_E02_E08_Mod42_Sevenths_2026-11-23/pa_pa_10M_mod42_sevenths_all_targets.csv.gz')]}
(D/'MANIFEST_SHA256.json').write_text(json.dumps({'date':'2026-11-23','scope':'1,500,000 full-family targets E02 E08 1M<E<=10M','input_sources':sources,'created_files':files},indent=2),encoding='utf-8')
zipout=Path('/mnt/data/5UP_Mod210_Cayley_Fraction_Shadow_Test_2026-11-23.zip')
with zipfile.ZipFile(zipout,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=8) as z:
 for name in names+['MANIFEST_SHA256.json']:
  z.write(D/name,arcname='5UP_Mod210_CapacityMatched_2026-11-23/'+name)
print(zipout,zipout.stat().st_size)
print('README bytes',len(header))
