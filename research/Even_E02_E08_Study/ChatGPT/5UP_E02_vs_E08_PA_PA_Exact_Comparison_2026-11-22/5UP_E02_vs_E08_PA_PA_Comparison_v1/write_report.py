import csv, json, math, statistics, hashlib, zipfile
from pathlib import Path
P=Path(__file__).resolve().parent
per=list(csv.DictReader(open(P/'per_target.csv')))
sc=list(csv.DictReader(open(P/'group_summary.csv')))
bands=list(csv.DictReader(open(P/'factor_matched_band_comparison.csv')))
powers=[r for r in per if r['cohort']=='E08_power2_odd_exponent']
lookup={x['group']:x for x in sc}
median=lambda vals:float(statistics.median(vals))
def fmt(x,places=3):return f'{float(x):.{places}f}'
order=['E08_power2_odd_exponent','E02','E10','E04','E08_nonpower']
labels={'E08_power2_odd_exponent':'E08: odd powers of 2','E02':'E02: 2p (two singleton factors)','E10':'E10: 2p rail control','E04':'E04: even-composite rail control','E08_nonpower':'E08: non-power rail control'}
lines=[]
def add(s=''): lines.append(s)
add('# 5UP — Exact PA–PA E02 versus E08 Radius Comparison (v1)')
add('**Finite, reproducible source-grounded survey · 22 November 2026.** No Lean kernels changed; all hits are *prime + prime* (P-A/P-A), not Chen-2, prime-square, or merely coprime chords.')
add()
add('## Study design')
add('We compare the seven odd-exponent power-of-two even targets **E = 2^11, 2^13, …, 2^23** (each E08), and at each target size construct four independent *size-matched, balanced* control cohorts:')
add()
add('- **E02 two singletons:** E=2p, p prime, p≡1 (mod 6), 20 nearest p below and 20 nearest p above M=2^k.')
add('- **E10 two-singleton rail control:** E=2p, p prime, p≡5 (mod 6), same 20+20 selection.')
add('- **E04 composite-rail control:** E=2M with M composite and M≡2 (mod 6), same 20+20 selection.')
add('- **E08 nonpower within-rail control:** E=2M with M composite and M≡4 (mod 6), M≠2^k, same 20+20 selection.')
add()
add('Seven power anchors + 7×4×40 controls = **1,127 targets**. This includes a new out-of-previous-survey power **E=2^23=8,388,608**. A primary comparison is **E08 pure powers vs E02 two singletons**, with E10/E04/E08-nonpower separating rail effects and odd prime-support effects.')
add()
add('**Exact counted object:** For each E=2M and lower source p, the PA–PA bit is `Prime(p) AND Prime(E−p)`; unordered pairs use `p≤M`. For fair strict comparisons we exclude the diagonal `p=M`, and for the main high-rail radius/gap metric we further require `p≥7` (excluding the small-prime boundary cases 3 and 5). Record all valid radii `r=M−p` sorted ascending and compute all adjacent differences. Both E02 and E08 have **one** valid high-prime r mod 6 class, respectively r≡0 and r≡3. E02 has an automatic prime diagonal, which is tracked separately and *not* counted in positive-radius gaps or first-strict search ranks.')
add()
add('Mean gap is an exact telescoping quantity: `(largest r − smallest r)/(number of strict-high prime radii−1)`. We additionally report median, 95th percentile, maximum, Z0/Z3 quarter occupancy and first-witness ranks, so the conclusions are not based solely on this average.')
add()
add('## Group summary')
add('Group medians below are computed as **median of seven size-band medians**, not a size-confounded pooled statistic. Each power cohort has only one target in each band.')
add()
add('| Group | n | Median normalized mean gap | Median high-chord P-A/P-A occupancy | Median max gap / ln²(E) | Mid first | Ext first | Ties |')
add('|---|---:|---:|---:|---:|---:|---:|---:|')
for g in order:
 r=lookup[g]
 add(f'| {labels[g]} | {r["targets"]} | {fmt(r["macro_median_norm_gap"],4)} | {100*float(r["macro_median_occupancy"]):.2f}% | {fmt(r["macro_median_max_gap_over_lnE2"],3)} | {r["midpoint_wins"]} | {r["extremis_wins"]} | {r["ties"]} |')
add()
add('**Do not use the group-median columns to infer a causal difference.** The definitive scale-controlled statistic is the seven *within-band* power/control ratios below. The E08 pure-power median raw gap appears larger than the E02 pooled macro median, but the size-matched ratios are almost exactly 1 after the two smallest bands.')
add()
add('## Seven matched E08 powers versus E02 two-singleton pairs')
add('| E08 even target | Strict P-A/P-A pairs (p≥7) | First radius | Maximum gap | Mean gap / ln² E | E08 / E02 median gap | First strict rank (M / X) |')
add('|---:|---:|---:|---:|---:|---:|---|')
for r in powers:
 k=int(r['anchor_k']); br=next(x for x in bands if int(x['k'])==k and x['group']=='E02')
 add(f'| {int(r["E"]):,} | {int(r["PAPA_strict_high_p_ge7"]):,} | {r["min_positive_radius_high"]} | {r["max_high_radius_gap"]} | {fmt(r["mean_gap_over_lnE2"],4)} | {fmt(br["power_over_ctrl_raw"],3)}× | {r["mid_source_first_rank"]} / {r["ext_source_first_rank"]} |')
ratios=[float(x['power_over_ctrl_raw']) for x in bands if x['group']=='E02']
late=[float(x['power_over_ctrl_raw']) for x in bands if x['group']=='E02' and int(x['k'])>=14]
add()
add(f'**Primary finding:** band-median E08/E02 normalized gap ratio **{median(ratios):.4f}×** over seven matched bands and **{median(late):.4f}×** over k≥14 (E≥2^15). Two smallest bands give {ratios[0]:.3f}× and {ratios[1]:.3f}×. This supports no persistent large E08/E02 mean-gap separation in the observed higher bands; it does **not** prove a universal equivalence.')
add()
add('## Do odd prime factors explain the same-rail comparison?')
add('E08 powers have midpoint M=2^k, with no odd prime divisors. The E08 nonpower controls typically have additional odd prime factors, giving more coincident mirrored residue phases. As a **descriptive normalization** only, calculate `S(M)=prod_{odd prime p|M}(p−1)/(p−2)` and compare `normalized_gap * S(M)` (do not regard this as a proved quantitative Goldbach law).')
add()
add('| Comparison to E08 power | Median raw gap ratio | Median odd-support-adjusted gap ratio | Adjusted ratio at k≥14 |')
add('|---|---:|---:|---:|')
for g in ('E02','E10','E04','E08_nonpower'):
 rr=[x for x in bands if x['group']==g]
 add(f'| {labels[g]} | {median(float(x["power_over_ctrl_raw"]) for x in rr):.4f}× | {median(float(x["power_over_ctrl_adjusted"]) for x in rr):.4f}× | {median(float(x["power_over_ctrl_adjusted"]) for x in rr if int(x["k"])>=14):.4f}× |')
add()
add('The E08-power versus **E08 nonpower within-rail** raw ratio is roughly 1.0735 (all seven anchor bands). Once the controls’ odd support is accounted for, the median ratio is approximately 1.0001. Thus this within-rail difference is *consistent with* extra odd prime divisors of the controls rather than a stand-alone power-of-2 law. In contrast, E02 has `S(M)≈1` because M itself is prime, and is already nearly matched against E08 powers at larger scales.')
add()
add('## Search orientation and certificate geography')
add('| Population | Midpoint earlier | Extremis earlier | Tie | Diagonal targets |')
add('|---|---:|---:|---:|---:|')
for g in order:
 s=lookup[g]
 add(f'| {labels[g]} | {s["midpoint_wins"]}/{s["targets"]} | {s["extremis_wins"]}/{s["targets"]} | {s["ties"]} | {s["with_diagonal"]} |')
add()
add('- **E02 has diagonal r=0 in all 280/280 controls.** The first-strict-rank statistic intentionally excludes that trivial winner. When the diagonal is admitted, E02 has an immediate midpoint witness by construction.')
add('- **E08 pure powers:** midpoint first on 4/7, Extremis first on 3/7. Seven special-power targets are far too few to claim a population-level orientation law.')
add('- **E02 two singletons:** Extremis first on 151/280 *strict* comparisons, Midpoint on 108/280, ties 21. This measures the first additional strict witness, not the presence/absence of Goldbach representations.')
add('- **Same-rail E08 nonpowers:** 125 midpoint, 127 Extremis, 28 ties. A within-rail control remains essential before calling E08 odd powers “midpoint-favoring.”')
add()
add('### Exact source-defined certificate clips')
add('The supplied `OMC-PA-PA-Corrected.pdf` selects **G1 Midpoint** on E02 (R7-only lower prime rail in the symmetric clip), and **G3 Interior** on E08 (two factorial-snapped PA rasters with `X=120 floor(E/1200)` and `2c<X`, c=E−10X). Those are *candidate certificate designs*; they are not definitions of the true pair population.')
add()
add('- Every surveyed target (1127/1127) has a genuine **strict p≥7** P-A/P-A hit in a symmetric clipped radius `r≤2A(E)`; this is a finite sample property, not a universal 4A theorem. Previous exhaustive testing identified misses elsewhere at E=10262 and E=14132.')
add('- The **E02 R7-only G1 clip** contains at least one pair for **278/280** controls, versus **280/280** with the complete 4A high-prime PA/PA clip. Source-selected R7 is strictly smaller than the full P-A/P-A set and can fail when another valid rail succeeds.')
add('- The **E08 power G3 interior clip** satisfies source applicability on **5/7** powers and contains true P-A/P-A hits on all five applicable powers. The first two powers, E=2048 and E=8192, fail the source applicability inequality; they were **not** counted as G3 failures.')
add('- The corresponding E08 nonpower controls have G3 applicability 203/280, and all 203 applicable cases contain a PA/PA pair. Thus G3 viability in this sample is not exclusive to pure powers.')
add()
add('## Exactness and validation')
add('- Prime bitmap computed with a finite Eratosthenes sieve through the maximum tested E; for every candidate lower prime p, the upper endpoint E−p must also have `prime=True`. No P-2, square or compositeness-admissible candidates can pass.')
add('- First strict witness ranks count prime-source *trials*, not elapsed runtime or cost of constructing the exact bitmap.')
add('- 150 overlapping target rows were compared against `5UP_Power2_ThreeGroup_Compare_v2/comparison_all_targets.csv` for exact pair cardinality, high-prime cardinality, first-search ranks, and normalized mean gaps: **all matched**.')
add('- All seven power anchors received additional independent ordinary trial-division checks on hundreds of sampled upper endpoints.')
add('- Files preserve every positive high-prime P-A/P-A radius in an exact compressed sequence CSV. The finite-run results do **not** discharge a universal minimum-radius or all-even proof obligation.')
add()
add('## Inputs and source references')
add('- User-uploaded `OMC-PA-PA-Corrected.pdf` and `two-step-law-version1.pdf`: corrected 1&1 exact prime comparison, three certificate groups and factorial `A(E)` window proposal.')
add('- `ExactFlickerTheorem/ExactSpecies/PrimeEvenSubfamilies.MD` and Lean modules `SixRail_EvenSpecies.lean`, `GoldbachEvenSpecies.lean`: six mod-12 families and prime-rail classifications. The prime-rail chord population is not equivalent to Goldbach prime population.')
add('- Reproduced prior output: `5UP_Power2_ThreeGroup_Compare_v2/comparison_all_targets.csv`. The new seventh E08 power is independent of that historical 12-power sample.')
add()
add('**Recommendation for a follow-up mathematical question:** On E02 versus E08 compare the **exact signed first-incidence/FTDM rail and P-A/P-A side-by-side** after conditioning on the first nonzero radius and first-strict source rank. Average gap is close to neutral at high scales, so the sharper signal, if any, may be in the *joint placement of early/late witnesses, ordered strike phases, and rail-specific windows*, not in unconditional average density.')
add()
report=P/'README.md';report.write_text('\n'.join(lines)+'\n')
# Update manifest with report hash
man=json.load(open(P/'manifest.json'))
man['hashes'][report.name]=hashlib.sha256(report.read_bytes()).hexdigest()
(P/'manifest.json').write_text(json.dumps(man,indent=2)+'\n')
# Bundle only source required to reproduce + full sequences; hash includes all
zip_path=P.parent/'5UP_E02_vs_E08_PA_PA_Exact_Comparison_2026-11-22.zip'
with zipfile.ZipFile(zip_path,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6,allowZip64=True) as z:
 for path in sorted(P.iterdir()):
  if path.is_file():z.write(path,arcname=f'{P.name}/{path.name}')
with zipfile.ZipFile(zip_path) as z:
 assert z.testzip() is None
 assert '5UP_E02_vs_E08_PA_PA_Comparison_v1/README.md' in z.namelist()
print('REPORT',report,'chars',len(report.read_text()))
print('ZIP',zip_path,'MB',round(zip_path.stat().st_size/1e6,2))
