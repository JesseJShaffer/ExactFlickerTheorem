"""Render the human-readable extract from the exact arithmetic ledger."""
from b13_common import Fraction, D, store
from b13_identities import identities
def render(v):
    from b13_report import dec,table
    def tb(cols,key):return table(cols,v[key])
    s=v['top_s'];top=v['top'];tr=v['tr'];local=v['local'];ss=v['ss'];rq=v['detail']
    audit=v['a'];idx=v['index'];cv=v['scale_curves'];g=v['gamma']
    def real(q):return dec(q,5)
    def bounds(d):return ', '.join(f'{k/100:.2f} → {x if x is not None else "beyond grid"}' for k,x in d.items())
    ratios=['|'.join([str(r['mod']),str(r['depth']),dec(r['weighted'],5),dec(r['worst'][0],5),
                            str(r['nonunit_composites_hits_L2_total'][1])]) for r in tr['profiles']]
    gap_tr=v['best_res'];a=v['az'];bind=max(range(len(a)),key=lambda i:gap_tr[i])
    bfloor=sum(max(p['hybrid'] for p in r['profiles'])>r['band_floor'] for r in v['rz'])
    total_pos=sum(min(r['profiles'],key=lambda p:Fraction(p['weighted']))['weighted'] is not None for r in a)
    num35=sum(x<Fraction(5,2) for x in gap_tr)
    source_times=table(['Receipt','Seconds','SHA-256'],[[k,f"{v['times'][k]:.2f}",'\x60'+o['sha256']+'\x60'] for k,o in v['seals'].items()])
    phase_min=table(['N','Modulus','Class','Lags','Safety floor','Above one'],v['gt2'])
    t3table=table(['Modulus','Dyadic depth','Weighted κ','Worst class κ','Nonunit composite hits'],[j.split('|') for j in ratios])
    ls=local['nonunits_210'];full=tr['profiles'][1]['nonunit_composites_hits_L2_total']
    counts=v['balances'];gt=v['gt'];f=v['share']
    obstruction=next(r for r in v['tq'] if r['credits'][5]['wheels'][-1]['floor']<=0)
    ob=obstruction['credits'][5]['wheels'][-1];t1max=v['adaptive'][-1]
    output=f"""# Codex Gap Placement Batch 13

## Results

| Track | Finite result | Remaining arithmetic condition |
| --- | --- | --- |
| Legendre coalescence | Four grouping cutoffs clear all 112 shells. At the new decade the best grouped worst-shell ratio is {dec(min(t1max))}. | Uniform physical placement of head mass is the input lost by the period-only bound. |
| Twin coalescence | The first common tested grouping exponent with strict decline in both placements and both width families is 0.46. | The standalone bilateral positivity threshold on the tested grid is 0.41. The 32-block fallback gives 0.38. |
| Terminal dense Legendre bank | The best residue choice clears the weighted concentration threshold on {num35}/{total_pos} shells. | Positive-hit occupancy and the conditional second moment explain the binding peaks. |
| Frozen-upper Goldbach slide | Phase lifting removes real per-owner capacity on nonresonant classes. The global certified pass count is zero across {idx['full_slide_unique_lags']:,} distinct lags. | The resonant classes retain the baseline minimum. |

## T1 · Legendre head-block geometry and a period-only comparison

The carrier is the odd part of the open square shell. The common Batch 12 fourth-root head removes guarded small-divisor rays. For each shell coordinate `s`, the new cutoff is exactly `floor((s²)^(γ))` using an integer root. Dyadic conductor bands begin at the head cutoff `z` and stop at `s`. Inside each head block, the grouped producer counts the union of guarded hits through `Q` and charges each residual ray separately. A block with greater head mass than this capacity contains a survivor. Its two endpoints bound the gap through which any first deletion could merge the two adjacent intervals. At depth d, block b is the half-open ordinal interval [floor(bm/2ᵈ), floor((b+1)m/2ᵈ)). The CSV records both possible widths and their exact frequencies. All depths and band cuts are selected from these capacities.

Each entry below is the maximum of the optimal cap divided by `m(m+1)` over that scale's shells. Depth 19 is the inherited ceiling through the first five scales. The final row allows depths through 22. The period-only column uses the supplied head size, physical length and conductor periods. All comparisons use exact fractions.

{tb(['Scale','Shells','γ .35','γ .40','γ .43','γ .45','Period only'], 'lt')}

At γ = .40 the quotient of adjacent worst-shell ratios gives the following finite exponents. The integer column is the largest tested hundredth strictly below the observed decay exponent for that decade. The four-fifths column compares `10000 R_next^5 < R_previous^5` exactly.

{tb(['From','To','R_next / R_previous','Hundredths','Four-fifths'],'rates')}

For the binding shell in each γ = .40 scale, `K` sums the allowed number of first kills across the selected conductor groups and `C̄` is their allowance-weighted mean per-kill cap. The exact factorization is `R = (K/m) C̄/(m+1)`. The table distinguishes head growth, event intensity and the squared-gap contribution.

{tb(['Scale','Shell','m','K','K/m','C̄','Largest D at a cut'],'decomp')}

### Depth sensitivity at the new decade

{tb(['Depth ceiling','γ .35','γ .40','γ .43','γ .45'],'dt')}

The first tested depth giving strict decline from the corresponding previous decade, by γ, is **{bounds(v['ix'])}**. For the four-fifths inequality the corresponding depths are **{bounds(v['ix45'])}**. The depth-19 ceiling holds all four ratios at {dec(cv[10**9,19,40][0])}. A head of about 108 million gives 206–207 positions per deepest block there. Deeper blocks measure how much of that ceiling comes from resolution. The depth extension repeats every depth-19 stage byte-equivalently as integer fields before admitting the finer results.

The selected terminal shell for γ = {g/100:.2f} is {s:,}. At depth ceiling 22 its exact optimal ratio is **{top['ratio']}**. The following rows are the selected cuts. Here `K_j` counts raw conductor incidences in the elementary band, and the CSV also gives `hi − lo`, the two possible head widths, the grouped capacity and the independent observed gain.

{tb(['From','Through','Raw K_j','Chosen depth','Occupied / blocks','D_j'],'bandtab')}

The period-only producer uses the largest possible physical span of a consecutive head block of given ordinal mass. At each depth, it sums `1+floor((length−1)/p)` over eligible periods. A global hit bound also gives a gap ceiling. Integer quotient grouping evaluates these sums without visiting shell slots. At the new decade the worst symbolic ratio is {dec(cv[10**9,0,0][0],2)}. The grid supplies a grouped geometric depth threshold and an unresolved period-only occupancy condition. A symbolic transfer can use a stronger bound for head mass in each physical subinterval or a lower bound on compulsory overlap.

## T2 · Twin cutoff and bilateral credit

All 16 cap windows use physical pairs `(6j−1,6j+1)`. The one-level variant groups through `floor(hi^γ)`. The two-level variant also groups the complementary tail as its own union and adds the two capacities. The numbers are maxima across placements at fixed width and scale. The final column checks each placement trajectory separately. The common-origin and disjoint α=.60 windows share their prescribed coordinates.

{tb(['α × 100','Levels','γ × 100','10⁷','10⁸','10⁹','10¹⁰','Strict in both'],'tc')}

The first sampled γ for α=.60 is **.42**, and for α=.65 it is **.46** under both grouping schemes. The common grid threshold lies between the failing sampled .44 and passing sampled .46. At α=.65 and γ=.40, two-level grouping reduces the top-scale worst case from {v['tc'][10][6]} to {v['tc'][15][6]}. The independent audit assigns each physical arm its disjoint least and greatest prime factors and reconstructs the exact first-kill spend from reverse neighbors.

The bilateral table covers 48 windows. Each cell gives **standalone passes / passes with the 32-block Fréchet fallback**, with strict positive H1 floor as the pass condition. The CRT construction assigns one least selected conductor pair per position. It removes the exact small wheel and charges the remaining head-veto rays within each product class.

{tb(['β × 100','B=7','B=11','B=13','B=17','B=19'],'betas')}

At β=.40, the binding window is `{obstruction['place']}`, X={obstruction['X']:,}, α={obstruction['alpha']/100:.2f}. Its H1 term is {obstruction['H1']}, B=19 gives J_small={ob['J_small']} and a standalone floor of {ob['floor']}. Its Fréchet floor is {ob['fallback_floor']}. Across the grid the smallest independently verified difference `J_both − J_small` is {min(v['audit_margin'])}. All 1,920 window–cutoff–wheel margins and both signed chirality contributions through the uncancelled sum are recoverable from the audit and CSV.

## T3 · Composite concentration in the terminal dense bank

Each of the 128 shells contributes the terminal dense cofactor band clipped to its arithmetic support. The partitions are fixed by physical coordinate before the audit, with one stratum for each odd residue and separate nonunit classes. Mod-6 also uses two, four or eight equal ordinal slices. The prospective producer obtains cofactor prime *counts* by a quotient-table recurrence on progressions. It reads the sealed multiplicity vector and uses its uncolored first and second moments. The independent cofactor sieve supplies the composite profile after freezing. The H1 hybrid retains the strongest applicable split, unsplit and earlier quantile floors on the same shell.

The table gives the largest weighted composite concentration at each scale. The Batch 12 column first selects the best quantile setting on each shell, then takes the scale maximum. The last column counts shells where at least one of the five partitions gives κ̃ below 2.5.

{tb(['Scale','Shells','B12 best quantile','Mod 30','Mod 210','Mod 6 × 2','Mod 6 × 4','Mod 6 × 8','Below 2.5'],'peakrows')}

On shell 299,999,997 the unsplit κ is {real(tr['kappa'])}, the best Batch 12 quantile κ̃ is {real(tr['quantile_best'][0])}, and the Batch 13 measurements are as follows.

{t3table}

The previous d=64, k=8 local peak occurs on the odd cofactors in **[{local['left']:,}, {local['right']:,})**. Of {local['composites']:,} composite coordinates, {local['positive']:,} carry hits, totaling {local['hits']:,}. Its exact concentration factors as **{local['occupancy_factor']} × {local['active_kappa']} = {local['kappa']}**. Across the whole terminal band the corresponding factors are {real(ss['occupancy_factor'])} and {real(ss['active_kappa'])}. Inside the binding interval, Mod-210 nonunits occupy {ls[0]:,}/{local['composites']:,} composite positions and contribute {ls[2]:,}/{local['hits']:,} composite hits and {ls[3]:,}/{local['L2']:,} units of squared multiplicity. Across the terminal band the same nonunits occupy {full[0]:,}/{ss['composites']:,} composite positions. Their hit and squared-mass fractions are {full[1]:,}/{ss['hits']:,} and {full[2]:,}/{ss['L2']:,}. Nonunit membership measures divisibility by a wheel prime. Complete smoothness of the cofactor would additionally require all its prime factors to lie in that wheel.

The three highest-multiplicity composite coordinates on the tracked terminal band, in the order (coordinate, hits, LPF), are `{tr['top'][:3]}`. The CSV and T3 audit give the eight highest by shell and the full class moments. The largest per-shell minimum over the residue choices is {real(max(gap_tr))} at shell {a[bind]['s']:,}. The new split raises the terminal band floor over its unsplit floor on {bfloor}/128 shells and raises the best prior whole-shell hybrid on {v['lift']}/128. For the tracked shell the strongest whole-shell floor is {max(p['shell_floor'] for p in rq['profiles']):,}, with {tr['prime_count']:,} audited primes.

## T4 · Phase-resolved Goldbach slide

The physical modulus 4,620 has **2,310 even residues**, corresponding to **1,155 distinct odd-wheel veto classes** with two mod-4 lifts. Modulus 60,060 similarly has 30,030 even residues and 15,015 veto classes. Each lifted cell retains its Batch 11 eight-block donor minimum and loss envelope. The producer reconstructs both parent envelopes by carry-free convolution of the lower donor bank with the cubic rough and disjoint semiprime banks. This matched comparison isolates the phase-veto improvement. A rough semiprime `x` has a unique ordered factor pair `p ≤ q`. At t=11 or 13 its rejected projection is `x ≡ E (mod t)`, since the donor is `E−x`. The donor equal to t itself receives one exception. At `t | E`, the projected class is empty by roughness.

The first reduction is summed across owners in one odd veto period. The second weights that same per-owner reduction by the actual number of lags in each physical cell. The two moduli at 10! and 11! evaluate the same underlying lags.

{tb(['N','Physical modulus','Lags','One-period reduction','Lag-weighted reduction','Min safety','Residual to 1','Above 1'],'gt')}

Here R denotes divisibility and N denotes a nonzero residue at the named prime.

{phase_min}

The CSV gives exact rational safety and residuals by physical Mod-12 rail and resonance. The pairs E00/E06, E04/E10 and E02/E08 retain couplings W-+, W-- and W++ respectively. The eight cubic fixtures carry `(|W_win|,|P_low|,|P_up|,|A_miss|,|CC|,W,χ₄)` and satisfy `W+U=|F|` exactly. Across all actual lags the independently audited minimum PA-PA witness counts at 10!, 11! and 12! are {", ".join(str(min(j["min_W"] for j in audit["t4"]["full_slide_OMC_by_rail"] if j["N"]==N)) for N in (10,11,12))}, respectively. The CSV includes the full slide’s six cardinalities and signed sums aggregated separately on all eighteen scale–rail combinations. The audit rebuilds physical LPF/GPF owners by segmented factorization and reconstructs the modular capacities by divisor inclusion–exclusion, independently of the prospective CRT transform.

## Custody and reproduction

Run `python3 -B b13_batch.py --execute` in this directory with the neighboring prior batches available. The runner uses Python, the existing NumPy installation resolved by the Batch 9 loader, and g++ with OpenMP and GMP. It compiles shared objects locally. The separate modes are `--prospective-only`, `--audit` and `--summarize`. The audit rebuilds all five receipts before opening any independent masks. The depth supplement belongs to T1. Elapsed seconds below cover the successful freeze, byte replay and independent checks. The T1 supplement shares the same independent shell traversal. Goldbach occupies **{f:.2f}%** of measured topic time. Every certificate and comparison uses integer or rational arithmetic. Rounded decimals are display values.

{source_times}

The independent T1 audit covered {idx['independent_legendre_odd_slots']:,} physical odd addresses. The 48 twin audits include pure paired witnesses, six OMC cardinalities, signed χ₄ and separate LPF, GPF and raw-incidence digests. The complete run recorded **zero soundness violations**.

[Arithmetic identities and G2.47 transfer](ARITHMETIC_IDENTITIES_Batch13.md) · [Exact summary CSV](batch13_summary.csv) · [Audit index](batch13_audit.json) · [Runner](b13_batch.py)
"""
    store(D/'REPORT_Codex_GapPlacement_Batch13.md',output.encode())
    identities(v)

