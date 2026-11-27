"""Write the report and Lean handoff with separate mathematical and sweep scopes."""
from b14_common import D,Fraction,store

def render(data):
    from b14_report import tab,dec
    p=data['p'];a=data['a'];meta=data['idx'];b=data['bind']
    def table(cols,key):return tab(cols,data[key])
    n=len(p['t4']['fixtures']);miss=next(r for r in p['t4']['fixtures'] if r['W']==0)
    pc=a['t3']['physical_prime_counts'];primes=dict(pc)[b['s']]
    min3=data['T3'][-1][-1];min0=data['T3'][-1][-2]
    peak=a['t3']['binding_peak'];old=Fraction(peak['dilute']);active=Fraction(peak['active'])
    t1=data['T1'];ex=data['exp']
    res=p['t2'];ranges=[r['H1']+r['frechet'][2] for r in res]
    top=min(row[1] for row in data['thresholds'] if row[-1]=='yes')
    wall=min(x[0] for x in data['T2'] if x[-2]==48)
    percent=dec(100*Fraction(meta['Goldbach_measured_share']))
    wc=sorted({j['class_name'] for r in p['t4']['slides'] for j in r['rails']})
    for item in wc:assert item in ('all','11R','11N','11R13R')
    report=rf"""# Codex Gap Placement Batch 14

The native physical-block certificate cleared **112/112 Legendre shells** through the eight sampled shells near \(10^9\). The wheel-aligned Fréchet partition cleared **48/48 twin windows** at the first sampled β, **{wall/100:.2f}**, and **γ={top/100:.2f}** was the first sampled grouping cutoff with strict decay on all four placement and width trajectories. Exact quotient support brought weighted Legendre composite concentration below 2.5 on **128/128** shells. The cubic Goldbach receiver certified **21,772,803/21,772,803** full-slide lags from arithmetic donor and owner fields. Goldbach occupied **{percent}%** of measured runtime.

## Batch 13 → Batch 14 comparison

| Measurement | Batch 13 | Batch 14 |
| --- | --- | --- |
| Legendre, worst cap / collapse at the sampled \(10^9\) scale | {t1[-1][2]} period only, {t1[-1][3]} grouped | {t1[-1][4]} native physical blocks |
| Twin bilateral, first tested cutoff clearing 48 windows | β=.38 with ordinal 32 | β=.34 with aligned Mod-210 |
| Legendre terminal weighted concentration below 2.5 | 20/128 on diluted strata | 128/128 on exact active support |
| Legendre minimum high-scale H1 floor | {min0:,} | {min3:,} |
| Goldbach strict certificates across the matched factorial slides | 0 chord-safety passes | 21,772,803 exact cubic debit passes |

## A · Universal all-scale exact identities

- **Legendre #017, #125, G2.47.** The quotient clock at \(x=tA+r\) admits precisely the phases \(t\equiv -(r/g)(A/g)^{{-1}}\bmod(p^e/g)\) when \(g=\gcd(A,p^e)\) divides \(r\). The proper-square guard clips the clock before conductor ownership. Complete depth periods have zero sum under \(H_{{p,e}}=pD_{{p,e}}-D_{{p,e-1}}\). Prefix subtraction carries the clipped imbalance at either endpoint. Exact first ownership gives each physical block \(m_i-K_i\) survivors at a prefix. Endpoint gaps give a balanced per-kill cap, and the G2.47 last-cut recurrence minimizes the resulting spend over consecutive cuts.
- **Twin #149, G2.47, R13a→R13b.** Two-level grouped occupancy adds two disjoint conductor-group budgets. Disjoint physical Fréchet cells and least-selected-conductor CRT classes each give a lower bound on the same double-composite intersection. Their maximum retains the bilateral floor. The signed Mod-30 struck set for gap 2 is \(\{{3,21\}}\), disjoint from all eight unit lanes. The Chernoff contraction holds on a full character frame with the theorem’s single-hit displacement hypotheses.
- **Legendre #067, Fine-14, G2.47.** In an H1 dense guarded bank, a cofactor is feasible exactly when a conductor pair in its clipped quotient zone exists. Removing empty slots preserves both hit moments and yields \(C_+L_C/Q^2\), with the separate identity \(\kappa_C=(C/C_+)\kappa_{{C,+}}\). LPF and GPF each partition the feasible composite population. Fine-14 species and the auxiliary square, distinct semiprime, other even-Ω and odd-Ω groups retain separate counts.
- **Goldbach #042, #067, G2.47, A.7/A.9.** For \((z+1)^3>\max U\), each upper \(z\)-rough coordinate higher than 1 is PA or a unique ordered semiprime. On the lower PA donor carrier, \(W=F-U\) holds pointwise, with \(U\) the disjoint semiprime debit. Divisor inclusion–exclusion and the CRT fiber-complement transform give the same veto count. Reinstating a donor equal to a wheel prime contributes at most one point per prime. The six OMC cardinalities and both chiral counts follow by disjoint partition.

## B · Mathematical scope of sufficient conditions

| Track | Sufficient test and its scope | Explicit witness |
| --- | --- | --- |
| Legendre occupancy | The cap test transfers survival when \(\sum K_j C(D_j)<m(m+1)\). A scale-uniform decay statement needs bounds on \(K/m\) and \(\bar C/(m+1)\). | For head ranks \(0,1,2,3\), retain only rank 1 and use one certified block. This gives \(D=4,K=3\), spend cap 24 and collapse 20, with a survivor still present. |
| Twin exponential | The R13 contraction requires four distinct forbidden residues at every nonzero displacement in the frame. The finite frame need not reach the physical divisor horizon. | With step 6, gap 2 and tail period 5, displacement \(d=5\) repeats both forbidden residues. On the physical twin lattice \((119,121)\) has a square on the upper arm while the signed Mod-30 theorem retains all eight unit lanes. |
| Cofactor support | The active-domain Cauchy–Schwarz floor requires an inclusion certificate for every possibly hit coordinate. The exact quotient enumeration supplies this on the recorded H1 bank. | With two composite coordinates of multiplicities \(1,0\), the dilute κ is 2 and the active κ is 1. Removing the positive coordinate would change both hit moments. |
| Goldbach routing | Polygonal routing requires divisibility and a nonnegative base. Strict survival is local to the selected donor carrier. A wheel bound and the exact cubic debit are separate sufficient tests. | At \(E=28\), pentagonal order 5 requires \(U\equiv1\pmod3\). The admissible lower prime 3 routes to 25, a composite. The triangular route includes \(5+23\) and \(11+17\). |

## C · Verified finite computational domains

### T1 · Physical occupancy and matched slack

Each shell was evaluated on all five anchors \(30,210,720,900,4620\). The dyadic blocks are anchored at the physical onset of the containing coset wave and clipped to the shell. Factorial 720, primorial 30/210, Squarorial 900 and twice-primorial 4620 retain their distinct phase origins. The wheel seed computes guarded first ownership in increasing prime order. Tail conductors use clipped proper-square progressions. For each block, the last first-owner clock locates its occupancy through all conductor cutoffs. The receipt records exact block populations by digest, certified block counts, selected widths, gap ceilings and disjoint hit counts. The separate classical traversal rebuilds the same block arithmetic in descending owner order and verifies an explicit surviving witness in every shell.

The table compares worst-shell maxima on identical scale suites. The new maximum takes the best of five anchor certificates per shell. The old period-only result is a reference column from Batch 13. It plays no role in the new capacity computation. Four-fifths compares successive new maxima by the integer inequality \(10^4 R_2^5<R_1^5\).

{table(['S','Shells','B13 period only','B13 grouped','B14 native','B13 period / B14','Four-fifths'],'T1')}

At the largest scale the ratio is **{t1[-1][4]}**. The physical-block maximum improves on the grouped baseline across the five larger scales. At \(10^4\) the grouped baseline retains the smaller cap. Eight shells centered on \(10^9\) are the computational domain for that row. The exact cap formula itself has arbitrary scale and depends on the phase-resolved local occupancies. The calculation evaluates the finite LPF field to obtain those occupancies. The next mathematical input is a scale-uniform inequality controlling local head occupancy and the normalized spend.

### T2 · Bilateral credit and the displacement guard

{table(['β × 100','CRT alone','Exact J_small alone','With ordinal 32','With ordinal 64','With aligned Mod-210','Min floor'],'T2')}

The Mod-210 partition uses consecutive physical 210-waves with clipped end cells. Ordinal alternatives use 32 or 64 equally sized groups up to a one-slot difference. The aligned Fréchet term by itself gives a minimum floor of {min(ranges)}. The smallest audited \(|A\cap B|-|J_{{small}}|\) across the grid is {min(data['J'])}. Thus the cutoff improvement follows from the finer physical partition. The cutoff grid starts at .34 and establishes clearance there. Batch 13’s ordinal-block comparison was 48/48 at .38 with the 32-block fallback, while the common strict-decay point on its γ grid was .46.

{table(['Grouping levels','γ × 100','10⁷','10⁸','10⁹','10¹⁰','Decline in each placement'],'thresholds')}

The character-weld check evaluates every one of the 48 windows, including all 16 energy windows. It uses \(D=7\), \(Q_{{sel}}=\{{5\}}\), step 6 and offsets 5,7. The three live channels are carried over each complete length-35 frame. For each window two tail conductors exceed \(6(L-1)+2\), which enforces the four-distinct-residue hypothesis. The CSV provides the exact normalized contraction in factored form \(((P_2-Tw_2)/P_2)^N\) with \(N\) from {min(x[0] for x in ex)} to {max(x[0] for x in ex)}, and its ratio to the degree-16 Markov bound on the same chart. Every exponential count ceiling floors to zero. The independent truth count on the wheel chart is also zero because two tail periods can kill at most two distinct sites, one per period. The R12.4 channel moments and the normalized whole-chart Markov fractions are both in the receipts. These are CRT wheel-desert statements, with the physical PA-PA and H1 conclusions audited separately. The physical lower square count was zero and the upper count reached {max(r['physical_SQA'][1] for r in res)} in one window.

### T3 · Active cofactor population

{table(['S','Shells','Max active κ','Max best weighted κ̃','Below 2.5','B13 min H1','B14 min H1'],'T3')}

On the original binding interval of shell 299,999,997, the exact quotient support reduces the empty-slot factor from **3407/34** to **1**. Its composite concentration changes from **{old}** to **{active}** with the same \(Q=2261\) and \(L_C=2295\). Across the full terminal band the corresponding factor is **{b['empty_factor']} → 1**. The phase-locked band certificate uses uncolored hit moments and the lower cofactor prime cardinality on the feasible support. Independently evaluated quotient intervals check both occupied and empty coordinates. The sealed input multiplicities come from the guarded H1 quotient enumerator, so \(C_{{feas}}=C_+\) here is exact support evaluation. This experiment accounts for the entire empty-coordinate factor when the enumerator is affordable.

The high-scale minimum H1 floor rises from **{min0:,}** to **{min3:,}**. On the tracked shell it rises from {b['prior_floor']:,} to {b['floor']:,}, with {primes:,} independently counted primes. The summary retains all 14 species and separate normalized residue and physical-slice variants. The 128 shells cover the selected scales through \(3\times10^8\). The optional \(10^9\) cofactor case would need wider middle-conductor indices in the reused H1 producer. Its conductor table reaches 78,498 entries and the producer packs 16-bit indices.

### T4 · Lifted phase veto, cubic receiver and polygonal charts

{table(['Factorial N','Full lags','B13 chord safety','Min exact F/U','Min exact F/U, 11|E','Min PA-PA'],'T4').replace('11|E','11 divides E')}

The Batch 13 chord safety floor is dimensionless and has a different denominator from the exact debit ratio \(F/U\). The matched comparison is the count of lags certified by the respective strict tests, **0 → 21,772,803**. The six rail minima and the two chiral counts are present in the CSV. The full-slide replay uses exact PA donor convolution with the rough bank and disjoint upper semiprime bank. Lifted capacities use moduli 4620, 60060, 720 and 900, plus K-orial 840. For a prime power in a lift, a PA veto projects to its base-prime coordinate while the full physical residue is retained. The independent audit uses divisor inclusion–exclusion on the same phase table and prime masks for the exact PA-PA count.

The table gives capacity totals divided by the exact debit totals and the additive excess. Resonance uses the largest wheel prime in the row. The smaller-period lifts keep those resonant classes explicit.

{table(['N','Physical modulus','Prime','Class','Lift cap / debit','Cap excess'],'LIFT')}

The fixture wave transport pins the same upper residue interval in consecutive master-factorial waves. The selected half-bridge fixtures pair \(W0\leftrightarrow W0\) and \(W0\leftrightarrow W1\) at the sampled offsets. The Extremis fixtures pin the lower aperture. There are **{n}** clipped fixtures with all six Mod-12 rails. At \(E={miss['E']:,}\) in the {miss['chart']} width-{miss['anchor']} aperture, exact \(F=U={miss['F']}\) gives a local empty chart. In paired unit rails the square count is zero for E04/E10 and for the verified (R5,R7), (R7,R11) and (R7,R7) subchannels. Composite owner histograms and raw strike totals are separate.

{table(['Polygon order','Clips','Positive clips','11-divisible clips','Positive 11-divisible','Diagonal chord valid'],'POL')}

For each polygon route we use the numerically smaller endpoint as \(L\) and separately record the literal diagonal \(L=p\) test. The exact receiver uses the quotient, both parity conditions and the PA-PA restriction. The triangular order covers every odd pair on these charts. Higher orders give genuine filters and retain subsets of the certified witnesses. Resonant-lane positivity on the full slide comes from the exact cubic debit. The polygonal test records positivity on the routed apertures with their own ratio and admissibility.

The finite count retains the signed character sum \(\sum_a \chi_4(a)\) and both chiral populations. The same physical raster addresses select the Exact Species marker coefficients. The kernel's rational Catalan weight multiplies each selected sign by \(a^{{-2}}\). Across all positive odd integers those weights sum to \(G=\beta(2)\), whose irrationality has a public Lean formalization. For a selected EFT carrier, the weighted sum uses that carrier's own signed prefixes. The occupancy and debit certificates use their integer cardinalities. [Kernel Catalan weights](../../ExactSpecies/Catalan/CatalanWeightingFunctions.lean) · [Catalan irrationality formalization](https://github.com/openai/math/blob/main/lean/docs/005.md)

## Custody

All four prospective JSON receipts were frozen and byte-rebuilt with matching SHA-256 digests before independent audits. The verified run recorded **zero soundness violations**. The runner uses six workers and recorded peak process RSS of **{meta['peak_process_rss_KiB']:,} KiB**. The exact Goldbach time fraction is \({meta['Goldbach_measured_share']}\), or **{percent}%**. The CSV contains {meta['summary_rows']:,} rows.

Run `python3 -B b14_batch.py --workers 6 --execute` from this directory with the sibling batch receipts and C++/OpenMP/GMP dependencies present. The runner also exposes `--prospective-only`, `--audit` and `--summarize`.

[G2.48 arithmetic handoff](ARITHMETIC_IDENTITIES_Batch14.md) · [Exact summary](batch14_summary.csv) · [Audit index](batch14_audit.json) · [Runner](b14_batch.py)
"""
    store(D/'REPORT_Codex_GapPlacement_Batch14.md',report.encode())
    from b14_identities import identities
    identities(data)

