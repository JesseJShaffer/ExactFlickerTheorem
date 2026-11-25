"""Build the finite-domain tables from independently audited receipts."""
from b11_common import *
from b11_batch import TOPICS
import csv,json
from collections import defaultdict
from decimal import Decimal,localcontext
from statistics import median
def dec(x,n=5):
    if x is None:return '—'
    f=Fraction(x)
    with localcontext() as c:
        c.prec=35
        return f'{Decimal(f.numerator)/Decimal(f.denominator):.{n}f}'
def table(cols,rows):
    return '\n'.join(['| '+' | '.join(cols)+' |','|'+'|'.join('---' for _ in cols)+'|',
                      *['| '+' | '.join(map(str,r))+' |' for r in rows]])
def omc(v):
    return dict(zip(('W_win','P_low','P_up','A_miss','CC','W','chi4'),v))
def maximum(xs):
    return max((Fraction(x) for x in xs if x is not None),default=None)
def minval(xs):return min((Fraction(x) for x in xs if x is not None),default=None)
def metadata():
    audits={};timings={};data={}
    for t in TOPICS:
        audit=json.loads((D/(t+'_audit.json')).read_bytes());receipt=(D/(t+'_prospective.json')).read_bytes()
        frozen=json.loads((D/(t+'_freeze.json')).read_bytes());h=sig(receipt)
        assert h==audit['sha256']==frozen['sha256']==(D/(t+'_prospective.sha256')).read_text().strip()
        assert audit['soundness_violations']==0
        rebuild=0
        if t!='t2b':
            r=json.loads((D/(t+'_rebuild.json')).read_bytes())
            assert r['sha256']==h and audit['byte_identical']
            rebuild=r['seconds']
        else:assert audit['deterministic_subset_shell']==10000
        audits[t]=audit;timings[t]=[frozen['seconds'],rebuild,audit['seconds']];data[t]=json.loads(receipt)
    return audits,timings,data
def summarize():
    audit,times,d=metadata()
    rows=[]
    def add(topic,kind,**o):rows.append(dict(topic=topic,kind=kind,**o))
    model=[];twcaps=[]
    for x in d['t1a']:
        key={k:x[k] for k in ('kind','X','label','lo','hi','z')};key['carrier']=key.pop('kind')
        for q in x['runs']:
            a=q['anatomy'];r=q['totals'];k=dict(**key,rule=q['control'],seed=q['seed'])
            add('T1a','window',**k,head=r['head'],X_ratio=q['X_ratio'],survival=a['survival'],
                actual_spend=r['gain_index'],ceiling=a['ceiling'],budget=a['empirical_cap'],
                **(omc(x['omc']) if q['control']==0 else dict(translated_survivors=r['survivors'])))
            for j,v in enumerate(a['local']):add('T1a','tile_max',**k,depth=j,X_ratio=v)
            for b in a['bands']:add('T1a','band',**{**k,'window_lo':k['lo'],'window_hi':k['hi'],**b})
        if x['X']>=10**8:
            q,g,*rand=x['runs']
            model.append([x['kind'],x['X'],dec(q['anatomy']['survival']),dec(minval(t['anatomy']['survival'] for t in rand)),
                          dec(maximum(t['anatomy']['survival'] for t in rand)),dec(q['X_ratio'],7),g['totals']['collapse_p']])
    cross=d['t1b'];cutrows=[]
    for j in range(4):
        a=[x['cutoffs'][j] for x in cross];cutrows.append([a[0][0],sum(v[3]>0 for v in a),min(v[3] for v in a),max(v[3] for v in a)])
    for x in cross:
        k={a:x[a] for a in ('X','place','alpha','lo','hi','z','c','m','A','B','J','H1_alone','H1_with_J',
                              'j_cov','j_relative','frechet','partition_frechet','mixed','first_positive_Q')}
        add('T1b','window',**k,**omc(x['omc']),mixed_by_arm=json.dumps(x['mixed_arms']))
        for exp,Q,J,H in x['cutoffs']:
            add('T1b','small_product',X=x['X'],place=x['place'],alpha=x['alpha'],cutoff_exponent=exp,Q=Q,J=J,floor=H)
        if 'budget' not in x:continue
        b=x['budget'];key={a:x[a] for a in ('X','place','alpha','z')}
        cap=b['ceiling'];valid=[p for p,v in b['one_cut'] if v<cap]
        twcaps.append([x['place'],x['X'],x['alpha'],dec(ratio(b['gain'],cap),6),dec(ratio(b['dyadic'],cap),6),
                       dec(ratio(b['naive'],cap),6),min(valid) if valid else '—',len(valid)])
        for q in b['bands']:add('T1b','per_kill_band',**key,ceiling=cap,**q)
        for p,v in b['one_cut']:add('T1b','one_cut',**key,p=p,budget=v,ceiling=cap)
        for r in unblob(b['stages']):
            p,k,c,g,rep,j=map(int,r);add('T1b','conductor',**key,p=p,deaths=k,C=c,gain=g,repeats=rep,J=j)
    bands=defaultdict(list)
    shellfloor=defaultdict(list)
    for x in d['t2a']:
        f=x['floors'];shellfloor[x['scale']].append(f)
        add('T2a','shell',scale=x['scale'],s=x['s'],T=x['T'],A=x['A'],B=x['B'],W=x['W'],
            trim_floor=f[0],split_floor=f[1],hybrid_floor=f[2])
        for b in x['bands']:
            k={v:b[v] for v in ('bank','K','end','Kmax','group')}
            bands[x['scale'],b['bank'],b['group']].append(b)
            add('T2a','band',scale=x['scale'],s=x['s'],**k,**{v:b[v] for v in ('a','G','N','P','Q','L','Lc','kappa','floor')},
                weighted16=b.get('weighted16'),split_floor=b.get('split_floor'))
            for q in b.get('strata',[]):
                add('T2a','stratum',scale=x['scale'],s=x['s'],**k,**q)
    peak=[]
    for S,f in shellfloor.items():
        entries=[]
        for bank in ('dense','sparse'):
            for g in ('bulk','terminal'):
                z=bands[S,bank,g];entries.append(dec(maximum(b['kappa'] for b in z),4))
                if g=='terminal':entries.append(dec(maximum(b['weighted16'] for b in z),4))
        peak.append([S,*entries,*[min(b[i] for b in f) for i in range(3)]])
    leg=defaultdict(list)
    for r in d['t2b']:
        for q in r['runs']:
            rule,seed=q['rule'],q['seed'];k=dict(scale=r['scale'],s=r['s'],z=r['z'],rule=rule,seed=seed)
            m,n,g,v=q['tiles'][0][0]
            leg[r['scale']].append(q)
            add('T2b','shell_control',**k,m=m,live=n,actual_spend=g,ceiling=m*(m+1),X_ratio=v,
                survival=q['ratio'],collapse=q['collapse'],**(r['owners'] if not rule else {}))
            for j,tiles in enumerate(q['tiles']):
                mx=maximum(t[3] for t in tiles)
                add('T2b','tile_max',**k,depth=j,X_ratio=str(mx) if mx is not None else None)
    legrows=[]
    for s,x in leg.items():
        p=[q for q in x if not q['rule']];g=[q for q in x if q['rule']==1];r=[q for q in x if q['rule']==2]
        legrows.append([s,len(p),dec(median(Fraction(q['ratio']) for q in p)),dec(median(Fraction(q['ratio']) for q in r)),
                        sum(q['W']==0 for q in g),dec(maximum(q['tiles'][0][0][3] for q in p),9),
                        dec(maximum(t[3] for q in p for t in q['tiles'][4]),9)])
    gold=[];sg=d['t3']['seams']
    for r in d['t3']['cubic']:
        o={k:v for k,v in r.items() if k not in ('omc','owners','ambient_digests')}
        add('T3','cubic',**o,**{k:v for k,v in omc(r['omc']).items() if k!='W'})
        gold.append([r[k] for k in ('E','z','F','W','U','ambient_clip','ambient_half','ratio_clip','ratio_half')])
    for r in sg:
        add('T3','seam',**{k:v for k,v in r.items() if k not in ('omc','owners')},**omc(r['omc']))
    for r in d['t3']['siblings']:add('T3','siblings',**r)
    coupled=[]
    for r in d['t3']['coupled']:
        for cell in r['results']:add('T3','coupled_cell',N=r['N'],**cell)
        add('T3','coupled_slide',**{k:v for k,v in r.items() if k not in ('results','Bmax','prior_min','phase_cap_min','coupled_min')})
        coupled.append([r['N'],r['targets'],dec(r['prior_min'],7),dec(r['phase_cap_min'],7),dec(r['coupled_min'],7),r['passes']])
    wave=d['t4'];single=[];two=[]
    for r in wave['solo']:
        first=r['first_certificate']
        add('T4','single_wave',**{k:v for k,v in r.items() if k not in ('first_certificate','crt_obstruction','above30m_certificate')},
            **({k:first[k] for k in ('k_over_W','phi','lp_count','gp_count')} if first else {}))
        single.append([r['width'],*r['gap'],r['prefix_min'],r['prefix_at'],r['first'] if first else '—',
                       *([first['k_over_W'],first['phi'],first['lp_count'],first['gp_count']] if first else ['—']*4)])
    ext={(r['carrier'],r['width']):r for r in wave['dual_aligned_extension']}
    for r in wave['bilateral']['summary']:
        c,w=r['carrier'],r['width'];ph=r['phase_first'];a=r['aligned_first']
        ex=ext.get((c,w));hit=a or (ex['first'] if ex else None)
        add('T4','paired_wave',carrier=c,width=w,entry=r['entry'],tiles=r['tiles'],empty=r['empty'],
            aligned_tiles=r['aligned_tiles'],aligned_empty=r['aligned_empty'],first_phase=ph['E'] if ph else None,
            first_aligned=hit['E'] if hit else None,extended_to=ex['horizon'] if ex else None)
        two.append([c,w,r['tiles'],r['empty'],ph['E'] if ph else '—',hit['E'] if hit else '—',
                    ex['horizon'] if ex else wave['bilateral']['to_E']])
        for tag,f in [('first_reflected',ph),('first_both_aligned',hit)]:
            if f:add('T4',tag,carrier=c,width=w,**{k:v for k,v in f.items() if k!='omc'},**omc(f['omc']))
    prom=[]
    for r in wave['promotions']:
        f=r['first'];add('T4','promotion',**{k:v for k,v in r.items() if k!='first'},first_phase=f['E'] if f else None)
        if r['tiles']:prom.append([r['N'],r['width'],r['alignment'],r['tiles'],r['empty'],r['min'],f['E'] if f else '—'])
    chart=unblob(wave['bilateral']['charts']);widths=[r['width'] for r in wave['solo']]
    def chain(mask,ws):
        return next((w for w in ws if mask&(1<<widths.index(w))),None)
    for j,v in enumerate(chart):
        E=wave['bilateral']['from_E']+2*j
        fields={}
        for c,q in zip(('middle','extremis'),v,strict=True):
            a,s,b,t=map(int,q)
            values=dict(eligible=a,clear=s,aligned_eligible=b,aligned_clear=t,
                reflected_crit_factorial=chain(s,(6,24,120,720)),reflected_crit_primorial=chain(s,(6,30,210)),
                aligned_crit_factorial=chain(t,(6,24,120,720)),aligned_crit_primorial=chain(t,(6,30,210)))
            fields.update({c+'_'+key:val for key,val in values.items()})
        add('T4','width_frontier',E=E,**fields)
    cols=list(dict.fromkeys(k for r in rows for k in r));tmp=D/'batch11_summary.pending'
    with tmp.open('w',newline='') as f:
        w=csv.DictWriter(f,cols);w.writeheader();w.writerows(rows)
    assert tmp.stat().st_size<20_000_000
    tmp.replace(D/'batch11_summary.csv')
    run=sum(sum(v[1:]) for v in times.values())+times['t3'][0]+times['t4'][0]+times['t1b'][0]
    remaining_share=times['t3'][0]+sum(times['t3'][1:])
    share=Fraction(str(remaining_share))/Fraction(str(run));assert share<=Fraction(15,100)
    history=D/'superseded_t3_timing.log'
    exploratory=sum(sum(v) for v in json.loads(history.read_bytes()).values()) if history.exists() else 0
    inclusive=Fraction(str(remaining_share+exploratory))/Fraction(str(run+exploratory))
    assert inclusive<=Fraction(25,100)
    tw=d['t1a'];greedy=sum(r['runs'][1]['totals']['survivors']==0 for r in tw)
    vals=[]
    for r in d['t2a']:
        if r['s']==299999997:
            vals=[b for b in r['bands'] if b['bank']=='dense' and b['group']=='terminal']
    s=vals[0]
    out=['# Codex Gap Placement Batch 11','November 25, 2026 · ExactFlickerTheorem',
         'Six independent audits recorded zero soundness violations. The five fast receipts rebuilt byte-for-byte before the audit opened any upper mask. T2b used the verified frozen SHA-256 and independently replayed every shell, schedule and tile. Its scalar all-phase maximum check covers the 24 smallest shells, with a byte-exact producer fixture on shell 10,000.',
         '## T1 · Twin per-kill budgets and constructive bilateral credit',
         f'The {greedy} greedy translated schedules in T1a spent the entire index collapse budget. For the two physical alpha65 placements at 10¹⁰ the final excess ratios are {dec(tw[-2]["runs"][0]["X_ratio"],7)} and {dec(tw[-1]["runs"][0]["X_ratio"],7)}. The observed head survival fractions approach the proposed Buchstab and translated Mertens reference values on these carriers. Two proper late divisors on a head-surviving arm must leave a third prime factor above the head cutoff, except when the number equals their product. The translated schedules can intersect without these physical divisibility constraints. The exact near-diagonal semiprime cases and all repetitions remain in the raw stage ledgers.',
         table(['Placement','X','Pinned W/m','Min seeded W/m','Max seeded W/m','Pinned X/Xmax','Greedy collapse p'],model),
         'For the G2.44 receiver, each C is the greatest actual single deletion gain in its prime-clock band. The per-kill budget is the sum of kC over bands with k distinct first removals. Every dyadic band aggregate and every tested two-block dyadic cut on the 16 pinned windows is below the collapse ceiling. The naive empirical cap counts all eligible primes at the maximum observed aggregate conductor gain and also stays below the ceiling on these pinned carriers. The greedy translated schedules reach the ceiling, so any sound cap on those schedules is at least the ceiling. These measured bounds use exact stage geometry and its verified death order.',
         table(['Placement','X','α×100','Spend / ceiling','Dyadic cap / ceiling','Naive cap / ceiling','First passing dyadic cut','Passing cuts'],twcaps),
         'The small-product credit counts a slot once when each arm has a guarded late divisor under Q. Monotonicity in Q gives the first successful tested cutoff for each window. The cross-correlation is diagnostic. Its exact relative factor ranges from '+dec(minval(r['j_relative'] for r in cross))+' to '+dec(maximum(r['j_relative'] for r in cross))+'. The Fréchet floor is the sharp universal marginal-only lower bound. Applying it separately to 32 index blocks gives a constructive refinement. The paired Regime-3 credit counts the union of dense/dense, dense/sparse, sparse/dense and sparse/sparse hits. The CSV retains the four components.',
         table(['Cutoff exponent ×100','Positive H1 floors / 48','Least H1 floor','Greatest H1 floor'],cutrows),
         f'Blockwise Fréchet gives positive H1 floors on {sum(r["H1_alone"]+r["partition_frechet"]>0 for r in cross)}/48. Mixed Regime-3 pairing gives positive H1 floors on {sum(r["H1_alone"]+r["mixed"]>0 for r in cross)}/48. The full guarded bilateral arithmetic gives the exact PA–PA count on all 48 windows.',
         '## T2 · Legendre terminal bands and all-phase controls',
         'Each clipped terminal band uses sixteen equal-cardinality odd-index strata. The piecewise geometric weight is its mean raw pair count. The weighted concentration is the product of total composite weight and weighted inverse-square energy divided by the squared composite hit count. Taking the exact pointwise multiplicity as weight gives one identically, so the sixteen-stratum version measures how much geometry explains before resolving individual points. Zero-weight strata carry zero hits.',
         f'On shell 299,999,997 at K={s["K"]:,}, the original clipped peak is {dec(s["kappa"],4)}. The sixteen-stratum weighted value is {dec(s["weighted16"],4)} and the largest within-stratum composite concentration is {dec(maximum(q["kappa"] for q in s["strata"]),4)}. The exact first, midpoint and last odd geometric probes give {s["probes"]}. The surviving dispersion is larger than the reduction from coarse normalization. A uniform bound over growing shells requires additional control of sparse within-stratum support.',
         table(['S','Dense bulk max','Dense terminal max','Weighted dense max','Sparse bulk max','Sparse terminal max','Weighted sparse max','Min trim H1','Min split H1','Min hybrid H1'],peak),
         'The split floor sums the exact integer lower floors over disjoint strata. The hybrid keeps the greater of the whole-band and split floors per band. The pinned and seeded Legendre medians approach the proposed single-arm Buchstab and Mertens reference values. The all-phase greedy rule uses the smallest residue attaining the maximum immediate deletion count. Every shell has whole-shell and depth 0–4 exact excess in the CSV and receipts.',
         table(['S','Shells','Pinned median W/m','Seeded median live/m','Greedy collapses','Largest pinned whole X/Xmax','Largest pinned depth-4 X/Xmax'],legrows),
         '## T3 · Exact cubic carrier and v39 two-seam aperture',
         table(['E','z','F','W','U','Clipped ambient S₂','Half-bank S₂','U / clipped','U / half bank'],gold),
         f'All {len(gold)} anchor or terminal fixtures have W+U=F. The ambient column counts disjoint semiprime LPF bands within the physical upper carrier. The half-bank column counts the same bands over (E/2,E). The two-seam replay trims 120 at each end and uses actual PA–PA points on the prior sliver to measure and bracket G. The exact span inequality and bracketing pass on {sum(r["exact_gate"] for r in sg)}/{len(sg)} rail fixtures. The sufficient symmetric 5G inequality with its seam hypotheses passes on {sum(r["symmetric_gate"] for r in sg)}/{len(sg)}. Sibling-wave residue checks verify at most one hit at each tested power. Batch 10 retains the exhaustive witness census on the three slides.',
         'Eight contiguous blocks crossed with every even Mod-420 residue exhaust the three slides. The exact pooled late-loss first moment and the maximum pointwise late loss are retained per cell. The latter couples the LPF bucket caps through one common loss budget. The variance upper bounds use directed integer ceilings with denominator 2⁴⁰. The worst-cell safety values give rigorous full-slide lower bounds. The last column counts all lags covered by a cell with safety strictly greater than one.',
         table(['N','All even lags','Batch 10 lower','Wheel-only lower','Coupled lower','Lags certified >1'],coupled),
         '## T4 · First full wave obstruction',
         f'The single-arm sweep checks every aligned tile from W to {wave["solo"][0]["horizon"]:,}. A run between consecutive primes p and q can contain an empty aligned tile only if an integer k satisfies p < kW and (k+1)W ≤ q. The 23 to 29 gap meets the length-six test and misses the alignment test. Each first empty tile has its full rough-slot LPF and GPF partition in the receipt. A separate CRT construction gives an aligned empty tile for every tested width, including width 720.',
         table(['Width','First gap left','First gap right','Min in [W,W²)','First minimizer','First empty lo','lo/W²','φ(W)','Distinct LPFs','Distinct GPFs'],single),
         'The bilateral prefix scans every even target from 4 to 60,060. The reset stride is 24. The middle chart clips both physical arms to the A.7 repeating middle. Extremis uses half the factorial anchor with A²≤H, then clips both seams. A lower-aligned tile always has a phase-locked reflected tile. The both-aligned chart restricts to E divisible by width, so both odd physical banks share the zero phase. The extended search starts immediately after the complete prefix for widths without a both-aligned obstruction there. Separate promotion panels report the first 1,464 physical units after each factorial-square promotion.',
         table(['Carrier','Width','Prefix tiles','Prefix misses','First reflected-phase E','First both-aligned E','Both-aligned search cap'],two),
         table(['N','Width','Alignment','Tiles','Misses','Minimum pairs','First empty E'],prom),
         'The per-target width bisection is computed along the two divisibility chains (6,24,120,720) and (6,30,210). The CSV records the first admitted width in each chain with zero misses and the complete eligible and clear masks. A passing small width transfers to admitted multiples by partition. The two chains provide a frontier for the incomparable widths. Across increasing scale each fixed-width prefix remains clear up to its first recorded obstruction. The CRT witness gives a finite upper bound in the single-arm chart. Symbolic scale convergence requires a growing-width bound.',
         '## Custody and runtime',
         table(['Stage','SHA-256','Freeze s','Rebuild s','Audit s'],[[t,audit[t]['sha256'],
            f'{times[t][0]:.2f}',f'{times[t][1]:.2f}' if t!='t2b' else 'frozen reuse',f'{times[t][2]:.2f}'] for t in TOPICS]),
         f'T3 used {remaining_share:.2f} of {run:.2f} seconds in the final remaining custody phases ({dec(share*100,2)}%). This includes new freezes, fast rebuilds and all independent audits. The initial aperture-only pass and an exploratory verbose serialization were superseded. Including {exploratory:.2f} seconds of superseded T3 runs, Goldbach used {dec(inclusive*100,2)}% of measured remaining topic time.',
         'Run the remaining custody phases with `python3 -B b11_batch.py --execute`. The runner also exposes `--prospective-only`, `--audit` and `--summarize`. [All-scale identities and G2.45 handoff](ARITHMETIC_IDENTITIES_Batch11.md) · [CSV](batch11_summary.csv) · [Audit manifest](batch11_audit.json)']
    store(D/'REPORT_Codex_GapPlacement_Batch11.md',('\n\n'.join(out)+'\n').encode())
    store(D/'batch11_audit.json',encoded(dict(soundness_violations=0,topics=audit,timings=times,
              goldbach_share_remaining=str(share),remaining_topic_seconds=round(run,6),
              superseded_goldbach_seconds=exploratory,goldbach_share_including_superseded=str(inclusive),csv_rows=len(rows))))

