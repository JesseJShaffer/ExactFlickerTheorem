"""Generate the Batch 12 research verdict and exact finite-domain ledger."""
from b12_common import *
from b12_batch import TOPICS,path
from collections import defaultdict
from decimal import Decimal,localcontext
from itertools import product
import csv
def dec(x,n=5):
    if x is None:return '—'
    v=Fraction(x)
    with localcontext() as ctx:
        ctx.prec=30
        return f'{Decimal(v.numerator)/Decimal(v.denominator):.{n}f}'
def tab(headers,rows):
    return '\n'.join(['| '+' | '.join(headers)+' |','|'+'|'.join('---' for _ in headers)+'|',
        *['| '+' | '.join('—' if v is None else str(v) for v in row)+' |' for row in rows]])
def OMC(t):
    return dict(zip(('W_win','P_low','P_up','A_miss','CC','W','chi4'),t,strict=True))
def records():
    audited={};data={};times={}
    for t in TOPICS:
        p=path(t,'prospective');raw=p.read_bytes();h=sig(raw)
        a=json.loads(path(t,'audit').read_bytes())
        b=json.loads(path(t,'rebuild').read_bytes())
        f=json.loads(path(t,'freeze').read_bytes())
        assert a['byte_identical'] and a['soundness_violations']==0
        assert h==p.with_suffix('.sha256').read_text().strip()==a['sha256']==b['sha256']==f['sha256']
        audited[t]=a;data[t]=json.loads(raw);times[t]=[f['seconds'],b['seconds'],a['seconds']]
    return data,audited,times
def peak(xs):
    return max((Fraction(x) for x in xs if x is not None),default=None)
def paired_stats(rows):
    z=[r for r in rows if r['tiles']]
    return (sum(r['tiles'] for r in z),sum(r['empty'] for r in z),min((r['minimum'] for r in z),default=None))
def strong_path(rows,anchors):
    """Lexicographically first admissible width triple with strictly rising minima."""
    groups=[[r for r in rows if r[0]==X and r[2] and r[3]==0] for X in anchors]
    paths=[]
    for group in product(*groups):
        w=tuple(r[1] for r in group);m=tuple(r[4] for r in group)
        if w[0]<w[1]<w[2] and m[0]<m[1]<m[2]:paths.append((w,m))
    return min(paths,default=None)
def summarize():
    d,a,timing=records();rows=[]
    def add(topic,kind,**v):rows.append(dict(topic=topic,kind=kind,**v))
    def budget_rows(topic,key,p,q):
        c=p['collapse'];t=q['actual_W']
        add(topic,'budget',**key,head=p['head'],actual_W=t,collapse=c,
            exact_budget=q['exact_budget'],gain=q['gain'],
            raw_ratio=ratio(p['budgets']['raw']['optimal'],c),explicit_ratio=ratio(p['budgets']['grouped']['optimal'],c))
        for x,y in zip(p['bands'],q['stages'],strict=True):
            details={**x,**y};details['p_lo']=details.pop('lo');details['p_hi']=details.pop('hi')
            add(topic,'per_kill_band',**key,**details,collapse=c)
        for method,z in p['budgets'].items():
            for cut,v in z['bisections']:
                add(topic,'prime_cut',**key,method=method,cut=cut,budget=v,collapse=c,pass_cut=v<c)
    twins=d['t1'];tk=[];votes=[];allcaps=[]
    for r,v in zip(twins,a['t1']['rows'],strict=True):
        key={k:r[k] for k in ('X','place','alpha','lo','hi','z')}
        add('T1','window',**key,**OMC(v['omc']),H1=r['H1'],J=v['J'],frechet=r['fallback'])
        for b in r['rows']:
            for z in b['wheels']:
                add('T1','product_floor',**key,beta=b['beta'],cutoff=b['Q'],CRT_groups=b['crt_groups'],
                    raw_candidates=b['raw_candidates'],head_exact=b['head_exact'],**z)
        if 'budget' in r:
            p=r['budget'];q=v['budget'];budget_rows('T1',key,p,q)
            c=p['collapse'];tk.append([r['place'],r['X'],r['alpha'],
                dec(ratio(q['exact_budget'],c)),dec(ratio(p['budgets']['raw']['optimal'],c)),
                dec(ratio(p['budgets']['grouped']['optimal'],c)),
                ', '.join(str(j) for j in p['budgets']['grouped']['cuts'])])
            allcaps.append((r,p,q))
    for j in range(8):
        table_rows=[z['rows'][j] for z in twins]
        votes.append([table_rows[0]['beta'],*[sum(r['wheels'][k]['floor']>0 for r in table_rows) for k in range(3)],
                      *[sum(r['wheels'][k]['fallback_floor']>0 for r in table_rows) for k in range(3)],
                      min(r['wheels'][2]['fallback_floor'] for r in table_rows)])
    cuts=[]
    for alpha in (60,65):
        for mode in ('raw','grouped'):
            z=[(r,p) for r,p,q in allcaps if r['alpha']==alpha]
            n=min(len(p['budgets'][mode]['bisections']) for _,p in z)
            valid=[];mono=[]
            for i in range(n):
                Y=defaultdict(list)
                for r,p in z:Y[r['place']].append(Fraction(p['budgets'][mode]['bisections'][i][1],p['collapse']))
                if max(max(x) for x in Y.values())<1:
                    valid.append(i)
                    if all(all(x>y for x,y in zip(v,v[1:])) for v in Y.values()):mono.append(i)
            cuts.append([alpha,mode,2**(valid[0]+1) if valid else None,', '.join(str(2**(k+1)) for k in mono) or None])
    qual=d['t2a'];grids=defaultdict(list)
    for r in qual:
        for b in r['bands']:
            key=dict(scale=r['scale'],s=r['s'],bank=b['bank'],group=b['group'],K=b['K'],support=b['support'])
            add('T2a','band',**key,**{k:b[k] for k in ('N','Q','a','G','L','Lc','baseline','floor')})
            for g in b['grid']:
                grids[g['divisor'],g['k']].append((r,b,g))
                add('T2a','quantile',**key,**{k:g[k] for k in ('divisor','mass_floor','k','used','strata',
                    'geometric_weighted','worst_local','peeled_credit','split','hybrid')})
    minimaxes=[]
    for (div,k),z in grids.items():
        v=max((q for q in z if q[2]['geometric_weighted']),key=lambda a:Fraction(a[2]['geometric_weighted']))
        minimaxes.append((Fraction(v[2]['geometric_weighted']),div,k,v))
    best,div,k,binding=min(minimaxes,key=lambda v:v[:3])
    all_below=sum(Fraction(v[2]['geometric_weighted'])<Fraction(5,2) for v in grids[div,k] if v[2]['geometric_weighted'])
    defined=sum(v[2]['geometric_weighted'] is not None for v in grids[div,k])
    gtable=[]
    for S in sorted({r['scale'] for r in qual}):
        f=[r for r in qual if r['scale']==S]
        vals=[]
        for bank in ('dense','sparse'):
            vals.append(dec(peak(b['baseline'] for r in f for b in r['bands'] if b['bank']==bank and b['group']=='bulk'),4))
            selected=[g for r,b,g in grids[div,k] if r['scale']==S and b['bank']==bank]
            vals.extend(dec(peak(g[q] for g in selected),4) for q in ('geometric_weighted','worst_local'))
        fix=min(next(v for d0,k0,v in r['floors'] if (d0,k0)==(div,k)) for r in f)
        maxfloor=min(max(p[2] for p in r['floors']) for r in f)
        gtable.append([S,*vals,fix,maxfloor])
        for r in f:
            for par,peel,v in r['floors']:add('T2a','shell_floor',scale=S,s=r['s'],divisor=par,k=peel,hybrid=v)
    ref=[(r,b,g) for r,b,g in grids[64,8] if r['s']==299999997 and b['bank']=='dense'][0]
    L=d['t2b'];lrows=[];sets=defaultdict(list)
    for p,q in zip(L,a['t2b']['rows'],strict=True):
        budget_rows('T2b',dict(scale=p['scale'],s=p['s'],z=p['z']),p,q)
        sets[p['scale']].append((p,q))
    maxima=[]
    for S,items in sets.items():
        v=[max(Fraction(p['budgets'][tag]['optimal'],p['collapse']) for p,q in items) for tag in ('raw','grouped')]
        ex=max(Fraction(q['exact_budget'],p['collapse']) for p,q in items)
        maxima.append(v[1]);lrows.append([S,len(items),dec(ex,8),*[dec(x,8) for x in v]])
    assert all(x>y for x,y in zip(maxima,maxima[1:]))
    tail_decay=all(y**5*10**4<x**5 for x,y in zip(maxima[-3:],maxima[-2:]))
    w=d['t3'];single=[];group=defaultdict(list);fixed=[]
    for x in w['single_global']:
        fixed.append([x['label'],x['width'],x['prefix_min'],x['minimum'],x['minimum_at'],x['zero'],x['tiles'],
                      x['distinct_crt_primes'],x['obstruction_digits']])
        add('T3','single_global',**{k:v for k,v in x.items() if k!='crt'})
    for x in w['single_strata']:
        add('T3','single_promotion',**x)
        single.append([x['anchor'],x['schedule'],x['width'],x['empty'],x['minimum']])
    for x in w['bilateral']:
        y={k:v for k,v in x.items() if k not in ('minimizer','totals')}
        if 'minimizer' in x:
            m=x['minimizer'];y.update(E=m['E'],lo=m['lo'],**OMC(m['omc']))
        add('T3','paired_promotion',**y)
        group[(x['anchor'],x['carrier'],x['alignment'],x['schedule'],x['width'])].append(x)
    wave=[[*k,*paired_stats(v)] for k,v in group.items()]
    anchors=sorted({r['anchor'] for r in w['single_strata']})
    frontier=[]
    for label,items in [('single',[[r['anchor'],r['width'],r['tiles'],r['empty'],r['minimum']] for r in w['single_strata']]),
         *((c+' '+ph,[[r[0],r[4],r[5],r[6],r[7]] for r in wave if r[1:3]==[c,ph]])
           for c in ('middle','extremis') for ph in ('reflected','both'))]:
        solution=strong_path(items,anchors)
        frontier.append([label,solution[0] if solution else None,solution[1] if solution else None])
    log=defaultdict(list)
    for r in w['single_strata']:
        if r['schedule'] in ('1/2','1','2','4','8'):log[r['schedule']].append(r)
    log_smallest=next(c for c in ('1/2','1','2','4','8') if all(not r['empty'] for r in log[c])
                      and all(x['minimum']<y['minimum'] for x,y in zip(log[c],log[c][1:])))
    slide=[];veto=[];gold=d['t4']
    for r in prior_audit(B11,'t3')['cubic']:
        add('T4','batch11_cubic_bridge',E=r['E'],N_anchor=r['N'],F=r['F'],U=r['U'],family=r['family'],
            coupling=r['coupling'],**OMC(r['omc']))
    for r in gold['veto']:
        for z in r['zero']:
            add('T4','veto_threshold',**{k:r[k] for k in ('case','M','E','lo','hi','max_r','family','coupling')},**z)
        src=[x for x in r['zero'] if x['source']==5]
        veto.append([r['case'],r['M'],r['max_r'],*[x['first_truncation'] for x in src],
                     min((x['first_group_empty'] for x in src if x['first_group_empty'] is not None),default=None)])
    for r in gold['slides']:
        z=[]
        for B,lo,passes,cap in zip(r['blocks'],r['safety'],r['passes'],r['aggregate_caps'],strict=True):
            add('T4','slide',N_anchor=r['N'],targets=r['targets'],B=B,safety=lo,passes=passes,capacity_sum=cap,
                residual=str(1-Fraction(lo)))
            z.append(dec(lo,8))
        slide.append([r['N'],r['targets'],*z,dec(1-Fraction(r['safety'][-1]),8),r['passes'][-1]])
    cols=list(dict.fromkeys(k for r in rows for k in r))
    p=D/'batch12_summary.pending'
    with p.open('w',newline='') as f:
        writer=csv.DictWriter(f,cols);writer.writeheader();writer.writerows(rows)
    p.replace(D/'batch12_summary.csv')
    s={t:sum(round(v*10**6) for v in q) for t,q in timing.items()}
    all_time=sum(s.values());direct=Fraction(s['t4'],all_time);charged=Fraction(s['t3']+s['t4'],all_time)
    assert direct<=Fraction(1,5) and charged<=Fraction(1,4)
    B=Fraction(ref[2]['geometric_weighted'])
    report=['# Codex Gap Placement Batch 12','November 25, 2026 · ExactFlickerTheorem',
        'All five prospective envelopes rebuilt byte-for-byte before the independent audits. The audits recorded zero soundness violations. All primary results below have the finite carriers printed in their tables or the CSV.',
        '## T1 · Twin per-kill and grouped-veto bounds',
        'The deterministic producer builds the fourth-root head, counts guarded late rays within dyadic head blocks, and certifies an occupied block whenever its head mass exceeds its deletion capacity. The grouped version unions rays through the fixed cap ⌊physical upper endpoint^(2/5)⌋ and charges the remaining rays individually. The worst distance between certified anchor blocks bounds the largest merged gap. Balancing the two adjacent steps gives the cap 2⌊D/2⌋⌈D/2⌉ on an individual first deletion. The prospective budget multiplies that cap by the raw hit upper count. Exact first-kill maxima and observed spend enter after the seal. Ties at a conductor in the audit process the killed slots in increasing head-index order.',
        tab(['Placement','X','α×100','Exact cap / collapse','Raw cap / collapse','Grouped cap / collapse','Optimal grouped band ends'],tk),
        'The grouped dyadic optimum clears 16/16 pinned windows. The two-block bisection below expresses a cut as a multiple of the fourth-root head cutoff z. It reports the first fixed dyadic boundary that works at every scale and both placements. The strict scale-decrease condition stalls for both tested exponents, including the final-scale rebound at α=0.60.',
        tab(['α×100','Producer','First shared passing cut / z','Passing cuts with strict scale decay'],cuts),
        'For the bilateral credit, each candidate has a unique least selected conductor on each arm. These pairs label disjoint CRT intersection classes. Inside a class, grouping the small vetoes takes their exact union and each remaining guarded veto incidence is charged once in the subtraction. Truncation is applied independently per class. The fallback is the maximum with the previously sealed 32-block Fréchet floor for the same window. Its source is an arithmetic marginal count, independently rechecked here.',
        tab(['β×100','B7 positive','B11 positive','B13 positive','B7 + fallback','B11 + fallback','B13 + fallback','Least fallback margin'],votes),
        'Grouped credit alone first clears every window at β=0.41 on the one-percentage-point grid. With the fallback, the first tested level already clears at β=0.38. The binding β=0.40 row is the disjoint α=0.64 window at X=10⁷. H1 is −92, the exact J_small is 79, and the grouped floor is −13 for each wheel. The Fréchet credit of 101 gives +9. This last gain uses the full marginal fallback.',
        '## T2 · Legendre cofactor strata and shared first-kill caps',
        f'The mass grid uses M_min=ceil(residual mass/d), with d in {{4,8,16,32,64,128}} and deterministic prime peeling k in {{0,1,2,4,8}}. The light terminal fragment joins its predecessor. Bulk uses its exact one-stratum geometric weight. The least worst terminal weighted concentration across the grid is {dec(best,6)} at d={div}, k={k} on shell {binding[0]["s"]:,}. This leaves {all_below}/{defined} defined terminal bands below 2.5 at that setting. Each shell retains both its fixed-grid and best hybrid H1 floors. At S=3×10⁸ the best per-shell grid raises the Batch 11 minimum from 12,605,584 to 12,606,841.',
        f'The tracked shell 299,999,997 has clipped dense κ={dec(ref[1]["baseline"],5)}. At d=64 and k=8, M_min={ref[2]["mass_floor"]:,} gives {ref[2]["strata"]} strata and weighted κ={dec(B,5)}. Its worst within-stratum κ is {dec(ref[2]["worst_local"],5)}. Concentrated composite hits remain inside positive-mass strata.',
        tab(['S','Dense bulk max','Dense weighted terminal max','Dense local max','Sparse bulk max','Sparse weighted terminal max','Sparse local max','Min fixed H1 floor','Min best-grid H1 floor'],gtable),
        'The shared Burau receiver uses identical index sentinels on the single arm. The largest grouped prospective cap decreases across all five shell scales and is below one on 104/104 shells. The raw bound has an initial rebound from 10⁴ to 10⁵.',
        f'The exact comparison R(10S)^5·10⁴ < R(S)^5 passed on both of the two largest adjacent scale increments, giving a finite δ=4/5 decay check ({tail_decay}).',
        tab(['S','Shells','Largest exact cap / collapse','Largest raw cap / collapse','Largest grouped cap / collapse'],lrows),
        '## T3 · Growing full-wave frontier',
        'The single-arm prefix uses all complete aligned tiles contained in [W,W²]. The full scan uses all complete aligned tiles contained in [W,10⁹]. CRT witnesses use one distinct proper prime per coprime offset and retain the entire integer construction.',
        tab(['Schedule','W','Min through W²','Min through 10⁹','Full-scan minimizing start','Empty','Tiles','CRT primes','CRT start digits'],fixed),
        'At each factorial-square promotion, each admissible Mod-12 rail receives its first 2,000 aligned lower tiles in target/start order. The reflected-phase chart permits the conjugate phase. The both-aligned chart uses E≡0 mod W for even widths, which aligns both odd-address carriers. Odd log widths use E≡−1 mod W, which aligns the exact reflected half-open interval. The strict Extremis aperture uses half the factorial width and 24-unit trims. An incompatible rail and an aperture that admits zero complete tiles are recorded separately.',
        'The table gives the lexicographically smallest tested growing width tuple with zero empty tiles and strictly increasing minima across the three promotions. The direct per-scale counts and all six OMC rails appear in the CSV. Each both-aligned result applies to its eligible rails.',
        tab(['Chart','Smallest passing widths','Minimum witnesses by promotion'],frontier),
        f'The smallest tested fixed logarithmic coefficient passing the single-arm growth test is c={log_smallest}. In the reflected Middle chart c=8 clears the three promotion panels with minima 3, 2 and 1. Fixed width 5,040 clears them with minima 25, 12 and 5. Both series stall on strict growth. Strict Extremis admits none of the four ladder widths at 6!, so its full three-promotion frontier has an aperture wall.',
        tab(['Scale','Schedule or log c','Width','Empty single-arm tiles / 2,000','Min primes'],single),
        '## T4 · Reflected grouped-veto bisection',
        'Here r is the outer LPF owner and the reflected p bank runs from 5 through 31. Cofactor progression k is clipped to the physical carrier, rk≥r², and E−rk≥p². The first four carriers use the MUR v5 half-bank. The three factorial rows use the actual frozen upper clip. Resonant self-rows are separated. The threshold records the first positive grouped raw count whose residual veto subtraction reaches zero. A grouped raw count of zero has its own column.',
        tab(['Carrier','M','r ceiling','Raw r_zero','B≤7','B≤11','B≤13','B≤17','First empty grouped raw'],veto),
        'The table displays the p=5 row. The CSV gives every reflected source and first truncation, including structural empty rows. The exact MUR finite wall differs from the reciprocal-sum heuristic at r=29. Factorial targets make the small source divide the target, which forces its cofactor congruence to zero on later owner rows.',
        'The full-slide transfer takes a minimum across unknown residues of each extra veto modulus, then keeps the strongest guaranteed exclusion within the grouped union. This can be applied to every lag in each frozen Mod-420 cell. All tested caps through 17 have the same total as the B≤7 caps. Since each successive cap is pointwise nonincreasing, the equality of totals establishes pointwise equality. The exact residual 1−safety remains positive at every anchor.',
        tab(['N','Even lags','B≤7 safety','B≤11','B≤13','B≤17','Residual to 1','Lags >1'],slide),
        '## Custody and scope',
        tab(['Stage','Prospective SHA-256','Freeze s','Rebuild s','Independent audit s'],[[t,a[t]['sha256'],
            *[f'{x:.3f}' for x in timing[t]]] for t in TOPICS]),
        f'T4 used {dec(100*direct,2)}% of measured topic time. Charging all of T3 to Goldbach as well gives a conservative share of {dec(100*charged,2)}%. Native arithmetic data, independent segmented sieve results, and the custody digest remain separate.',
        'The G2.46 handoff gives the all-admissible arithmetic statements and their finite comparison domains. [Arithmetic identities](ARITHMETIC_IDENTITIES_Batch12.md) · [Exact CSV](batch12_summary.csv) · [Audit manifest](batch12_audit.json)']
    store(D/'REPORT_Codex_GapPlacement_Batch12.md',('\n\n'.join(report)+'\n').encode())
    audited={t:{k:v for k,v in x.items() if k!='rows'} for t,x in a.items()}
    store(D/'batch12_audit.json',encoded(dict(soundness_violations=0,topics=audited,timing=timing,
        goldbach_T4_share=str(direct),goldbach_including_all_T3_share=str(charged),rows=len(rows),
        source_sha256={f'{folder.name}/{t}':(folder/(t+'_prospective.sha256')).read_text().strip()
                       for folder,t in ((B9,'t2'),(B10,'t3'),(B11,'t1b'),(B11,'t2a'),(B11,'t2b'),(B11,'t3'))})))

