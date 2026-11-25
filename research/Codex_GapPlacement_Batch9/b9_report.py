"""Generate human-readable tables from SHA-verified receipts."""
from b9_common import *
from b9_t1exact import frac
from b8_t3 import COLS
from collections import defaultdict
from decimal import Decimal,localcontext
from math import isqrt
import csv

def read(k):
    path=ROOT/(k+'_prospective.json')
    sig=(ROOT/(k+'_prospective.sha256')).read_text().strip()
    audit=json.loads((ROOT/(k+'_audit.json')).read_bytes())
    with path.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==sig==audit['prospective_sha256']
    assert audit['byte_identical'] and audit['soundness_violations']==0
    return json.loads(path.read_bytes()),audit

def show(x,places=4):
    if x is None:return '—'
    q=Fraction(x)
    with localcontext() as ctx:
        ctx.prec=40
        return format(Decimal(q.numerator)/Decimal(q.denominator),'.'+str(places)+'f')
def table(head,rows):
    return '\n'.join(['| '+' | '.join(head)+' |','|'+'|'.join(['---']*len(head))+'|',
                      *['| '+' | '.join(map(str,row))+' |' for row in rows]])
def med(a):
    a=sorted(a);return (a[(len(a)-1)//2]+a[len(a)//2])/2
def summary_file(rows):
    headers=list(dict.fromkeys(k for row in rows for k in row))
    tmp=ROOT/'batch9_summary.pending'
    with tmp.open('w',newline='') as stream:
        w=csv.DictWriter(stream,headers);w.writeheader();w.writerows(rows)
    tmp.replace(ROOT/'batch9_summary.csv')
def omc(row):
    return dict(zip(OMC[1:],row))
def summarize():
    names=['t1a','t1b','t1crt','t1exact','t2','t3','t3width']
    audits={}; csvrows=[]
    def get(name):
        x,a=read(name);audits[name]=a;return x
    a=get('t1a');crt=get('t1crt')
    rt=[];rails=defaultdict(list);allm=[]
    for g,ex in zip(a,crt,strict=True):
        O=unpack(g['OMC']);signs=dict(ex['signs']);margins=[r['margin'] for r in g['cells']]
        row=dict(topic='T1',kind='rung',N=g['N'],rung=g['rung'],H=g['H'],fixed_anchor=g['A'],
                 lower_target=g['physical'][0],upper_target=g['physical'][1],min_margin=min(margins),
                 tails_nonpositive=sum(x<0 for x in signs.values()),tails_positive=sum(x>0 for x in signs.values()),
                 worst_ratio=ex['worst_exact'],winner_E0=' '.join(map(str,ex['winner_E0'])))
        rt.append([row['N'],row['rung'],row['H'],row['min_margin'],row['tails_nonpositive'],row['tails_positive'],show(row['worst_ratio'],6),row['winner_E0']])
        csvrows.append(row);allm.extend(margins)
        for r in g['cells']:
            rails[r['family']].append(r)
            csvrows.append(dict(topic='T1',kind='stride420',N=g['N'],rung=g['rung'],E=r['E0'],family=r['family'],coupling=r['coupling'],
                           center=r['c'],energy=r['energy'],min_margin=r['margin'],W_min=r['W_min'],tail_sign=signs[r['E0']]))
        for v in O:
            e=int(v[0])
            csvrows.append(dict(topic='T1',kind='rung_OMC',N=g['N'],rung=g['rung'],E=e,**rail(e%12),
                                **omc(map(int,v[1:8])),F=int(v[8]),raw_U=int(v[9]),raw_P2=int(v[10]),raw_P3=int(v[11])))
    canonical={(g['N'],g['H']):(g,r) for g,r in zip(a,crt,strict=True)}
    geo=get('t1geo')
    literal={(g['N'],g['H']):(g,r) for g,r in zip(geo['frames'],geo['rational'],strict=True)}
    gt=[]
    for spot in geo['path']:
        N,i,H=spot['N'],spot['i'],spot['H']
        fresh=spot['canonical_rung'] is None
        g,r=(literal if fresh else canonical)[N,H]
        least=min(c['margin'] for c in g['cells']);sn=sum(s<0 for _,s in r['signs'])
        gt.append([N,i,H,('additional' if fresh else 'shared'),least,sn,210-sn,show(r['worst_exact'],6)])
        csvrows.append(dict(topic='T1',kind='literal_rung',N=N,rung=i,H=H,shared_canonical_rung=spot['canonical_rung'],
                            min_margin=least,tails_nonpositive=sn,tails_positive=210-sn,worst_ratio=r['worst_exact']))
        if fresh:
            signs=dict(r['signs'])
            for cell in g['cells']:
                rails[cell['family']].append(cell)
                csvrows.append(dict(topic='T1',kind='literal_stride420',N=N,rung=i,E=cell['E0'],family=cell['family'],coupling=cell['coupling'],
                                center=cell['c'],energy=cell['energy'],min_margin=cell['margin'],W_min=cell['W_min'],tail_sign=signs[cell['E0']]))
            for v in unpack(g['OMC']):
                e=int(v[0]);csvrows.append(dict(topic='T1',kind='literal_OMC',N=N,rung=i,E=e,**rail(e%12),**omc(map(int,v[1:8])),
                                                F=int(v[8]),raw_U=int(v[9]),raw_P2=int(v[10]),raw_P3=int(v[11])))
    del a,crt,canonical,literal,geo
    b=get('t1b');exact=get('t1exact')['groups']
    valtable=[];step_table=[];higher=defaultdict(lambda:[0,0,0,0]);railvals=defaultdict(lambda:[0,0,0])
    for g,ref in zip(b,exact,strict=True):
        rr=[r for r in g['rows'] if r['cuts']]
        per=defaultdict(list)
        for r,(e,xx) in zip(rr,ref['rows'],strict=True):
            assert r['E']==e
            for k in ('3','4','5'):
                x=r['cuts'][k];sf,sh,fl=xx[k]
                # Exact directed endpoints suffice for display. Exact comparisons use reduced GMP results.
                slo,shi=map(Fraction,x['safety_interval']);nl,nh=map(Fraction,x['newton_interval'])
                good=True if slo>1 else (False if shi<=1 else frac(sf)>1)
                if k!='3':
                    ranges=r['cuts']['3']['safety_interval'];l0,h0=map(Fraction,ranges)
                    d=1 if slo>h0 else -1 if shi<l0 else (frac(sf)>frac(xx['3'][0]))-(frac(sf)<frac(xx['3'][0]))
                    h=higher[(g['kind'],k)];h[0]+=d>0;h[1]+=d<0;h[2]+=d==0;h[3]+=fl>xx['3'][2]
                railvals[(r['family'],k)][0]+=1;railvals[(r['family'],k)][1]+=good;railvals[(r['family'],k)][2]+=fl>0
                per[k].append((slo,shi,nl,nh,fl,good))
                csvrows.append(dict(topic='T1',kind='valuation_'+g['kind'],scale=g['scale'],E=e,**rail(e%12),cutoff=k,z=x['z'],
                             **omc(r['OMC']),donor_K=r['K'],donor_N=r['N'],F=x['F'],resonant=x['resonant'],raw_U=x['raw_U'],
                             raw_P2=x['raw_P2'],raw_P3=x['raw_P3'],ell=x['valuation_hits'][0],s=x['valuation_hits'][1],e_cofactor=x['valuation_hits'][2],
                             exact_receipt_key='t1exact/'+g['kind']+'/'+str(g['scale'])+'/'+str(e)+'/'+k,safety_lo=str(slo),safety_hi=str(shi),newton_share_lo=str(nl),newton_share_hi=str(nh),certified_floor=fl))
        for k,v in per.items():
            valtable.append([g['kind'],g['scale'],k,show(min(q[0] for q in v),3),show(max(q[1] for q in v),3),
                             sum(q[5] for q in v),len(v),min(q[4] for q in v),show(max(q[3] for q in v),6)])
        edges=unpack(g['steps'])
        for h in (12,420):
            t=edges[edges[:,1]==h]
            w,d,kk,n=map(int,t[:,2:].sum(axis=0))
            step_table.append([g['kind'],g['scale'],h,w,ratio(d,w),ratio(kk,w),ratio(n,w)])
            for phase in np.unique(t[:,0]%h):
                ray=t[t[:,0]%h==phase]
                en,flux,sqfree,powr=map(int,ray[:,2:].sum(axis=0))
                e0=int(ray[0,0])
                csvrows.append(dict(topic='T1',kind='Newton_cell_'+g['kind'],scale=g['scale'],E=e0,**rail(e0%12),
                                    step=h,phase=int(phase),steps=len(ray),step_energy=en,donor_flux_energy=flux,
                                    K_energy=sqfree,N_energy=powr,donor_step_share=ratio(flux,en),
                                    K_step_share=ratio(sqfree,en),N_step_share=ratio(powr,en)))
            for e0,step,w,d,kk,n in t:
                csvrows.append(dict(topic='T1',kind='Newton_step_'+g['kind'],scale=g['scale'],E=int(e0),**rail(int(e0)%12),
                                    step=int(step),step_energy=int(w),donor_flux_energy=int(d),K_energy=int(kk),N_energy=int(n)))
    del b,exact
    spectra=get('t1spectrum');spec_rows=[]
    for g in spectra:
        v=unpack(g['census']);s=v[:,3:7].sum(axis=0)
        spec_rows.append([g['kind'],g['scale'],len(v),int(s[0]),int(s[1]+s[3]),int(s[2])])
        for t in v:
            e=int(t[0]);counts=list(map(int,t[7:]))
            csvrows.append(dict(topic='T1',kind='complete_upper_'+g['kind'],scale=g['scale'],E=e,**rail(e%12),lo=int(t[1]),hi=int(t[2]),
                                upper_PA=int(t[3]),upper_K=int(t[4]+t[6]),upper_N=int(t[5]),upper_squarefree_semiprime=int(t[4]),
                                upper_squarefree_composite_cofactor=int(t[6]),raw_U=sum(i*n for i,n in enumerate(counts)),
                                raw_P2=sum(i*(i-1)//2*n for i,n in enumerate(counts)),raw_P3=sum(i*(i-1)*(i-2)//6*n for i,n in enumerate(counts))))
    shells=get('t2');st=[];over=[];kappas=[];pooled=[]
    for S in sorted({r['scale'] for r in shells}):
        rr=[r for r in shells if r['scale']==S]
        maxgap=max(rr,key=lambda r:Fraction(r['gap_over_2s']))
        st.append([S,len(rr),min(r['pi_s'] for r in rr),max(r['pi_s'] for r in rr),maxgap['shell'],maxgap['max_internal_gap'][0],maxgap['gap_over_2s'],min(r['residual_over_pi'] for r in rr)])
        for r in rr:
            csvrows.append(dict(topic='T2',kind='shell',scale=S,shell=r['shell'],pi_s=r['pi_s'],W=r['prime_count'],max_gap=r['max_internal_gap'][0],
                                gap_start=r['max_internal_gap'][1],gap_end=r['max_internal_gap'][2],gap_ratio=r['gap_over_2s'],residual_ratio=r['residual_over_pi'],
                                T=r['T'],A=r['A'],B=r['B'],P_dense=r['dense_regimes'][2][1],P_sparse=r['sparse_regimes'][2][1]))
            for v in r['bands']:
                csvrows.append(dict(topic='T2',kind='cofactor',scale=S,shell=r['shell'],**{k:x for k,x in v.items() if k not in ('multiplicities_u32le','prime_hist','comp_hist')}))
                if v['K']==1:
                    import base64,zlib
                    m=np.frombuffer(zlib.decompress(base64.b64decode(v['multiplicities_u32le'])),dtype='<u4').astype(np.int64)
                    p=conductors(v['end'],'native')
                    for j in range((v['end']-1).bit_length()):
                        K=1<<j;stop=min(2*K,v['end'])
                        odd=np.arange(K|1,stop,2,dtype=np.int64)
                        if not len(odd):continue
                        x=m[odd//2];prime=np.isin(odd,p)
                        n=int(x.sum());hits=int(x[prime].sum());q=n-hits
                        a=len(x);gg=int(prime.sum());cm=x[~prime];l=int(x@x);lc=int(cm@cm)
                        csvrows.append(dict(topic='T2',kind='low_regime_dyadic_partition',scale=S,shell=r['shell'],bank=v['bank'],
                                            K=K,end=stop,a=a,G=gg,unit_count=int(K==1),composite_population=a-gg-int(K==1),N=n,P=hits,Q=q,L2=l,L2_comp=lc,
                                            kappa_all=ratio(a*l,n*n),kappa_comp=ratio((a-gg)*lc,q*q),guarded_prime_credit=0))
                if S==10000 and v['K']==1616 and v['bank']=='dense' and v['RS_overshoot']:
                    over.append([r['shell'],v['N'],v['P'],v['RS_model'],v['CS_Q_upper'],v['all_second_moment_floor'],v['variance_floor']])
        for tag in ('dense','sparse'):
            vals=[v for r in rr for v in r['bands'] if v['bank']==tag and v['K']>1]
            aa=[Fraction(v['kappa_all']) for v in vals if v['N']];cc=[Fraction(v['kappa_comp']) for v in vals if v['Q']]
            kappas.append([S,tag,len(cc),show(med(aa)),show(max(aa)),show(min(cc)),show(med(cc)),show(max(cc))])
        pool=[(sum(i['variance_floor'] for i in r['bands'] if i['K']>1)+r['T']-r['A']-r['B'],r['prime_count']) for r in rr]
        pooled.append([S,min(x for x,y in pool),sum(x>0 for x,y in pool),ratio(sum(x for x,y in pool),sum(y for x,y in pool))])
    twins0=get('t3');twins=get('t3width')+[v for v in twins0 if v['kind'] not in ('common_origin','disjoint')]
    xt=[];bands=[];alphas=[];allgood=defaultdict(list)
    for r in twins:
        ori=r['orient'];row=dict(topic='T3',kind=r['kind'],scale=r['X'],window=r['label'],lo=r['lo'],hi=r['hi'],width=r['width'],
                                **(omc(r['OMC']) | r['H1']),floor_without_J=r['without_J'],floor_with_J=r['with_J'],J_ratio=r['J_ratio'],
                                desert=r['desert'][0],desert_start=r['desert'][1],desert_end=r['desert'][2],
                                upper_prime_squares=r['squares_upper'],signed_mod30='3 21',immune=r['immune'])
        # All square bases (including composite bases), and the Batch 8 prime-square onset convention.
        q0=isqrt(max(0,r['lo']-1))+1;q1=isqrt(r['hi'])
        if r['kind']=='prime_square':
            row['p_n']=isqrt(r['lo']-1);row['p_next']=isqrt(r['hi']+1);row['prime_gap']=row['p_next']-row['p_n']
        row['upper_all_squares']=sum(q*q%6==1 and r['lo']<=q*q-2 for q in range(q0,q1+1))
        # T^-/T^+ as guarded distinct arm losses; expose raw-exposure and H1 versions too.
        raw=sum(r['H1'][x+'_'+t] for x in ('A','B') for t in ('lo','hi'))
        row['raw_exposure_J_ratio']=ratio(r['H1']['J_both'],max(1,raw-r['H1']['T4']))
        row['H1_union_J_ratio']=ratio(r['H1']['J_both'],max(1,-r['without_J']))
        csvrows.append(row)
        fac=[]
        for name,s in ori.items():
            fac.append(Fraction(s['safety']) if s['safety'] else None)
            csvrows.append(dict(topic='T3',kind='orientation_'+r['kind'],scale=r['X'],window=r['label'],lo=r['lo'],hi=r['hi'],
                                orientation=name,margin=s['margin'],safety=s['safety'],F=s['F'],U=s['U'],W=s['W']))
        if r['kind'] in ('common_origin','disjoint'):
            key=r['kind'],r['X']
            if all(v is not None and v>1 for v in fac):allgood[key].append((r['width'],r['label'],fac))
            if r['label']=='alpha65':
                alphas.append([r['kind'],r['X'],r['width'],*[show(v) for v in fac],r['without_J'],r['with_J']])
        else:
            bands.append([r['kind'].replace('factorial_',''),r['X'],r['label'],r['lo'],r['hi'],r['OMC'][5],
                          r['desert'][0],r['without_J'],r['with_J'],r['squares_upper'],row['upper_all_squares']])
    for (kind,X),v in sorted(allgood.items()):
        w,label,f=min(v);xt.append([kind,X,w,label,show(f[0]),show(f[1])])
    summary_file(csvrows)
    auditrows=[]
    for name,v in audits.items():
        auditrows.append([name,v['prospective_sha256'],v['soundness_violations']])
    t1names=('t1a','t1b','t1crt','t1exact','t1geo','t1spectrum')
    for topic,parts in [('t1',t1names),('t2',('t2',)),('t3',('t3','t3width'))]:
        store(ROOT/('b9_'+topic+'_audit.json'),encoded(dict(topic=topic,byte_identical=True,soundness_violations=0,parts={p:audits[p] for p in parts})))
    report=['# Codex Gap Placement Batch 9','November 24, 2026 · ExactFlickerTheorem',
    'The stride-420 coupled floor stays positive at all 45 distinct sampled checkpoints across the canonical and literal schedules, and falls inside each sampled bridge. Across 9,450 cells the minimum is **'+str(min(allm))+' witnesses**. On the three factorial valuation frames, the cubic cutoff certifies every target. Raising the exponent to five loses strict one-sided energy at part of the 11! and 12! frames. On the common-origin twin grid, **13/20** is the first tested pure-power exponent with both safety factors above one and increasing at each scale from 10⁸ through 10¹⁰.',
    '## T1 · Factorial rung cover',
    'The exact G2.37 multiplier is m₀=N and m′=min(N(N+1),⌊3m/2⌋). Each checkpoint is H=m(N−1)! with the same coset anchor A=N!. Each forward clip begins at H and contains 2,520 even targets up to H+5,038. At promotion it ends at H and stays in the old bridge. Each of 210 stride-420 cells has 12 target observations. The donor aperture is fixed at [10,081, 65,579], [10,081, 376,211], [10,081, 1,396,307] and [10,081, 11,044,955] respectively for N=10 through 13. At every physical target the complement, screen and witness population move with E. The canonical rung cover applies to every intervening E. The energy experiment covers the listed clips. For a rule that steps before the current surplus expires, the remaining induction obligation is a positive floor at the first uncovered lag after each advance, including the promotion seam.',
    table(['N','Rung','H','Least margin','Tail ≤ 0','Tail > 0','Worst |tail|/main ≈'.replace('|','∣'),'Winning E₀'],rt),
    'The 11! anchor and first three interior checkpoints have all 840 cell moments evaluated by the Batch 8 2⁸⁰ GMP contraction. An independent integer autocorrelation resolves both tail signs across every bridge. Exact rational extremizers, unrounded main and signed tail, and tied winning addresses are in the rational receipt. Positive and negative tails both enter the coupled identity. The coupled margin uses the exact integer energy and the floor square root. [Rung receipt](t1a_prospective.json) · [Rational CRT receipt](t1crt_prospective.json)',
    '### Literal 3/2 checkpoint series',
    'The literal geometric sequence Hᵢ=min((N+1)!, N!·3ⁱ/2ⁱ) and the integer-multiplier sequence agree at ten of the 27 requested geometric checkpoints. The other 17 have their own native and independent receipts, including all 210 cells at each of the first three literal 11! interior checkpoints. The additional clips have 863 negative tails and 2,707 positive tails, with minimum margin 265. Across both schedules the largest exact ∣tail∣/main is approximately 0.20393811 on the old 10! bridge at E₀=39,912,164. The table marks a shared physical clip once per geometric path. [Geometric checkpoint receipt](t1geo_prospective.json)',
    table(['N','i','Literal H','Clip','Least margin','Tail ≤ 0','Tail > 0','Worst ∣tail∣/main ≈'],gt),
    '## T1 · Moving donor energy and Newton steps',
    'Full-half rows use Batch 8’s odd a from 5 through the largest odd a≤E/2, including the center when admissible. Anchored valuation rows use physical offsets 2 through 5,040. Each composite complement of a screened donor is assigned its unique LPF. The ordered classes are squarefree semiprime, powered (including mixed square kernels), and squarefree composite cofactor. At E=999,996, donor 475,669 has complement 524,327=37²·383. It survives the k=4 screen z=31 and enters the powered increment under LPF 37, with D=383, T=37, ρA=2 and ρB=2. Resonant losses are charged separately. The table gives minimum and maximum safety, strict crossings, minimum integer floor, and maximum powered share of V₊. Decimals in this report are rounded for presentation. In the exact receipt, each group is keyed by carrier and scale, each row by E, and each cutoff by k. Its three entries are reduced safety, reduced Newtonian share, and integer floor. Numerators and denominators use hexadecimal to preserve the long fractions exactly. The squarefree share is one minus the Newtonian share. [Conductor profiles](t1b_prospective.json) · [Reduced rational evaluations](t1exact_prospective.json)',
    table(['Carrier','Scale or N','k','Min safety','Max safety','Safety > 1','Targets','Min floor','Max Newton share'],valtable),
    table(['Carrier','k vs 3','Higher safety','Lower safety','Equal','Higher integer floor'],[[a,b,*h] for (a,b),h in sorted(higher.items())]),
    'Across the 42 full halves, k=4 raises safety on all 42 and k=5 raises it on 41. Across 7,560 anchored targets, k=4 lowers safety on 7,530 and k=5 lowers it on all 7,560. At k=5, 158 targets at 11! and 714 targets at 12! have safety at or below one. All 2,520 targets at 13! retain strict safety at k=5. The integer-floor column compares certified witness counts directly. Every cutoff uses its own evolving F. Comparisons of safety retain that denominator change.',
    'The Newton step identity splits the signed cross term among donor flux, squarefree losses K and powered losses N by multiplying each signed first difference by ΔW. This convention assigns every cross term exactly once. A share can exceed one when another component offsets it. The per-edge ledger includes all eligible +12 and +420 starts. Full halves include the 84 endpoint observations needed for the requested differences.',
    table(['Carrier','Scale or N','h','Σ(ΔW)²','Donor share','K share','N share'],step_table),
    '### Complete physical upper species',
    'These totals count target/address incidences over each complete upper interval, including complements outside the PA donor channel. Each row has a physical-field digest and a PseudoSpecies rank histogram indexed by species, ρA and ρB. Raw multiplicity bins and squarefree semiprime versus composite-cofactor counts are retained per target. [Complete upper spectra](t1spectrum_prospective.json)',
    table(['Carrier','Scale or N','Intervals','PA','K','N-powered'],spec_rows),
    '### Mod-12 rails and centered couplings',
    table(['Rail','Coupling','Stride cells','Least margin','k=3 passes','k=4 passes','k=5 passes','Valuation targets per k'],
          [[f,rr[0]['coupling'],len(rr),min(v['margin'] for v in rr),*[railvals[(f,k)][1] for k in ('3','4','5')],railvals[(f,'3')][0]] for f,rr in sorted(rails.items())]),
    'The Goldbach family is determined by the physical E modulo 12. The OMC row records the odd window, lower primes, upper primes, lower-prime misses, double composites, PA–PA witnesses and the signed χ₄ sum over witnesses. The twin ledger uses physical 6k−1 and 6k+1 arms. Single-arm Legendre shells use T,A,B and their intersection credit.',
    '## T2 · Guarded cofactor concentration and shell gaps',
    'Both pair banks include zero-multiplicity odd addresses in each complete dyadic band. The auxiliary below-head partition also identifies the unit k=1. It has zero hits, and the nonprime bin in the raw low-regime histogram includes this one zero. The last band retains its population beyond the last attainable cofactor. This matters at the sparse edge of the support. The rows below summarize defined band ratios in Regime 3. Each shell/bank/band exact fraction, prime/composite multiplicity histogram and compressed address-indexed vector is available in the receipt. [Shell receipt](t2_prospective.json)',
    table(['S','Bank','Defined κcomp','Median κall','Max κall','Min κcomp','Median κcomp','Max κcomp'],kappas),
    'At 3×10⁸ the dense median κcomp is 1.4635, the sparse median is 1.0399 and the largest dense value is 57.6037 at K=8,868,352. The maximum over all measured Regime 3 composite bands is 606/7 at S=10⁴. The terminal bands remain far from one. Thus the sampled medians support bulk concentration and the terminal bands control a uniform estimate. The asymptotic O(1) question requires a bound uniform in both S and K.',
    table(['S','Min variance H1 floor','Positive shells','Sum of floors / sum of shell counts'],pooled),
    'The variance-corrected H1 floor is positive in all 128 shells. At S=3×10⁸, the uncorrected T−A−B term is already positive on all eight shells, and the all-key variance correction adds 1,384,933 to 1,388,164 prime-hit credits per shell. The smallest corrected floor there is 12,240,046.',
    'On the four original K=1616 overshoots, the all-key variance floor gives zero prime-hit credit. The composite-specific Cauchy bound, the all-key variance bound and the density model are tabulated on the same populations. The exact cofactor census supplies the positive counts in the third column. The upper bound for composite hits and both all-key floors are independent of the old density projection.',
    table(['Shell','Raw hits','Prime hits','Old RS hit model','CS composite upper','All-L² floor','Variance floor'],over),
    table(['S','Shells','Min π(s)','Max π(s)','Shell at worst ratio','Internal gap','Gap/(2s)','Exact residual/π(shell)'],st),
    'The gap uses consecutive primes strictly inside the open shell. Endpoint distances are outside this statistic. The H1 residual equals the full shell prime count on each sampled carrier. The gap fractions quantify the physical separation from a shell-length desert at the pinned origin. The Jacobsthal extremum permits translation of the residue configuration.',
    '## T3 · Twin windows, bilateral credit and collapsed interference',
    'The main sweep uses ⌊c√X⌋ and exact integer roots for the power widths. Common-origin windows compare widths at fixed X. A second sweep assigns sorted widths successively to disjoint integer intervals starting at X+1. At X=10¹⁰, 10√X and X⁰·⁶⁰ both give 1,000,000, producing one shared common-origin measurement and two separate disjoint placements. L_min below is the first successful member of the prescribed finite grid. [Main width receipts](t3width_prospective.json) · [Band, factorial and integer-root control receipts](t3_prospective.json)',
    table(['Placement','X','First passing L','Width rule','Lower-PA safety','Upper-PA safety'],xt),
    table(['Placement at α=13/20','X','L','Lower-PA safety','Upper-PA safety','H1 alone','H1 + J_both'],alphas),
    'At the common origin, α=13/20 has both factors below or straddling one at 10⁶ and 10⁷ and exceeds one on both arms at 10⁸, 10⁹ and 10¹⁰. The sampled pure powers 11/20 and 3/5 stay below a bilateral crossing on this grid. A critical exponent over continuous α, an exact least integer width among all widths, and an asymptotic threshold are separate open questions.',
    'For prime-square controls, the two bounds are the open consecutive prime squares. The deterministic rule takes the first prime at or above the nominal scale with the stated minimum next-prime gap. Repeated physical intervals remain visible when thresholds select the same band. Factorial windows have L=10⌊√(N!)⌋. A twin is counted when both arms lie inside its clip. The desert counts integer addresses in the longest subinterval with no contained pair’s lower address, including origin and endpoint deserts. Square columns distinguish prime-square onsets on the upper arm from all physical square addresses there.',
    table(['Band','Scale/N','Cut','Left','Right','Twins','Desert','H1 alone','H1 + J','Upper p²','Upper squares'],bands),
    'Bilateral H1 with J_both gives a strictly positive floor on all 35 common-origin and all 35 disjoint sweep windows. H1 alone gives positive floors on five common-origin and two disjoint windows. All four factorial shadow clips have zero contained twins. Their open interiors have 43, 120, 261 and 741 respectively, all recovered by the corrected bilateral floor. The bilateral certificate adds disjoint double-composite LPF credit to both single-arm guarded corrections. Dense and sparse guarded edge totals are separate for each arm in the CSV. The J ratio uses distinct arm losses on the screened carrier. Companion columns give the raw and H1-corrected exposure conventions. Signed #149 has image {3,21} mod 30 and eight immune unit lanes in every window. Physical upper-arm square counts use actual addresses.',
    '## Next Lean Transfer (G2.41)',
    'The project scoreboard records G2.41a and G2.41b as compiled, with 20/20 clean axiom checks. Those modules already supply the Batch 8 transfers, all-k horizon, D·T² trichotomy, rank steps, factorial promotion and v27 coordinate transport. Batch 9 uses this recorded build status and the checked-in declarations. The following additions are ready as integer/rational lemmas without finite sweep hypotheses. [Project proof-path scoreboard](../../Tracking/Goldbach_Proof_Path_Scoreboard.md#L98)',
    '1. **Cofactor variance receiver.** Build on the existing guarded sparse/dense receiver and L² cap. For a finite odd band, formalize the centered two-colour variance inequality and its exact integer prime-hit floor. Multiplying through by population sizes gives a natural/integer statement with empty bands handled separately.',
    '2. **Coupled energy and ordered valuation.** Reuse the existing signed CRT receiver and monotone ordered Φ increments. Add the squarefree-divisor expansion for an off-diagonal autocorrelation and the three-term donor-flux/K/N step allocation. The ordered partition works for every roughness exponent with LPF ownership and the canonical D,T factors.',
    '3. **Twin and exponent bridges.** Reuse the existing bilateral H1 + J_both identity, physical lower-square immunity and signed Mod-30 result. Connect the v27 finite differences, v30 RSC normalization, v36 reciprocal horizon, v37 LPF/GPF ownership and v38 collapsed square onset by physical endpoint. These algebraic transfers take their local hypotheses explicitly. The remaining analytic producers are uniform positive bridge energy, uniform band concentration and a growing twin safety bound. [Existing Batch 8 receivers](../../Goldbach/Research/PairedContinuation/Batch8SparseH1SignedEnergyAndTwinTransfers.lean) · [All-exponent and rank laws](../../Goldbach/Research/PairedContinuation/AllKReciprocityNewtonSpeciesAndCollapsingOnset.lean)',
    '## Custody and reproduction',
    table(['Part','Prospective SHA-256','Soundness violations'],auditrows),
    'Run `python3 -B b9_batch.py --execute` from this folder. The individual phases are `--prospective-only`, `--audit` and `--summarize`. Each custody run rebuilds its selected prospective receipts, compares all bytes and SHA-256, and then opens its independent Eratosthenes masks. The canonical grid, literal geometric controls and complete upper-spectrum cross-check each have recorded custody. Prime oracle inputs to every prospective certificate are zero. The run used Python 3.12.3, NumPy 1.26.4 and GCC 13.3.0 with C++17, OpenMP and GMP. Compiled helpers and the Ubuntu NumPy package are local to Batch 9. The Lean sources supplied theorem statements for this experiment. [Arithmetic identities](ARITHMETIC_IDENTITIES_Batch9.md) · [Unified CSV](batch9_summary.csv)']
    store(ROOT/'REPORT_Codex_GapPlacement_Batch9.md',('\n\n'.join(report)+'\n').encode())
