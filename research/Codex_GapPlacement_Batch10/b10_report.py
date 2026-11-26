"""Summarize only hash-matched, independently verified prospective receipts."""
from b10_common import *
from b10_batch import TOPICS
from decimal import Decimal,localcontext
import csv
from collections import defaultdict
def dec(x,n=4):
    if x is None:return '—'
    if x=='infinite':return '∞'
    f=Fraction(x)
    with localcontext() as c:
        c.prec=35
        return f'{Decimal(f.numerator)/Decimal(f.denominator):.{n}f}'
def table(cols,rows):
    return '\n'.join(['| '+' | '.join(cols)+' |','|'+'|'.join('---' for _ in cols)+'|',
                      *['| '+' | '.join(map(str,r))+' |' for r in rows]])
def stats(vals):
    v=sorted(Fraction(a) for a in vals if a is not None)
    return [str(v[0]),exact_median(v),str(v[-1])] if v else [None]*3
def omc(v):
    return dict(zip(['W_win','P_low','P_up','A_miss','CC','W','chi4'],v))
def geom(t):
    o={}
    for s in ('index','physical'):
        v=t[s]
        for key in ('R','S','V'):
            for col,x in zip(('D','energy','excess'),v[key]):o[s+'_'+key+'_'+col]=x
        for key in ('gap_gate','energy_gate','D_R_over_D_S','E_R_over_D_S2','H2_floor'):o[s+'_'+key]=v[key]
    return o
def summarize():
    rows=[];docs=[];audits={};times={};all_data={}
    for t in TOPICS:
        a=json.loads((D/(t+'_audit.json')).read_bytes());p=D/(t+'_prospective.json');data=p.read_bytes()
        assert a['soundness_violations']==0 and a['byte_identical'] and sig(data)==a['prospective_sha256']==p.with_suffix('.sha256').read_text().strip()
        run=json.loads((D/(t+'_run.json')).read_bytes());assert run['sha256']==sig(data)
        times[t]=[run['seconds'],a['rebuild_seconds'],a['audit_seconds']]
        audits[t]=a;all_data[t]=json.loads(data)
    verify=json.loads((D/'stage_verification.json').read_bytes());assert verify['soundness_violations']==0
    twin=all_data['t1'];leg=all_data['t2a'];single=all_data['t2b'];gold=all_data['t3'];en=all_data['t3bounds']
    basics=[];controls=[];fine=[];tilegroups=defaultdict(list);cohorts=defaultdict(list)
    for j,r in enumerate(twin):
        h=r['twin'];p=r['pinned'];v=p['totals'];t=p['tiles'][0]
        base=dict(topic=r['topic'],series=h['kind'],X=h['X'],label=h['label'],lo=h['lo'],hi=h['hi'])
        phys=h['physical_rails']
        row=dict(**base,kind='window',L=h['width'],head_z=h['z4'],cubic_z=h['z'],**omc(h['OMC']),**v,**geom(t),
                 X_ratio=p['X_ratio'],D_ratio=p['D_ratio'],index_Xmax=v['head']*(v['head']+1),index_Emax=(v['head']+1)**2,physical_Emax=(h['hi']-h['lo']+12)**2,H1_alone=h['without_J'],J_both=h['H1']['J_both'],
                 H1_plus_J=h['with_J'],deficit=h['deficit'],J_ratio=h['J_ratio'],upper_prime_squares=h['squares_upper'],
                 lower_all_squares=0,upper_all_squares=sum(q*q%6==1 and q*q-2>=h['lo'] for q in range(isqrt(h['lo']-1)+1,isqrt(h['hi'])+1)),
                 signed_lanes='3 21',immune_lanes=h['immune'])
        for role,entry in h['orient'].items():row[role+'_safety']=entry['safety'];row[role+'_floor']=entry['margin']
        row.update({k:value for k,value in h['H1'].items() if k.startswith(('P_dense','P_sparse','slack','lower_composites','upper_composites'))})
        rows.append(row)
        for k,u in enumerate(h['physical_rails']):
            if u[0]:
                from b8_t3 import COLS
                rows.append(dict(**base,kind='lower_mod30_rail',residue=k,**dict(zip(COLS,u))))
        for tt in p['tiles']:
            rows.append(dict(**base,kind='tile',level=tt['level'],tile=tt['tile'],tile_lo=tt['lo'],tile_hi=tt['hi'],
                             head=tt['n'],W=tt['W'],**geom(tt)))
            tilegroups[(r['topic'],tt['level'])].append(tt)
        if r['topic']=='T1b':
            cohorts[(h['kind'],int(h['label']))].append(row)
            fine.append([h['kind'],h['X'],h['label'],h['width'],v['head'],dec(row['lower_PA_safety']),dec(row['upper_PA_safety']),
                         row['H1_alone'],row['J_both'],row['H1_plus_J'],row['W'],dec(row['J_ratio']),dec(p['X_ratio'],5),
                         dec(t['physical']['D_R_over_D_S'])])
        else:
            basics.append([h['kind'],h['X'],h['label'],v['head'],v['survivors'],v['kill_lo']+v['kill_hi'],
                           v['repeat_lo']+v['repeat_hi'],v['first_other_arm'],dec(p['X_ratio'],5),dec(p['D_ratio'],5),
                           int(t['physical']['gap_gate']),int(t['physical']['energy_gate'])])
        for i,q in enumerate(r['controls']):
            w=q['totals'];k=q['tiles'][0];rows.append(dict(**base,kind=('greedy' if q['control']==1 else 'random'),seed=q['seed'],
                **w,**geom(k),X_ratio=q['X_ratio'],D_ratio=q['D_ratio'],
                X_control_minus_pinned=k['index']['V'][2]-t['index']['V'][2],
                physical_gain_control_minus_pinned=w['gain_physical']-v['gain_physical']))
        if r['controls']:
            greedy,*random=r['controls']
            controls.append([h['kind'],h['X'],h['label'],v['survivors'],greedy['totals']['collapse_p'],
                             *[q['totals']['survivors'] for q in random],
                             *[q['tiles'][0]['index']['V'][2]-t['index']['V'][2] for q in random]])
    crosses={}
    for placement in ('common_origin','disjoint'):
        for alpha in range(60,66):
            rr=sorted((r for r in cohorts[placement,alpha] if r['X']>=10**8),key=lambda r:r['X'])
            ok=all(all(x>1 for x in vals) and all(b>a for a,b in zip(vals,vals[1:])) for vals in
                   ([Fraction(r[role+'_safety']) for r in rr] for role in ('lower_PA','upper_PA')))
            if ok and placement not in crosses:crosses[placement]=alpha
    assert crosses=={'common_origin':65,'disjoint':65}
    cs=[];vs=[];shells={};groups=defaultdict(list);floor_stats=defaultdict(list)
    for r in leg:
        shells[r['s']]=r
        floor_stats[r['scale']].append(r['floor'])
        for bank,(envelope,k,pair) in r['ceilings'].items():
            rows.append(dict(topic='T2a',kind='shell_ceiling',scale=r['scale'],s=r['s'],bank=bank,z=r['z'],c=r['c'],
                envelope=envelope,K_max=k,attaining_p=pair[0],attaining_q=pair[1],attaining_x=pair[3],
                T=r['T'],A=r['A'],B=r['B'],W=r['W'],full_floor=r['floor'][0],trim_floor=r['floor'][1]))
        for i in r['bands']:
            g=dict(topic='T2a',kind='band',scale=r['scale'],s=r['s'],**{k:x for k,x in i.items() if k not in ('full','trim')})
            for key in ('full','trim'):
                g.update({key+'_'+k:v for k,v in i[key].items()})
                for scale in (r['scale'],'all'):
                    for label in (i['bank'],'both'):
                        groups[(scale,label,key)].append(i[key])
            rows.append(g)
    for (S,bank,kind),gr in groups.items():
        st={}
        for name in ('kappa_all','kappa_comp'):
            a=stats([x[name] for x in gr]);st.update({name+'_'+k:v for k,v in zip(('min','median','max'),a)})
        rows.append(dict(topic='T2a',kind='band_extrema',scale=S,bank=bank,series=kind,**st))
        if kind=='trim':
            old=groups[S,bank,'full']
            cs.append([S,bank,dec(max(Fraction(x['kappa_comp']) for x in old if x['kappa_comp'])),
                       *[dec(st['kappa_comp_'+x]) for x in ('min','median','max')],dec(st['kappa_all_max'])])
    for S,fl in floor_stats.items():vs.append([S,len(fl),min(x[0] for x in fl),min(x[1] for x in fl),min(b-a for a,b in fl),max(b-a for a,b in fl)])
    lbs=[];leggroups=defaultdict(list)
    for rr in single:
        q=rr['burau'];t=q['tiles'][0];st=q['totals'];s=rr['s'];r=shells[s]
        assert st['head']==r['T'] and st['survivors']==r['W'] and max(r['floor'])<=st['survivors']
        leggroups[rr['scale']].append((q,r))
        rows.append(dict(topic='T2b',kind='shell',scale=rr['scale'],s=s,W=r['W'],**st,**geom(t),X_ratio=q['X_ratio'],
                         D_ratio=q['D_ratio'],full_floor=r['floor'][0],trim_floor=r['floor'][1]))
        for tt in q['tiles']:
            rows.append(dict(topic='T2b',kind='tile',scale=rr['scale'],s=s,level=tt['level'],tile=tt['tile'],lo=tt['lo'],hi=tt['hi'],
                             head=tt['n'],W=tt['W'],**geom(tt)))
            tilegroups[('T2b',tt['level'])].append(tt)
    for S,rr in leggroups.items():
        q=[a for a,r in rr];st=[x['totals'] for x in q]
        lbs.append([S,len(q),sum(x['kill_lo'] for x in st),sum(x['repeat_lo'] for x in st),dec(max(Fraction(a['X_ratio']) for a in q),8),
                    dec(max(Fraction(a['tiles'][0]['physical']['D_R_over_D_S']) for a in q)),
                    dec(min(Fraction(a['tiles'][0]['physical']['E_R_over_D_S2']) for a in q)),min(r['floor'][1] for a,r in rr)])
    tg=[]
    for (name,d),tt in sorted(tilegroups.items()):
        tg.append([name,d,len(tt),*[sum(t[k][f] for t in tt) for k in ('index','physical') for f in ('gap_gate','energy_gate')],
                   sum(t['W']==0 for t in tt)])
    gs=[];sm=[]
    for s,e in zip(gold['slides'],en,strict=True):
        N=s['N'];end=s['endpoint'];se=next(r['energy']['safety'] for r in s['exact_samples'] if r['delta']==s['width'])
        gs.append([N,s['width'],s['all_even'],min(r['min_W'] for r in s['rails']),e['min_W'],end['omc'][5],
                   dec(se,3),str(e['profiled'])+'/'+str(e['stride12_count']),dec(e['ordered_min'],3),
                   dec(s['global_safety_lower'],6),dec(e['pooled_min'],3)])
        base=dict(topic='T3',N=N)
        rows.append(dict(**base,kind='slide',width=s['width'],all_even=s['all_even'],zero_W=s['zero_count'],
                         first_outside_even=s['first_outside_even'],first_outside_stride12=s['first_outside_stride12'],
                         global_ordered_safety_lower=s['global_safety_lower'],ordered_stride12_min_upper=e['ordered_min'],
                         energy_sample_min=s['min_sample_safety'],stride12_min_W=e['min_W'],pooled_min=e['pooled_min'],
                         profiled=e['profiled'],stride12_count=e['stride12_count'],exact_ordered_domain=e['exact_over_whole_stride12']))
        for kind,r in [('entry',s['entry']),('terminal',end)]+[('rail_minimum',r) for r in s['rails']]:
            rows.append(dict(**base,kind=kind,E=r['E'],delta=r['delta'],**omc(r['omc']),F=r['F'],**rail(r['E']%12)))
        for val in s['exact_samples']+e['ordered_min_candidates']:
            x=val.get('energy',val.get('profile'));rows.append(dict(**base,kind='exact_ordered_safety',delta=val['delta'],
                E=s['A']+val['delta'],**{k:x[k] for k in ('W','F','B','V','g','res','safety')}))
    for g in gold['seams']:
        n=g['N']
        for a in g['tests']:
            t=a['record'];rows.append(dict(topic='T3',N=n,kind=a['role'],E=t['E'],**omc(t['omc']),safety=t['energy']['safety'],
                    family=t['family'],coupling=t['coupling'],lower_lo=t['lower'][0],lower_hi=t['lower'][1],offset=a.get('offset'),gap_end=a.get('gap',[0,None])[1]))
            if a.get('offset')==0:sm.append([n,a['role'],t['E'],*t['omc'],dec(t['energy']['safety'],3)])
    # Compact decoded stage maxima; per-conductor increments are losslessly stored in the prospective JSON.
    for kind,all_peaks in [('T1',verify['twins']),('T2b',[[p] for p in verify['legendre']])]:
        for j,series in enumerate(all_peaks):
            for i,peaks in enumerate(series):
                for p,di,dx in peaks:rows.append(dict(topic=kind,kind='stage_max_change',window_id=j,control_id=i,p=p,index_D=di,physical_D=dx))
    headers=list(dict.fromkeys(k for row in rows for k in row));tmp=D/'summary.pending'
    with tmp.open('w',newline='') as f:
        w=csv.DictWriter(f,headers);w.writeheader();w.writerows(rows)
    tmp.replace(D/'batch10_summary.csv')
    gtime=sum(sum(times[t]) for t in ('t3','t3bounds'))
    total=sum(map(sum,times.values()))+verify['twin_audit_seconds']+verify['legendre_audit_seconds']
    share=Fraction(round(gtime*1000),round(total*1000))
    report=['# Codex Gap Placement Batch 10','November 24, 2026 · ExactFlickerTheorem',
        '**Twins.** At both placements, 65/100 is the first tested exponent with both ordered safety factors above one and strictly increasing across 10⁸, 10⁹ and 10¹⁰. On whole fine-grid windows the physical max-gap gate already passes at 60/100. The stronger quadratic-energy gate passes on zero of those 48 whole windows.',
        '**Legendre.** Exact physical clipping lowers the 3×10⁸ dense composite concentration maximum from 57.6037 to 17.6399. A dense endpoint peak survives. The clipped variance-corrected H1 floor stays positive on all 128 shells.',
        '**Goldbach.** Every even target on all three prescribed zero-reset slides has a PA–PA witness. The two larger slides have rigorous full-domain ordered-energy bounds and exact sampled minima under the agreed targeted budget.',
        '## T1 · Twin coalescence and phases',
        'The joint head is the bilateral H1 fourth-root head. The oriented one-sided energy has its own cubic cutoff. The raw slots are 6k−1 with both physical arms inside the inclusive window. Index sentinels are −1 and m=|A_s|. Physical sentinels are the requested window endpoints displaced by six. R is the head, S its union of late obstructions, and V=R∖S. Each raw arm ray begins at its own p². The separate second-arm incidence J_both is already included among redundant union hits. The six OMC cardinalities, χ₄, individual arm rails, positive upper square addresses, and signed image {3,21} are in the CSV and receipts.',
        table(['Series','X or N','Cut','Head','W','First kills','Repeats','J_both','X/Xmax','D(V)/m','Phys gap','Phys energy'],basics),
        'The prime-square selectors are the first consecutive conductors at or above the nominal scale with next gap ≥4, ≥10 or ≥20. Some selectors pick the same band. The factorial clips include the right endpoint N!+10⌊√(N!)⌋. The 13/20 placement controls in T1a use the Batch 9 width ladder. The six-width disjoint T1b ladder advances from X+1 in increasing exponent order. Every row carries its actual physical endpoints.',
        '### Translated clocks on the same head',
        'Both arms use the same translation per conductor and keep their physical square guards. The greedy rule maximizes immediate newly killed slots with the lowest residue breaking a tie. Every one of the 15 greedy controls reaches complete collapse. Across the 45 pseudorandom controls, 43 retain more live slots than the corresponding pinned window, one ties and one retains fewer. Random phases spend less index coalescence energy than the physical origin in 44 of 45 controls. The three signed ΔX columns are random minus pinned in index space. The CSV retains the physical energy differences as well.',
        table(['Series','X or N','Cut','Pinned W','First greedy collapse p','W₁₇','W₂₇₁','W₆₅₅₃₇','ΔX₁₇','ΔX₂₇₁','ΔX₆₅₅₃₇'],controls),
        '### Fine exponent grid',
        'The printed safety and ratio columns are rounded. The CSV gives reduced rationals. T⁻ and T⁺ count distinct composite arms on the same head. J/max(1,T⁻+T⁺−m) uses these losses. H1 alone includes both arms’ dense and sparse guarded credits. The final gap ratio in this table uses physical coordinates. The bilateral floor alone is nonpositive on every one of the 48 fine-grid windows. Adding J_both recovers the exact twin count on all 48, with minimum 90.',
        table(['Placement','X','α×100','L','Head','Lower safety','Upper safety','H1 alone','J','H1+J','W','Recovery','X/Xmax','D_R/D_S'],fine),
        '### Tile receivers',
        'Dyadic levels 0–4 partition the physical interval into contiguous children. Each child receives its own sentinels and local dense indexing. Gate counts include empty child carriers, which have zero strict passes. The identity embedding gives the independent chord floor ⌈ℰ(S)/ℰ(R)⌉−1. The gap and quadratic-energy tests have separate columns. On the dense head index the initial maximum step is one, so the strict max-gap test detects exactly the existence of a retained head slot once the obstruction set is specified. An analytic predictor would still need a bound on that obstruction set.',
        table(['Topic','Depth','Tiles','Index gap','Index energy','Physical gap','Physical energy','Empty V'],tg),
        '## T2 · Legendre concentration and coalescence',
        'The product-envelope column uses the least conductor product allowed by the bank. The attained K_max additionally enforces the open shell, odd cofactor and square onset. The descending odd-k search uses integer quotient bounds and prime conductors. The attaining (p,q,k,pqk) and independently verified last raw cofactor are retained. Each trim removes only zero-weight addresses. Per-band multiplicities, totals N,P,Q,L₂,L₂comp, both populations, both variance floors and exact reduced extrema appear in the summary. Medians are unweighted over defined shell/bank/band ratios and average the middle two observations for even populations.',
        table(['S','Bank','Full max κcomp','Trim min','Trim median','Trim max','Trim max κall'],cs),
        'The bulk and sparse samples support smaller dispersion after clipping. On shell 299,999,997 at K=8,868,352 the original 57.6037 becomes 17.6358 on that same row, with exact attained K_max=11,589,145. The largest trimmed value at this scale is 47,050,381,279/2,667,274,722 on shell 300,000,000. Across all measured scales the largest trimmed composite concentration is 187/7 on shell 9,992 at K=1,616. Uniform O(1) over unbounded scales requires a separate upper bound on the surviving endpoint weights.',
        table(['S','Shells','Lowest full floor','Lowest trim floor','Least paired gain','Largest paired gain'],vs),
        '### Single-arm Burau bridge',
        'Legendre uses the same ordered deletion, two coordinate systems and same H2 tests. Its odd lattice has step two and one physical arm. The head is the Batch 9 fixed ambient fourth-root head and the shell is open between consecutive squares. The largest-scale eight shells are centered on 10⁸. Each row compares both mechanisms on exactly the same carrier. Whole-shell physical max-gap exclusion passes all 104 times. The stronger whole-shell energy threshold passes zero times.',
        table(['S','Shells','First kills','Redundant hits','Largest X/Xmax','Largest phys D_R/D_S','Smallest phys ℰ_R/D_S²','Min clipped H1 floor'],lbs),
        '## T3 · Zero-reset fractional window and seams',
        'The frozen upper odd bitmap is [11W+1,12W−1]. For these anchors 144 divides A. For every N≥6 the width is a multiple of 12. At N=5 the width is 10. At target A+t the lower odd carrier is [t+1,t+W−1]. The unit contributes zero to PA. All even lags, including the +6 and +2 subgrids, have exact counts via carry-free integer polynomial multiplication. The cubic cutoff uses the frozen upper physical bound A. The +12 OMC/chirality columns are materialized, and the six-family minima, endpoint records and full even-lag column digests are frozen.',
        table(['N','W width','Even targets','Min PA–PA','Min on +12','End PA–PA','End safety','Profiled +12 / total','Min profiled ordered','All-lag ordered lower','Min pooled +12'],gs),
        'The ordered LPF energy is evaluated exactly at each reported extremizer and at both endpoints. Directed comparisons identify the sampled minimizer. The 10! ordered minimum on +12 is exhaustive. For 11! and 12!, the full +12 ordered minimum lies between the all-lag lower bound and the profiled minimum. The 5,040-lag sample includes prespecified endpoint probes and the witness-minimum lags. The pooled column is a separate one-bucket receiver evaluated on every +12 lag. Its safety uses the exact native total late loss, so it answers a different question from the per-LPF dispersion. The user selected the bounded runtime for this comparison.',
        'Within the three slides, the number of uncovered even witness lags is zero. The first even targets beyond their prescribed geometry are 3,931,202, 43,243,202 and 518,918,402. On +12 the first outside target is A+W+12. For the two Batch 9 promotion bridges, each gap between sampled clips has its first unchecked even target replayed at k=3. The CSV gives that target, the end of the original sampling gap, both seam apertures at offsets −12,−6,−2,0,2,6,12, full OMC and χ₄. These sampled bridge gaps describe the coverage of the earlier experiment.',
        table(['Old N','Aperture','Promotion E','Window','P_low','P_up','A_miss','CC','W','χ₄','Safety'],sm),
        '## Custody, decoding and Lean handoff',
        table(['Topic','Frozen SHA-256','Freeze s','Rebuild s','Independent audit s','Violations'],
              [[t,audits[t]['prospective_sha256'],*times[t],0] for t in TOPICS]),
        f'The measured Goldbach phases sum to {gtime:.3f} seconds out of {total:.3f} summed producer/rebuild/audit seconds ({dec(100*share,2)}%). Timings include the independent nearest-neighbor stage and cofactor-support verification. Concurrent topic timings are added for workload attribution. All prospective bytes were rebuilt before independent segmented Eratosthenes verification.',
        'Each prospective Burau stage stream is zlib-compressed unsigned LEB128, eleven values per active conductor. In order these are the prime delta, shared phase, lower and upper first kills, lower and upper redundant events, first collision across arms, index and physical energy increments, and distinct lower and upper arm losses. Omitted pinned conductors have zero increments. Cumulative increments give ℰ and X after every stage. The independent nearest-neighbor replay exports each change of maximum gap. The CSV window and control IDs use receipt order, with control zero pinned. Actual LPF and GPF label the same physical loss in separate partitions. Translated controls have artificial residue labels.',
        'Run the full sequence from this folder with `python3 -B b10_batch.py --execute`. The runner also accepts `--prospective-only`, `--audit` and `--summarize`. For G2.42, the strongest transfer candidates are the signed coalescence telescope with double-arm ownership, the exact cofactor ceiling and trim identities, and a conditional stage budget for survival. [All-scale identities and Lean transfer](ARITHMETIC_IDENTITIES_Batch10.md) · [Unified CSV](batch10_summary.csv) · [Independent stage replay](stage_verification.json)']
    store(D/'REPORT_Codex_GapPlacement_Batch10.md',('\n\n'.join(report).replace(chr(92)+chr(96),chr(96))+'\n').encode())
    store(D/'batch10_audit.json',encoded(dict(soundness_violations=0,byte_identical=True,topics=audits,stage_replay_sha256=sig((D/'stage_verification.json').read_bytes()),
        measured_goldbach_share=str(share),csv_rows=len(rows))))
