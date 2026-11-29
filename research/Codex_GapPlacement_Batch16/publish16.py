"""Check custody, independently verify the four carriers, and index the published results."""
import csv
import io
import platform
import importlib.metadata
from collections import Counter
from itertools import product
from core16 import *

def independent(x):
    a,b,c,d=x
    checks={}
    for s in a['shells']:
        for v in s['rows']:
            C,g,Q1,L=(v[q] for q in ('Cplus','g_prime','Q','L'))
            if C:
                k=Q(C*L,Q1*Q1)
                assert k==Q(v['kappa']) and Q(v['kappa_g'])-k==Q(v['residual'])
                l,u=map(Q,v['pincer']);assert l<=k<=u and u-l<=Q(1,10**8)
            if g:
                lo,hi=map(Q,v['active_ratio_pincer']);assert lo<=Q(C,g)<=hi
            assert v['PA_floor_centered']<=v['prime_moments'][0]
    # Exhaust all cut partitions on each full shell at the requested anchors.
    for shell in a['whole_shell_charts']:
        for v in shell['anchors']:
            stages=v['stages'];m=shell['m'];cost=[]
            for i in range(len(stages)):
                amt=0;row=[]
                for j in range(i,len(stages)):
                    amt+=stages[j]['raw'];dd=stages[j]['D'];row.append(min(m,amt)*2*(dd//2)*(dd-dd//2))
                cost.append(row)
            def allcost(i):
                if i==len(cost):yield 0
                else:
                    for j,val in enumerate(cost[i],i):
                        for tail in allcost(j+1):yield val+tail
            assert min(allcost(0))==v['optimal']
    checks['t1']={'shells':len(a['shells']),'strips':sum(len(s['rows']) for s in a['shells']),
                  'whole_shell_anchor_scores_by_exhaustive_partition':sum(len(s['anchors']) for s in a['whole_shell_charts'])}
    events=0
    for f in b['windows']:
        for w,W,credit,rescue in f['credits']:
            assert credit==f['frechet'][str(w)]-f['frechet'][str(W)]>=0
            assert f['H']+f['frechet'][str(w)]<=f['wins']
            events+=rescue
    for r in b['gate']:
        totals=Counter()
        for z in r['rows']:
            ledger=Counter(z['ledger']);totals.update(ledger)
            assert ledger['wins']==ledger['S']+ledger['both']-sum(ledger[v] for v in ('inert0','inert1','split0','split1'))
            assert z['moments'][2]<=z['lower']<=ledger['S'] and z['n']<r['D']
        assert r['cert']==r['min_global']+totals['wins']-totals['S']
    checks['t2']=dict(windows=len(b['windows']),historical_windows=b['B15_windows_checked'],strict_coarse_failures_repaired=events,
        energy_transitions=len(b['transitions']),continuous_traces=b['continuous_cells'],gate_fibers=sum(len(z['rows']) for z in b['gate']),
        global_cert_positive=sum(z['cert']>0 for z in b['gate']))
    tight=dict(baseline('t5')['verified_class_sums'])
    for r in c['tower']['cases']:
        for setting in ('uniform','fixed'):
            k=r[setting+'_minimal_k']
            assert k is not None and all(v[setting+'_sign']<0 for v in r['orders'][:k]) and r['orders'][k][setting+'_sign']>0
        if r['D'] in tight: assert r['h']==tight[r['D']]
    for z in c['tower']['collars']:
        a0,a1=z['collar'];b0,b1=z['mobius_collar_with_infinite_remainder']
        assert max(a0,b0)<=min(a1,b1) and a1<0
    for z in c['weil']:
        lo,hi=z['margin_nano']
        assert (lo>0 and z['phase']=='positive') or (hi<0 and z['phase']=='negative_margin')
    checks['t3']=dict(tight_discriminants=len(tight),total_discriminants=len(c['tower']['cases']),
        tight_minimal_k=sorted({(r['fixed_minimal_k'],r['uniform_minimal_k']) for r in c['tower']['cases'] if r['D'] in tight}),
        weil_counts=dict(Counter(z['phase'] for z in c['weil'])),collar_orders=len(c['tower']['collars']))
    for r in d['seams']+d['offsets']+d['controls']+d['factorial_rails']:
        n,l,u,miss,cc,w=r['OMC']
        assert miss==l-w and cc==n-l-u+w and w==r['F']-r['U'] and r['U']==r['SQA']+r['P2']
        if r['Wmin']:
            y,x0=r['first_pair']
            assert x0+y==r['E'] and y==r['u0']+r['Wmin']-2
    for r in d['promotions']:
        assert r['old']['W']+r['release']-r['block']+r['enter']-r['leave']==r['new']['W']
        assert r['guaranteed_from_old']==r['old']['W']-r['block']-r['leave']>0
        assert sum(n for _,n in r['blocked_first_LPF'])==r['block']
    for s in d['ladder']:
        for i,(_,n,m,j,w,frac) in enumerate(s['levels']):
            assert w==n-2*m+j and Q(frac)>=1-Q(1,2)*Q(2,3)**i
    for f in d['fixtures']:
        assert 2*(f['W']+f['p2'])==f['F']+f['modelB']
        if f['ratio_pincer']:
            lo,hi=map(Q,f['ratio_pincer']);assert lo<=Q(f['signed_purity'])<=hi
    checks['t4']=dict(seam_and_adjacent_charts=len(d['seams']),different_donor_promotions=len(d['promotions']),
          factorial_rail_charts=len(d['factorial_rails']),bilateral_clips=len(d['bilateral_clips']),
          positive_seam_min=min(v['W'] for v in d['seams']),fixture_tensors=len(d['fixtures']))
    return checks

def main():
    if not __debug__:raise RuntimeError('enable assertions')
    tracks=['t1','t2','t3','t4'];datas=[];receipts={};spans=[]
    spec=D/'prospective_batch16_spec.json';specsha=sha(spec.read_bytes())
    assert specsha==(D/'prospective_batch16_spec.sha256').read_text().split()[0]
    for t in tracks:
        f=D/(t+'.json');v=read(f);assert enc(v)==f.read_bytes()
        h=sha(enc(v));pair={}
        for att in ('first','replay'):
            rec=read(D/f'{t}_{att}.json')
            assert rec['sha256']==h and rec['start']>spec.stat().st_mtime and rec['end']>=rec['start']
            spans.append([rec['end']-rec['wall'],rec['end']]);pair[att]=rec
        receipts[t]=dict(byte_identical=True,**pair);datas.append(v)
    a,b,c,d=datas;checks=independent(datas)
    intervals=[]
    for l,u in sorted(spans):
        if intervals and l<=intervals[-1][1]:intervals[-1][1]=max(intervals[-1][1],u)
        else: intervals.append([l,u])
    union=sum(u-l for l,u in intervals)
    def total(ts,key):return sum(receipts[t][attempt][key] for t in ts for attempt in ('first','replay'))
    charge=dict(cpu_total=total(tracks,'cpu'),active_wall_union=union,sum_track_wall=total(tracks,'wall'),
                goldbach_cpu=total(['t4'],'cpu'),goldbach_wall=total(['t4'],'wall'))
    charge.update(cpu_share=charge['goldbach_cpu']/charge['cpu_total'],active_wall_share=charge['goldbach_wall']/union)
    assert max(charge['active_wall_share'],charge['cpu_share'])<.25
    stream=io.StringIO();wr=csv.writer(stream,lineterminator='\n');wr.writerow(['track','tier','series','parameters','result_json'])
    count=0
    def series(t,name,key,val):
        nonlocal count
        wr.writerow([t,'C',name,key,enc(val).decode().strip()]);count+=1
    for s in a['shells']:
        for v in s['rows']:series('T1','hyperbola support',f"{s['S']}/{v['W']}",v)
    for s in a['whole_shell_charts']:
        for v in s['anchors']:series('T1','full shell anchor',f"{s['S']}/{v['A']}",v)
    prior_twin=[]
    for v in baseline('t2')['windows']:
        fine=v['frechet']['210'];coarse=v['frechet']['2310'];h=v['H']
        assert fine>=coarse and h+fine<=v['PA_PA']
        prior_twin.append(dict(X=v['X'],alpha=v['alpha'],place=v['place'],H=h,coarse=coarse,fine=fine,
          gain=fine-coarse,repaired=h+coarse<=0<h+fine,truth=v['PA_PA']))
    checks['t2']['repaired_prior_examples']=[v for v in prior_twin if v['repaired']]
    for v in prior_twin:series('T2','archived width refinement',f"{v['X']}/{v['alpha']}/{v['place']}",v)
    for v in b['windows']:series('T2','physical cells and energy',f"{v['X']}/{v['alpha']}/{v['place']}",v)
    for v in b['transitions']:series('T2','stability threshold',f"{v['X']}/{v['alpha']}/{v['place']}",v)
    for v in b['continuous_cells']:series('T2','continuous cutoff cells',v['alpha'],v)
    for v in b['gate']:
        key=f"{v['D']}/{v['q']}";series('T2','character carrier',key,{k:u for k,u in v.items() if k!='rows'})
        for u in v['rows']:series('T2','character fiber',key+'/'+str(u['r']),u)
    for v in c['tower']['cases']:
        series('T3','adaptive depth',v['D'],{k:u for k,u in v.items() if k!='orders'})
        for u in v['orders']:series('T3','tower enclosure',f"{v['D']}/{u['k']}",u)
    for v in c['tower']['collars']:series('T3','collar',v['k'],v)
    for i,v in enumerate(c['tower']['one_term_critical_y_half_nano']):series('T3','one-term threshold',i,v)
    for v in c['weil']:series('T3','Weil margin',f"{v['N']}/{v['t0']}/{v['dt']}/{v['H']}",v)
    for key in ('seams','offsets','controls','factorial_rails','promotions','ladder','fixtures','step_checks','bilateral_clips'):
        for j,v in enumerate(d[key]):
            raw={k:u for k,u in v.items() if k!='physical'} if isinstance(v,dict) else v
            series('T4',key,j,raw)
    out=D/'batch16_summary.csv';out.write_text(stream.getvalue())
    with out.open(newline='') as f:assert sum(1 for r in csv.DictReader(f) if json.loads(r['result_json']) is not None)==count
    refs=['Goldbach/Research/PairedContinuation/'+name+'.lean' for name in ('LegendreFTDMPrimorialPincerBridge',
        'PrimorialPkLimitsAndAllKReciprocityTower','Batch13HeadHullSparsityAndLiftedVetoTransfers',
        'GoldbachJ1PromotionSeamAndModelBPincerBridge','GoldbachOMCCatalanSmoothFlickerPincerBridge',
        'Mod12SquareGroupExtremisCert','Mod12SquareImmunityAndF37')]
    refs+=['RiemannHypothesis/Research/'+n+'.lean' for n in ('CompletePrimeExIteratedTowerEngine','CompletePrimeExIteratedTowerAndCollarEngine',
          'AllDimWeilToeplitzSpectralAndSquarorialEngine','AllDimBochnerGershgorinToeplitzEngine')]
    refs+=['TwinPrimes/Research/Gate4Mod210InertSmallFrechetBridge.lean','Python/grh_stage10_research/probe_grh45_complete_primeex_iterated_tower_and_collar.py',
           'research/Codex_GapPlacement_Batch13/b13_caps.cpp','research/Codex_GapPlacement_Batch13/b13_budget.py',
           'research/Codex_GapPlacement_Batch8/b8_t3_kernel.cpp','research/Codex_GapPlacement_Batch14/t1_prospective.json',
           'research/Codex_GapPlacement_Batch14/b14_tiles.cpp']
    files=[*D.glob('*.py'),*D.glob('*.cpp'),*[R/p for p in refs],P/'batch15_audit.json',*(P/f't{i}.json' for i in range(1,6))]
    result=dict(byte_identical=True,soundness_violations=0,prospective_sha256=specsha,tracks=receipts,scope_checks=checks,
        timing=charge,timing_scope='Accepted full first and fresh replay processes. CPU includes compilers. Active wall is the union of measured intervals and omits idle gaps.',
        summary_rows=count,summary_sha256=sha(out.read_bytes()),source_sha256={str(f.relative_to(R)):sha(f.read_bytes()) for f in files},
        interval_units='Integer endpoints divided by 1000000000 for fields named nano.',
        environment=dict(python=platform.python_version(),versions={n:importlib.metadata.version(n) for n in ('numpy','gmpy2','mpmath')}))
    (D/'batch16_audit.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(count,charge,checks['t3'])
if __name__=='__main__':main()
