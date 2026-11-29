"""Assemble exact tables from audited receipts."""
from b14_common import *
from collections import Counter
from decimal import Decimal,localcontext
from math import prod
import csv,io

def dec(value):
    f=Fraction(value)
    with localcontext() as c:
        c.prec=12
        return str(Decimal(f.numerator)/Decimal(f.denominator))
def tab(cols,rows):
    return '\n'.join(['| '+' | '.join(cols)+' |','| '+' | '.join(['---']*len(cols))+' |',
        *['| '+' | '.join(map(str,r))+' |' for r in rows]])
def omc_fields(o):
    n,l,u,miss,cc,w,chi=map(int,o)
    assert w==l+u-n+cc and l==w+miss and abs(chi)<=w and (w+chi)%2==0
    return dict(W_win=n,P_low=l,P_up=u,A_miss=miss,CC=cc,W=w,chi4=chi,
                chi4_plus=(w+chi)//2,chi4_minus=(w-chi)//2)
def group_ratio(a,b):return str(Fraction(a)/Fraction(b))
def summarize():
    topics=('t1','t2','t3','t4')
    p={t:checked(D,t) for t in topics}
    a={t:json.loads(path(t,'audit').read_bytes()) for t in topics}
    receipts={}
    for t in topics:
        sha=sig(path(t,'prospective').read_bytes())
        f,r=[json.loads(path(t,i).read_bytes()) for i in ('freeze','rebuild')]
        u=a[t]
        assert f['sha256']==r['sha256']==u['sha256']==sha
        assert u['byte_identical'] and u['soundness_violations']==0
        receipts[t]=dict(sha256=sha,byte_identical=True,soundness_violations=0,
            elapsed_ns={k:m['elapsed_ns'] for k,m in zip(('freeze','rebuild','audit'),(f,r,u))})
    ns={k:sum(v['elapsed_ns'].values()) for k,v in receipts.items()}
    share=Fraction(ns['t4'],sum(ns.values()));assert share<=Fraction(1,4)
    rows=[]
    def put(topic,record,**v):rows.append(dict(topic=topic,record=record,**v))
    T1=[];scales=sorted({r['scale'] for r in p['t1']})
    for r in p['t1']:
        for j in r['anchors']:
            put('T1','shell',carrier='#017/#125/G2.47',S=r['scale'],shell=r['s'],anchor=j['A'],
                head=r['m'],witness=r['witness'],survivors=r['survivors'],bound=j['ratio'],
                B13_period=r['B13_period'],B13_grouped=r['B13_grouped'],
                slack_period_over_native=group_ratio(r['B13_period'],j['ratio']),
                slack_grouped_over_native=group_ratio(r['B13_grouped'],j['ratio']),cuts=' '.join(map(str,j['cuts'])))
            for b in j['bands']:
                gap,occupied,total,digest=b['tiles'][b['depth']]
                assert gap==b['D']
                put('T1','tile',carrier='#017/#125/G2.47',S=r['scale'],shell=r['s'],anchor=j['A'],
                    lo=b['lo'],hi=b['hi'],depth=b['depth'],physical_block=b['widths'][b['depth']],D=gap,
                    LPF_hits=b['raw'],occupied=occupied,blocks=total,block_digest=digest)
    prev=None
    for S in scales:
        r=[x for x in p['t1'] if x['scale']==S]
        x=max(Fraction(q['B13_period']) for q in r);y=max(Fraction(q['B13_grouped']) for q in r)
        z=max(min(Fraction(j['ratio']) for j in q['anchors']) for q in r)
        tested='—' if prev is None else ('yes' if 10000*z**5<prev**5 else 'below four-fifths rate')
        T1.append([S,len(r),dec(x),dec(y),dec(z),dec(x/z),tested])
        put('T1','scale',carrier='#017/#125/G2.47',S=S,baseline_period=str(x),baseline_grouped=str(y),
            bound=str(z),slack_period_over_native=str(x/z),slack_grouped_over_native=str(y/z),
            four_fifths=tested)
        prev=z
    T2=[];energy={};J=[];exp=[]
    for r,ar in zip(p['t2'],a['t2']['rows'],strict=True):
        g=dict(X=r['X'],alpha=r['alpha'],place=r['place'])
        c=r['weld'];power=c['Chernoff_fraction_power'];base=Fraction(power[0],power[1]);e=power[-1]
        exact_polynomial=Fraction(c['markov'][-1]['zero_fraction'])
        # A dyadic ceiling is ample to check the exponential is tighter, in exact arithmetic.
        assert base<=Fraction(1,2) and exact_polynomial>0
        assert (1<<min(e,4096))*exact_polynomial>1
        exp.append((e,exact_polynomial))
        put('T2','weld',carrier='#149/R13a→R13b/R12.4',**g,chart_length=c['L'],trim=c['ignored_edge'],
            P2=c['P2'],Tw2=c['Tw2'],live_exponent=e,power_base=str(base),
            markov_degree16=str(exact_polynomial),exp_div_markov=f'({base})^{e}/({exact_polynomial})',
            zero_desert_ceiling=c['zero_ceiling_integer'],physical_sq_lower=r['physical_SQA'][0],physical_sq_upper=r['physical_SQA'][1],
            **omc_fields(ar['omc']))
        for v in r.get('budget',{}).get('variants',[]):
            energy[r['alpha'],r['place'],v['gamma'],v['levels'],r['X']]=Fraction(v['ratio'])
            put('T2','energy',carrier='G2.47',**g,gamma=v['gamma'],levels=v['levels'],bound=v['ratio'],
                cutoff=v['Q'],exact_spend=ar['gain'])
        for j,d in zip(r['credits'],ar['J_margins'],strict=True):
            J.append(d)
            put('T2','bilateral',carrier='#067/G2.47',**g,beta=j['beta'],H1=r['H1'],Q=j['Q'],J_small=j['J_small'],
                J_both=ar['J_both'],J_gap=d,CRT_max=max(j['crt']),frechet32=r['frechet'][0],frechet64=r['frechet'][1],
                frechet210=r['frechet'][2],floor=j['floor'])
    thresholds=[]
    for i,b in enumerate(range(34,41)):
        test=[(r,r['credits'][i]) for r in p['t2']]
        T2.append([b,sum(r['H1']+max(t['crt'])>0 for r,t in test),sum(r['H1']+t['J_small']>0 for r,t in test),
            *[sum(r['H1']+max(*t['crt'],t['J_small'],r['frechet'][j])>0 for r,t in test) for j in range(3)],
            min(t['floor'] for r,t in test)])
    for l in (1,2):
        for g in (44,45,46,47):
            vals=[[energy[al,k,g,l,10**x] for x in range(7,11)] for al in (60,65) for k in ('disjoint','common_origin')]
            passing=all(all(1>v>w for v,w in zip(seq,seq[1:])) for seq in vals)
            thresholds.append([l,g,*[dec(max(r[i] for r in vals)) for i in range(4)],'yes' if passing else 'rebound'])
    legacy3={r['s']:r for r in json.loads((B13/'t3_audit.json').read_bytes())['rows']}
    T3=[];scale3=sorted({r['scale'] for r in p['t3']});bind=next(r for r in p['t3'] if r['s']==299999997)
    for r in p['t3']:
        s=r['s'];old=legacy3[s];b=min(Fraction(x['weighted']) for x in old['profiles'] if x['weighted'])
        put('T3','active',carrier='H1/#067/G2.47',S=r['scale'],shell=s,C=r['C'],C_feas=r['C_feas'],Cplus=r['Cplus'],
            Q=r['Q'],Lc=r['Lc'],old_dilution=r['empty_factor'],new_dilution=r['filtered_factor'],
            baseline_grouped=str(b),active_kappa=r['active_kappa'],slack_old_over_new=group_ratio(b,r['active_kappa']),
            terminal_floor=r['terminal_floor'],floor=r['floor'],baseline_floor=r['prior_floor'])
        for (name,values),n in zip(zip(a['t3']['fine14'],r['species']),range(14)):
            put('T3','species',carrier='#067/Fine-14',S=r['scale'],shell=s,species=name,
                support=values[0],hits=values[1],L2=values[2])
        for q in r['partitions']:
            put('T3','weighted',carrier='H1/#067/G2.47',S=r['scale'],shell=s,modulus=q['mod'],depth=q['depth'],
                active_kappa=q['active_kappa'],floor=q['floor'])
    for S in scale3:
        rr=[r for r in p['t3'] if r['scale']==S];nice=sum(min(Fraction(j['active_kappa']) for j in r['partitions'])<Fraction(5,2) for r in rr)
        T3.append([S,len(rr),dec(max(Fraction(r['active_kappa']) for r in rr)),
            dec(max(min(Fraction(j['active_kappa']) for j in r['partitions']) for r in rr)),nice,
            min(r['prior_floor'] for r in rr),min(r['floor'] for r in rr)])
    T4=[];POL=[];LIFT=[]
    for r in p['t4']['slides']:
        g={'N':r['N'],'A':r['A']}
        main=[x for x in r['rails'] if x['class_name']=='all']
        resonant=[x for x in r['rails'] if x['class_name']=='11R']
        assert sum(x['lags'] for x in main)==r['lags'] and all(x['passes']==x['lags'] for x in main)
        T4.append([r['N'],r['lags'],dec(r['B13_CRT_safety']),dec(min(Fraction(x['debit_ratio']) for x in main)),
            dec(min(Fraction(x['debit_ratio']) for x in resonant)),min(x['W_min'] for x in main)])
        for q in r['rails']:
            put('T4','full_slide',carrier='#067/G2.47 cubic',**g,family=q['family'],coupling=q['coupling'],
                class_name=q['class_name'],lags=q['lags'],W_min=q['W_min'],passes=q['passes'],
                F=q['F'],U=q['U'],debit_ratio=q['debit_ratio'],old_chord_safety=r['B13_CRT_safety'],**omc_fields(q['omc']))
        for m in r['lifted']:
            for q in m['rails']:
                put('T4','lifted_full_phase',carrier='G2.47 CRT',**g,modulus=m['M'],**q)
            for key in ('resonant','nonresonant'):
                cap=sum(v['capacity'] for v in m['rails'] if v['resonance']==key)
                u=sum(v['debit'] for v in m['rails'] if v['resonance']==key)
                LIFT.append([r['N'],m['M'],m['wheel'][-1],key,dec(ratio(cap,u)),cap-u])
    for r in p['t4']['fixtures']:
        key=dict(N=r['N'],E=r['E'],chart=r['chart'],anchor=r['anchor'],family=r['family'],coupling=r['coupling'])
        put('T4','fixture',carrier='A.7/#067/G2.47',**key,F=r['F'],U=r['U'],square_R1=r['square_R1'],
            LPF_hits=sum(v[1] for v in r['LPF']),veto_cap=r['veto']['cap'],donor_self=len(r['veto']['donor_self']),
            paired_chi4_product=r['paired_chi4_product'],**omc_fields(r['omc']))
        for q in r['polygon']:
            put('T4','polygon',carrier='Polygonal Goldbach/A.7/#067',**key,order=q['p'],F=q['F'],U=q['U'],
                witness=q['first_PA_PA'],debit_ratio=q['debit_ratio'],literal_chord=bool(q['literal_chord']),
                **omc_fields(q['Om']))
    for q in a['t4']['species_debits']:
        put('T4','species_debit',carrier='#042/#067 cubic',**q)
    for order in (3,5,7,11,13,19):
        v=[(r,q) for r in p['t4']['fixtures'] for q in r['polygon'] if q['p']==order]
        res=[q for r,q in v if r['E']%11==0]
        POL.append([order,len(v),sum(q['W']>0 for _,q in v),len(res),sum(q['W']>0 for q in res),
                    sum(q['literal_chord'] is not None for _,q in v)])
    cols=list(dict.fromkeys(c for row in rows for c in row))
    f=io.StringIO();w=csv.DictWriter(f,cols,lineterminator='\n')
    w.writeheader();w.writerows(rows)
    raw=f.getvalue().encode();assert len(raw)<25_000_000
    store(D/'batch14_summary.csv',raw)
    idx=dict(receipts=receipts,workers=6,peak_process_rss_KiB=max(x['peak_process_rss_KiB'] for x in a.values()),
             soundness_violations=0,Goldbach_measured_share=str(share),total_measured_elapsed_ns=sum(ns.values()),
             Goldbach_elapsed_ns=ns['t4'],summary_rows=len(rows),summary_sha256=sig(raw),
             finite_domains={t:{k:v for k,v in a[t].items() if isinstance(v,int) and k not in ('elapsed_ns','peak_process_rss_KiB','soundness_violations')} for t in topics})
    store(D/'batch14_audit.json',encoded(idx))
    from b14_document import render
    render(locals())

