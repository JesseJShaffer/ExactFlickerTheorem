"""Build the CSV, report, arithmetic register and custody index from sealed records."""
from b13_common import *
from b13_gold import severity
from b13_document import render
from collections import defaultdict
import csv,io
from decimal import Decimal,localcontext
from math import gcd

def dec(q,d=8):
    f=Fraction(q)
    with localcontext() as c:
        c.prec=d+24
        return f'{Decimal(f.numerator)/Decimal(f.denominator):.{d}f}'
def table(headers,rows):
    return '\n'.join(['| '+' | '.join(headers)+' |','| '+' | '.join(['---']*len(headers))+' |',
                      *['| '+' | '.join(map(str,r))+' |' for r in rows]])
def get(t,suffix):return json.loads((D/(t+'_'+suffix+'.json')).read_bytes())
def rate(a,b):return b<a and 10000*b**5<a**5
def summarize():
    keys=('t1','t1depth','t2','t3','t4')
    p={t:sealed(D,t) for t in keys};a={t:get(t,'audit') for t in keys}
    seals={};times={}
    for t in keys:
        f=get(t,'freeze');r=get(t,'rebuild')
        digest=(D/(t+'_prospective.sha256')).read_text().strip()
        assert f['sha256']==r['sha256']==a[t]['sha256']==digest
        assert a[t]['soundness_violations']==0 and a[t]['byte_identical']
        secs=f['seconds']+r['seconds']
        if t=='t1':secs+=a[t]['verification_seconds']
        elif t!='t1depth':secs+=a[t]['seconds']
        times[t]=secs;seals[t]=dict(sha256=digest,byte_identical=True,soundness_violations=0)
    share=100*times['t4']/sum(times.values())
    assert share<=20
    refs={}
    for folder,topic in ((B9,'t2'),(B10,'t3'),(B11,'t3'),(B12,'t2a'),(B12,'t2b')):
        refs[folder.name+'/'+topic]=(folder/(topic+'_prospective.sha256')).read_text().strip()
    lines=[]
    def add(topic,kind,**v):lines.append(dict(topic=topic,record=kind,**v))
    lq=p['t1'];depth={r['s']:r for r in p['t1depth']};scales=sorted({r['scale'] for r in lq});gs=[35,40,43,45]
    def leg(s,v):return Fraction(v['ratio'])
    scale_curves={}
    for r,ar in zip(lq,a['t1']['rows'],strict=True):
        assert r['s']==ar['s']
        groups=[(19,r['variants']),(0,[r['symbolic']])]
        if r['s'] in depth:groups.extend((d['depth_limit'],d['variants']) for d in depth[r['s']]['levels'] if d['depth_limit']>19)
        for limit,vs in groups:
            for v in vs:
                g=v.get('gamma',0);rat=Fraction(v['ratio']);k=(r['scale'],limit,g)
                scale_curves[k]=max(scale_curves.get(k,(Fraction(-1),0)),(rat,r['s']))
                values=dict(scale=r['scale'],shell=r['s'],depth_limit=limit,gamma=g,head=r['m'],Q=v.get('Q',''),
                            ratio=v['ratio'],cap=v['optimal'],collapse=r['collapse'])
                add('T1','budget',**values,cuts=' '.join(map(str,v['cuts'])),audit_survivors=ar['primes'],audit_spend=ar['gain'])
                for h,obs in zip(v['stages'],ar['stages'],strict=True):
                    block=h.get('blocks');d=h.get('depth')
                    add('T1','band',**values,lo=h['lo'],hi=h['hi'],width=h['hi']-h['lo'],
                        optimal_cut=int(h['hi'] in v['cuts']),raw_K=h['raw'],D=h['D'],depth=d,
                        certified=h['certified'],fraction_certified=ratio(h['certified'],block or (1<<d if d is not None else 1)),
                        head_widths=' '.join(map(str,h.get('head_widths',[]))),
                        blocks_at_floor_width=block-r['m']%block if block else '',blocks_one_wider=r['m']%block if block else '',capacity=h.get('capacity',''),
                        audit_raw=obs[0],audit_kills=obs[1],audit_max_gain=obs[2],audit_spend=obs[3])
    lt=[];adaptive=[]
    for s in scales:
        d=22 if s==10**9 else 19
        vals=[scale_curves[s,d,g][0] for g in gs];adaptive.append(vals)
        lt.append([s,sum(r['scale']==s for r in lq),*[dec(x) for x in vals],dec(scale_curves[s,0,0][0],2)])
    dt=[];Ds=sorted({v['depth_limit'] for r in depth.values() for v in r['levels']})
    for d in Ds:dt.append([d,*[dec(scale_curves[10**9,d,g][0]) for g in gs]])
    ix={g:next((d for d in Ds if scale_curves[10**9,d,g][0]<scale_curves[10**8,19,g][0]),None) for g in gs}
    ix45={g:next((d for d in Ds if rate(scale_curves[10**8,19,g][0],scale_curves[10**9,d,g][0])),None) for g in gs}
    last=adaptive[-1];gi=min(range(4),key=last.__getitem__);gamma=gs[gi]
    top_s=scale_curves[10**9,22,gamma][1];rr=next(r for r in lq if r['s']==top_s)
    top=depth[top_s]['levels'][-1]['variants'][gi]
    bandtab=[[b['lo'],b['hi'],b['raw'],b['depth'],str(b['certified'])+'/'+str(b['blocks']),b['D']] for b in top['stages'] if b['hi'] in top['cuts']]
    decomp=[];rates=[]
    for i,scale in enumerate(scales):
        d=22 if scale==10**9 else 19
        for j,g in enumerate(gs):
            rval,s=scale_curves[scale,d,g]
            r=next(h for h in lq if h['s']==s);m=r['m']
            v=depth[s]['levels'][-1]['variants'][j] if scale==10**9 else r['variants'][j]
            kg=0;Ktotal=0;price=0;peak=0
            for h in v['stages']:
                kg+=h['raw']
                if h['hi'] in v['cuts']:
                    mass=min(kg,m);Ktotal+=mass;gap=h['D'];peak=max(peak,gap)
                    price+=mass*2*(gap//2)*(gap-gap//2);kg=0
            assert price==v['optimal'] and not kg
            intensity=Fraction(Ktotal,m);mean=Fraction(price,Ktotal)
            assert intensity*mean/(m+1)==rval
            rec=dict(scale=scale,shell=s,gamma=g,depth_limit=d,head=m,D=peak,raw_K=Ktotal,
                     kill_allowance_over_head=str(intensity),average_gain_cap=str(mean),ratio=str(rval))
            if i:
                prevval=adaptive[i-1][j];rec['decade_ratio']=str(rval/prevval)
                # Greatest hundredth alpha strictly below the observed local exponent.
                k=0
                while 10**k*rval**100<prevval**100:k+=1
                rec['decay_exponent_floor_hundredths']=k-1
                rec['passes_four_fifths']=int(rate(prevval,rval))
                if g==40:rates.append([scales[i-1],scale,dec(rval/prevval),k-1,'yes' if rate(prevval,rval) else 'wall'])
            if g==40:decomp.append([scale,s,m,Ktotal,dec(intensity,5),dec(mean,3),peak])
            add('T1','scale_decomposition',**rec)
    tq=p['t2']; curves={};balances={};audit_margin=[]
    for r,ar in zip(tq,a['t2']['rows'],strict=True):
        v0=dict(X=r['X'],alpha=r['alpha'],place=r['place'])
        for v in r.get('budget',{}).get('variants',[]):
            val=Fraction(v['ratio']);curves[r['alpha'],r['place'],v['levels'],v['gamma'],r['X']]=val
            add('T2','budget',**v0,gamma=v['gamma'],levels=v['levels'],Q=v['Q'],head=r['m'],cap=v['optimal'],
                ratio=v['ratio'],cuts=' '.join(map(str,v['cuts'])),collapse=r['m']*(r['m']+1))
        for q,actual in zip(r['credits'],ar['balances'],strict=True):
            for w in q['wheels']:
                k=(q['beta'],w['B']);counts=balances.setdefault(k,[0,0])
                counts[0]+=w['floor']>0;counts[1]+=w['fallback_floor']>0
                gap=ar['J_both']-w['J_small'];audit_margin.append(gap)
                add('T2','bilateral',**v0,beta=q['beta'],B=w['B'],Q=q['Q'],H1=r['H1'],frechet32=r['frechet32'],
                    standalone=w['floor'],fallback=w['fallback_floor'],J_small=w['J_small'],J_both=ar['J_both'],
                    J_margin=gap,selected_exact=actual['exact_selected'])
        add('T2','twin_OMC',**v0,**ledger(ar['omc']))
    tc=[];cuts={}
    for al in (60,65):
        for lv in (1,2):
            for g in (40,42,44,46,48):
                xs=[10**j for j in range(7,11)];places=('common_origin','disjoint')
                series=[[curves[al,pl,lv,g,x] for x in xs] for pl in places]
                ok=all(all(b<a for a,b in zip(s,s[1:])) and max(s)<1 for s in series)
                if ok:cuts.setdefault((al,lv),g)
                tc.append([al,lv,g,*[dec(max(s[i] for s in series),6) for i in range(4)],'yes' if ok else 'rebound'])
    assert cuts=={(60,1):42,(60,2):42,(65,1):46,(65,2):46}
    assert len(lq)==112 and len(depth)==8 and len(tq)==48 and sum('budget' in r for r in tq)==16
    assert all(val<1 for val in curves.values())
    assert all(value[0]<1 for (_,_,gamma0),value in scale_curves.items() if gamma0)
    assert all(min(b for b in range(35,43) if balances[b,w][i]==48)==edge for w in (7,11,13,17,19) for i,edge in ((0,41),(1,38)))
    betas=[[b,*[str(balances[b,w][0])+'/'+str(balances[b,w][1]) for w in (7,11,13,17,19)]] for b in range(35,43)]
    rz=p['t3'];az=a['t3']['rows'];peakrows=[];best_res=[];lift=0;all_floors=[]
    previous_term={r['s']:next(b for b in r['bands'] if b['bank']=='dense' and b['group']=='terminal') for r in sealed(B12,'t2a')}
    for r,ar in zip(rz,az,strict=True):
        assert r['s']==ar['s']
        for j,(v,actual) in enumerate(zip(r['profiles'],ar['profiles'],strict=True)):
            args=dict(scale=r['scale'],shell=r['s'],K=r['K'],mod=v['mod'],depth=v['depth'])
            add('T3','terminal_dense',**args,ratio=actual['weighted'],worst=actual['worst'][0] if actual['worst'] else None,
                split=v['split'],hybrid=v['hybrid'],shell_floor=v['shell_floor'],B12_best=r['B12_best_shell'],prime_count=ar['prime_count'],
                unsplit_kappa=ar['kappa'],B12_min_quantile_kappa=ar['quantile_best'][0],B12_best_terminal=max(g['hybrid'] for g in previous_term[r['s']]['grid']))
            for h,observed in zip(v['strata'],actual['buckets'],strict=True):
                k,rr,slots,G,N,L,floor=h
                assert h[:2]==observed[:2]
                add('T3','residue',**args,subband=k,residue=rr,slots=slots,G=G,hits=N,L2=L,floor=floor,
                    comp_slots=observed[2],comp_hits=observed[3],comp_L2=observed[4])
        best=min((Fraction(v['weighted']),v['mod'],v['depth']) for v in ar['profiles'] if v['weighted'])
        best_res.append(best[0]);floor=max(v['shell_floor'] for v in r['profiles']);all_floors.append((r['scale'],floor))
        lift+=floor>r['B12_best_shell']
        if ar['quantile_local']:add('T3','old_local_peak',scale=r['scale'],shell=r['s'],**ar['quantile_local'])
        for k,m,owner in ar['top']:add('T3','top_composite',scale=r['scale'],shell=r['s'],cofactor=k,multiplicity=m,LPF=owner)
    for scale in sorted({r['scale'] for r in rz}):
        inds=[i for i,r in enumerate(rz) if r['scale']==scale]
        peakrows.append([scale,len(inds),dec(max(Fraction(az[i]['quantile_best'][0]) for i in inds),4),*[dec(max(Fraction(az[i]['profiles'][j]['weighted']) for i in inds),4) for j in range(5)],
                         sum(best_res[i]<Fraction(5,2) for i in inds)])
    tr=next(r for r in az if r['s']==299999997);local=tr['quantile_local'];ss=tr['sparsity']
    detail=next(r for r in rz if r['s']==tr['s'])
    gt=[];gt2=[]
    for r in p['t4']['slides']:
        delta=r['sum_parent_equal_period']-r['sum_caps_one_period']
        gt.append([r['N'],r['modulus'],r['targets'],delta,r['lag_weighted_reduction'],dec(r['safety']),dec(r['residual']),r['classes']['all']['passes']])
        for k,v in r['classes'].items():
            safety=severity(Fraction(r['Bmax']),r['resonance_cap'],v['F'],v['Vnum'])
            params=rail(int(k.split('/')[0])) if '/' in k else {}
            add('T4','lifted_safety',N=r['N'],mod=r['modulus'],cell_group=k,**params,lags=v['lags'],passes=v['passes'],
                safety=str(safety),residual=str(1-safety),F=v['F'],Vnum=v['Vnum'],block=v['block'],lane=v['lane'],
                capacity_reduction=v['delta_cap_lag_weighted'])
            if '/' not in k and k!='all':gt2.append([r['N'],r['modulus'],k,v['lags'],dec(safety),v['passes']])
        add('T4','cap_total',N=r['N'],mod=r['modulus'],cap=r['sum_caps_one_period'],old_cap=r['sum_parent_equal_period'],
            capacity_reduction=delta,lag_weighted=r['lag_weighted_reduction'])
    for v in a['t4']['full_slide_OMC_by_rail']:
        add('T4','full_slide_OMC',N=v['N'],family=v['family'],coupling=v['coupling'],lags=v['lags'],min_W=v['min_W'],**ledger(v['omc']))
    for v in p['t4']['cubic']:add('T4','cubic',N=v['N'],E=v['E'],F=v['F'],U=v['U'],**rail(v['E']%12),**ledger(v['omc']))
    cols=list(dict.fromkeys(k for line in lines for k in line));buf=io.StringIO()
    w=csv.DictWriter(buf,cols,lineterminator='\n');w.writeheader();w.writerows(lines)
    csvbytes=buf.getvalue().encode();assert len(csvbytes)<25_000_000
    store(D/'batch13_summary.csv',csvbytes)
    index=dict(soundness_violations=0,receipts=seals,prior_sources=refs,seconds=times,Goldbach_share_percent=share,
               csv_rows=len(lines),csv_bytes=len(csvbytes),csv_sha256=sig(csvbytes),legendre_shells=len(lq),
               independent_legendre_odd_slots=a['t1']['odd_slots'],twin_windows=len(tq),residue_shells=len(rz),
               full_slide_unique_lags=a['t4']['target_lags'],cubic_fixtures=len(p['t4']['cubic']))
    store(D/'batch13_audit.json',encoded(index))
    render(locals())
def ledger(v):
    return dict(zip(('W_win','P_low','P_up','A_miss','CC','W','chi4'),v,strict=True))
