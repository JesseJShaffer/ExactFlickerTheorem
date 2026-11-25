"""Five exact depth schedules and bounded-catalogue deterministic stencils."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, gcd, isqrt, prod

import numpy as np

from b3_common import (ROOT, FAMILIES, RECORDS, SOURCE, SUPPLEMENTS, audit_sieve, donors,
                       lpf_table, omc, rail, ray, run, source_fields)
from b2_t3_stage2_mixed_radix_and_tile_packing import (
    ADDITIONAL_RECORDS, denom_factors, exponent_audit, factors, kempner, threshold, vp_fact)

EXTENSION=[(7177162611713,674),(13829048559701,716),(19581334192423,766),(42842283925351,778),
           (90874329411493,804),(171231342420521,806),(218209405436543,906),
           (1189459969825483,916),(1686994940955803,924),(1693182318746371,1132),
           (43841547845541059,1184),(55350776431903243,1198),(80873624627234849,1220),
           (203986478517455989,1224),(218034721194214273,1248),(305405826521087869,1272),
           (352521223451364323,1328),(401429925999153707,1356),(418032645936712127,1370),
           (804212830686677669,1442),(1425172824437699411,1476),(5733241593241196731,1488),
           (6787988999657777797,1510),(15570628755536096243,1526),(17678654157568189057,1530),
           (18361375334787046697,1550),(18470057946260698231,1552),(18571673432051830099,1572),
           (20733746510561442863,1676),(68068810283234182907,1724),(101412319996363309069,1854)]
BASES=(2,3,5,7,11,13,17,19,23,29,31,37)
BOUND=318665857834031151167461
ALPHAS=((1,1),(3,2),(2,1))
SCHEDULES=('Factorial','Primorial','Squarorial','Cuborial','Half-Factorial')
RADICES=(tuple(range(2,10)),tuple(SOURCE(19)),tuple(p*p for p in SOURCE(19)),
         tuple(p**3 for p in SOURCE(19)),tuple(range(4,12)))


def strong(n,a):
    if n%a==0:
        return n==a
    d=n-1
    k=(d&-d).bit_length()-1
    v=pow(a,d>>k,n)
    if v in (1,n-1):
        return True
    for _ in range(k-1):
        v=v*v%n
        if v==n-1:
            return True
    return False


def backward_bank(lo,hi):
    if hi<=50_000_000:
        return list(map(int,donors(lo,hi)))
    assert hi<BOUND
    first=lo|1
    _,_,_,_,lpf=source_fields(first,hi,0,owners=True) if hi<=10**9 else (None,)*5
    if lpf is not None:
        return (np.flatnonzero(lpf==0)*2+first).tolist()
    mark=bytearray((hi-first)//2+1)
    for p in SOURCE(2000):
        if p==2: continue
        seg=ray(first,hi,p,p*p)
        if seg.start<seg.stop:
            mark[seg]=b'\1'*len(range(*seg.indices(len(mark))))
    return [first+2*j for j,active in enumerate(mark)
            if not active and all(strong(first+2*j,p) for p in BASES)]


def schedule_depth(f):
    h=max(f.values(),default=0)
    top=max(f,default=1)
    fac=kempner(f)
    half=max(3,max((threshold(p,e,vp_fact(3,p)) for p,e in f.items()),default=3))
    return (fac,*(top if h<=i else None for i in (1,2,3)),half)


def bridge(u,d,f,depth):
    q,r=divmod(u,d)
    for radix in RADICES:
        P,Q,R=1,q,r
        for x in radix:
            P*=x
            t,R=divmod(x*R,d)
            Q=Q*x+t
            assert 0<=t<x and (Q,R)==divmod(P*u,d)
    for stop,offset,bottom in ((depth[0],0,1),(depth[4],3,3)):
        assert all(vp_fact(stop,p)-(vp_fact(offset,p) if offset else 0)>=e for p,e in f.items())
        assert stop==bottom or any(vp_fact(stop-1,p)-(vp_fact(offset,p) if offset else 0)<e for p,e in f.items())


def mirrored(a,b,bf):
    E=a+b
    g=gcd(E,a*b)
    d=a*b//g
    f=denom_factors(a,b,bf)
    assert d==prod(p**e for p,e in f.items())
    depth=schedule_depth(f)
    highest=max(bf.values())
    assert max(f.values())==highest
    assert tuple(n is not None for n in depth[1:4])==tuple(highest<=q for q in (1,2,3))
    prime=len(bf)==1 and highest==1
    assert (depth[0]==b)==prime
    return d,f,depth,prime,highest


def depth_scan(scales):
    maximum=max(scales)
    table=lpf_table(2*maximum)
    rows=[]
    for scale in scales:
        for M in range(scale-5,scale+1):
            a=np.arange(5,M+1,2)
            lower=table[a]==a
            upper=table[2*M-a]==2*M-a
            records=[]
            species=Counter()
            for donor in map(int,a[lower]):
                b=2*M-donor
                bf=factors(b,table)
                d,f,depth,prime,h=mirrored(donor,b,bf)
                bridge((2*M)//gcd(2*M,donor*b),d,f,depth)
                species['prime' if prime else f'composite_max_v{h}']+=1
                records.append([donor,b,d,*depth,int(prime),h])
            rows.append({'M':M,**rail(2*M%12),'omc':omc(2*M,lower,upper,5),
                         'rows':records,'species':dict(species)})
    return rows


def factor_clip(lo,hi):
    odd=lo|1
    x=np.arange(odd,hi+1,2,dtype=np.int64)
    values=x.copy()
    columns=[]
    for p in SOURCE(isqrt(hi)):
        if p==2: continue
        s=ray(odd,hi,p,0)
        if s.start>=s.stop: continue
        rem=values[s]
        power=np.zeros(len(rem),dtype=np.uint8)
        hit=rem%p==0
        while np.any(hit):
            rem[hit]//=p
            power[hit]+=1
            hit=rem%p==0
        columns.append((p,s,power))
    return odd,values,columns


def verify_tiles():
    # Recreate Batch 2's physical layouts from its placement rule. Lower
    # candidates and all guards are generated here before the independent audit.
    cases=[]
    W=30030
    a0,a1=W+1,2*W-1
    all_a=np.arange(a0,a1+1,2)
    lower=donors(a0,a1)
    lower_mask=np.isin(all_a,lower)
    for n in (10,11,12):
        H=factorial(n)
        for f in FAMILIES:
            E=H+(f or 12)
            a=lower[np.isin(lower%6,(1,5)) & np.isin((E-lower)%6,(1,5))]
            lo,hi=E-a1,E-a0
            first,residual,columns=factor_clip(lo,hi)
            _,_,_,_,owners=source_fields(lo,hi,0,owners=True)
            upper_mask=owners[::-1]==0
            records=[]
            lpf=Counter()
            gpf=Counter()
            factor_by_index={}
            for p,s,powers in columns:
                for j,e in enumerate(powers):
                    if e:
                        factor_by_index.setdefault(s.start+j*s.step,{})[p]=int(e)
            for x in map(int,a):
                b=E-x
                j=(b-first)//2
                bf=factor_by_index.get(j,{}).copy()
                if residual[j]>1:
                    bf[int(residual[j])]=1
                d,_,depth,prime,_=mirrored(x,b,bf)
                selector=depth[0]==b and depth[1] is not None
                if not prime:
                    lpf[min(bf)]+=1
                    gpf[max(bf)]+=1
                assert selector==prime==bool(owners[j]==0)
                records.append([x,b,d,*depth,int(selector)])
            record=omc(E,lower_mask,upper_mask,a0)
            count=sum(r[-1] for r in records)
            assert count==record[6]
            cases.append({'target':E,'factorial':n,**rail(f),'omc_ledger':record,
                          'physical_carrier':[a0,a1],'upper_clip':[lo,hi],
                          'selected':count,'LPF_loads':dict(lpf),'GPF_loads':dict(gpf),
                          'donors':len(records),'rows':records})
    return cases


def early_shapes(maximum):
    _,_,_,_,lpf=source_fields(3,maximum,0,owners=True)
    field=np.arange(3,maximum+1,2,dtype=np.int32)
    m=np.zeros(len(field),dtype=np.uint8)
    gpf=lpf.copy()
    remain=field.copy()
    for p in SOURCE(isqrt(maximum)):
        if p==2: continue
        s=ray(3,maximum,p,p*p)
        m[s]+=1
        gpf[s]=p
        q=remain[s]
        hit=q%p==0
        while hit.any():
            q[hit]//=p
            hit=q%p==0
    return m,lpf,np.where(lpf>0,np.maximum(gpf,remain),0)


def rcap(maximum):
    n=1
    count=0
    for p in SOURCE(100):
        if p==2: continue
        if n*p>maximum:
            break
        n*=p
        count+=1
    return max(count,1)


def stencil(P,g):
    span=min(P-3,2*g)
    bank=backward_bank(P-span,P)
    assert bank[-1]==P
    step=np.arange(g//2,dtype=np.int64)
    m,lpf,gpf=early_shapes(3+span+g)
    policies=[]
    for quota in (1,2):
        selected=[]
        counts=Counter()
        for b in reversed(bank):
            if counts[b%210]<quota:
                selected.append(P-b)
                counts[b%210]+=1
        distances=np.asarray(selected,dtype=np.int64)
        addr=distances[:,None]//2+step
        witnesses=m[addr]==0
        covered=np.any(witnesses,axis=0)
        minimum=max((int(distances[np.argmax(witnesses[:,i])]) for i in range(len(step))),default=0) if all(covered) else None
        for num,den in ALPHAS:
            w=min(span,num*g//den)
            v=distances[distances<=w]
            ix=v[:,None]//2+step
            raw=m[ix].astype(np.int64)
            lower=raw==0
            R=rcap(3+int(v[-1])+g-2)
            U=raw.sum(axis=0)
            P2=(raw*(raw-1)//2).sum(axis=0)
            hits=lower.sum(axis=0)
            floor=-((-R*(len(v)-U)-2*P2)//R)
            assert np.all(floor<=hits) and int(raw.max())<=R
            signs=np.where((3+2*ix)%4==1,1,-1)
            signed=(signs*lower).sum(axis=0)
            ledgers=[[P+3+2*i,len(v),int(hit),len(v),0,0,int(hit),int(chi)]
                     for i,(hit,chi) in enumerate(zip(hits,signed))]
            family=[]
            for f in FAMILIES:
                idx=((P+3)%12+2*step)%12==f
                family.append({**rail(f),'lags':int(idx.sum()),'holes':int(np.count_nonzero(hits[idx]==0)),
                               'min_W':int(hits[idx].min()) if idx.any() else None,
                               'min_rcap':int(floor[idx].min()) if idx.any() else None})
            polys=Counter(map(int,raw.ravel()))
            lp=Counter(map(int,lpf[ix].ravel()))
            gp=Counter(map(int,gpf[ix].ravel()))
            assert lp.pop(0,0)==gp.pop(0,0)==int(hits.sum())
            policies.append({'quota':quota,'alpha':str(Fraction(num,den)),'limit':w,'span':int(v[-1]),
                             'distances':v.tolist(),'size':len(v),'minimal_span_within_2g':minimum,
                             'holes':int(np.count_nonzero(hits==0)),'rcap_positive_lags':int(np.count_nonzero(floor>0)),
                             'R':R,'rcap':floor.tolist(),'U':U.tolist(),'P2':P2.tolist(),'raw_m_hist':dict(polys),
                             'lpf_load':dict(lp),'gpf_load':dict(gp),'ledger':ledgers,'families':family})
    return {'P':P,'Q':P+g,'g':g,'bank_span':span,'bank_distances':[P-b for b in bank],'policies':policies}


def schedule_edges():
    examples=[]
    for a,b in [(3,3),(5,5),(5,9),(3,15),(5,45),(5,125),(5,625),(29,35)]:
        bf=factors(b,lpf_table(b))
        d,f,depth,_,_=mirrored(a,b,bf)
        bridge((a+b)//gcd(a+b,a*b),d,f,depth)
        examples.append({'a':a,'b':b,'d':d,'depth':depth})
    # The half-factorial first four digits carry denominator 840 exactly.
    assert prod(RADICES[-1][:4])==840
    f=factors(840,lpf_table(840))
    depth=schedule_depth(f)
    bridge(1,840,f,depth)
    examples.append({'fraction':'1/840','depth':depth})
    assert examples[2]['depth'][4]==9 and examples[2]['depth'][0]==6
    return examples


def catalogue_thresholds(stencils):
    caps=[]
    for k in (1,2):
        data=[(Fraction(p['minimal_span_within_2g'],r['g']),r['P'],r['g'])
              for r in stencils for p in r['policies']
              if p['quota']==k and p['alpha']=='2' and p['minimal_span_within_2g'] is not None]
        if len(data)==len(stencils):
            ratio,P,g=max(data)
            target=[]
            for r in stencils:
                p=next(q for q in r['policies'] if q['quota']==k and q['alpha']=='2')
                kept=[d for d in p['distances'] if d*ratio.denominator<=r['g']*ratio.numerator]
                cap=3+max(kept)+r['g']
                raw,_,_=early_shapes(cap)
                shifts=np.arange(r['g']//2)
                hits=raw[np.array(kept)[:,None]//2+shifts]==0
                assert np.any(hits,axis=0).all()
                target.append(len(kept))
            caps.append({'quota':k,'minimum_alpha':str(ratio),'binding_P':P,'binding_g':g,
                         'maximum_donors_at_threshold':max(target)})
        else:
            caps.append({'quota':k,'covered_at_2':len(data),'total':len(stencils)})
    return caps


def build(config):
    depth=depth_scan(config['scales'])
    if config['tiles']: tiles=verify_tiles()
    else: tiles=[]
    M=config['harmonic_max']
    lower=[p for p in SOURCE(M) if p>2]
    harmonic=exponent_audit(M,lower)
    cases=[]
    for a in lower:
        for k in range(2,(2*M)//(a*a)+1,2):
            b=a*(a*k-1)
            assert a<=b and (a+b)<=2*M and gcd(a*b,a+b)==a*a
            cases.append([a,b,b//a])
    assert len(cases)==harmonic['e1_cancel_both']
    catalogue=sorted(set(RECORDS[1:]+SUPPLEMENTS+ADDITIONAL_RECORDS+EXTENSION))[:config['records']]
    stencils=[stencil(P,g) for P,g in catalogue]
    thresholds=catalogue_thresholds(stencils)
    rows=[]
    for r in depth:
        rows.extend({'experiment':'B3-T3-depth','pivot':r['M'],**{k:r[k] for k in ('family','coupling')},
                     'species':key,'count':val} for key,val in r['species'].items())
    for r in tiles:
        rows.append({'experiment':'B3-T3-tile','target':r['target'],'factorial':r['factorial'],
                     'family':r['family'],'coupling':r['coupling'],'donors':r['donors'],'selected':r['selected']})
    for r in stencils:
        for p in r['policies']:
            rows.extend({'experiment':'B3-T3-stencil','P':r['P'],'g':r['g'],**{k:p[k] for k in ('quota','alpha','size','span','minimal_span_within_2g')},**x}
                        for x in p['families'])
    rows.append({'experiment':'B3-T3-harmonic',**{k:v for k,v in harmonic.items() if k!='edge_examples'}})
    return {'catalogue':'https://t5k.org/notes/GapsTable.html','depth':depth,'tiles':tiles,'stencils':stencils,
            'harmonic':harmonic,'cancel_both_catalogue':cases,'depth_column_order':list(SCHEDULES),
            'schedule_edge_fixtures':schedule_edges(),'catalogue_thresholds':thresholds},rows,None


@lru_cache(maxsize=1)
def independent_base():
    return list(map(int,np.flatnonzero(audit_sieve(0,100_000))))


@lru_cache(maxsize=None)
def certify_residual(n):
    # A strong witness proves compositeness. Remaining sites use independently
    # checked complete n-1 factors and a Lucas certificate.
    if n<=100_000:
        from bisect import bisect_left
        p=independent_base()
        i=bisect_left(p,n)
        return i<len(p) and p[i]==n
    for a in (41,43,47,53,59,61,67,71,73,79,83,89,97,*BASES):
        if not strong(n,a):
            return False
    from sympy import factorint
    factor={int(p):int(e) for p,e in factorint(n-1).items()}
    assert prod(p**e for p,e in factor.items())==n-1
    assert all(certify_residual(p) for p in factor)
    for a in range(2,10000):
        if pow(a,n-1,n)==1 and all(gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in factor):
            return True
    candidate={int(p):int(e) for p,e in factorint(n).items()}
    if prod(p**e for p,e in candidate.items())==n and len(candidate)>1:
        return False
    raise RuntimeError(f'Exact terminal certificate missing for {n}')


def independent_segment(lo,hi):
    mark=bytearray(b'\1')*(hi-lo+1)
    for p in independent_base():
        if p*p>hi: break
        j=max(lo+(-lo%p),p*p)-lo
        if j<len(mark): mark[j::p]=bytes(1+(len(mark)-j-1)//p)
    whole=isqrt(hi)<=100_000
    return [lo+j for j,x in enumerate(mark) if x and lo+j>=2 and (whole or certify_residual(lo+j))]


def audit(config,data,state):
    errors=0
    pairs=0
    base=list(map(int,np.flatnonzero(audit_sieve(0,isqrt(2*max(config['scales']))))))
    for s in data['depth']:
        M=s['M']
        mask=audit_sieve(0,2*M)
        a=np.arange(5,M+1,2)
        errors+=int(omc(2*M,mask[a],mask[2*M-a],5)!=s['omc'])
        for a,b,d,K,pr,sq,cu,hf,v,h in s['rows']:
            fac={}
            for prime in base:
                if prime*prime>b: break
                while b%prime==0:
                    fac[prime]=fac.get(prime,0)+1
                    b//=prime
            if b>1: fac[b]=1
            b=2*M-a
            high=max(fac.values())
            errors+=int(not mask[a] or bool(mask[b])!=bool(v) or (K==b)!=bool(v) or d!=a*b//gcd(a+b,a*b) or
                        h!=high or tuple(x is not None for x in (pr,sq,cu))!=tuple(high<=x for x in (1,2,3)))
            pairs+=1
    tile_targets=0
    tile_witness=0
    import json
    archived=json.loads((ROOT.parent/'Codex_GapPlacement_Batch2'/'b2_t3_prospective.json').read_bytes())
    tile_legacy={x['target']:x for x in archived['result']['packing'] if x['tile']==30030}
    for t in data['tiles']:
        a,b=t['physical_carrier']; lo,hi=t['upper_clip']
        lower=audit_sieve(a,b)[::2]
        upper=audit_sieve(lo,hi)
        legacy=tile_legacy[t['target']]
        errors+=int(omc(t['target'],lower,upper[::2][::-1],a)!=t['omc_ledger'])
        errors+=int([row[0] for row in t['rows']]!=legacy['packing_donors'] or
                    t['selected']!=legacy['full_floor'] or t['omc_ledger']!=legacy['omc_ledger'])
        for x,y,d,K,p,*other,sel in t['rows']:
            is_p=bool(upper[y-lo])
            errors+=int(is_p!=bool(sel) or not lower[(x-a)//2] or d!=x*y//gcd(x+y,x*y))
            tile_targets+=1
            tile_witness+=is_p
    state_count=0
    for r in data['stencils']:
        P,Q,g=r['P'],r['Q'],r['g']
        lo=P-r['bank_span']
        mask=independent_segment(lo,Q)
        errors+=int([x for x in mask if x>=P]!=[P,Q])
        errors+=int([P-x for x in mask if x<=P and x%2]!=r['bank_distances'])
        maximum=3+r['bank_span']+g
        small=audit_sieve(0,maximum)
        strike=np.zeros(maximum+1,dtype=np.int32)
        low=np.zeros_like(strike)
        high=np.zeros_like(strike)
        for a in range(3,maximum+1,2):
            rem=a
            owned=[]
            for p in independent_base():
                if p*p>rem: break
                if rem%p==0:
                    owned.append(p)
                    while rem%p==0:
                        rem//=p
            if rem>1:
                owned.append(rem)
            if not small[a]:
                low[a],high[a]=owned[0],owned[-1]
                strike[a]=sum(p*p<=a for p in owned)
        for policy in r['policies']:
            distances=np.asarray(policy['distances'],dtype=np.int64)
            shifts=np.arange(g//2)
            pts=3+distances[:,None]+2*shifts
            hits=small[pts]
            W=hits.sum(axis=0)
            m=strike[pts]
            u=m.sum(axis=0)
            p2=(m*(m-1)//2).sum(axis=0)
            R=policy['R']
            errors+=int(int(m.max())>R or u.tolist()!=policy['U'] or p2.tolist()!=policy['P2'])
            errors+=int((-((-R*(len(distances)-u)-2*p2)//R)).tolist()!=policy['rcap'])
            for field,native in ((low,policy['lpf_load']),(high,policy['gpf_load'])):
                result=Counter(map(int,field[pts].ravel()))
                errors+=int(result.pop(0,0)!=int(W.sum()) or dict(result)!=native)
            signed=(np.where(pts%4==1,1,-1)*hits).sum(axis=0)
            for j,(a,b,f) in enumerate(zip(W,signed,policy['rcap'])):
                expected=[P+3+2*j,len(distances),int(a),len(distances),0,0,int(a),int(b)]
                errors+=int(expected!=policy['ledger'][j] or f>int(a))
            state_count+=len(shifts)
    M=config['harmonic_max']
    base=np.flatnonzero(audit_sieve(0,M))
    pairs_formula=sum(M-int(p)+1 for p in base if p>2)
    expect={(int(a),k*int(a)**2-int(a),k*int(a)-1) for a in base if a>2
            for k in range(2,(2*M)//int(a)**2+1,2)}
    errors+=int(pairs_formula!=data['harmonic']['pairs'] or
                expect!=set(map(tuple,data['cancel_both_catalogue'])))
    return {'audited_harmonic_pairs':pairs_formula,'audited_cancel_both_cases':len(expect),
            'audited_depth_pairs':pairs,'audited_tile_donors':tile_targets,'audited_tile_witnesses':tile_witness,
            'audited_gap_brackets':len(data['stencils']),'audited_stencil_lags':state_count,
            'soundness_violations':errors}


if __name__=='__main__':
    run('b3_t3',build,audit,{'scales':[1000,10000,100000],'tiles':True,'harmonic_max':20000,'records':84},
        {'scales':[1000],'tiles':False,'harmonic_max':1000,'records':5})
