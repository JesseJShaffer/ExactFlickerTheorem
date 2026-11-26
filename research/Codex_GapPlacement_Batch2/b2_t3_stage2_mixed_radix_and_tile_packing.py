"""Stage-2 exact Euclidean signatures, owner packing, and deterministic stencils."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, gcd, isqrt, prod

import numpy as np

from b2_common import (FAMILIES, RECORDS, SOURCE, SUPPLEMENTS, audit_sieve, band_geometry,
                       cube_root, donors, lpf_table, omc, rail, ray, run, source_fields)

ADDITIONAL_RECORDS = [(1294268491,288),(1453168141,292),(2300942549,320),(3842610773,336),
    (10726904659,382),(20678048297,384),(22367084959,394),(25056082087,456),
    (127976334671,468),(182226896239,474),(241160624143,486),(297501075799,490),
    (303371455241,500),(416608695821,516),(461690510011,532),(614487453523,534),
    (738832927927,540),(1346294310749,582),(1408695493609,588),(1968188556461,602)]
# Endpoint differences from the maximal-gap catalogue. Keep the Batch 1 subset as its own flag.
BATCH1_RECORDS=set(RECORDS[1:]+SUPPLEMENTS)


def factors(x, table):
    out={}
    while x>1:
        p=int(table[x])
        out[p]=out.get(p,0)+1
        x//=p
    return out


def vp_fact(n,p):
    v=0
    while n>=p:
        n//=p
        v+=n
    return v


@lru_cache(maxsize=None)
def threshold(p,e,offset=0):
    lo,hi=1,p*(e+offset)
    while lo<hi:
        m=(lo+hi)//2
        if vp_fact(m,p)>=e+offset:
            hi=m
        else:
            lo=m+1
    return lo


def kempner(f):
    return max((threshold(p,e) for p,e in f.items()),default=1)


def denom_factors(a,b,bf):
    out=bf.copy()
    if a not in out:
        if b%a:
            out[a]=1
    else:
        e=out[a]
        if e>1:
            out[a]=e
        elif (1+b//a)%a==0:
            del out[a]
    return out


def mixed_bridge(num, den, factorization, bank, prefix_len):
    q,r=divmod(num,den)
    limits={}
    for name,xs in (
        ('Factorial',range(2,2+prefix_len)),('Primorial',bank[:prefix_len]),
        ('Squarorial',(p*p for p in bank[:prefix_len])),('K-orial',range(4,4+prefix_len))):
        P,R,Q=1,r,q
        first_zero=None if r else 1
        for i,x in enumerate(xs):
            P*=x
            digit,R=divmod(x*R,den)
            Q=Q*x+digit
            assert 0<=digit<x and (Q,R)==divmod(P*num,den)
            if first_zero is None and not R:
                first_zero=P
        if name=='Factorial':
            stop=kempner(factorization)
            assert all(vp_fact(stop,p)>=e for p,e in factorization.items())
            assert stop==1 or any(vp_fact(stop-1,p)<e for p,e in factorization.items())
        elif name in ('Primorial','Squarorial'):
            max_exp=1 if name=='Primorial' else 2
            stop=max(factorization,default=1) if max(factorization.values(),default=0)<=max_exp else None
        else:
            stop=max(3,max((threshold(p,e,vp_fact(3,p)) for p,e in factorization.items()),default=3))
            assert all(vp_fact(stop,p)-vp_fact(3,p)>=e for p,e in factorization.items())
            assert stop==3 or any(vp_fact(stop-1,p)-vp_fact(3,p)<e for p,e in factorization.items())
        limits[name]={'first_anchor_in_prefix':first_zero,'terminal_parameter':stop}
    return limits


def exponent_audit(M,bank):
    pairs=0; exceptional=0; e1=0; ordinary=0; plain=0; higher=0; witness=[]
    for a in bank:
        if a>M:
            break
        b=np.arange(a,2*M-a+1,2,dtype=np.int64)
        g=np.gcd(a*b,a+b)
        plain+=int(np.count_nonzero(b%a!=0))
        divisible=b%a==0
        powers=b%(a*a)==0
        first=divisible&~powers
        cancels=first&((1+b//a)%a==0)
        expect=np.where(divisible,np.where(cancels,a*a,a),1)
        assert np.array_equal(g,expect)
        pairs+=len(b)
        e1+=int(first.sum())
        exceptional+=int(cancels.sum())
        ordinary+=int((first&~cancels).sum())
        higher+=int(powers.sum())
        if cancels.any() and len(witness)<12:
            bb=int(b[cancels][0])
            witness.append([a,bb,a*bb//gcd(a*bb,a+bb)])
    return {'M':M,'pairs':pairs,'coprime':plain,'e1_count':e1,'e1_ordinary':ordinary,
            'e1_cancel_both':exceptional,'higher_exponent':higher,'edge_examples':witness}


def gaussian_roots(limit):
    out={}
    for p in SOURCE(limit):
        if p%4==1:
            t=2
            while pow(t,(p-1)//2,p)==1:
                t+=1
            root=pow(t,(p-1)//4,p)
            assert (root*root+1)%p==0
            out[p]=root
    return out


def poles(M,bank,table,roots):
    r=M-np.arange(M+1,dtype=np.int64)
    common=np.gcd(M,r)
    norm=(M//common)**2+(r//common)**2
    norm//=np.where(norm%2==0,2,1)
    selected=np.zeros(len(norm),dtype=bool)
    selected[bank]=True
    n0={int(a):{q for q in factors(int(common[a]),table) if q%4==1} for a in bank}
    max_q=isqrt(2*M*M)
    for q,i in roots.items():
        if q>max_q:
            break
        phases={(M+M*i)%q,(M-M*i)%q}
        for rr in phases:
            row=norm[rr::q]
            keep=row%q==0
            if keep.any():
                indices=np.flatnonzero(keep&selected[rr::q])*q+rr
                for a in indices:
                    n0[int(a)].add(q)
                while keep.any():
                    row[keep]//=q
                    keep=row%q==0
    for a in bank:
        rem=int(norm[a])
        if rem>1:
            assert rem%4==1
            n0[int(a)].add(rem)
    return n0


def depth_case(M,table,roots):
    candidates=np.arange(5,M+1,2)
    bank=candidates[table[candidates]==candidates]
    pole=poles(M,bank,table,roots)
    rows=[]
    detailed=[]
    stats={}
    off_coupling={}
    for a in map(int,bank):
        b=2*M-a
        coupled=b%3!=0
        bf=factors(b,table)
        df=denom_factors(a,b,bf)
        d=prod(p**e for p,e in df.items())
        assert d==Fraction(2*M,a*b).denominator
        K=kempner(df)
        k_b=kempner(bf)
        gpf=max(bf)
        pq=sum(bf.values())
        species=('PA-PA' if pq==1 else 'SQ-A' if len(bf)==1 and pq==2 else
                 'C-A' if len(bf)==1 and pq==3 else 'P-2' if pq==2 else 'other')
        assert (K==b)==(species=='PA-PA')
        assert K<=max(a,k_b)
        if a not in bf:
            assert K==max(a,k_b)
        if species=='P-2':
            assert (5 if coupled else 3)*k_b<=b
        elif species=='SQ-A':
            assert k_b==2*gpf
        elif species=='C-A':
            assert k_b==3*gpf
        f=(stats if coupled else off_coupling).setdefault(species,{'count':0,'K_over_b_histogram':Counter(),
                      'upper_K_over_b_histogram':Counter(),'lifted_by_lower':0,'K_above_GPF':0,
                      'first_lifted_example':None})
        f['count']+=1
        f['K_over_b_histogram'][str(Fraction(K,b))]+=1
        f['upper_K_over_b_histogram'][str(Fraction(k_b,b))]+=1
        f['lifted_by_lower']+=int(K>k_b)
        f['K_above_GPF']+=int(K>gpf)
        if K>k_b and f['first_lifted_example'] is None:
            f['first_lifted_example']=[a,b,d,K,k_b,gpf]
        rr=M-a
        assert a*b==M*M-rr*rr
        events=sorted(pole[a])
        assert all((M*M+rr*rr)%q==0 for q in events)
        assert all(gcd(q,a*b)==1 for q in events if M%q)
        rows.append([a,b,d,K,len(events),int(species=='PA-PA')])
        detailed.append([a,events])
    full_a = np.arange(5,M+1,2)
    ledger=omc(2*M,table[full_a]==full_a,table[2*M-full_a]==2*M-full_a,5)
    return {'M':M,'target':2*M,**rail(2*M%12),'pair_species':stats,'off_coupling_species':off_coupling,'omc_ledger':ledger,
            'gaussian_prime_poles':sum(n for a,b,d,K,n,prime in rows if prime),
            'gaussian_composite_poles':sum(n for a,b,d,K,n,prime in rows if not prime),
            'gaussian_events':[x for x in detailed if x[1]],'depth_rows':rows}


def capacity(E,lo,hi,cut,z,clean,roots):
    width=hi-lo+1
    wheel=prod(p for p in roots if p<=z and p<=13)
    hits=set()
    coset=0
    count=0
    for q in roots:
        if q<=cut:
            continue
        start=max(q,-(-lo//q))
        end=hi//q
        if end<start:
            continue
        count+=1
        coset+=(end-start+1)//2+int((end-start+1)%2==1 and start%2==1)
        for m in range(start|1,end+1,2):
            b=q*m
            a=E-b
            if gcd(m,wheel)==gcd(a,210)==1 and b in clean:
                hits.add(b)
    assert len(hits)<=coset<=sum(width//q+1 for q in roots if q>cut)
    return coset,len(hits),count


def tile_case(n,E,W,placement):
    H=factorial(n)
    c=cube_root(H-1)
    bandlo,top=band_geometry(c)
    z=isqrt(isqrt(top))
    a0=W+1
    a=np.arange(a0,2*W,2)
    b=(E-a)[::-1]
    lo,hi=int(b[0]),int(b[-1])
    assert bandlo<=lo<=hi<=top
    all_d=donors(a0,int(a[-1]))
    bank=all_d[np.isin(all_d%6,(1,5)) & np.isin((E-all_d)%6,(1,5))]
    indices=(E-bank-lo)//2
    first,rough,mid,high,own=source_fields(lo,hi,z,c,owners=True)
    full=(rough*(1-mid)*(1-high)).astype(bool)
    roots=[p for p in SOURCE(isqrt(hi)) if p>2]
    full_sum=int(full[indices].sum())
    owner=own[indices]
    counts=Counter(map(int,owner[owner>0]))
    # Factor by physical quotient rays. This GPF partition is separate from
    # both the LPF partition and the multiplicity-bearing bipartite overlap.
    remainder=b.copy()
    gpf=np.ones(len(b),dtype=np.int64)
    for q in roots:
        seg=ray(first,hi,q,0)
        x=remainder[seg]
        hit=x%q==0
        gpf[seg][hit]=q
        while hit.any():
            x[hit]//=q
            hit=x%q==0
    gpf=np.maximum(gpf,remainder)
    greatest=Counter(map(int,gpf[indices][owner>0]))
    assert sum(greatest.values())==sum(counts.values())
    assert sum(counts.values())==len(bank)-full_sum
    cuts=[]
    for cut in sorted({c,(c+isqrt(hi))//2,isqrt(hi)}):
        known=high
        if cut<isqrt(hi):
            known=np.zeros(len(b),dtype=np.int8)
            for q in roots:
                if c<q<=cut:
                    known[ray(first,hi,q,q*q)]+=1
        truncated=rough*(1-mid)*(1-known)
        clean={int(b[i]) for i in indices if rough[i] and mid[i]==known[i]==0}
        coarse,tail,qcount=capacity(E,lo,hi,cut,z,clean,roots)
        approx=int(truncated[indices].sum())
        coarse=min(len(clean),coarse)
        assert approx-coarse<=approx-tail<=full_sum
        cuts.append({'cut':cut,'active_tail_conductors':qcount,'clipped_stride_B_hi':coarse,
                     'wheel_union_B_hi':tail,'truncated_signed':approx,
                     'floor_stride':approx-coarse,'floor_wheel':approx-tail})
    left=np.isin(a,all_d)
    return {'factorial':n,'tile':W,'target':E,'placement':placement,**rail(E%12),'carrier_size':len(bank),
            'physical_carrier':[a0,int(a[-1])],'upper_clip':[lo,hi],'z':z,'split':c,
            'K_bip':len(bank)-full_sum,'full_floor':full_sum,'LPF_loads':dict(counts),'GPF_loads':dict(greatest),
            'truncated':cuts,'packing_donors':bank.tolist(),'omc_ledger':omc(E,left,full[::-1],a0)}


def stencil(P,g):
    span=min(P-3,2*g)
    known=donors(P-span,P)
    shift=np.arange(g//2,dtype=np.int64)
    lower=np.zeros((1+span//2+len(shift)),dtype=bool)
    low_d=donors(3,3+2*(len(lower)-1))
    lower[(low_d-3)//2]=True
    choices={}
    for quota in [1,2,4,8,None]:
        seen=Counter()
        picked=[]
        for b in known[::-1]:
            r=int(b)%210
            if quota is None or seen[r]<quota:
                picked.append(int(b))
                seen[r]+=1
        physical_a=3+P-np.asarray(picked,dtype=np.int64)[:,None]+2*shift
        lag=lower[(physical_a-3)//2]
        hits=lag.sum(axis=0)
        chirality=np.where(physical_a%4==1,1,-1)
        phase_ledger=[[P+3+2*j,len(picked),int(w),len(picked),0,0,int(w),int(chiral)]
                      for j,(w,chiral) in enumerate(zip(hits,(lag*chirality).sum(axis=0)))]
        by_family=[]
        for f in FAMILIES:
            lags=np.flatnonzero((P+3+2*shift)%12==f)
            by_family.append({**rail(f),'lags':len(lags),'holes':int(np.count_nonzero(hits[lags]==0)),
                              'minimum':int(hits[lags].min()) if len(lags) else None})
        choices['full' if quota is None else str(quota)]={'size':len(picked),'span':P-min(picked),
            'holes':int(np.count_nonzero(hits==0)),'minimum':int(hits.min()),'hits':hits.tolist(),
            'upper_members':picked,'families':by_family,'omc_ledger':phase_ledger}
    # OMC on the complete fixed backward physical carrier. A chosen stencil is
    # a separate subset screen; its witness count is recorded above.
    offsets=np.arange(0,span+1,2)
    right=np.isin(P-offsets,known)
    ledgers=[omc(P+3+2*int(s),lower[offsets//2+s],right,3+2*int(s)) for s in shift]
    return {'P':P,'Q':P+g,'g':g,'batch1_fixture':(P,g) in BATCH1_RECORDS,'bank_width':span,
            'choices':choices,'omc_ledger':ledgers}


def build(config):
    summary=[]
    maxima=[j+d for j in config['pivots'] for d in range(-5,1)]
    table=lpf_table(max(2023,2*max(maxima+[config['harmonic']])))
    radix_bank=SOURCE(53)
    bank=[p for p in SOURCE(config['harmonic']) if p>2]
    gaussian=gaussian_roots(isqrt(2*max(maxima)**2))
    depth=[depth_case(M,table,gaussian) for M in maxima]
    examples=[]
    # Sharp square/cube/lower-factor and exact first-integer/840 fixtures.
    points=[(5,45),(5,25),(5,125),(5,21),(5,2023),(101,121),(109,125),(11,11),(7,13),
            (7,49),(7,63),(29,35),(3,9)]
    for a,b in points:
        frac=Fraction(a+b,a*b)
        df=denom_factors(a,b,factors(b,table))
        assert frac.denominator==prod(p**e for p,e in df.items())
        examples.append({'a':a,'b':b,'denominator':frac.denominator,'K':kempner(df),
                          'K_b':kempner(factors(b,table)),'digits':mixed_bridge(frac.numerator,frac.denominator,df,SOURCE(200),16)})
    for num in range(1,25):
        frac=Fraction(num,840)
        examples.append({'fraction':str(frac),'digits':mixed_bridge(frac.numerator,frac.denominator,
                              factors(frac.denominator,table),SOURCE(200),16)})
    bridges=0
    for block in depth:
        # All arithmetic-mirror denominators, four schedules, and every prefix digit.
        for a,b,d,*_ in block['depth_rows']:
            numerator=Fraction(a+b,a*b).numerator
            mixed_bridge(numerator,d,denom_factors(a,b,factors(b,table)),radix_bank,8)
            bridges+=4
        summary.extend({'experiment':'B2-T3A','pivot':block['M'],'family':block['family'],
                        'coupling':block['coupling'],'species':s,'count':v['count'],
                        'lifted_by_lower':v['lifted_by_lower'],'K_above_GPF':v['K_above_GPF']}
                       for s,v in block['pair_species'].items())
    packed=[tile_case(n,factorial(n)+(f or 12),w,'first family target') for n in config['factorials']
            for f in FAMILIES for w in (2310,30030)]
    if 10 in config['factorials']:
        # Immutable T2C fixtures and their original 2,310-tile floors.
        offsets=(24,62,4,6,8,82)
        legacy=(48,21,24,49,27,27)
        for offset,baseline in zip(offsets,legacy):
            tile=tile_case(10,factorial(10)+offset,2310,'Batch 1 T2C fixture')
            assert tile['full_floor']==baseline
            packed.append(tile)
    for r in packed:
        summary.extend({'experiment':'B2-T3B-packing',**{k:r[k] for k in ('factorial','tile','family',
                        'coupling','placement','target','carrier_size','full_floor','K_bip')},**x} for x in r['truncated'])
    records=sorted(BATCH1_RECORDS|set(ADDITIONAL_RECORDS))
    stencils=[stencil(P,g) for P,g in records[:config['records']]]
    for r in stencils:
        for policy,choice in r['choices'].items():
            summary.extend({'experiment':'B2-T3B-stencil','P':r['P'],'g':r['g'],'policy':policy,
                            'span':choice['span'],'size':choice['size'],**x} for x in choice['families'])
    harmonic=exponent_audit(config['harmonic'],bank)
    return {'harmonic':harmonic,'bridges':bridges,'schedule_fixtures':examples,'depth':depth,
            'packing':packed,'stencils':stencils},summary,config


def audit(config,result):
    errors=0; shifts=0; classified=0; pole_events=0; owner_targets=0
    max_pivot=max(d['M'] for d in result['depth'])
    limit=isqrt(2*max_pivot**2)
    qmask=audit_sieve(0,limit)
    base=np.flatnonzero(qmask)
    large=np.array(sorted({q for d in result['depth'] for _,qs in d['gaussian_events']
                           for q in qs if q>limit}),dtype=np.int64)
    composite=np.zeros(len(large),dtype=bool)
    for p in base:
        i=np.searchsorted(large,int(p)**2)
        composite[i:] |= large[i:]%p==0
    errors+=int(composite.sum())
    for d in result['depth']:
        M=d['M']
        truth=audit_sieve(0,2*M)
        a=np.arange(5,M+1,2)
        errors+=int(omc(2*M,truth[a],truth[2*M-a],5)!=d['omc_ledger'])
        pole_map=dict(d['gaussian_events'])
        for a,b,den,K,n,prime in d['depth_rows']:
            errors+=int(bool(truth[b])!=(K==b) or bool(truth[b])!=bool(prime) or not truth[a])
            errors+=int(den!=a*b//gcd(a*b,a+b))
            norm=M*M+(M-a)**2
            components=pole_map.get(a,())
            errors+=int(n!=len(set(components)))
            for q in components:
                errors+=int(q%4!=1 or norm%q!=0 or (q<=limit and not qmask[q]))
                while norm%q==0:
                    norm//=q
            while norm%2==0:
                norm//=2
            # Every inert divisor lives in the common coordinate gcd.
            rem=isqrt(norm)
            errors+=int(rem*rem!=norm or gcd(M,M-a)%rem!=0)
            for p in base[:np.searchsorted(base,isqrt(rem),side='right')]:
                p=int(p)
                if rem%p==0:
                    errors+=int(p%4!=3)
                    while rem%p==0:
                        rem//=p
            errors+=int(rem>1 and rem%4!=3)
            pole_events+=n
            classified+=1
    for r in result['packing']:
        E=r['target']
        a,b=r['physical_carrier']; lo,hi=r['upper_clip']
        l=audit_sieve(a,b)[::2]
        u=audit_sieve(lo,hi)[::2][::-1]
        errors+=int(omc(E,l,u,a)!=r['omc_ledger'])
        bank=np.asarray(r['packing_donors'])
        valid=u[(bank-a)//2]
        errors+=int(valid.sum()!=r['full_floor'])
        errors+=sum(int(max(x['floor_wheel'],x['floor_stride'])>int(valid.sum())) for x in r['truncated'])
        owners=np.zeros(len(u),dtype=np.int32)
        rem=(E-bank[~valid]).copy()
        greatest=np.ones(len(rem),dtype=np.int64)
        for q in np.flatnonzero(audit_sieve(0,isqrt(hi))):
            if q==2:
                continue
            loc=np.flatnonzero(((E-bank)%q==0)&(E-bank>=q*q))
            ix=(bank[loc]-a)//2
            owners[ix[owners[ix]==0]]=q
            hit=rem%q==0
            greatest[hit]=q
            while hit.any():
                rem[hit]//=q
                hit=rem%q==0
        o=owners[owners>0]
        errors+=int(dict(Counter(map(int,o)))!={int(k):v for k,v in r['LPF_loads'].items()})
        expected_gpf=Counter(map(int,np.maximum(greatest,rem)))
        errors+=int(dict(expected_gpf)!={int(k):v for k,v in r['GPF_loads'].items()})
        owner_targets+=len(bank)
    for r in result['stencils']:
        P,g,span=r['P'],r['g'],r['bank_width']
        truth=audit_sieve(P-span,P+g)
        errors+=int(not truth[span] or not truth[-1] or truth[span+1:-1].any())
        low=audit_sieve(0,g+span+5)
        for rule,c in r['choices'].items():
            selected=np.asarray(c['upper_members'])
            errors+=int(not truth[selected-(P-span)].all())
            b=3+2*np.arange(g//2)[None,:]+P-selected[:,None]
            hits=low[b]
            sums=hits.sum(axis=0)
            errors+=int(sums.tolist()!=c['hits'])
            for j,(w,term) in enumerate(zip(sums,np.sum(hits*(1-2*(b%4==3)),axis=0))):
                expect=[P+3+2*j,len(selected),int(w),len(selected),0,0,int(w),int(term)]
                errors+=int(c['omc_ledger'][j]!=expect)
            shifts+=sums.size
        for E,*ledger in r['omc_ledger']:
            offsets=np.arange(0,span+1,2)
            errors+=int(omc(E,low[E-P+offsets],truth[span-offsets],E-P)[1:]!=ledger)
    M=config['harmonic']
    lower_primes=np.flatnonzero(audit_sieve(0,M))
    expected_edges=0; expected_pairs=0
    for a in map(int,lower_primes[lower_primes>2]):
        expected_pairs+=M-a+1
        # b=a(ak-1) is odd exactly when k is even for odd a.
        expected_edges+=( (2*M)//(a*a) )//2
    errors+=int(expected_edges!=result['harmonic']['e1_cancel_both'] or expected_pairs!=result['harmonic']['pairs'])
    return {'audited_harmonic_pairs':expected_pairs,'audited_large_pole_primes':len(large),
            'audited_depth_pairs':classified,'audited_pole_events':pole_events,
            'audited_stencil_shifts':shifts,'audited_tile_donors':owner_targets,
            'audited_gap_brackets':len(result['stencils']),'soundness_violations':errors}


if __name__=='__main__':
    run('b2_t3',build,audit,{'pivots':[1000,10000,100000],'harmonic':20000,'factorials':[10,11,12],'records':53},
        {'pivots':[1000],'harmonic':1000,'factorials':[10],'records':5})
