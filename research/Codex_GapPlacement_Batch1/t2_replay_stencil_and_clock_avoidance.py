"""NSC-17 physical backward stencils, turnover and finite owner packing."""
from collections import Counter
from decimal import Decimal, localcontext
from functools import lru_cache
from math import factorial, gcd, isqrt

import numpy as np

from batch_common import (SOURCE, COUPLINGS, FAMILIES, WHEELS, audit_sieve,
                          donors, ray, run_topic, source_fields)
from t1_wide_band_bipartite_scaling import band_geometry
from batch_common import cube_root

# Published maximal records, expressed as endpoint difference, not interior count.
RECORDS = [(2,1),(3,2),(7,4),(23,6),(89,8),(113,14),(523,18),(887,20),(1129,22),
           (1327,34),(9551,36),(15683,44),(19609,52),(31397,72),(155921,86),
           (360653,96),(370261,112),(492113,114),(1349533,118),(1357201,132),
           (2010733,148),(4652353,154),(17051707,180),(20831323,210),
           (47326693,220),(122164747,222),(189695659,234),(191912783,248),
           (387096133,250),(436273009,282)]
SUPPLEMENTS = [(4302407359,354),(42652618343,464),(304599508537,514),(2614941710599,652)]
STEPS = (2,4,6,8,12)


def log_width(p,g):
    with localcontext() as c:
        c.prec=55
        return int(Decimal(p).ln()*g)


def mask_rows(P,g,indices,lower):
    shifts=np.arange(g//2,dtype=np.int64)
    for i in range(0,len(indices),8192):
        js=indices[i:i+8192]
        chunks=np.packbits(lower[js[:,None]+shifts],axis=1,bitorder='little')
        for j, bits in zip(js,chunks):
            yield int(j),int.from_bytes(bits.tobytes(),'little')


def greedy(rows,full):
    chosen=[]; left=full
    while left:
        j,m=max(rows,key=lambda r: ((r[1]&left).bit_count(),-r[0]))
        if not m&left:
            break
        chosen.append(j)
        left&=~m
    return chosen,left


class SearchLimit(Exception):
    pass


def exact_small(rows,full,chosen,left,node_limit):
    if left:
        return {'status':'deterministic_bank_has_holes','lower_bound':None,'nodes':0},chosen
    best_for_mask={}
    for j,m in rows:
        if m and m not in best_for_mask:
            best_for_mask[m]=j
    masks=list(best_for_mask)
    lower=(full.bit_count()+max(m.bit_count() for m in masks)-1)//max(m.bit_count() for m in masks)
    if len(chosen)==lower:
        return {'status':'optimal','lower_bound':lower,'nodes':0},chosen
    if len(masks)>2500 or node_limit==0:
        return {'status':'bracket','lower_bound':lower,'nodes':0},chosen

    incident=[[] for _ in range(full.bit_length())]
    for m in masks:
        rest=m
        while rest:
            b=rest&-rest
            incident[b.bit_length()-1].append(m)
            rest-=b
    nodes=0
    @lru_cache(maxsize=60_000)
    def decide(bits,k):
        nonlocal nodes
        nodes+=1
        if nodes>node_limit:
            raise SearchLimit
        if not bits:
            return ()
        if not k:
            return None
        capacity=max((m&bits).bit_count() for m in masks)
        if k*capacity<bits.bit_count():
            return None
        remaining=bits
        pivot=None
        while remaining:
            b=remaining&-remaining
            group=incident[b.bit_length()-1]
            if pivot is None or len(group)<len(pivot):
                pivot=group
            remaining-=b
        distinct={m&bits:m for m in pivot}
        for covered,m in sorted(distinct.items(),key=lambda x:(-x[0].bit_count(),x[1])):
            tail=decide(bits&~covered,k-1)
            if tail is not None:
                return (m,*tail)
        return None

    try:
        for k in range(lower,len(chosen)):
            answer=decide(full,k)
            if answer is not None:
                return {'status':'optimal','lower_bound':k,'nodes':nodes},[best_for_mask[m] for m in answer]
            lower=k+1
    except SearchLimit:
        return {'status':'bracket','lower_bound':lower,'nodes':nodes},chosen
    return {'status':'optimal','lower_bound':lower,'nodes':nodes},chosen


def stencil(P,g,limit):
    if g==1:
        return {'P':P,'Q':P+g,'gap':g,'status':'prime-2 boundary','shifts':0},None
    widths={'2g':2*g,'4g':4*g,'g_logP':log_width(P,g),'sqrtP':isqrt(P)}
    width=min(P-3,max(widths.values()))
    upper=donors(P-width,P)
    indices=(P-upper[::-1])//2
    maximum=3+g-2+width
    lower=np.zeros((maximum-1)//2,dtype=bool)
    lower[(donors(3,maximum)-3)//2]=True
    full=(1<<(g//2))-1
    ms=list(mask_rows(P,g,indices,lower))
    choices,holes=greedy(ms,full)
    bracket,choice=exact_small(ms,full,choices,holes,limit)
    chosen=np.array(sorted(choice),dtype=np.int64)
    deterministic={}
    family_rows={}
    s_range=np.arange(g//2)
    hits=lower[chosen[:,None]+s_range].sum(axis=0)
    for name,span in widths.items():
        arr=np.array([j for j,_ in ms if 2*j<=span],dtype=np.int64)
        counts=np.zeros(len(s_range),dtype=np.int64)
        for begin in range(0,len(arr),8192):
            counts+=lower[arr[begin:begin+8192,None]+s_range].sum(axis=0)
        deterministic[name]={'width':span,'upper_members':len(arr),'minimum':int(counts.min()),
                             'holes':int(np.count_nonzero(counts==0))}
    for f in FAMILIES:
        mask=(P+3+2*s_range)%12==f
        family_rows[f'E{f:02d}']={'lags':int(mask.sum()),'minimum':int(hits[mask].min()) if mask.any() else None,
                                'holes':int(np.count_nonzero(hits[mask]==0))}
    worst=int(hits.argmin()); footprint=(3+2*(worst+chosen)).tolist()
    screens={}
    for w in (30, 210, 2310):
        next_p={30:7,210:11,2310:13}[w]
        rough=[a for a in footprint if gcd(a,w)==1]
        max_a=max(rough,default=1)
        diameter=max_a-min(rough,default=1)
        qmax=isqrt(max_a)
        mult=0; rail_mult=0; possible=0
        roots=SOURCE(2*qmax+2)
        wavelets=Counter()
        for idx,q in enumerate(roots):
            if q>qmax:
                break
            if q<next_p:
                continue
            ctr=Counter(a%q for a in rough if q*q<=a)
            if ctr:
                mult=max(mult,max(ctr.values()))
            possible+=ctr.get(0,0)>0
            rc=Counter((a%12,a%q) for a in rough if q*q<=a)
            if rc:
                rail_mult=max(rail_mult,max(rc.values()))
            qnext=roots[idx+1]
            for a in rough:
                if a%q or q*q>a:
                    continue
                u=a; e=0
                while u%q==0:
                    u//=q;e+=1
                wavelets['guarded_depth_hits']+=1
                wavelets['cofactor_in_exact_window']+=qnext<=u<qnext*qnext
                wavelets['pure_power_hits']+=u==1
        # Max residue multiplicity is a safe upper count even when the actual
        # required phase is absent. The diameter supplies an independent cap.
        cap=min(max(1,mult),1+diameter//(2*next_p))
        screens[str(w)]={'sites':len(rough),'diameter':diameter,
                       'anti_shield_one':diameter<2*next_p,
                       'same_rail_max':rail_mult,'per_source_cap':cap,
                       'required_distinct':-(-len(rough)//cap),
                       'depth_wavelet':dict(wavelets),
                       'physically_active_external_owners':possible,
                       'max_wheel_closed_run':max((len(x) for x in ''.join(
                           '0' if gcd(a,w)==1 else '1' for a in footprint).split('0')),default=0)}
    span=2*int(chosen[-1]) if len(chosen) else 0
    result={'P':P,'Q':P+g,'gap':g,'pool_width':width,'candidate_count':len(ms),
            'greedy_size':len(choices),'size':len(chosen),'span':span,'max_lower':3+g-2+span,
            'worst_shift':worst,'minimum':int(hits.min()),'shifts':len(hits),
            'shift_hits':hits.tolist(),'stencil':chosen.tolist(),'exact_search':bracket,
            'deterministic':deterministic,'family':family_rows,'diversity':screens}
    return result,(upper,lower,width,ms)


def turn_case(n):
    H=factorial(n); delta=120
    width=factorial(n-1)//4
    F=donors(2*delta+1,width-delta-1)
    lo=int(H+2-F[-1]); hi=int(H+delta+12-F[0])
    start,_,_,_,own=source_fields(lo,hi,0,owners=True)
    targets=np.arange(H+2,H+delta+13,2)
    x=(targets[:,None]-F[None,:]-start)//2
    owners=own[x]
    hits=(owners==0).sum(axis=1)
    cases=[]
    for f in FAMILIES:
        eligible=np.flatnonzero((targets%12==f)&(targets<=H+delta))
        i=int(eligible[np.argmin(hits[eligible])])
        E=int(targets[i]); a=owners[i]
        transitions={}
        for d in STEPS:
            b=owners[i+d//2]
            blocked=(a>0)&(b>0); rel=(a>0)&(b==0); new=(a==0)&(b>0)
            same=(a==b)&blocked
            external=(a>=5)
            assert not np.any(same&external)
            by_pair=Counter((int(q),int(r)) for q,r in zip(a,b) if q and r and q!=r)
            transitions[d]={'to_family':f'E{(E+d)%12:02d}','new_witnesses':int(hits[i+d//2]),
                            'carried':int(np.count_nonzero((a==0)&(b==0))),
                            'released':int(rel.sum()),'newly_blocked':int(new.sum()),
                            'both_blocked':int(blocked.sum()),'same_owner':int(same.sum()),
                            'external_owner_forbidden':int(external.sum()),
                            'blocked_donors':int((a>0).sum()),
                            'distinct_new_handoff_owners':len(set(r for _,r in by_pair)),
                            'rescued_by_owner':dict(Counter(int(q) for q in a[rel])),
                            'handoff_matrix':[(q,r,k) for (q,r),k in sorted(by_pair.items())]}
            assert hits[i]+int(rel.sum())-int(new.sum())==hits[i+d//2]
        cases.append({'factorial':n,'family':f'E{f:02d}','coupling':COUPLINGS[f%6],
                      'target':E,'minimum_native':int(hits[i]),'bank':len(F),
                      'transitions':transitions,'native_frame_minimum_rule':'first minimum on 60 legal lags'})
    return cases,(start,hi,F,targets,owners)


def packing(case,bank,anchor):
    target=case['target']
    F=bank[(bank>=2310)&(bank<4620)&np.isin(bank%6,(1,5))&np.isin((target-bank)%6,(1,5))]
    mirrors=target-F
    hi=int(mirrors.max()); lo=int(mirrors.min())
    c=cube_root(anchor-1); lower,top=band_geometry(c); z=isqrt(isqrt(top))
    assert lower<=lo and hi<=top
    _,rr,a,b,smallest=source_fields(lo,hi,z,c,owners=True)
    idx=(mirrors-lo)//2
    chosen=rr[idx]
    exact_bip=int(((1-a[idx])*(1-b[idx])*chosen).sum())
    roots=SOURCE(isqrt(hi))
    edges={q:set(np.flatnonzero((mirrors%q==0)&(mirrors>=q*q)).tolist()) for q in roots if q>2}
    edges={q:x for q,x in edges.items() if x}
    caps={}
    for q,x in edges.items():
        # Cofactor capacity on the clipped ray. A lower-rail subgroup has
        # spacing 12*q, and distinct physical donors have disjoint assignments.
        cores=Counter(int(F[i]%12) for i in x)
        rail_bound=len(cores)*(1+(int(F[-1])-int(F[0]))//(12*q)) if q>=5 else len(x)
        qlo=max(q,-(-lo//q))
        capacity=hi//q-qlo+1
        qr=Counter((target-q*m)%12 for m in range(qlo,hi//q+1) if gcd(target-q*m,210)==1)
        coset=sum(min(count,qr[r]) for r,count in cores.items())
        caps[q]=min(len(x),capacity,rail_bound,coset)
    owner_assignment={}
    for i,q in enumerate(smallest[idx]):
        if q:
            owner_assignment.setdefault(int(q),set()).add(i)
    assert all(len(x)<=caps[q] and x<=edges[q] for q,x in owner_assignment.items())
    compatible_pairs=0
    from itertools import combinations
    for q,p in combinations(edges,2):
        J=len(edges[q])*len(edges[p])-len(edges[q]&edges[p])
        assert len(owner_assignment.get(q,()))*len(owner_assignment.get(p,()))<=J
        compatible_pairs+=1
    # Full LPF assignment attains the union capacity and satisfies each pair
    # constraint. Bipartite debit supplies an independent cap on the same F.
    cap=min(len(F)-exact_bip,sum(caps.values()),len(set().union(*edges.values())))
    assert cap==sum(map(len,owner_assignment.values()))
    return {'target':target,'family':case['family'],'coupling':case['coupling'],
            'carrier_size':len(F),'clip':[int(F[0]),int(F[-1])],'K_joint':cap,'floor':len(F)-cap,
            'K_coset':sum(caps.values()),'K_bip':len(F)-exact_bip,
            'pair_constraints':compatible_pairs},(F,target,len(F)-cap)


def build(config):
    rs=[]; st_audit=[]
    records=(RECORDS[:5] if config['smoke'] else RECORDS+SUPPLEMENTS)
    for p,g in records:
        row,info=stencil(p,g,config['nodes'])
        rs.append(row); st_audit.append(info)
    ts=[]; tt=[]; ps=[]; pp=[]
    for n in config['factorials']:
        rows,c=turn_case(n)
        ts.extend(rows);tt.append(c)
        if n==10:
            for entry in rows:
                p,a=packing(entry,c[2],factorial(n))
                ps.append(p);pp.append(a)
    summary=[]
    for i,row in enumerate(rs):
        summary.append({'experiment':'stencil','in_1e9':row['Q']<=10**9,'P':row['P'],'Q':row['Q'],'gap':row['gap'],
                        'size':row.get('size'),'span':row.get('span'),'minimum':row.get('minimum'),
                        'search_status':row.get('exact_search',{}).get('status'),
                        'proven_lower_size':row.get('exact_search',{}).get('lower_bound'),
                        **{f'{k}_min':v['minimum'] for k,v in row.get('deterministic',{}).items()}})
        for fam,group in row.get('family',{}).items():
            summary.append({'experiment':'stencil_family','P':row['P'],'Q':row['Q'],'gap':row['gap'],
                            'family':fam,'coupling':COUPLINGS[int(fam[1:])%6],**group})
    for row in ts:
        for delta,t in row['transitions'].items():
            summary.append({'experiment':'turnover','factorial':row['factorial'],'family':row['family'],
                            'coupling':row['coupling'],'target':row['target'],'minimum':row['minimum_native'],
                            'step':delta,**{k:v for k,v in t.items() if not isinstance(v,(dict,list))}})
    summary.extend({'experiment':'packing',**p} for p in ps)
    return {'record_source':'https://t5k.org/notes/GapsTable.html','stencil':rs,
            'turnover':ts,'packing':ps},summary,(st_audit,tt,pp)


def audit(inputs,results):
    points=0; shift_comparisons=0
    for row,data in zip(results['stencil'],inputs[0]):
        P,Q=row['P'],row['Q']
        truth=audit_sieve(P,Q)
        assert truth[0] and truth[-1] and not truth[1:-1].any()
        if data is None:
            continue
        upper,lower,width,ms=data
        true_up=audit_sieve(P-width,P)
        assert np.array_equal(np.flatnonzero(true_up & ((np.arange(P-width,P+1)%2)==1))+P-width,upper)
        true_low=audit_sieve(3,3+2*(len(lower)-1))[::2]
        assert np.array_equal(lower,true_low)
        shifts=np.arange(row['shifts'])
        j=np.array(row['stencil'],dtype=np.int64)
        hits=true_low[j[:,None]+shifts].sum(axis=0)
        assert hits.tolist()==row['shift_hits']
        for k,d in row['deterministic'].items():
            jj=np.array([j for j,_ in ms if 2*j<=d['width']],dtype=np.int64)
            test=np.zeros(len(shifts),dtype=np.int64)
            for off in range(0,len(jj),8192):
                test+=true_low[jj[off:off+8192,None]+shifts].sum(axis=0)
            assert int(test.min())==d['minimum'] and int(np.count_nonzero(test==0))==d['holes']
        points+=len(true_up)+len(true_low)
        shift_comparisons+=5*len(shifts)
    transitions=0
    for lo,hi,F,E,owner in inputs[1]:
        truth=audit_sieve(lo,hi)
        assert np.array_equal(truth[E[:,None]-F[None,:]-lo],owner==0)
        transitions+=owner.size
        # Match the bound owner independently with conventional sieve roots.
        lp=np.zeros((hi-lo)//2+1,dtype=np.int32)
        for q in np.flatnonzero(audit_sieve(0,isqrt(hi))):
            if q==2:
                continue
            k=int(q); seg=ray(lo,hi,k,k*k); view=lp[seg]; view[view==0]=k
        assert np.array_equal(lp[(E[:,None]-F[None,:]-lo)//2],owner)
    for F,E,lower in inputs[2]:
        b=E-F; lo,hi=int(b.min()),int(b.max())
        assert int(audit_sieve(lo,hi)[b-lo].sum())>=lower
    bound=10**9 if len(results['stencil'])==len(RECORDS)+len(SUPPLEMENTS) else 100
    seen=[]; max_gap=0; last=None
    for lo in range(0,bound+1,4_000_000):
        seg=np.flatnonzero(audit_sieve(lo,min(bound,lo+3_999_999)))+lo
        if last is not None:
            seg=np.r_[last,seg]
        if len(seg)>1:
            gaps=np.diff(seg)
            prior=np.r_[max_gap,np.maximum.accumulate(gaps[:-1])]
            for i in np.flatnonzero(gaps>np.maximum(prior,max_gap)):
                seen.append((int(seg[i]),int(gaps[i])))
            max_gap=max(max_gap,int(gaps.max()))
        if len(seg):
            last=int(seg[-1])
    assert seen==[r for r in RECORDS if sum(r)<=bound]
    return {'soundness_violations':0,'record_intervals':len(results['stencil']),
            'exhaustive_record_audit_end':bound,'exhaustive_records_verified':len(seen),
            'stencil_points':points,'stencil_shift_checks':shift_comparisons,
            'turnover_position_checks':transitions,'packing_tiles':len(inputs[2])}


if __name__=='__main__':
    run_topic('t2',build,audit,{'nodes':2500,'factorials':[8,9,10,11],'smoke':False},
              {'nodes':250,'factorials':[8,10],'smoke':True})
