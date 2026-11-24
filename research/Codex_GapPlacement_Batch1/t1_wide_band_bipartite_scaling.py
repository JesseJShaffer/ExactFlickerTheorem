"""NSC-16 guarded gap caps and strict reset capacities."""
from fractions import Fraction
from math import factorial, gcd, isqrt
import hashlib
import sys

import numpy as np

from batch_common import (SOURCE, WHEEL, COUPLINGS, FAMILIES, audit_sieve, cube_root,
                          donors, floor_summary, ls, m4, ray, run_topic, source_fields)
sys.set_int_max_str_digits(0)

CARRIERS = [('odd',2,1),('R+ mod 6',6,1),('R- mod 6',6,5),
            *((f'R{r} mod 12',12,r) for r in (1,5,7,11))]
METHODS = ('v2', 'global', 'band')


def band_geometry(c):
    return (c-1)*c*c+1, (c+1)**3-1


def bip(lo, hi, early, c):
    lo, rough, a, b, _ = source_fields(lo, hi, early, c)
    return lo, np.where(rough, (1-a)*(1-b), 0).astype(np.int8), rough, a, b


def slab_field(hi):
    out = np.empty((hi-1)//2,dtype=np.int8)
    rows = []
    end = hi
    while end >= 3:
        c = cube_root(end)
        low, top = band_geometry(c)
        low = max(low,3)
        z = isqrt(isqrt(top))
        start, vals, rough, a, b = bip(low,end,z,c)
        idx = (start-3)//2
        out[idx:idx+len(vals)] = vals
        assert vals.min(initial=0)>=0 and vals.max(initial=0)<=1
        roots = SOURCE(isqrt(end))
        count_a = sum(z<p<=c and p>2 for p in roots)
        count_b = sum(p>c and p>2 for p in roots)
        rows.append((start,end,c,int(rough.sum()),count_a*count_b,int((a*b*rough).sum())))
        end = low-1
    return out, rows


def v2_field(hi):
    _, rough, raw, _, _ = source_fields(3,hi,13)
    path = np.zeros_like(raw)
    star = np.zeros_like(raw)
    tail = [q for q in SOURCE(isqrt(hi)) if q>13]
    for p,q in zip(tail,tail[1:]):
        path[ray(3,hi,p*q,q*q)] += 1
    for q in tail[1:]:
        star[ray(3,hi,tail[0]*q,q*q)] += 1
    return np.where(rough,1-raw+np.maximum(path,star),0).astype(np.int8)


def prefix(values):
    out=np.empty(len(values)+1,dtype=np.int32)
    out[0]=0
    np.cumsum(values,out=out[1:])
    return out


def cap(t, start, max_slots, stride):
    # A sampled nonpositive value rejects a width; every accepted cap is
    # checked across the full carrier. Signed windows need not be monotone.
    for length in range(start, min(max_slots,len(t)-1)+1):
        if np.any(t[length::2048]-t[:-length:2048]<=0):
            continue
        minimum=None
        for off in range(0,len(t)-length,1_000_000):
            stop=min(off+1_000_000,len(t)-length)
            m=int((t[off+length:stop+length]-t[off:stop]).min())
            minimum=m if minimum is None else min(m,minimum)
            if m<=0:
                break
        if minimum>0:
            return {'cap':length*stride,'minimum_window_margin':minimum,'windows':len(t)-length}
    return {'cap':None,'searched_ticks_through':max_slots}


def gap_rows(hi, fields, max_slots):
    for label,d,r in CARRIERS:
        lo=3+(r-3)%d
        pick=slice((lo-3)//2,None,d//2)
        fs=[field[pick] for field in fields]
        exact=fs[2]
        positions=np.flatnonzero(exact)
        gaps=np.diff(positions)
        obs=int(gaps.max())
        point=int(positions[int(gaps.argmax())])
        boundary=max(int(positions[0]),len(exact)-1-int(positions[-1]))+1
        caps={name:cap(prefix(f),obs,max_slots,d) for name,f in zip(METHODS[:2],fs[:2])}
        caps['band']={'cap':max(obs,boundary)*d,'minimum_window_margin':1,
                      'windows':len(exact)-max(obs,boundary)+1}
        prefixes=[prefix(x) for x in fs]
        # Small prime endpoints are retained by the proper-square-onset guard.
        slots=(lo+d*np.arange(len(exact),dtype=np.int32))
        endpoint=WHEEL[slots%30030]
        endpoint[:8] |= (slots[:8]<=13)&(slots[:8]>1)&(exact[:8]>0)
        widths,first=np.unique(gaps,return_index=True)
        total=0
        exclusions=[0,0,0]
        tests=0
        for w,j in zip(widths,first):
            pos=int(positions[j])
            w=int(w)
            if lo+d*pos<=100_000:
                continue
            tests+=1
            for off in range(0,pos,1_000_000):
                end=min(pos,off+1_000_000)
                eligible=endpoint[off:end]&endpoint[off+w:end+w]
                total+=int(eligible.sum())
                for i,p in enumerate(prefixes):
                    exclusions[i]+=int(np.count_nonzero(eligible&(p[off+w:end+w]>p[off+1:end+1])))
        yield {'scale':hi,'carrier':label,'carrier_stride':d,'certified_exact_max':obs*d,
               'first_max_pair':[lo+d*point,lo+d*(point+obs)],'caps':caps,
               'first_width_tests':tests,'earlier_w30030':total,
               'interior_excluded':dict(zip(METHODS,exclusions)),
               'remaining':{m:total-n for m,n in zip(METHODS,exclusions)}}


def diagonal(bank, e, stride, early, a, b):
    # Exact diagonal of the infinite-period, fully-active model, in the
    # prime-order ANOVA projection. Diagnostic only on the actual finite clip.
    selected=bank[(e-bank)%3!=0] if 3 in early and stride%3==0 else bank
    early=[p for p in early if stride%p]
    density=Fraction(1)
    for p in early:
        density*=Fraction(p-1,p)
    ma=1-sum((Fraction(1,p) for p in a),Fraction())
    mb=1-sum((Fraction(1,p) for p in b),Fraction())
    n=len(selected)
    diag=Fraction()
    for band,key in ((early,'early'),(a,'mid'),(b,'hi')):
        variance=Fraction()
        for p in band:
            hist=np.bincount(selected%p)
            v=Fraction(p*int(hist@hist)-n*n,p*p)
            if key=='early':
                v*=Fraction(p*p,(p-1)**2)
            variance+=v
        multiplier={'early':ma*mb,'mid':mb,'hi':ma}[key]*density
        diag+=variance*multiplier**2
    return diag


def complete_signed_projection(bank, first, N, z, split, hi):
    """MK.2 complete-class part of the factored guarded bipartite expansion.

    The full expansion uses square-free conductors. Since all mirrors are
    odd and the stride is 12, d/gcd(d,12) is at least d/3. Longer reduced
    rays can hit at most one lag and belong to the clipped remainder.
    """
    ceiling=3*(N-1)
    small_primes=SOURCE(isqrt(max(1,ceiling)))
    phases={}
    max_q=isqrt(hi)
    for d in range(1,ceiling+1,2):
        left=d
        factors=[]
        repeated=False
        for p in small_primes:
            if p*p>left:
                break
            if left%p==0:
                left//=p
                if left%p==0:
                    repeated=True
                    break
                factors.append(p)
        if repeated:
            continue
        if left>1:
            factors.append(left)
        middle=sum(z<p<=split for p in factors)
        high=sum(p>split for p in factors)
        if middle>1 or high>1 or (factors and factors[-1]>max_q):
            continue
        period=d//gcd(d,12)
        if period>=N:
            continue
        cut=max([p*p for p in factors if p>z],default=0)
        phase_table=phases.setdefault(period,np.zeros(period,dtype=np.int64))
        hist=np.bincount(bank%d,minlength=d)
        sign=(-1)**len(factors)
        for r in range(min(period,N-period)):
            physical=first+12*r
            block=physical-cut
            a_res=physical%d
            n=int(hist[a_res]) if block>=bank[-1] else int(np.count_nonzero((bank<=block)&(bank%d==a_res)))
            phase_table[r]+=sign*n
    k=np.arange(N)
    P=sum((p[k%d] for d,p in phases.items()),np.zeros(N,dtype=np.int64)).tolist()
    exact_diag=Fraction()
    for d,vals in phases.items():
        xs=list(map(int,vals))
        exact_diag+=Fraction(d*sum(a*a for a in xs)-sum(xs)**2,d*d)
    return P, exact_diag


def reset_case(n, delta):
    H=factorial(n)
    c=cube_root(H-1)
    band_lo,top=band_geometry(c)
    z=isqrt(isqrt(top))
    natural=factorial(n-1)//4
    width=(min(natural,H-band_lo)//12)*12
    assert width>3*delta and H-1<=top
    bank=donors(2*delta+1,width-delta-1)
    carrier=np.arange(2*delta+1,width-delta,2)
    lower_pa=np.zeros(len(carrier),dtype=bool)
    lower_pa[(bank-carrier[0])//2]=True
    lo=H-width+delta
    start,val,rough,a,b=bip(lo,H-1,z,c)
    root=SOURCE(isqrt(H-1))
    assert start>=z*z
    is_periodic=[p for p in root if p<=isqrt(start) and p>2]
    diag={r:diagonal(bank,r,12,[p for p in is_periodic if p<=z],
                     [p for p in is_periodic if z<p<=c],[p for p in is_periodic if p>c]) for r in (0,2,4)}
    result=[]
    cases=[]
    for fam in FAMILIES:
        E0=H+(fam or 12)
        targets=list(range(E0,H+delta+1,12))
        seq=[]; ledgers=[]
        for E in targets:
            idx=(E-bank-start)//2
            assert idx.min()>=0 and idx.max()<len(val)
            witness=int(val[idx].sum())
            seq.append(witness)
            # Reverse the gathered upper arm onto the fixed physical lower
            # carrier. All six cardinalities use this same clipped domain.
            first=(E-carrier[-1]-start)//2; stop=first+len(carrier)
            upper_pa=val[first:stop][::-1].astype(bool)
            assert len(upper_pa)==len(carrier)
            low_n=len(bank); up_n=int(upper_pa.sum())
            misses=int(np.count_nonzero(lower_pa&~upper_pa))
            cc=int(np.count_nonzero(~lower_pa&~upper_pa))
            assert low_n==witness+misses and witness==low_n+up_n-len(carrier)+cc
            chiral=int(np.sum(np.where(bank%4==1,1,-1)*val[idx]))
            ledgers.append([E,len(carrier),low_n,up_n,misses,cc,witness,chiral])
        seq_p, ray_diag = complete_signed_projection(bank,E0,len(seq),z,c,H-1)
        seq_b=[m-p for m,p in zip(seq,seq_p)]
        N=len(seq); S=sum(seq)
        dp=N*sum(x*x for x in seq_p)-sum(seq_p)**2
        db=N*sum(x*x for x in seq_b)-sum(seq_b)**2
        cross=N*sum(x*y for x,y in zip(seq_p,seq_b))-sum(seq_p)*sum(seq_b)
        spread=dp+db+2*cross
        assert spread==N*sum(x*x for x in seq)-S*S
        d=diag[fam%6]
        floors=floor_summary(seq)
        assert all(floors[k]<=min(seq) for k in ('ls2','m4'))
        result.append({'factorial':n,'H':H,'delta':delta,'family':f'E{fam:02d}',
                       'coupling':COUPLINGS[fam%6],'width':width,'natural_width':natural,
                       'upper_band':[band_lo,top],'upper_segment':[start,H-1],'bank':len(bank),
                       'z':z,'split':c,'P_definition':'MK.2 complete signed residue classes with at least two clipped hits',
                       'D_P':dp,'D_B':db,'D_PB':cross,
                       'rho_display':cross/(dp*db)**.5 if dp*db else None,
                       'slack_ratio':str(Fraction(spread*(N-1),S*S)) if S else None,
                       'periodic_model_diagonal_variance':str(d),
                       'empirical_to_diagonal_display':float(Fraction(spread,N*N)/d) if d else None,
                       'complete_ray_group_diagonal_variance':str(ray_diag),
                       'empirical_to_ray_diagonal_display':float(Fraction(spread,N*N)/ray_diag) if ray_diag else None,
                       'signed_targets':seq,'omc_ledger':ledgers, **floors})
        cases.append((start,H-1,bank,carrier,lower_pa,targets,seq,floors,ledgers))
    return result,cases


def build(config):
    largest=max(config['scales'])
    bands,slabs=slab_field(largest)
    v2=v2_field(largest)
    rows=[]
    checks=[]
    cost=[]
    for hi in config['scales']:
        c=cube_root(hi); z=isqrt(isqrt(hi))
        _,g,rough,a,b=bip(3,hi,z,c)
        size=len(g)
        fields=(v2[:size],g,bands[:size])
        rows.extend(gap_rows(hi,fields,config['max_slots']))
        roots=SOURCE(isqrt(hi))
        aa=[p for p in roots if z<p<=c]
        bb=[p for p in roots if p>c]
        possible=len(aa)*len(bb)
        active=sum(bool(rough[ray(3,hi,p*q,q*q)].any()) for p in aa for q in bb)
        hits=int((a*b*rough).sum())
        cost.append({'scale':hi,'z':z,'c':c,'eligible_edges':possible,
                     'active_edges':active,'active_edge_fraction':str(Fraction(active,possible)),
                     'edge_incidences':hits,
                     'rough_positions':int(rough.sum()),'raw_field_bytes':sum(x.nbytes for x in fields),
                     'prospective_exact_site_digest':hashlib.sha256(bands[:size].tobytes()).hexdigest()})
        checks.append((hi,fields))
        print(f'T1 gap scale {hi} complete',flush=True)
    mr=[]; rc=[]
    for n,delta in config['resets']:
        r,cases=reset_case(n,delta)
        mr.extend(r);rc.extend(cases)
        print(f'T1 {n}! reset {delta} complete',flush=True)
    rows_csv=[{'experiment':'gap',**{k:v for k,v in row.items() if k not in ('caps','remaining','interior_excluded')},
               **{f'{m}_cap':v['cap'] for m,v in row['caps'].items()},
               **{f'{m}_remaining':v for m,v in row['remaining'].items()}} for row in rows]
    rows_csv.extend({'experiment':'reset',**{k:v for k,v in r.items() if k not in ('signed_targets','omc_ledger','periodic_model_diagonal_variance','complete_ray_group_diagonal_variance')}}
                    for r in mr)
    return {'gaps':rows,'edge_cost':cost,'sliding_band_count':len(slabs),
            'omc_ledger_columns':['E','window','lower_PA','upper_PA','A_miss','CC','witnesses','witness_chiral'],
            'largest_scale_sliding_slabs':slabs,'resets':mr},rows_csv,(checks,rc)


def audit(inputs,result):
    comparisons=0
    for hi,fields in inputs[0]:
        oracle=audit_sieve(3,hi)[::2]
        for m,v in zip(METHODS,fields):
            assert np.all(v<=oracle), (hi,m)
            if m=='band':
                assert np.array_equal(v,oracle)
            comparisons+=len(v)
        for row in (r for r in result['gaps'] if r['scale']==hi):
            lo=3+(next(r for k,d,r in CARRIERS if k==row['carrier'])-3)%row['carrier_stride']
            d=row['carrier_stride']
            p=np.flatnonzero(oracle[(lo-3)//2::d//2])
            assert int(np.diff(p).max())*d==row['certified_exact_max']
    targets_n=0
    for lo,hi,F,carrier,lower,targets,vals,floors,ledgers in inputs[1]:
        truth=audit_sieve(lo,hi)
        true=[int(truth[E-F-lo].sum()) for E in targets]
        assert true==vals
        for (E,n,l,u,a,cc,w,chi) in ledgers:
            upper=truth[E-carrier-lo]
            assert (n,l,u,a,cc,w)==(len(carrier),int(lower.sum()),int(upper.sum()),
                                    int((lower&~upper).sum()),int((~lower&~upper).sum()),
                                    int((lower&upper).sum()))
            assert chi==int(np.sum(np.where(F%4==1,1,-1)*truth[E-F-lo]))
        assert all(max(floors['ls2'],floors['m4'])<=x for x in true)
        for p in (5,7,11,35):
            for r in range(min(p,len(true))):
                for f in (ls(vals[r::p]),m4(vals[r::p])):
                    assert all(f<=x for x in true[r::p])
        targets_n+=len(true)
    return {'soundness_violations':0,'pointwise_site_comparisons':comparisons,
            'exact_zero_slack_reset_targets':targets_n}


if __name__=='__main__':
    run_topic('t1', build, audit, {'scales':[500000,2000000,10000000,50000000],
              'max_slots':2048,'resets':[[n,d] for n in (10,11,12) for d in ((120,720,5040) if n<12 else (120,720))]},
              {'scales':[500000], 'max_slots':2048, 'resets':[[10,120]]})
