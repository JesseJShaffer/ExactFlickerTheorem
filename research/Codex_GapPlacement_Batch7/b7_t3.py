"""H1 segment counts and exact symbolic multiplicative discrepancies."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod
from time import perf_counter

import numpy as np

from b7_common import SOURCE, array, band_geometry, cube_root, i64, ls, m4, native, run
from b7_t3_phase import phase_analysis
from b7_t3_cofactor import cutoffs, cofactor_analysis

ODDS=16_000_000
WORKERS=8
Q=1<<60
OUT=1<<28


def kernel():
    lib=native('b7_t3_kernel')
    u=array(np.uint32); b=array(np.uint8); i=array(np.int64)
    lib.h1_segment.argtypes=[i64]*8+[u,i64,b,i,i,i,b,i64,i]
    lib.saw_arc.argtypes=[i64,i64,i64,i]
    lib.saw_arc.restype=None
    lib.pair_fixture.argtypes=[i64]*5+[u,i64,i]
    lib.pair_fixture.restype=None
    lib.h1_segment.restype=i64
    lib.ordinary_base.argtypes=[i64,u]
    lib.ordinary_base.restype=i64
    lib.native_conductors.argtypes=[i64,u,i64,u]
    lib.native_conductors.restype=i64
    lib.classical_segment.argtypes=[i64,i64,u,i64,b]
    lib.classical_segment.restype=None
    return lib


def conductors(limit,mode):
    lib=kernel()
    p=np.empty(limit//2+2,dtype=np.uint32)
    if mode=='native':
        seed=np.asarray(SOURCE(isqrt(limit)),dtype=np.uint32)
        n=lib.native_conductors(limit,seed,len(seed),p)
    else:
        n=lib.ordinary_base(limit,p)
    return p[:n].copy()


def layout(S,n):
    c=cube_root((S+1)**2-1)
    lo,hi=band_geometry(c)
    left=S-n//2
    right=left+n
    assert lo<=left**2+1 and right**2-1<=hi
    return {'S':S,'c':c,'z':isqrt(isqrt(hi)),'first_s':left,'stop_s':right,
            'ambient':[lo,hi],'clip':[left**2+1,right**2-1]}


def prime_powers(primes,lo,hi):
    out=[]
    for p0 in primes:
        p=int(p0); k=3; n=p**3
        if n>hi: break
        while n<=hi:
            if n>=lo: out.append([n,p,k])
            n*=p*p; k+=2
    return sorted(out)


def shell(p,s,b,mode,cof=None,edges=None):
    lib=kernel()
    left,right=s*s+1,(s+1)**2-1
    lo=left|1
    h=sha256()
    counts=np.zeros(8,dtype=np.int64)
    raw=np.zeros((12,4,18),dtype=np.int64)
    ch=np.zeros((4096,9,8),dtype=np.int64) if mode=="native" else None
    for start in range(lo,right+1,2*ODDS):
        stop=min(right,start+2*ODDS-1)
        v=np.empty((stop-start)//2+1,dtype=np.uint8)
        if mode=='native':
            status=lib.h1_segment(start,stop,b['z'],b['c'],b['clip'][1]-b['clip'][0]+1,
                     b['ambient'][1]-b['ambient'][0]+1,left,right-left+1,p,len(p),v,counts,raw,edges,cof,len(cof)-1,ch)
            assert status==0,(start,stop,status)
        else:
            lib.classical_segment(start,stop,p,len(p),v)
            counts[0]+=int(v.sum())
        h.update(np.packbits(v).tobytes())
    n,T,U,P,clip,A,Sa,Sb=map(int,counts)
    if mode=='audit': return n,h.hexdigest()
    assert U==Sa+Sb and n==T-Sa-Sb+P and clip<=A<=P
    assert int(raw[:,:,1].sum())==A
    return {'cofactor_hits':ch,'pair_histograms':raw.tolist(),'shell':s,'bounds':[left,right],'prime_count':n,'mask_sha256':h.hexdigest(),
            'T':T,'S_A':Sa,'S_B':Sb,'P_dense':A,'P_sparse':P-A,'P_clip':clip}


def bracket(lo,hi):
    a=lo*OUT; b=hi*OUT
    return [a.numerator//a.denominator,-((-b.numerator)//b.denominator)]


def pair_bounds(p,pre,mid,tail,j,cap):
    pp=p[mid:tail].astype(np.uint64)
    cut=np.maximum(tail,np.minimum(j,np.searchsorted(p,np.uint64(cap)//pp,side='right')))
    lo=pre[cut]-pre[tail]
    count=cut.astype(np.uint64)-tail
    return int(np.sum(lo//pp)),int(np.sum((lo+count+pp-1)//pp))


def periods(p,mid,tail,j,W,cap):
    if tail==j or mid==tail: return 0
    pp=p[mid:tail].astype(np.uint64)
    minq=int(p[tail]); minp=int(pp[0])
    total=0
    for k in range(1,W//(minp*minq)+1):
        lim=np.minimum(np.uint64(cap)//pp,(np.uint64(W)//pp)//k)
        ix=np.searchsorted(p,lim,side='right')
        total+=int(np.maximum(0,np.minimum(j,ix)-tail).sum())
    return total


def arithmetic(rows,b,p,pre):
    z,c=b['z'],b['c']
    mid=int(np.searchsorted(p,z,side='right')); tail=int(np.searchsorted(p,c,side='right'))
    small=[int(t) for t in p[:mid]]
    v=Fraction(prod(t-1 for t in small),prod(small))
    b['early_wheel_density']=str(v)
    b['main_formula']={'T':'sublength * early_wheel_density',
        'S_A':'T_main * sum(1/p for z<p<=c)',
        'S_B':'T_main * sum(1/q for c<q<=floor_sqrt(shell_hi))',
        'P_dense':'T_main * sum(1/(p*q) for above bands and p*q<=ambient_width)',
        'P_clip':'same pair sum at clip_width',
        'discrepancy':'physical_count minus corresponding exact rational expression',
        'period_projection':'early_wheel_density * sum(floor(width/(p*q))) over selected pairs'}
    b['delta_fixed_scale']=OUT
    ca=b['ambient'][1]-b['ambient'][0]+1
    cb=b['clip'][1]-b['clip'][0]+1
    j0=int(np.searchsorted(p,isqrt(b['clip'][1]),side='right'))
    b['block_period_baselines']={}
    for name,cap in (('ambient',ca),('clip',cb)):
        ticks=periods(p,mid,tail,j0,cb,cap)
        b['block_period_baselines'][name]={'raw_periods':ticks,'wheel_expectation':str(ticks*v),
               'small_210_expectation':str(Fraction(ticks*48,210)),
               'odd_full_periods':periods(p,mid,tail,j0,cb//2,cap)}
    observed_totals={key:0 for key in ('T','S_A','S_B','P_dense','P_clip')}
    sum_bounds={k:[0,0] for k in observed_totals}
    for row in rows:
        l,h=row['bounds']; W=h-l+1; P=row['prime_count']
        j=int(np.searchsorted(p,isqrt(h),side='right'))
        a0=int(pre[tail])-int(pre[mid]); b0=int(pre[j])-int(pre[tail])
        main_t=v*W
        bands={'T':(Q,Q),'S_A':(a0,a0+tail-mid),'S_B':(b0,b0+j-tail),
               'P_dense':pair_bounds(p,pre,mid,tail,j,ca),'P_clip':pair_bounds(p,pre,mid,tail,j,cb)}
        row['root_horizon']=isqrt(h)
        row['arithmetic']={}
        for key,(a,c0) in bands.items():
            lo=main_t*Fraction(a,Q); hi=main_t*Fraction(c0,Q)
            d_lo=row[key]-hi; d_hi=row[key]-lo
            row['arithmetic'][key]={'reciprocal_sum_scale':Q,'reciprocal_sum_bounds':[a,c0],
                   'main_fixed_bounds':bracket(lo,hi),'delta_fixed_bounds':bracket(d_lo,d_hi),
                   'delta_integer_bracket':[d_lo.numerator//d_lo.denominator,
                                            -((-d_hi.numerator)//d_hi.denominator)],
                   'normalized_delta_bounds':bracket(d_lo/P,d_hi/P)}
            iv=row['arithmetic'][key]['delta_fixed_bounds']
            sum_bounds[key][0]+=iv[0]; sum_bounds[key][1]+=iv[1]
            observed_totals[key]+=row[key]
        row['period_baseline']={}
        for name,cap in (('ambient',ca),('clip',cb)):
            ticks=periods(p,mid,tail,j,W,cap)
            row['period_baseline'][name]={'raw_periods':ticks,'wheel_expectation':str(ticks*v),
                       'small_210_expectation':str(Fraction(ticks*48,210))}
        assert isqrt(l-1)==isqrt(h)==row['shell']
        row['sqrt_anchor_ratio']=1
    b['aggregate_signed_delta_bounds']=sum_bounds
    b['observed_totals']=observed_totals
    b['max_abs_delta_over_count_fixed']={}
    for key in observed_totals:
        vals=[x['arithmetic'][key]['normalized_delta_bounds'] for x in rows]
        lo=max(0,max(max(a,-c0) for a,c0 in vals))
        hi=max(max(abs(a),abs(c0)) for a,c0 in vals)
        b['max_abs_delta_over_count_fixed'][key]=[lo,hi]


def build(config,cust):
    blocks=[layout(S,n) for S,n in config['scales']]
    limit=isqrt(blocks[-1]['clip'][1])
    lib=kernel()  # Compile before starting the worker team.
    p=conductors(limit,'native')
    data=[]; rows=[]; profile={}
    max_cof=max(b['clip'][1]//( (b['z']+1)*(b['c']+1)) for b in blocks)
    lo_p=p[:np.searchsorted(p,max_cof,'right')]
    cof=np.zeros(max_cof+1,dtype=np.uint8)
    cof[lo_p]=1
    cof_hash=sha256(memoryview(cof)).hexdigest()
    prefix=np.zeros(len(p)+1,dtype=np.uint64)
    np.cumsum(np.uint64(Q)//p,dtype=np.uint64,out=prefix[1:])
    for b in blocks:
        t=perf_counter()
        cut=cutoffs(b['S'],b['z'])
        ed=np.array(cut,dtype=np.int64)
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            v=list(pool.map(lambda s:shell(p,s,b,'native',cof,ed),range(b['first_s'],b['stop_s'])))
        events=prime_powers(p,*b['clip'])
        for r in v:
            lo,hi=r['bounds']
            r['odd_prime_powers']=[x for x in events if lo<=x[0]<=hi]
        extent=int(np.searchsorted(p,isqrt(b["clip"][1]),"right"))
        exact_p=p[:extent].astype(np.uint64)
        arithmetic(v,b,exact_p,prefix[:extent+1])
        phase_analysis(v,b,exact_p,prefix[:extent+1],rows,lib)
        cofactor_analysis(v,b,exact_p,prefix[:extent+1],cut,rows)
        counts=[r['prime_count'] for r in v]; total=sum(counts)
        b.update({'shells':v,'prime_count':total,'minimum':min(counts),'LS2':ls(counts),'M4':m4(counts),
                  'odd_prime_power_events':events,
                  'ambient_ratio':str(Fraction(total-sum(r['P_sparse'] for r in v),total)),
                  'clip_ratio':str(Fraction(sum(r['T']-r['S_A']-r['S_B']+r['P_clip'] for r in v),total))})
        simple={k:v for k,v in b.items() if not isinstance(v,(dict,list))}
        for k,(lo,hi) in b['max_abs_delta_over_count_fixed'].items():
            simple[f'max_abs_delta_{k}_relative']=str(Fraction(hi,OUT))
        rows.append({'experiment':'B7-T3-scale',**simple})
        for r in v:
            base={'experiment':'B7-T3-shell','S':b['S'],'shell':r['shell'],'count':r['prime_count'],
                  **{k:r[k] for k in ('T','S_A','S_B','P_dense','P_sparse','P_clip')}}
            for k,info in r['arithmetic'].items():
                rows.append({**base,'term':k,'delta_low_integer':info['delta_integer_bracket'][0],
                             'delta_high_integer':info['delta_integer_bracket'][1]})
        data.append(b)
        profile[str(b['S'])]=round(perf_counter()-t,3)
        print('H1',b['S'],len(v),total,b['ambient_ratio'],profile[str(b['S'])],flush=True)
    return {'conductor_count':len(p),'conductor_sha256':sha256(memoryview(p)).hexdigest(),
            'bands':data,'segment_odd_slots':ODDS,'cofactor_horizon':max_cof,'cofactor_sha256':cof_hash},rows,profile


def audit(config,res,state):
    profile={}
    p=conductors(isqrt(res['bands'][-1]['clip'][1]),'audit')
    errors=int(len(p)!=res['conductor_count'] or sha256(memoryview(p)).hexdigest()!=res['conductor_sha256'])
    cof=np.zeros(res['cofactor_horizon']+1,dtype=np.uint8)
    cof[p[:np.searchsorted(p,len(cof)-1,'right')]]=1
    errors+=int(sha256(memoryview(cof)).hexdigest()!=res['cofactor_sha256'])
    n=fixture_shells=saw_fixture=0
    lib=kernel()
    for b in res['bands']:
        t=perf_counter()
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            vals=list(pool.map(lambda s:shell(p,s,b,'audit'),range(b['first_s'],b['stop_s'])))
        all_events=prime_powers(p,*b['clip'])
        if b['S']<=10**5:
            for r in b['shells'][:4]:
                raw=np.zeros((12,4,18),dtype=np.int64)
                lib.pair_fixture(*r['bounds'],b['z'],b['c'],b['ambient'][1]-b['ambient'][0]+1,p,len(p),raw)
                for x in r['pair_discrepancy']:
                    a=raw[x['p_dyadic'],x['pq_over_W_bin']].tolist()
                    errors+=int(a!=[x['raw_odd_hits'],x['rough_hits'],*x['odd_hit_offset_eighths'],
                                    *x['first_phase_eighths']])
                fixture_shells+=1
        for q,a,h,e,cap,den,length in b['quadratic_arcs']:
            if q>4096 and q%257!=1:
                continue
            weights=[(x*x)%q-(x*x+2*x)%q for x in range(q)]
            errors+=int((min(weights),max(weights),sum(weights[(b['first_s']+j)%q] for j in range(length)))
                        !=(a,h,e) or sum(weights)!=0)
            saw_fixture+=1
        errors+=int(all_events!=b['odd_prime_power_events'])
        for (count,checksum),r in zip(vals,b['shells']):
            errors+=int(count!=r['prime_count'] or checksum!=r['mask_sha256'])
            errors+=int(r['T']-r['S_A']-r['S_B']+max(r['P_dense'],r['P_clip'])>count)
            lo,hi=r['bounds']
            errors+=int([x for x in all_events if lo<=x[0]<=hi]!=r['odd_prime_powers'])
        counts=[v[0] for v in vals]
        errors+=int(ls(counts)!=b['LS2'] or m4(counts)!=b['M4'] or min(counts)!=b['minimum'])
        n+=len(vals)
        profile[str(b['S'])]=round(perf_counter()-t,3)
    return {'audited_shells':n,'audited_scales':len(res['bands']),'rebuild_band_seconds':state,
            'audit_band_seconds':profile,'independent_pair_fixture_shells':fixture_shells,
            'independent_sawtooth_periods':saw_fixture,'soundness_violations':errors}


if __name__=='__main__':
    run('b7_t3',build,audit,{'scales':[(10**k,24) for k in range(4,9)]+[(3*10**8,8)]},
        {'scales':[(10**4,4),(10**5,4)]})
