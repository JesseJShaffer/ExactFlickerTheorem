"""Twenty-four matched whole shells per scale, with independent segmented replay."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from hashlib import sha256
from math import isqrt

import numpy as np

from b4_common import SOURCE, array, band_geometry, cube_root, i64, ls, m4, native, run

ODDS=12_500_000
WORKERS=8


def kernel():
    lib=native('b4_t2_kernel')
    u=array(np.uint32); b=array(np.uint8); i=array(np.int64)
    lib.h1_segment.argtypes=[i64]*6+[u,i64,b,i]
    lib.h1_segment.restype=i64
    lib.ordinary_base.argtypes=[i64,u]
    lib.ordinary_base.restype=i64
    lib.classical_segment.argtypes=[i64,i64,u,i64,b]
    lib.classical_segment.restype=None
    return lib


def layout(S,n):
    c=cube_root((S+1)**2-1)
    lo,hi=band_geometry(c)
    left=S-n//2
    right=left+n
    assert lo<=left*left+1 and right*right-1<=hi
    return {'S':S,'c':c,'z':isqrt(isqrt(hi)),'first_s':left,'stop_s':right,
            'ambient':[lo,hi],'clip':[left*left+1,right*right-1]}


def prime_powers(primes,lo,hi):
    events=[]
    for item in primes:
        p=int(item)
        first=p**3
        if first>hi:
            break
        k,step=3,p*p
        while first<=hi:
            if first>=lo: events.append([first,p,k])
            first*=step; k+=2
    return sorted(events)


def shell(lib,primes,s,x,mode):
    left,right=s*s+1,(s+1)**2-1
    begin=left|1
    h=sha256()
    counts=np.zeros(6,dtype=np.int64)
    for lo in range(begin,right+1,2*ODDS):
        hi=min(right,lo+2*ODDS-1)
        v=np.empty((hi-lo)//2+1,dtype=np.uint8)
        if mode=='native':
            k=lib.h1_segment(lo,hi,x['z'],x['c'],
                x['clip'][1]-x['clip'][0]+1,x['ambient'][1]-x['ambient'][0]+1,
                primes,len(primes),v,counts)
            if k: raise ArithmeticError(f'H1 guard case {k} at {lo}–{hi}')
        else:
            lib.classical_segment(lo,hi,primes,len(primes),v)
            counts[0]+=int(v.sum())
        h.update(np.packbits(v).tobytes())
    n,z_mass,strikes,edge,dense,amb=map(int,counts)
    if mode=='audit': return n,h.hexdigest()
    assert n==z_mass-strikes+edge and dense<=amb<=edge
    return {'shell':s,'bounds':[left,right],'count':n,'mask_sha256':h.hexdigest(),
            'rough':z_mass,'strikes':strikes,'pair_mass':edge,'clip_dense_mass':dense,'ambient_dense_mass':amb,
            'clip_floor':z_mass-strikes+dense,'ambient_floor':z_mass-strikes+amb,'sqrt_anchor_ratio':1}


def build(config,cust):
    frames=[layout(S,config['shells']) for S in config['centers']]
    lim=isqrt(frames[-1]['clip'][1])
    p=np.asarray(SOURCE(lim),dtype=np.uint32)
    lib=kernel()
    rows=[]
    for x in frames:
        lo,hi=x['clip']
        events=prime_powers(p,lo,hi)
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            shells=list(pool.map(lambda s:shell(lib,p,s,x,'native'),range(x['first_s'],x['stop_s'])))
        for item in shells:
            j,k=item['bounds']
            assert isqrt(j-1)==isqrt(k)==item['shell']
            item['odd_prime_powers']=[event for event in events if j<=event[0]<=k]
        counts=[r['count'] for r in shells]
        total=sum(counts)
        x.update({'shells':shells,'total':total,'minimum':min(counts),'LS2':ls(counts),'M4':m4(counts),
                  'LS2_over_min':str(Fraction(ls(counts),min(counts))),
                  'M4_over_min':str(Fraction(m4(counts),min(counts))),
                  'clip_floor_over_exact':str(Fraction(sum(r['clip_floor'] for r in shells),total)),
                  'ambient_floor_over_exact':str(Fraction(sum(r['ambient_floor'] for r in shells),total)),
                  'odd_prime_powers':sum(len(r['odd_prime_powers']) for r in shells)})
        rows.append({'experiment':'B4-T2-band',**{k:v for k,v in x.items() if k!='shells'}})
        rows.extend({'experiment':'B4-T2-shell','S':x['S'],**{k:v for k,v in s.items() if k!='mask_sha256'}}
                    for s in shells)
        print('Legendre',x['S'],x['minimum'],x['M4'],x['ambient_floor_over_exact'],flush=True)
    return {'native_conductors':len(p),'segment_odd_slots':ODDS,'bands':frames},rows,None


def audit(config,result,state):
    lib=kernel()
    lim=isqrt(result['bands'][-1]['clip'][1])
    buf=np.empty(lim//2+2,dtype=np.uint32)
    count=lib.ordinary_base(lim,buf)
    p=buf[:count].copy()
    del buf
    violations=int(count!=result['native_conductors'])
    checked=0
    for x in result['bands']:
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            truths=list(pool.map(lambda s:shell(lib,p,s,x,'audit'),range(x['first_s'],x['stop_s'])))
        counts=[]
        for (n,digest),r in zip(truths,x['shells']):
            violations+=int(digest!=r['mask_sha256'] or n!=r['count'] or max(r['clip_floor'],r['ambient_floor'])>n)
            lo,hi=r['bounds']
            violations+=int(prime_powers(p,lo,hi)!=r['odd_prime_powers'])
            counts.append(n)
        checked+=len(counts)
        violations+=int(min(counts)!=x['minimum'] or ls(counts)!=x['LS2'] or m4(counts)!=x['M4'])
    return {'audited_whole_shells':checked,'audited_scale_count':len(result['bands']),
            'audited_physical_shell_width':sum(sum(r['bounds'][1]-r['bounds'][0]+1 for r in x['shells'])
                                               for x in result['bands']),
            'soundness_violations':violations}


if __name__=='__main__':
    run('b4_t2',build,audit,{'centers':[10**k for k in range(4,9)],'shells':24},
        {'centers':[10**4,10**5],'shells':4})
