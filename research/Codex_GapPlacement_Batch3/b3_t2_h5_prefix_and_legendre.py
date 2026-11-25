"""H5 ordered clip replay and high-shell H1/GRH14 certificates."""
from concurrent.futures import ThreadPoolExecutor
from ctypes import c_int, c_int64, c_uint32
from hashlib import sha256
from math import gcd, isqrt
from fractions import Fraction

import numpy as np

from b3_common import CARRIERS, SOURCE, array_type, band_geometry, cube_root, ls, m4, native, run, slab_field


def kernel():
    lib=native('b3_t2_kernel')
    u=array_type(np.uint32)
    b=array_type(np.uint8)
    i=array_type(np.int64)
    lib.legendre_h1.argtypes=[c_int64]*6+[u,c_int64,b,i]
    lib.legendre_h1.restype=c_int
    lib.eratosthenes_base.argtypes=[c_uint32,u]
    lib.eratosthenes_base.restype=c_int64
    lib.independent_odd.argtypes=[c_int64,c_int64,u,c_int64,b]
    lib.independent_odd.restype=None
    return lib


def digest(bits):
    return sha256(np.packbits(bits).tobytes()).hexdigest()


def parts(field):
    return [digest(field[i:i+4_000_000]) for i in range(0,len(field),4_000_000)]


def first_incidence(ix, widths, firsts, start, stride, mask):
    # Quotient phases on 30030. Earlier candidates with an empty open
    # interior fit exactly between two successive occupied rail ticks.
    period=30030//gcd(30030,stride)
    coord=start+stride*np.arange(period,dtype=np.int64)
    wheel=np.gcd(coord,30030)==1
    def count(pref,s,e):
        n=int(pref[-1])
        return (e//period-s//period)*n+pref[e%period]-pref[s%period]
    candidates=0; remains=0; fully=0
    per_width=[]
    for width,j in zip(widths,firsts):
        w=int(width)
        stop=int(ix[j])
        legal=wheel & np.roll(wheel,-w)
        pref=np.empty(period+1,dtype=np.int32)
        pref[0]=0
        np.cumsum(legal,out=pref[1:])
        n=int(count(pref,0,stop))
        # Small prime self-headers supplement wheel representatives.
        small=[]
        for k in range(max(0,(13-start)//stride+1)):
            if k>=stop or legal[k%period]: continue
            left=start+k*stride
            right=left+w*stride
            lo=wheel[k%period] or (left<=13 and mask[k])
            up=wheel[(k+w)%period] or (right<=13 and mask[k+w])
            if lo and up:
                n+=1; small.append(k)
        A=np.empty(j+1,dtype=np.int32)
        A[0]=0
        A[1:]=ix[:j]
        B=ix[:j+1]
        keep=A<=np.minimum(B-w,stop-1)
        a=A[keep]
        e=np.minimum(B[keep]-w,stop-1)+1
        # The virtual prefix has no duplicate window because its right end is the first hit.
        left=int(np.sum(count(pref,a,e),dtype=np.int64))
        for k in small:
            nxt=ix[np.searchsorted(ix,k,side='right')]
            left+=int(nxt>=k+w)
        # Both guarded endpoints can survive only at an actual successive pair.
        false=int(np.count_nonzero((ix[1:j+1]-ix[:j])==w))
        candidates+=n; remains+=left; fully+=false
        per_width.append([w*stride,start+stride*stop,start+stride*(stop+w),n,left,false])
    return candidates,remains,fully,per_width


def metrics(field,seams,X):
    summary=[]
    for name,stride,r in CARRIERS:
        start=3+(r-3)%stride
        mask=field[(start-3)//2::stride//2]
        ix=np.flatnonzero(mask).astype(np.int32)
        widths=np.diff(ix)
        seam_ix=(np.asarray(seams,dtype=np.int64)-start+stride-1)//stride
        j=np.searchsorted(ix,seam_ix,side='left')-1
        good=(j>=0)&(j<len(widths))
        j=np.unique(j[good][ix[j[good]+1]>=seam_ix[good]])
        cross=int(widths[j].max(initial=0))
        local=widths.copy()
        local[j]=0
        unique, first=np.unique(widths,return_index=True)
        q=int(widths.argmax())
        candidate,remainder,fully,fi=first_incidence(ix,unique,first,start,stride,mask)
        summary.append({'experiment':'B3-T2-prefix','carrier':name,'prefix':X,'seams':len(seams),
                'prime_sites':len(ix),'crossing_gaps':len(j),'crossing_max':cross*stride,
                'interior_max':int(local.max())*stride,'exact_max':int(widths[q])*stride,
                'first_max_pair':[int(start+stride*ix[q]),int(start+stride*ix[q+1])],
                'cap_ticks_with_boundaries':max(int(widths[q]),int(ix[0])+1,len(mask)-int(ix[-1])),
                'fi_widths':len(unique),'fi_earlier_wheel':candidate,'fi_after_interior':remainder,
                'fi_after_endpoints':fully,'first_incidence':fi})
    return summary


def empty_fixture(field,X,carrier_rows):
    goal=next(x for x in carrier_rows if x['carrier']=='R7 mod 12')
    a,b=goal['first_max_pair']
    cells=[[a,a+11],[a+12,a+23],[a+24,b-1],[b,b+11]]
    assert cells[-1][1]<=X and b-a>=36
    endpoints=[]
    prev=None
    stitched=[]
    for lo,hi in cells:
        sites=[x for x in range(lo+(7-lo)%12,hi+1,12) if field[(x-3)//2]]
        endpoints.append([sites[0],sites[-1]] if sites else None)
        if sites:
            if prev is not None: stitched.append([prev,sites[0]])
            prev=sites[-1]
    assert endpoints[1:3]==[None,None] and stitched==[[a,b]]
    return {'carrier':'R7 mod 12','clips':cells,'endpoint_options':endpoints,'crossing_pairs':stitched,'width':b-a}


def band(config,lib):
    S=config['S']
    c=cube_root((S+1)**2-1)
    lo,hi=band_geometry(c)
    z=isqrt(isqrt(hi))
    s0=S-config['shells']//2
    s1=s0+config['shells']
    assert lo<=s0*s0+1 and s1*s1-1<=hi
    clip_lo,clip_hi=s0*s0+1,s1*s1-1
    roots=np.array(SOURCE(isqrt(clip_hi)),dtype=np.uint32)
    events=[]
    for p in map(int,roots):
        k=2; x=p*p
        while x<=clip_hi:
            if x>=clip_lo: events.append((x,p,k))
            x*=p; k+=1
    events.sort()
    def one(s):
        l,h=s*s+1,(s+1)**2-1
        odd=l|1
        raw=np.empty((h-odd)//2+1,dtype=np.uint8)
        out=np.zeros(6,dtype=np.int64)
        assert lib.legendre_h1(odd,h,z,c,clip_hi-clip_lo+1,hi-lo+1,roots,len(roots),raw,out)==0
        n,rough,sw,edge,dense,dense_ambient=map(int,out)
        assert n==rough-sw+edge and dense<=dense_ambient<=edge
        p=roots[:np.searchsorted(roots,isqrt(h),side='right')].astype(np.int64)
        change=(l-1)%p-h%p
        assert np.array_equal(p*(h//p-(l-1)//p),2*s+change)
        power=[(v,q,k) for v,q,k in events if l<=v<=h]
        assert all(k%2==1 for v,q,k in power)
        return {'experiment':'B3-T2-shell','S':s,'clip':[l,h],'prime_count':n,'rough':rough,
                'raw_strikes':sw,'edge_mass':edge,'dense_clip_mass':dense,'dense_ambient_mass':dense_ambient,
                'clip_floor':rough-sw+dense,'ambient_threshold_floor':rough-sw+dense_ambient,
                'indicators_sha256':digest(raw),'sawtooth_conductors':len(p),
                'sawtooth_num_sha256':sha256(change.astype('<i8').tobytes()).hexdigest(),
                'jump':{'prime_product_count':n,'prime_product_support_sha256':digest(raw),
                        'prime_product_interval':[l,h],'square_root_factor':1,'odd_prime_powers':power}}
    with ThreadPoolExecutor(max_workers=4) as executor:
        rows=list(executor.map(one,range(s0,s1)))
    counts=[r['prime_count'] for r in rows]
    total=sum(counts)
    return {'center':S,'split':c,'z':z,'ambient_band':[lo,hi],'ambient_width':hi-lo+1,
            'clip':[clip_lo,clip_hi],'clip_width':clip_hi-clip_lo+1,'seam_square_count':s1-s0-1,
            'whole_shells':len(rows),'exact_minimum':min(counts),'LS2':ls(counts),'M4':m4(counts),
            'dense_clip_fraction':str(Fraction(sum(r['clip_floor'] for r in rows),total)),
            'dense_ambient_fraction':str(Fraction(sum(r['ambient_threshold_floor'] for r in rows),total)),
            'rows':rows}


def build(config):
    field,clips=slab_field(config['prefix'])
    seams=sorted(r[0] for r in clips if r[0]>3)
    g=metrics(field,seams,config['prefix'])
    fixture=empty_fixture(field,config['prefix'],g)
    hashes=parts(field)
    del field
    block=band(config,kernel())
    rows=[{k:v for k,v in x.items() if k!='first_incidence'} for x in g]
    rows.extend({'experiment':'B3-T2-Legendre','pivot':x['S'],'exact':x['prime_count'],
                 'dense_clip_floor':x['clip_floor'],'ambient_threshold_floor':x['ambient_threshold_floor'],
                 'edge_mass':x['edge_mass'],'odd_pow_events':len(x['jump']['odd_prime_powers'])}
                for x in block['rows'])
    return {'prefix':g,'seams':seams,'clips':clips,'prefix_sha256':hashes,'empty_fixture':fixture,
            'legendre':block},rows,None


def base(lib,hi):
    limit=isqrt(hi)
    arr=np.empty(limit+1,dtype=np.uint32)
    n=lib.eratosthenes_base(limit,arr)
    return arr[:n].copy()


def independent(lib,p,lo,hi):
    odd=lo|1
    mask=np.empty((hi-odd)//2+1,dtype=np.uint8)
    lib.independent_odd(odd,hi,p,len(p),mask)
    return mask


def audit(config,result,state):
    lib=kernel()
    X=config['prefix']
    p=base(lib,X)
    field=np.empty((X-1)//2,dtype=np.uint8)
    for lo in range(3,X+1,16_000_000):
        x=independent(lib,p,lo,min(X,lo+15_999_999))
        a=(lo-3)//2
        field[a:a+len(x)]=x
    errors=int(parts(field)!=result['prefix_sha256'])
    g=metrics(field,result['seams'],X)
    errors+=sum(x!=y or x['fi_after_endpoints']!=0 for x,y in zip(g,result['prefix']))
    errors+=int(empty_fixture(field,X,g)!=result['empty_fixture'])
    del field
    block=result['legendre']
    p=base(lib,block['clip'][1])
    lo,hi=block['clip']
    independent_powers=[]
    for q in map(int,p):
        v=q*q
        k=2
        while v<=hi:
            if v>=lo and k%2:
                independent_powers.append((v,q,k))
            v*=q
            k+=1
    exact_lists=[tuple(v) for r in block['rows'] for v in r['jump']['odd_prime_powers']]
    errors+=int(sorted(independent_powers)!=sorted(exact_lists))
    def one(r):
        lo,hi=r['clip']
        test=independent(lib,p,lo,hi)
        return (int(test.sum()),digest(test))
    with ThreadPoolExecutor(max_workers=4) as executor:
        truth=list(executor.map(one,block['rows']))
    errors+=sum(n!=r['prime_count'] or h!=r['indicators_sha256'] or max(r['clip_floor'],r['ambient_threshold_floor'])>n
                 for (n,h),r in zip(truth,block['rows']))
    values=[n for n,h in truth]
    errors+=int(min(values)!=block['exact_minimum'] or ls(values)!=block['LS2'] or m4(values)!=block['M4'])
    return {'audited_prefix':X,'audited_seams':len(result['seams']),'audited_carriers':len(g),
            'audited_first_incidence_widths':sum(x['fi_widths'] for x in g),
            'audited_whole_shells':len(values),'audited_odd_prime_power_events':len(independent_powers),'audited_empty_clips':2,'soundness_violations':errors}


if __name__=='__main__':
    run('b3_t2',build,audit,{'prefix':500_000_000,'S':10_000_000,'shells':56},
        {'prefix':250_000,'S':100_000,'shells':4})
