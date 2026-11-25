"""H1 dense dyadic cofactor models and exact guarded sparse-edge census."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from hashlib import sha256
from math import isqrt
from time import perf_counter

import numpy as np

from b8_common import array,band_geometry,i64,ls,m4,native,root,run,SOURCE
from b8_exact_log import Q,lb,ceiling

ODDS=16_000_000
WORKERS=8
RECIP=1<<60
SCALES=[(10**j,24) for j in range(4,9)]+[(3*10**8,8)]


def setup():
    lib=native('b8_t1_kernel')
    U,B,I=[array(x) for x in (np.uint32,np.uint8,np.int64)]
    lib.edge_segment.argtypes=[i64]*6+[U,i64,B,i64,B,I,I]
    lib.edge_segment.restype=i64
    lib.ordinary_base.argtypes=[i64,U]
    lib.ordinary_base.restype=i64
    lib.native_conductors.argtypes=[i64,U,i64,U]
    lib.native_conductors.restype=i64
    lib.classical_segment.argtypes=[i64,i64,U,i64,B]
    lib.classical_segment.restype=None
    return lib


def primes(horizon,mode,lib):
    arr=np.empty(horizon//2+2,dtype=np.uint32)
    if mode=='native':
        seed=np.asarray(SOURCE(isqrt(horizon)),dtype=np.uint32)
        n=lib.native_conductors(horizon,seed,len(seed),arr)
    else:
        n=lib.ordinary_base(horizon,arr)
    return arr[:n].copy()


def plan(S,n):
    c=root((S+1)**2-1,3)
    A,B=band_geometry(c)
    first=S-n//2
    last=first+n
    assert A<=first**2+1 and last**2-1<=B
    z=isqrt(isqrt(B))
    assert (z+1)**3*(c+1)>last**2-1
    return {'S':S,'first':first,'last':last,'z':z,'c':c,'ambient':[A,B],'cap':B-A+1}


def shell(s,b,p,lib,mode,cof=None):
    start,end=s*s+1,(s+1)**2-1
    sums=np.zeros(21,np.int64)
    hist=np.zeros((20,2),np.int64)
    h=sha256()
    for a in range(start|1,end+1,2*ODDS):
        j=min(end,a+2*ODDS-1)
        mask=np.empty((j-a)//2+1,np.uint8)
        if mode=='native':
            result=lib.edge_segment(a,j,b['z'],b['c'],b['cap'],s*s,p,len(p),cof,len(cof)-1,mask,sums,hist)
            assert not result,(s,a,result)
        else:
            lib.classical_segment(a,j,p,len(p),mask)
            sums[16]+=int(mask.sum())
        h.update(np.packbits(mask).tobytes())
    if mode=='audit':
        return int(sums[16]),h.hexdigest()
    d,q=sums[:8].reshape(4,2),sums[8:16].reshape(4,2)
    pi,T,A,B,P=map(int,sums[16:])
    assert T-A-B+P==pi and int(d[:,1].sum()+q[:,1].sum())==P
    assert d[2].tolist()==hist.sum(axis=0).tolist()
    assert not np.any(d[[0,3]]) and not np.any(q[[0,3]]) and not d[1,1] and not q[1,1]
    return {'shell':s,'lo':start,'hi':end,'prime_count':pi,'mask_sha256':h.hexdigest(),
            'T':T,'A':A,'B':B,'P':P,'dense_regimes':d.tolist(),'sparse_regimes':q.tolist(),
            'dyadic_raw_rough':hist.tolist()}


def rs_band(K):
    a,b=K-1,2*K-1
    assert a>=17
    log_a=lb(a)[0];log_b=lb(b)[1]
    L=b*Q//log_b+1
    U=ceiling(125506*a*Q,100000*log_a)-1
    guaranteed=max(0,L-U)
    odd=(b+1)//2-(a+1)//2
    return guaranteed,odd


def recips(p,prefix,pp,q,F,G):
    if F>G:return 0,0,0
    x=np.maximum(q,np.searchsorted(p,np.uint64(F-1)//pp,'right'))
    y=np.maximum(x,np.searchsorted(p,np.uint64(G)//pp,'right'))
    n=y.astype(np.uint64)-x
    v=prefix[y]-prefix[x]
    return int(n.sum()),int((v//pp).sum()),int(((v+n+pp-1)//pp).sum())


def mult(b,row,K,p,pre,mid,q):
    l,h=row['lo'],row['hi']+1
    lo=max(1,ceiling(l+1,2*K));hi=min(b['cap'],(h-1)//K)
    cuts=sorted({lo,hi+1,*[x for x in (ceiling(h,2*K),ceiling(l,K)) if lo<x<=hi]})
    total=[0,0];support=0
    if lo>hi:return total,support
    for a,c in zip(cuts,cuts[1:]):
        top0,top1=(0,h) if 2*K*a>=h else (2*K,0)
        bot0,bot1=(K,0) if K*a>=l else (0,l)
        A,B=top0-bot0,top1-bot1
        assert A*a+B>0 and A*(c-1)+B>0
        n,x,y=recips(p,pre,mid,q,a,c-1)
        v=(x,y) if B>=0 else (y,x)
        support+=n
        for j in (0,1):total[j]+=A*n*RECIP+B*v[j]
    return total,support


def primes_powers(p,a,b):
    out=[]
    for q0 in p:
        q=int(q0);x=q**3
        if x>b:break
        k=3
        while x<=b:
            if x>=a:out.append([x,q,k])
            k+=2;x*=q*q
    return sorted(out)


def record_bands(rows,b,p,pre,table):
    z,c=b['z'],b['c']
    q=int(np.searchsorted(p,c,'right'))
    mid=p[int(np.searchsorted(p,z,'right')):q]
    assert (b['cap']//int(mid[0]))**2<=rows[0]['lo']
    assert int(mid[0])*int(p[q])>max(r['hi']-r['lo']+1 for r in rows)
    event=primes_powers(p,rows[0]['lo'],rows[-1]['hi'])
    b['odd_proper_powers']=event
    overs=bandovers=0
    for r in rows:
        r['cofactor_bands']=[]
        hit_model=Fraction()
        for i,(N,P) in enumerate(r.pop('dyadic_raw_rough')):
            K=(z+1)<<i
            if K>(r['hi']//(int(mid[0])*int(p[q]))):break
            G,a=rs_band(K)
            rho=Fraction(G,a)
            basis,nn=mult(b,r,K,p,pre,mid,q)
            if not N and not nn:continue
            hit=N*rho
            proj=[rho*Fraction(v,2*RECIP) for v in basis]
            positive=P-hit
            phase=[hit-proj[1],hit-proj[0]]
            bandovers+=positive<0
            hit_model+=hit
            rr={'K':K,'N_dense':N,'P_dense':P,'rho_RS':str(rho),'pi_interval_floor':G,
                'odd_count':a,'candidate_pairs':nn,'C_hit':str(hit),'C_mult':list(map(str,proj)),
                'P_minus_C_hit':str(positive),'C_hit_minus_C_mult':list(map(str,phase))}
            r['cofactor_bands'].append(rr)
            table.append({'experiment':'B8-T1-cofactor-band','S':b['S'],'shell':r['shell'],
                         **{k:v for k,v in rr.items() if not isinstance(v,list)},
                         'C_mult_lo':str(proj[0]),'C_mult_hi':str(proj[1]),
                         'phase_lo':str(phase[0]),'phase_hi':str(phase[1])})
        dense=sum(x[1] for x in r['dense_regimes'])
        sparse=sum(x[1] for x in r['sparse_regimes'])
        overs+=hit_model>dense
        # Budget selected by low-cofactor arithmetic. The conservative
        # integer model is eligible only after a cofactor-count check.
        guard=max(0,min(dense,hit_model.numerator//hit_model.denominator))
        base=r['T']-r['A']-r['B']
        r['dense_RS_model']=str(hit_model)
        r['dense_checked_credit']=guard
        r['dense_exact_credit']=dense
        r['sparse_exact_regime1']=r['sparse_regimes'][0][1]
        r['sparse_cofactor_credit']=r['sparse_regimes'][2][1]
        r['H1_RS_plus_sparse_floor']=max(0,base+guard+sparse)
        r['H1_exact_cofactor_floor']=base+dense+sparse
        assert r['H1_exact_cofactor_floor']==r['prime_count']
        assert isqrt(r['lo']-1)==isqrt(r['hi'])==r['shell']
        r['sqrt_anchor_ratio']=1
        table.append({'experiment':'B8-T1-shell','S':b['S'],
            **{k:v for k,v in r.items() if isinstance(v,(int,str))},
            'floor_ratio':str(Fraction(r['H1_RS_plus_sparse_floor'],r['prime_count']))})
        for x in ('dense','sparse'):
            for i,(N,P) in enumerate(r[f'{x}_regimes'],1):
                table.append({'experiment':'B8-T1-regime','S':b['S'],'shell':r['shell'],'edge_bank':x,
                              'regime':i,'N':N,'P_edge':P})
    total=sum(r['prime_count'] for r in rows)
    for x in ('dense','sparse'):
        b[x+'_regimes']=np.sum([r[x+'_regimes'] for r in rows],axis=0).tolist()
    band_hits=[Fraction(r['dense_RS_model']) for r in rows]
    b.update({'prime_count':total,'RS_shell_overshoots':overs,'RS_band_overshoots':bandovers,
        'dense_RS_model':str(sum(band_hits)),'RS_plus_sparse_ratio':str(Fraction(sum(x['H1_RS_plus_sparse_floor'] for x in rows),total)),
        'prime_M4':m4([r['prime_count'] for r in rows]),'prime_LS2':ls([r['prime_count'] for r in rows]),
        'exact_cofactor_ratio':'1','shells':rows})
    table.append({'experiment':'B8-T1-scale','S':b['S'],
                  **{k:v for k,v in b.items() if isinstance(v,(int,str))}})


def build(cfg,cust):
    base=[plan(S,n) for S,n in cfg['scales']]
    lib=setup()
    p=primes(base[-1]['last'],'native',lib)
    dp=[]
    for b in base:
        lo,hi=int(np.searchsorted(p,b['z'],'right')),int(np.searchsorted(p,b['c'],'right'))
        dp.append((b['last']**2-1)//(int(p[lo])*int(p[hi])))
    horizon=max(dp)
    assert horizon<=int(p[-1])
    co=np.zeros(horizon+1,np.uint8);co[p[:np.searchsorted(p,horizon,'right')]]=1
    rows=[];times={}
    for b in base:
        t=perf_counter()
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            rr=list(pool.map(lambda s:shell(s,b,p,lib,'native',co),range(b['first'],b['last'])))
        end=int(np.searchsorted(p,b['last'],'right'))
        data=p[:end].astype(np.uint64)
        pp=np.zeros(len(data)+1,np.uint64);np.cumsum(np.uint64(RECIP)//data,out=pp[1:])
        record_bands(rr,b,data,pp,rows)
        times[str(b['S'])]=round(perf_counter()-t,3)
        print('H1 edge budget',b['S'],b['prime_count'],b['RS_shell_overshoots'],b['RS_band_overshoots'],times[str(b['S'])],flush=True)
    return {'cofactor_horizon':horizon,'cofactor_sha256':sha256(memoryview(co)).hexdigest(),
            'conductor_sha256':sha256(memoryview(p)).hexdigest(),'bands':base},rows,times


def quotient_fixture(p,co,r,b):
    a=r['lo']|1
    h=r['hi']
    m0=int(np.searchsorted(p,b['z'],'right'))
    m1=int(np.searchsorted(p,b['c'],'right'))
    m2=int(np.searchsorted(p,isqrt(h),'right'))
    dense=[[0,0] for i in range(4)]
    sparse=[[0,0] for i in range(4)]
    for P in p[m0:m1].tolist():
        for q in p[m1:m2].tolist():
            v=P*q
            onset=max(a,q*q)
            off=ceiling(onset,v)
            off+=off%2==0
            if off*v>h:
                continue
            assert (off+2)*v>h
            k=off
            regime=(k>1)+(k>b['z'])+(k>=(b['z']+1)**2)
            bank=dense if v<=b['cap'] else sparse
            bank[regime][0]+=1
            bank[regime][1]+=int(k==1 or (regime==2 and co[k]))
    return dense,sparse


def audit(cfg,res,state):
    lib=setup()
    p=primes(res['bands'][-1]['last'],'audit',lib)
    co=np.zeros(res['cofactor_horizon']+1,np.uint8)
    co[p[:np.searchsorted(p,len(co)-1,'right')]]=1
    errors=int(sha256(memoryview(p)).hexdigest()!=res['conductor_sha256'])
    errors+=int(sha256(memoryview(co)).hexdigest()!=res['cofactor_sha256'])
    n=fixtures=0
    for b in res['bands']:
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            a=list(pool.map(lambda r:shell(r['shell'],b,p,lib,'audit'),b['shells']))
        for (count,digest),r in zip(a,b['shells']):
            errors+=int(count!=r['prime_count'] or digest!=r['mask_sha256'])
            errors+=int(not (r['H1_RS_plus_sparse_floor']<=r['H1_exact_cofactor_floor']==count))
        if b['S']<=10**5:
            for r in b['shells'][:3]:
                errors+=int(quotient_fixture(p,co,r,b)!=(r['dense_regimes'],r['sparse_regimes']))
                fixtures+=1
        n+=len(a)
    return {'verified_shells':n,'independent_sparse_dense_quotient_fixtures':fixtures,'rebuild_band_seconds':state,'soundness_violations':errors}


if __name__=='__main__':
    run('b8_t1',build,audit,{'scales':SCALES},{'scales':[(10**4,4),(10**5,4)]})
