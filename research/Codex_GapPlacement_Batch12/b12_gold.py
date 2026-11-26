"""Grouped reflected cofactor vetoes and the frozen-slide capacity receiver."""
from b12_common import *
from b8_t1 import primes,setup
from b11_fullwave import mask
from math import factorial
MIDS=(2097153,2097154,111546646,111546648)
WHEELS=(0,7,11,13,17)
SOURCES=(5,7,11,13,17,19,23,29,31)
D4=array(np.int64)
def spec():
    for M in MIDS:yield ('MUR_v5',M,2*M,3,M-1)
    for k in (10,11,12):
        A=factorial(k)
        yield ('frozen_upper',A//2,A,A-A//12+1,A-1)
def veto_jobs(mode):
    out=[];f=native('b12_veto').veto_rows
    f.argtypes=[i64,i64,i64,U,i64,U,i64,U,i64,ctypes.c_void_p,i64,i64,I];f.restype=i64
    for label,M,E,lo,hi in spec():
        p=primes(isqrt(E)+1,mode,setup())
        cutoff=isqrt(121*M)//20
        os=p[(p>=5)&(p<=cutoff)]
        src=np.asarray(SOURCES,np.uint32)
        data=np.zeros((len(os),len(src),len(WHEELS),5),np.int64)
        if mode=='audit':
            start=(E-hi)|1;end=(E-lo)|1
            if end>E-lo:end-=2
            truth=mask(start,end,p,mode)
            ptr=ctypes.c_void_p(truth.ctypes.data)
        else:
            start=0;ptr=None;truth=[]
        v=f(E,lo,hi,p,len(p),os,len(os),src,len(src),ptr,start,len(truth),data)
        assert v>=0
        raw=data[:,:,:,:3]
        assert np.all(raw[:,:,1:,0]==raw[:,:,:1,0])
        floors=np.maximum(0,raw[:,:,:,1]-raw[:,:,:,2])
        assert np.all(floors[:,:,1:]>=floors[:,:,:-1])
        if mode=='audit':assert np.all(floors<=data[:,:,:,3])
        zero=[];details=[]
        for i,p0 in enumerate(src):
            for j,B0 in enumerate(WHEELS):
                p0=int(p0)
                active=(raw[:,i,j,0]>0);eligible=raw[:,i,j,1]>0
                fail=np.flatnonzero(eligible&(floors[:,i,j]==0))
                filter0=np.flatnonzero(active&(~eligible))
                qq=np.flatnonzero(floors[:,i,j]>0)
                fill=lambda ix:int(os[ix[0]]) if len(ix) else None
                zero.append(dict(source=p0,block=B0,first_truncation=fill(fail),first_group_empty=fill(filter0),
                                 first_positive=fill(qq),positive=len(qq),raw_rows=int(active.sum())))
                if len(fail):
                    k=int(fail[0]);details.append([int(os[k]),p0,B0,*raw[k,i,j].tolist()])
        out.append(dict(case=label,M=M,E=E,lo=lo,hi=hi,max_r=cutoff,owners=os.tolist(),
            reflected=src.tolist(),wheels=list(WHEELS),rows=blob(np.ascontiguousarray(raw.astype('<i8'))),zero=zero,
            first_rows=details,admission_visits=v,**rail(E%12)))
    return out
def slide_rows(mode):
    frozen=verified_prior(B11,'t3');prev=verified_prior(B10,'t3')
    result=[]
    lib=native('b12_veto')
    rough=lib.rough_bank;rough.argtypes=[U,i64,i64,i64,i64,B];rough.restype=None
    f=lib.frozen_caps;f.argtypes=[U,i64,U,i64,i64,i64,I,I,U,i64,I];f.restype=None
    solve=lib.knapsack;solve.argtypes=[U,i64,I,I,I,i64,I];solve.restype=None
    for r,old in zip(frozen['coupled'],prev['slides'],strict=True):
        A,z,w=old['A'],old['z'],old['width'];lo=A-w+1
        ps=primes(A//(z+1),mode,setup());owners=ps[(ps>z)&(ps<=isqrt(A))]
        n=len(owners);l=np.ones(w//2,np.uint8);rough(ps,len(ps),lo,len(l),z,l)
        allowed=(lo+2*np.flatnonzero(l)).astype(np.uint32)
        cap=np.zeros((105,n,4),np.int64);counts=np.zeros(n,np.int64);misses=counts.copy()
        f(owners,n,ps,len(ps),lo,A-1,counts,misses,allowed,len(allowed),cap)
        assert np.all(cap[:,:,1:]<=cap[:,:,:-1])
        cells=np.asarray([[g['lane']//2%105,g['Fmin'],g['Umax']] for g in r['results']],np.int64)
        nums=np.zeros((len(cells),4),np.int64)
        solve(owners,n,misses,cap,cells,len(cells),nums)
        B0=Fraction(r['Bmax']);nB,dB=B0.numerator,B0.denominator;R=r['resonance_cap'];S=1<<40
        best=[None]*4;wins=[0]*4
        for g,cols in zip(r['results'],nums.tolist(),strict=True):
            assert cols==sorted(cols,reverse=True) and cols[0]==Fraction(g['V_coupled'])*S
            F=g['Fmin'];numer=max(0,(dB-nB)*F-R*dB)**2*S
            for k,v in enumerate(cols):
                denominator=F*F*v
                if best[k] is None or numer*best[k][1]<denominator*best[k][0]:
                    best[k]=(numer,denominator)
                wins[k]+=g['number']*int(numer>nB*dB*denominator)
        safety=[ratio(a,nB*dB*b) for a,b in best]
        assert safety[0]==r['coupled_min']
        result.append(dict(N=r['N'],targets=r['targets'],blocks=[7,11,13,17],safety=safety,passes=wins,
            aggregate_caps=[int(cap[:,:,j].sum()) for j in range(4)],slots=int(counts.sum()),cells=blob(nums)))
    return result
def run(mode):return dict(veto=veto_jobs(mode),slides=slide_rows(mode))
def build():return run('native')
def audit(frozen):
    assert run('audit')==frozen
    # Reconcile the Batch 11 cubic bridge against its independently audited receipt.
    r=prior_audit(B11,'t3')
    for v in r['cubic']:assert v['F']==v['W']+v['U']
    return dict(soundness_violations=0,targets=len(frozen['veto']),veto_progression_checks=sum(r['admission_visits']//len(WHEELS) for r in frozen['veto']),
                cubic_fixtures=len(r['cubic']),slide_targets=sum(r['targets'] for r in frozen['slides']))

