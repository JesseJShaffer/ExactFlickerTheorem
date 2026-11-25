"""Canonical valuations and evolving donor-conditioned LPF energy profiles."""
from b9_common import *
from b8_species import SCALES
from b8_goldbach import targets,interval_ca
from b9_t1a import shape,DELTA
from math import isqrt,factorial
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr
import base64,zlib

Q=1<<44
@functools.lru_cache(None)
def kernel():
    lib=native('b9_species');U,B,I,J=[array(x) for x in (np.uint32,np.uint8,np.int64,np.int32)]
    lib.classify.argtypes=[i64,i64,U,i64,i64,B,U,B,B,I,I];lib.classify.restype=i64
    lib.profile.argtypes=[i64,i64,U,B,B,I,i64,U,i64,i64,J,I,I];lib.profile.restype=i64
    return lib

def field(lo,hi,mode):
    p=conductors(isqrt(hi),mode)
    truth=interval_ca(lo,hi,mode)[1] if mode=='audit' else np.empty(0,np.uint8)
    n=(hi-lo)//2+1
    low=np.zeros(n,np.uint32);cls=np.zeros(n,np.uint8);raw=np.zeros(n,np.uint8)
    gp=np.zeros(n,np.int64);ranks=np.zeros((4,20,20),np.int64)
    assert kernel().classify(lo,hi,p,len(p),int(mode=='audit'),truth,low,cls,raw,gp,ranks)==0
    sig=digest(low,gp,cls,raw)
    return low,cls,raw,dict(lo=lo,hi=hi,owner_species_sha256=sig,ranks=packed(ranks)),truth

def sums(f):
    f=list(f)
    while len(f)>1:f=[f[j]+f[j+1] if j+1<len(f) else f[j] for j in range(0,len(f),2)]
    return f[0] if f else Fr(0)

def exact_values(E,F,res,p,prof):
    """Exact reduced evaluations from the per-conductor receipt (any cell)."""
    terms=[[] for j in range(4)]
    for p0,(diff,l,s,e) in zip(p,prof):
        q=int(p0);n=F+int(diff)
        if E%q==0 or n==0:continue
        terms[0].append(Fr(n,F*(q-1)))
        for t,h in enumerate((int(l),int(l)+int(s),int(l)+int(s)+int(e)),1):
            terms[t].append(Fr(max(0,h*(q-1)-n)**2,F*n*(q-1)))
    B,L,S,V=map(sums,terms);g=1-Fr(res,F)-B
    return {'safety':str(g*g/(B*V)) if g>0 and B*V else None,
            'newton_share':str((S-L)/V) if V else None,
            'squarefree_share':str((L+V-S)/V) if V else None}

def encoded_profile(x):
    # Most entries share an eligibility count and zero strikes. Column planes compress independently.
    return base64.b64encode(zlib.compress(np.ascontiguousarray(x.T,dtype='<i4').tobytes(),1)).decode()
def profile_values(item,k):
    rec=item['cuts'][str(k)];E=item['E'];z=rec['z']
    p=conductors(isqrt(E),'native');p=p[p>z]
    prof=np.frombuffer(zlib.decompress(base64.b64decode(rec['profile_i32le'])),dtype='<i4').reshape(4,-1).T
    return exact_values(E,rec['F'],rec['resonant'],p,prof)

def target(E,lo,fields,p,donor,bank,domain,mode,detail=True):
    low,cls,raw,_,truth=fields
    lower,last=domain
    don=donor[:donor.searchsorted(last,'right')]
    sel=slice((E-last-lo)//2,(E-lower-lo)//2+1)
    up=int(np.count_nonzero(truth[sel])) if mode=='audit' else int((low[sel]==0).sum())
    t={'E':E,**rail(E%12),'domain':domain,'cuts':{}}
    for k in ((3,4,5) if detail else (3,)):
        z=root(E,k);ps=p[(p>z)&(p<=isqrt(E))]
        pr=np.zeros((len(ps),4),np.int32);s=np.zeros(10,np.int64);m=np.zeros(8,np.int64)
        assert kernel().profile(E,lo,low,cls,raw,don,len(don),ps,len(ps),z,pr,s,m)==0
        w,l,n,e,ch,U,P2,P3,res,F=map(int,s)
        win=(last-lower)//2+1
        assert len(don)==w+l+n+e and F==w+int(pr[:,1:].sum())
        t.update(OMC=[win,len(don),up,len(don)-w,win-len(don)-up+w,w,ch],K=l+e,N=n)
        if not detail:continue
        rec=dict(z=z,F=F,resonant=res,raw_U=U,raw_P2=P2,raw_P3=P3,
                 valuation_hits=list(map(int,pr[:,1:].sum(axis=0))),profile_i32le=encoded_profile(pr),
                 moment_intervals=m.reshape(4,2).tolist())
        blo,bhi,llo,lhi,slo,shi,vlo,vhi=map(int,m)
        glo=Fr(F-res,F)-Fr(bhi,Q);ghi=Fr(F-res,F)-Fr(blo,Q)
        rec['gap_positive']=glo>0
        rec['safety_interval']=[str(max(Fr(0),glo)**2*Q**2/(bhi*vhi)),str(max(Fr(0),ghi)**2*Q**2/(blo*vlo))] if blo*vlo else None
        rec['newton_interval']=[ratio(max(0,slo-lhi),vhi),str(min(Fr(1),Fr(max(0,shi-llo),vlo)))] if vlo else None
        if bank=='half':rec['exact']=exact_values(E,F,res,ps,pr)
        t['cuts'][str(k)]=rec
    return t

def steps(points,starts):
    group={r['E']:r for r in points}
    rows=[]
    for h in (12,420):
        for first in starts:
            if first+h not in group:continue
            a=group[first];b=group[first+h]
            dw=b['OMC'][5]-a['OMC'][5];dd=b['OMC'][1]-a['OMC'][1]
            dk=b['K']-a['K'];dn=b['N']-a['N']
            assert dw==dd-dk-dn
            rows.append([first,h,dw*dw,dd*dw,-dk*dw,-dn*dw])
    return packed(np.asarray(rows,np.int64).reshape(-1,6))

def build(mode='native'):
    out=[]
    for scale in SCALES:
        base=[e for _,e in targets([scale])]
        ext=sorted(set(base)|{e+h for e in base for h in (12,420)})
        hi=max(ext)-5;lo=3
        fields=field(lo,hi,mode); p=conductors(isqrt(hi+5),mode)
        half=max(ext)//2; l=5
        upper=(half-1)|1
        sl=slice((l-lo)//2,(upper-lo)//2+1)
        valid=(fields[0][sl]==0) if mode=='native' else fields[4][sl]
        don=l+2*np.flatnonzero(valid)
        rows=[target(E,lo,fields,p,don,'half',[l,(E//2-1)|1],mode,E in base) for E in ext]
        out.append(dict(kind='half',scale=scale,physical_field=fields[3],rows=rows,steps=steps(rows,base)))
        del fields,valid
        print('valuation half',mode,scale,flush=True)
    for N in (11,12,13):
        A,V,L,R=shape(N,DELTA)
        es=list(range(A+2,A+DELTA+1,2));lo=es[0]-R;hi=es[-1]-L
        fields=field(lo,hi,mode); p=conductors(isqrt(es[-1]),mode)
        lower=field(L,R,mode)
        don=L+2*np.flatnonzero((lower[0]==0) if mode=='native' else lower[4])
        # Upper PA prefix makes the full six-cardinality ledger affordable per target.
        def one(E):return target(E,lo,fields,p,don,'anchor',[L,R],mode)
        with ThreadPoolExecutor(6) as pool:rows=list(pool.map(one,es))
        out.append(dict(kind='anchor',scale=N,physical_field=fields[3],lower_field=lower[3],rows=rows,steps=steps(rows,es)))
        print('valuation anchor',mode,N,flush=True)
    return out
def audit(data):
    # Reclassify in reverse conductor order and use classical masks on both arms.
    import gc
    actual=build('audit')
    assert data==actual
    return dict(soundness_violations=0,full_half_primary=42,anchored_targets=3*2520,
                additional_half_step_endpoints=84,cutoffs=[3,4,5])
