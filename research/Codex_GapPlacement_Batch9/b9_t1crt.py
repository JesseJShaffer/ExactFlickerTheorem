"""All-rung signed tails, certified winners and exact rational winning ratios."""
from b9_common import *
from b9_t1a import geometry,frame
from b8_crt import centers
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
from math import prod
from fractions import Fraction as Fr
from b9_t1b import sums

def divisors(span,primes,cuts):
    rows=[(1,1,0)]
    # Squarefree expansion of prod(1+[q|a-b]/(q-2)).
    for q in primes:
        group=int(np.searchsorted(cuts,q))
        ext=[(d*q,den*(q-2),group) for d,den,_ in rows if d<=span//q]
        rows+=ext
    return [np.ascontiguousarray(x,dtype=np.uint32) for x in zip(*sorted(rows))]

@functools.lru_cache(None)
def correlation_kernel():
    U=array(np.uint32);Z=array(np.uint64)
    return ctypes.CFUNCTYPE(i64,array(np.int64),i64,i64,U,U,U,i64,i64,i64,U,Z)(('moments',native('b9_correlation')))

def correlation(bank,phase,u,divs,ng,precise):
    a=bank[(bank%11!=u)]
    step=6 if phase%3 else 2
    fn=correlation_kernel()
    nd=len(divs[0])
    counts=np.zeros((nd,2) if precise else (0,2),np.uint32)
    out=np.zeros((ng,4),np.uint64)
    assert fn(a,len(a),step,*divs,nd,ng,int(precise),counts,out)==0
    return len(a),[(int(l)+(int(lh)<<64),int(h)+(int(hh)<<64)) for l,lh,h,hh in out],counts

def bounds(weights,cell,p=11):
    # Each weight is integral in a common denominator before ratios are formed.
    c,clipped,counts=cell
    J=sum(counts)
    den=weights[0][2]
    assert all(d==den for _,_,d in weights)
    main=[J*sum(v[i] for v in weights) for i in (0,1)]
    obs=[p*sum(n*v[i] for n,v in zip(counts,weights)) for i in (0,1)]
    tail=[clipped*p*den-obs[1],clipped*p*den-obs[0]]
    assert main[0]>0
    return [Fr(max(0,tail[0],-tail[1]),main[1]),Fr(max(abs(t) for t in tail),main[0])],(1 if tail[0]>0 else -1 if tail[1]<0 else 0)

def weight(m,D,P,Q,c,l,h,scale):
    # Centered conditional second moment, in common denominator Q*scale.
    common=scale*(m*D*(1-2*c)+c*c*Q)
    return common+2*P*l,common+2*P*h,scale*Q

def build(gs=None):
    res=[]
    for N,group in groupby(geometry() if gs is None else gs,key=lambda g:g[0]):
        frames=[];bank=None
        for g in group:
            meta,E,O,bank=frame(g,'native')
            frames.append((meta,O))
        cuts=sorted(set(x['z'] for x,_ in frames))
        ps=[int(p) for p in conductors(cuts[-1],'native') if p>11]
        divs=divisors((int(bank[-1])-int(bank[0]))//2,ps,cuts)
        products=[(prod(q-1 for q in ps if q<=z),prod(q-2 for q in ps if q<=z),prod(q for q in ps if q<=z)) for z in cuts]
        nested={}
        for meta,O in frames:
            for j in range(210):
                seq=O[j::210];E0=int(seq[0,0]);c=centers(seq[:,8])
                counts=np.bincount(seq[:,0]%11,minlength=11).tolist()
                cell=(c,sum((int(x)-c)**2 for x in seq[:,8]),counts)
                nested.setdefault(E0%105,[]).append((meta['rung'],E0,cuts.index(meta['z']),cell))
        def bank_for(phase):
            a=bank
            for q in (3,5,7):a=a[(a-phase)%q!=0]
            return a
        def one(phase):
            a=bank_for(phase)
            result=[correlation(a,phase,u,divs,len(cuts),False) for u in range(11)]
            bounded=[]
            for i,e,k,cell in nested[phase]:
                weights=[weight(m,*products[k],cell[0],*v[k],1<<56) for m,v,_ in result]
                R,sign=bounds(weights,cell)
                assert sign,(N,i,e)
                bounded.append((i,e,R,sign))
            return bounded
        with ThreadPoolExecutor(6) as pool:
            allcells=[row for subgroup in pool.map(one,range(105)) for row in subgroup]
        for meta,O in frames:
            i=meta['rung'];rows=[r for r in allcells if r[0]==i]
            best=max(r[2][0] for r in rows)
            candidates=[r for r in rows if r[2][1]>=best]
            exact=[]
            for _,e,interval,sgn in candidates:
                phase=e%105
                _,_,k,cell=next(x for x in nested[phase] if x[:2]==(i,e))
                a=bank_for(phase);ww=[]
                for u in range(11):
                    m,v,hits=correlation(a,phase,u,divs,len(cuts),True)
                    mask=(divs[2]<=k)&np.any(hits!=0,axis=1)
                    pairs=sums(Fr(int(l)+(int(h)<<32),int(d)) for (l,h),d in zip(hits[mask],divs[1][mask]))
                    d,p,q=products[k]
                    ww.append(Fr(m*d*(1-2*cell[0])+q*cell[0]**2,q)+Fr(2*p,q)*pairs)
                main=sum(cell[2])*sum(ww)/11
                tail=cell[1]-sum(n*w for n,w in zip(cell[2],ww))
                r=abs(tail)/main
                assert interval[0]<=r<=interval[1]
                exact.append((r,e,tail,main))
            win=max(x[0] for x in exact)
            res.append(dict(N=N,rung=i,H=meta['H'],winner_E0=[e for r,e,_,_ in exact if r==win],
                            worst_exact=str(win),exact_candidates=[dict(E0=e,tail=str(t),main=str(m),ratio=str(r)) for r,e,t,m in exact],
                            signs=[[e,sgn] for _,e,_,sgn in sorted(rows)],
                            # Short outward intervals certify the winning cell without storing large repeated denominators.
                            nonwinner_ratio_ceiling_1e12=max(((-(-rr[1].numerator*10**12//rr[1].denominator)) for _,e,rr,_ in rows if e not in [y[1] for y in exact]),default=0)))
        print('rational CRT',N,len(frames),flush=True)
    return res
def audit(data,gs=None,base=None):
    checked=0;cross=0
    if base is None:base=json.loads((ROOT/'t1a_prospective.json').read_bytes())
    for g,r,prior in zip(geometry() if gs is None else gs,data,base,strict=True):
        meta,E,O,bank=frame(g,'audit')
        assert r['H']==meta['H'] and len(r['signs'])==210
        signs=dict(r['signs']);certified=[]
        for cell in prior['cells']:
            lo,hi=cell['signed_tail']
            if hi<=0:assert signs[cell['E0']]==-1
            if lo>0:assert signs[cell['E0']]==1
            if prior['method']=='GMP80':
                assert hi<=0 or lo>0
                cross+=1
            certified.append(list(map(Fr,cell['abs_tail_over_main'])))
        assert max(x[0] for x in certified)<=Fr(r['worst_exact'])<=max(x[1] for x in certified)
        for x in r['exact_candidates']:
            e=x['E0'];seq=O[(e-int(E[0]))//2::210];c=centers(seq[:,8])
            assert c-isqrt(sum((int(w)-c)**2 for w in seq[:,6]))<=int(seq[:,6].min())
            assert abs(Fr(x['tail']))/Fr(x['main'])==Fr(x['ratio'])
            checked+=1
    return dict(soundness_violations=0,exact_extremal_candidates=checked,GMP80_crosschecks=cross,segmented_frame_targets=2520*len(data))
from math import isqrt
