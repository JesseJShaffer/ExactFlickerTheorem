"""Compact co-scaled pencils. A floating eigensolver proposes a vector; integers certify it."""
from shared import *
import numpy as np
import scipy.linalg as la
import gmpy2 as gp
import weil
from horizons import entries, suffix
from balls16 import iv, I, ends
from interval18 import Box
from weil19 import definiteness
from fractions import Fraction as Q

SCALE=10**19
SHAPES=tuple(weil.SHAPES)
DS=(1,-4,12,-163)

def fixed(box):
    a,b=box.l.item().as_integer_ratio()
    c,d=box.u.item().as_integer_ratio()
    return [a*SCALE//b,-(-c*SCALE//d)]

def combine(parts, prec):
    # Endpoints are exact dyadics before directed MPFR accumulation.
    result=[]
    for upper in (False,True):
        with gp.context(precision=prec,round=gp.RoundUp if upper else gp.RoundDown):
            total=gp.mpfr(0)
            for box in parts:
                n,d=(box.u if upper else box.l).item().as_integer_ratio()
                total+=gp.mpfr(n)/d
            value=total*SCALE
            result.append(int(gp.ceil(value) if upper else gp.floor(value)))
    return result

def mincert(a,b):
    n=len(a)
    def split(col):
        center=[(x+y)//2 for x,y in col]
        return center,[max(v-x,y-v) for v,(x,y) in zip(center,col)]
    av,ar=split(a);bv,br=split(b)
    ix=np.abs(np.subtract.outer(np.arange(n),np.arange(n)))
    vals,vec=la.eigh(np.asarray(av,float)[ix]/SCALE,np.asarray(bv,float)[ix]/SCALE,
                    subset_by_index=[0,0],driver='gvx')
    v=vec[:,0];v=[round(float(x)*2**40/max(abs(vec[:,0]))) for x in v]
    cc=[(1 if j==0 else 2)*sum(x*y for x,y in zip(v,v[j:])) for j in range(n)]
    def ray(c,r):
        val=sum(x*y for x,y in zip(cc,c));err=sum(abs(x)*y for x,y in zip(cc,r))
        return [val-err,val+err]
    lo,hi=ray(bv,br); assert lo>0
    top=ray(av,ar)[1]
    upper=math.ceil(max(Q(top,lo),Q(top,hi))*SCALE)
    def test(t):
        rr=[x*SCALE+abs(t)*y for x,y in zip(ar,br)]
        prefix=[0]
        for e in rr[1:]:prefix.append(prefix[-1]+e)
        rad=rr[0]+max(prefix[i]+prefix[n-i-1] for i in range(n))
        c=[x*SCALE-t*y for x,y in zip(av,bv)]
        c[0]-=rad
        return definiteness(c)
    guess=round(vals[0]*SCALE)
    delta=max(100,abs(upper-guess)*2,abs(guess)//200)
    low=min(guess,upper)-delta
    while not test(low):
        delta*=2
        low=min(guess,upper)-delta
    return [int(low),int(upper)]

def run(H,M,shape):
    # Only atoms below the actual support are required.
    weil.HS=[H]
    ns,ps,es,logs,wt,chi=weil.atoms()
    w=weil.exactiv(iv.ln(I(H))/(M+2));cc=weil.coeff(w)
    gram,arch=weil.arch_columns(shape,w,M,cc,fine=True)
    G=[fixed(gram[j]) for j in range(M)]
    eye=[[SCALE,SCALE]]+[[0,0]]*(M-1)
    rows={d:[] for d in DS}
    end=ns.searchsorted(H);depth=[0,0,0]
    unseen={d:np.ones(end,dtype=bool) for d in DS}
    last={d:-1 for d in DS}
    restore=[0,0,0];chiral=[0,0,0]
    for j in reversed(range(M)):
        l=int(logs.u[:end].searchsorted(max(0,((j-3)*w).l)))
        u=int(logs.l[:end].searchsorted(((j+3)*w).u,'right'))
        val=entries(shape,logs[l:u]/w,j,cc)*w*wt[l:u] if l<u else Box(np.array([]))
        e=es[l:u]
        parts=[e==1,e%2==0,(e>1)&(e%2==1)]
        for k,mask in enumerate(parts):depth[k]+=int(mask.sum())
        assert sum(int(m.sum()) for m in parts)==len(e)
        for d in DS:
            signed=val*chi[d][l:u]
            total=signed.total()
            for idx,k in enumerate((2,3,4)):
                check=signed[e<k].total()+signed[e>=k].total()-total
                assert check.l<=0<=check.u
                restore[idx]+=1
            for idx,res in enumerate((2,1,3)):
                chiral[idx]+=int(((ps[l:u]%4==res)&(chi[d][l:u]!=0)).sum())
            terms=[arch[int(d<0)][j],gram[j]*weil.exactiv(iv.ln(I(abs(d)))),-total]
            p80,p128=[combine(terms,k) for k in (80,128)]
            assert p80[0]<=p128[0]<=p128[1]<=p80[1]
            rows[d].append(p128)
            if l==u:continue
            nz=np.flatnonzero((signed.l>0)|(signed.u<0))
            if last[d]<0 and len(nz):
                last[d]=l+int(nz[-1]); assert np.all(chi[d][last[d]+1:end]==0)
                unseen[d][last[d]+1:]=False
            left,right=suffix(signed);clear=(left>0)|(right<0)
            if clear[0]:unseen[d][:l]=False
            unseen[d][l:u]&=~clear
            candidates=np.flatnonzero(unseen[d])
            if len(candidates)<=128:
                for i in candidates:
                    if i<u:
                        bound=signed[max(i-l,0):].total()
                        if bound.l>0 or bound.u<0:unseen[d][i]=False
    gr=mincert(G,eye)
    out={}
    for d in DS:
        cols=rows[d][::-1];left=np.flatnonzero(unseen[d])
        raw=mincert(cols,eye);mu=mincert(cols,G)
        if mu[0]>0:raw[0]=max(raw[0],mu[0]*gr[0]//SCALE)
        assert raw[0]<=raw[1] and gr[0]>0
        horizon=int(ns[last[d]])
        out[d]=dict(raw=raw,mu=mu,last_atom=horizon,unexcluded_earlier=len(left),columns=cols)
    return dict(H=H,M=M,shape=shape,scale=SCALE,gram=G,gram_min=gr,rows=out,
        depths=depth,restorations=restore,chiral_source_counts=chiral)

if __name__=='__main__':
    H,M,shape=sys.argv[1:4]
    emit(f'weil_{H}_{M}_{shape}',run(int(H),int(M),shape))

