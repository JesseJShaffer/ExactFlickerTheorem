"""Independent binary64 enclosures of directed MPFR columns on physical prime powers."""
from functools import lru_cache
import hashlib
from math import isqrt
import numpy as np
from weil22_build import HERE
from interval18 import Box, exactiv, logints, sqrtbox, iv, I
from screen18 import character
from weil_function18 import r0
import weil

DS=(1,-4,-163)
COLS=(1,2,4)

@lru_cache(1)
def atoms(h):
    prime=np.ones(h,dtype=bool);prime[:2]=False
    for q in range(2,isqrt(h-1)+1):
        if prime[q]:
            prime[q*q::q]=False
    p=np.flatnonzero(prime)
    parts=[(p,p,np.ones(len(p),np.int64))]
    others=[]
    for pp in p[:p.searchsorted(isqrt(h-1),"right")]:
        pp=int(pp); n=pp**2;e=2
        while n<h:
            others.append((n,pp,e))
            n*=pp;e+=1
    parts.append(tuple(np.array(others,dtype=np.int64).T))
    n,p,e=(np.concatenate([v[j] for v in parts]) for j in range(3))
    order=n.argsort(); n,p,e=n[order],p[order],e[order]
    log=logints(n);weight=2*log/(Box(e)*sqrtbox(Box(n)))
    chi={d:np.where(e%2,character(d,p),character(d,p)**2) for d in DS}
    wave,slot=np.divmod(n,27720);quot,rem=np.divmod(n,p)
    assert np.all(n==wave*27720+slot) and np.all(n==quot*p+rem) and not np.any(rem)
    matrix=np.column_stack((wave,slot,quot,rem,p,e,p%4))
    meta=dict(count=len(n), depths=[int(np.sum(m)) for m in (e==1,e%2==0,(e>1)&(e%2==1))],
              grid_sha256=hashlib.sha256(matrix.astype("<i8").tobytes()).hexdigest(),
              frozen_prefix=int(np.sum(wave==0)), last_atom=int(n[-1]),
              source_chiral=[int(np.sum(p%4==i)) for i in (1,2,3)])
    meta["signed_owners"]={}
    masks=(e==1,e%2==0,(e>1)&(e%2==1))
    for d in DS:
        ch=chi[d]
        groups={}
        for label,hit in (("2",p==2),("3",p==3),("5",p==5),("7",p==7),("13",p==13),
                          ("other",~np.isin(p,[2,3,5,7,13]))):
            groups[label]=[[[int(np.sum(ch[hit & depth & (p%4==lane)])),
                             int(np.sum(hit & depth & (p%4==lane)))] for lane in (1,2,3)]
                           for depth in masks]
        whole=sum(a for data in groups.values() for row in data for a,count in row)
        assert whole==int(np.sum(ch))
        for cutoff in (2,3,4):
            assert int(np.sum(ch[e<cutoff]))+int(np.sum(ch[e>=cutoff]))==whole
        meta["signed_owners"][str(d)]=groups
    assert sum(meta["depths"])==len(n) and sum(meta["source_chiral"])==len(n)
    return n,log,weight,chi,meta

def independent(h,m,shape,rows):
    n,log,weight,chi,meta=atoms(h)
    w=exactiv(iv.ln(I(h))/(m+2)); coeff=weil.coeff(w)
    gram,arch=weil.arch_columns(shape,w,m,coeff,fine=False)
    # Directly translate incomplete physical bins, with both signs of the lag.
    # The main C++ producer instead indexes two bump polynomials per source.
    num=0
    for j in range(m):
        def cross(band,b):
            x,y=b.ints(10**26);assert max(x,band[0])<=min(y,band[1])
        cross(rows[j][:2],gram[j])
        k=int(log.u.searchsorted(max(0,((j-3)*w).l)))
        l=int(log.l.searchsorted(((j+3)*w).u,'right'))
        if k<l:
            val=weil.translate(shape,log[k:l]/w,j,coeff)*w*weight[k:l]
        else:
            val=Box(np.array([]))
        for d,pos in zip(DS,COLS):
            base=arch[int(d<0)][j]+gram[j]*exactiv(iv.ln(I(abs(d))))
            total=(val*chi[d][k:l]).total()
            cross(rows[j][2*pos:2*pos+2],base-total)
            num+=1
    return meta,num+m
