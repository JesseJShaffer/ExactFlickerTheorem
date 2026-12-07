"""Native full-shell sawtooth control, frozen clipped wave period and measured changing-shell moments."""
from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt
import numpy as np
from physical import S,root,geometry,prime_bank,BANK,NAMES

def sqrt_bracket(lo,hi,den=10**8):
    assert 0<=lo<=hi
    lower=isqrt(lo.numerator*den*den//lo.denominator)
    top=isqrt(hi.numerator*den*den//hi.denominator)
    return [str(F(lower,den)),str(F(top+int(F(top*top,den*den)<hi),den))]

def sq(a,b):
    return (0 if a<=0<=b else min(a*a,b*b),max(a*a,b*b))

def rough_offsets(a,w,h,ps):
    v=bytearray([1])*w
    for p in ps[:bisect_right(ps,h)]:
        i=(-a)%p;v[i::p]=bytes(len(range(i,w,p)))
    return v

def head_mean(w,h,qs,ps):
    vl=vu=S
    for p in ps[:bisect_right(ps,h)]:
        vl=vl*(p-1)//p;vu=(vu*(p-1)+p-1)//p
    hl=sum(S//p for p in qs);hu=sum((S+p-1)//p for p in qs)
    return w*vl*hl//S,(w*vu*hu+S-1)//S

def multishell(n,idx,ps):
    observations=[];samples=[]
    for s in range(n,n+64):
        a,w=geometry(s,idx);h=root(s**3,8) if idx==0 else w;head=rough_offsets(a,w,h,ps)
        qs=ps[bisect_right(ps,w):bisect_right(ps,s)]
        c=sum(1 for q in qs if (j:=(-a)%q)<w and head[j])
        lo,hi=head_mean(w,h,qs,ps)
        observations.append((c,lo,hi))
        for q in qs[::max(1,len(qs)//4)]:
            assert (-s*s-(2*s+1))%q==(-(s+1)**2)%q
        samples.append([s,a,w,h,c,lo,hi])
    bands={}
    for M in (16,64):
        o=observations[:M];a=sum(m[1] for m in o);b=sum(m[2] for m in o)
        es=[(S*c-y,S*c-x) for c,x,y in o]; lowmean=sum(x for x,y in es);highmean=sum(y for x,y in es)
        l2,u2=sq(lowmean,highmean)
        squares=[sq(x,y) for x,y in es]
        qlo=max(0,M*sum(x for x,y in squares)-u2);qhi=M*sum(y for x,y in squares)-l2
        bands[str(M)]={'variance_of_C_minus_Cstar_ticks_squared_over_M2':[qlo,qhi],
                       'sigma_over_sqrt_mean_Cstar':sqrt_bracket(F(qlo,M*S*b),F(qhi,M*S*a))}
    return dict(N=n,theta=NAMES[idx],blocks=bands,samples=samples)

def pincer(n,fi,ps):
    a,w=geometry(n,fi);h=root(n**3,8) if fi==0 else w
    offs=rough_offsets(a,w,h,ps);qbank=ps[bisect_right(ps,w):bisect_right(ps,n)]
    if not qbank:return []
    result=[];shift=a-n*(n+1);heads=ps[:bisect_right(ps,h)]
    for q in sorted({qbank[0],qbank[len(qbank)//2],qbank[-1]}):
        H=1
        for p in heads:H=H*p%q
        t=np.arange(q,dtype='int64')
        offset=(-t*(t+1)-shift)%q
        valid=(offset<w)
        cells=np.zeros(q,dtype='uint8')
        cells[valid]=np.frombuffer(offs,dtype='uint8')[offset[valid]]
        count=int(cells.sum());sw=t*t%q-((t+1)*(t+1)-1)%q
        assert sw.sum()==0
        cases=[]
        for M in (16,64):
            r=M%q; arc=(n+H*np.arange(M,dtype='int64'))%q
            err=q*int(cells[arc].sum())-M*count
            assert abs(err)<=r*(q-r)
            e_full=int(sw[arc].sum())
            assert abs(e_full)*q<=2*r*(q-r)*(q-1)
            cases.append([M,str(F(err,q)),str(F(r*(q-r),q)),str(F(e_full,q)),str(F(2*r*(q-r)*(q-1),q*q))])
        result.append(dict(q=q,head_step_mod_q=H,head_allowed=sum(offs),good_quadratic_residues=count,arc=cases))
    return result
