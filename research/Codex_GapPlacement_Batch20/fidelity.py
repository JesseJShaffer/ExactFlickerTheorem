"""Lossless FTDM factor views, reduced F37 and two independent chiral moment checks."""
from common20 import *
from gold19 import unpack
from fibres18 import segment
from goldbach import SHIFTS
from collections import Counter
from functools import lru_cache
def phasecheck(first,Facts,A,E,upper):
    p,e,sp=Facts;n=len(e);v=first+2*np.arange(n,dtype=np.int64)
    a=E-v if upper else v;t,r=np.divmod(a,A);qe,re=divmod(E,A);borrow=r>re
    assert np.all((qe-t-borrow)*A+re+A*borrow-r==E-a)
    assert np.all((p**e).prod(axis=1)==v)
    ticks=0;sq=0
    for i in range(e.shape[1]):
        power=np.ones(n,dtype=np.int64)
        for j in range(1,int(e[:,i].max())+1):
            mask=e[:,i]>=j;power[mask]*=p[mask,i];q=power[mask]
            gg=np.gcd(q,A);off=E if upper else 0;phase=off-r[mask]
            assert np.all(phase%gg==0)
            # Only a small tile number is multiplied; every remaining operation is reduced.
            assert np.all(((A//gg)*t[mask]-phase//gg)%(q//gg)==0)
            ticks+=int(mask.sum())
    size=(e!=0).sum(axis=1)
    lpf=p[:,0];gpf=p[np.arange(n),size-1]
    assert np.all(v%lpf==0) and np.all(v%gpf==0)
    squares=np.all(e%2==0,axis=1)
    assert np.all(v[squares]%4==1)
    # Exact scaled Catalan interval for each arm species on both lanes.
    ledger=Counter();scale=10**60
    for x,s in zip(v.tolist(),sp.tolist()):
        den=x*x;key=(int(s),(x%4)//2)
        ledger[key,'count']+=1;ledger[key,'lo']+=scale//den;ledger[key,'hi']+=-(-scale//den)
    return dict(ticks=ticks,squares=int(squares.sum()),borrow=int(borrow.sum()),
                arm=[[s,l,ledger[(s,l),'count'],ledger[(s,l),'lo'],ledger[(s,l),'hi']] for s,l in sorted(set(k for k,_ in ledger))])
def exact_chiral(a,b):
    # Direct rational and cofactor convolution have independent loop variables.
    def isprime(p):return p>=2 and all(p%i for i in range(2,math.isqrt(p)+1))
    l=[F(0),F(0)];c=l.copy();count=[0,0];full=c.copy()
    for n in range(a,b+1):
        if n%2==0:continue
        h=n%4//2;l[h]+=F(1,n*n)
        if not isprime(n):c[h]+=F(1,n*n)
        else:count[h]+=1
    for q in range(3,math.isqrt(b)+1,2):
        if not isprime(q):continue
        for k in range(max(q,-(-a//q)),b//q+1):
            if k%2 and all(k%p for p in range(3,q,2) if isprime(p)):
                full[(q%4//2)^(k%4//2)]+=F(1,q*q)*F(1,k*k)
    assert full==c
    signed=l[0]-l[1];absolute=sum(l)
    assert [absolute+signed,absolute-signed]==[2*x for x in l]
    for j in (0,1):
        prev=F(0);corr=F(0)
        for n in range(a,b+1):
            if isprime(n) and n%4==2*j+1:prev+=F(1,n*n)
            if n!=b:corr+=(2*n+1)*prev
        assert b*b*(l[j]-c[j])-corr==count[j]
    return dict(interval=[a,b],prime=count,comp=list(map(str,c)),mass=list(map(str,l)))
def run():
    prev=read(B19/'t4.json');old=read(B18/'t4_fibres.json')['segments']
    seg19={}; checks=[];rows=read(HERE/'t4.json')['rows']
    for n in range(10,20):
        E=math.factorial(n);gap=(n-1)*(n-2);lo=10081
        sample=[z for z in rows if z['n']==n];w=max(z['width'] for z in sample)
        store=old if n<18 else prev['segments18'] if n==18 else seg19
        if n==19:
            ps=history.primes(math.isqrt(E+max(SHIFTS)+10))
            _,store['lower']=segment(lo,lo+w+gap-2,ps)
            for d in (0,*SHIFTS):
                start=lo+(gap if d else 0);first=E+d-start-w+2
                _,store[f'{n}-{d}']=segment(first,E+d+10-start,ps)
        for name in ('lower',*[f'{n}-{d}' for d in (0,*SHIFTS)]):
            z=store[name];f=unpack(z);delta=0 if name=='lower' else int(name.split('-')[1])
            # Exact arm mass is independent of target phase. Other target rails are shifts of the same stored factor grid.
            for A in (840,2310):
                val=phasecheck(z['first'],f,A,E+delta,name!='lower')
                checks.append(dict(n=n,source=name,A=A,**val))
    save('t4_factor_extension.json',seg19)
    # Phase-locks on factorial, k-orial and squared primorial anchors.
    anchors=[]
    for W in (30,210,2310):
        for A in (W,W*W,4*W):
            checks_=[]
            for p in (2,3,5,7,11,13,17,19):
                for e in (1,2,3):
                    q=p**e;g=math.gcd(A,q)
                    for E in (60,62):
                        for r in (0,1,5,17):
                            rhs=E-r
                            if rhs%g:continue
                            m=q//g;t=(rhs//g)*pow(A//g,-1,m)%m
                            assert (t*A+r-E)%q==0
                            checks_.append([p,e,E,r,t,m])
            anchors.append([A,checks_])
    return dict(inputs={str(path.relative_to(HERE.parent)):digest(path) for path in [B18/'t4_fibres.json',B19/'t4.json']},
      factor_checks=checks,anchors=anchors,meter=[exact_chiral(a,b) for a,b in ((100,121),(101,120),(224,256),(729,784),(1681,1764))])
if __name__=='__main__':save('fidelity.json',run())
