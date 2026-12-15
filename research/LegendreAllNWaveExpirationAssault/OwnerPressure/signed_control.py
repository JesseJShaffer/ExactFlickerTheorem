"""Hold the signed per-owner calculation below the final prime horizon."""
from collections import Counter
from hashlib import sha256
from math import isqrt


def partial(n,b,w,z,frozen,pulse):
    L=n*n
    U=L+2*n
    h=max(z,isqrt(U//(b+1)))
    assert h<=n and (b+1)*(z+1)>n
    # Short columns carry (first owner, full power bank, distinct middle count).
    slots={}
    head=set()
    for p in frozen(h):
        for u in range(L//p+1,U//p+1):
            x=u*p
            if p<=b:
                head.add(x)
            elif p<=w and x not in head:
                slots.setdefault(x,[p,1,0,0])
            if x not in slots:
                continue
            row=slots[x]
            if p<=z:
                v=x
                for _ in range(x.bit_length()):
                    if not pulse(p,v):
                        break
                    row[1]*=p
                    v//=p
                assert not pulse(p,v)
                row[2]+=int(w<p)
            elif row[1]==row[0] and not row[3]:
                r=u//row[0]
                assert row[0]*p*r==x and z<p<=r<=n
                row[3]=1+int(p!=r)
    return h,{x:(p,(1-mid)*int(s<=n or s==x)-t) for x,(p,s,mid,t) in slots.items()}


def run(n,bank,frozen,pulse,cube,window,cell,Z):
    z=cube(n)
    w=isqrt(n)
    b=max(i for i in range(1,w+1) if i*i*i<=n)
    h,read=partial(n,b,w,z,frozen,pulse)
    a,P,_,_,_,tags,trace=window(n,b,n,bank)
    actual={}
    J,B,count,prime=(Counter() for _ in range(4))
    sets={m:[Counter() for i in range(5)] for m in ('real','twin')}
    for x,ps in a.items():
        lo=[p for p in ps if p<=w]
        V=(1-sum(w<p<=z for p in ps))*(1-sum(z<p for p in ps))
        m=len(lo)
        if m:
            actual[x]=(lo[0],V)
        assert int(not m)*V==int(x in P)
        correction=max(0,m-1)*max(0,V)-int(m>1 and V<0)
        assert (1-m)*V+correction==int(x in P)
        k,j,_,ell,*_=tags[x]
        pure=j==ell==0
        for t,s in [('real',1),('twin',int(not(pure and k in (1,3)))+int(pure and k==2))]:
            count[t]+=s
            prime[t]+=s*int(x in P)
            J[t]+=s*V
            B[t]+=s*(V+correction)
            if m:
                d,g,f,all_d,abs_d=sets[t]
                d[lo[0]]+=s*V
                g[lo[0]]+=s
                f[lo[0]]+=s*abs(V)
                for p in lo:
                    all_d[p]+=s*V
                    abs_d[p]+=s*abs(V)
    assert read==actual
    assert not prime['twin']
    cp=count['real']-prime['real']
    prime['thin']=cp//199
    count['thin']=cp+prime['thin']
    B['thin']=B['real']-prime['real']+prime['thin']
    J['thin']=J['real']-prime['real']+prime['thin']
    sets['thin']=sets['real']
    out={}
    for t,(d,g,f,all_d,abs_d) in sets.items():
        assert J[t]-sum(d.values())==B[t]-sum(all_d.values())==prime[t]
        def harmonic(values):
            # TurnGram uses a strict comparison on nonzero mass.
            e=sum(p*v*v for p,v in values.items())
            return isqrt(e-1) if e else 0
        def prior(values):
            return isqrt(sum(g.values())*sum(cell(v*v,g[p]) for p,v in values.items())//Z)
        floors=dict(original=B[t]-harmonic(all_d),absolute=B[t]-harmonic(abs_d),
                    once=J[t]-harmonic(d),once_absolute=J[t]-prior(f),
                    once_prior=J[t]-prior(d))
        assert max(floors.values())<=prime[t]
        out[t]=dict(floors=floors,primes=prime[t],rows=count[t],supply=J[t],
                    original_supply=B[t],marked=sum(g.values()),net=sum(d.values()))
    return dict(n=n,b=b,w=w,z=z,h=h,checked=len(read),out=out,rsc_sha256=trace['rsc_sha256'],
                signed_sha256=sha256(str(sorted(actual.items())).encode()).hexdigest())
