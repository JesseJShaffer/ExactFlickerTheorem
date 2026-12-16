"""Test the two independent #051 depths before summing the clipped carries."""
from sweep import Q, HERE, X, isqrt, json
from tensor_probe import pulse, labels, prod
from types import SimpleNamespace
from functools import lru_cache
from replay import frozen

def token(x):
    return [hex(x.numerator),hex(x.denominator)]

def small_setup(n):
    head=frozen(40)[:n+1]
    W=prod(head)
    V=isqrt(max(case['t'] for case in cases if case['n']==n)*W)
    ps=frozen(isqrt(V)+1)
    return SimpleNamespace(n=n,head=head,ps=ps,W=W,y=[0,0,0,37,117,412,1525][n])

def arm(primes,r):
    D,G,w,L,F=labels(SimpleNamespace(bank=primes),r)
    # Reconstruct the occupancy from its prime-strand definition independently.
    @lru_cache(None)
    def read(a):
        x=sum(Q(prod(1-p*pulse(p,a) for p in f),prod(p-1 for p in f)) for f in D.values())/G
        assert x==sum(v*pulse(m,a) for m,v in w.items())
        return x*x
    assert G==sum(Q(1,prod(p-1 for p in f)) for f in D.values())
    assert sum(abs(v) for v in L.values())<=r*r
    assert all(m<=r*r for m in L)
    return G,L,read

def box(s,t,r,y):
    L=t*s.W-1
    U=L+2*s.W
    T=isqrt(L)
    P=max(s.y*s.y,T-1024,T//2+1)
    assert r<P<T<=2*P
    # Same #171 tests restricted to the source clip. The entire divisor bank
    # through sqrt(T) is already promoted, and p > sqrt(T) on these clips.
    assert isqrt(T)<P
    def marked(p):
        return all(not pulse(d,p) for d in s.ps if d*d<=p)
    def on_slot(u):
        return all(not pulse(d,u) for d in s.head)
    G,C,source=arm(s.ps[:r],r)
    D,F,cofactor=arm(s.head,y)
    scalar=unit=one=both=live=0
    ec=0
    first=None
    for p in range(P+1,T+1):
        a=source(p)
        for u in range(L//p+1,U//p+1):
            b=cofactor(u)
            x=p*u
            flag=int(marked(p) and on_slot(x))
            assert (marked(p) and on_slot(u))==bool(flag)
            assert a*b>=flag and pulse(p,x)
            scalar+=1
            unit+=b
            one+=a
            both+=a*b
            live+=flag
            if flag and first is None:
                first=dict(x=x,p=p,u=u,wave_slot=divmod(x,s.W))
    # Group the square tensor into the labels of the two reciprocal coordinates.
    total=model=Q()
    floor=Q()
    for d,v in C.items():
        lower=P//d
        upper=T//d
        ids=range(lower+1,upper+1)
        price=sum(Q(2*s.W,d*i) for i in ids)
        floor+=v*(upper-lower)
        for e,w in F.items():
            count=sum(U//(e*d*i)-L//(e*d*i) for i in ids)
            total+=v*w*count
            model+=v*w*price/e
            ec+=len(ids)
    assert both==total
    assert model==sum(source(i)*Q(2*s.W,i*D) for i in range(P+1,T+1))
    assert floor==sum(source(i) for i in range(P+1,T+1))
    assert model<=2*s.W*floor/(D*P)
    assert floor<=(T-P)/G+r*r
    return dict(n=s.n,t=t,R=r,cofactor_radius=y,L=L,U=U,P=P,T=T,frozen=first,labels=ec,
        base=scalar,unit_only=str(unit),p_only=str(one),joint=str(both),
        retained=live,model_hex=token(model),main=str(2*s.W*Q(T-P,P)/G/D),
        signed_hex=token(both-model),G=str(G),D=str(D))

def scales():
    # A=2^(n+4), W>=A^4500, P>=W/A^3, V<=AW, U<=A^3 W^2.
    # R=A^128 on each axis, B=A^520. Use exponents, no large stage allocation.
    costs=[]
    for n in [32,256,32768,10**9]:
        k=n+4
        bands=4*k
        slope=1+3+3*3+6*128+7*520
        assert slope<=4500
        # Normalized by 2 phi(W); W/phi(W) <= n+2.
        # geometric sum over P_i <=2V. G_E>= W/(2 phi(W)), G_R >= 64k.
        main=Q(2*bands,64*k)
        scale=2**min(4*k,256)
        err=Q(4+74*(n+2),scale)
        assert main+err<Q(126,1000)
        costs.append(dict(n=n,k=k,slope=slope,bands=bands,main=str(main),err=str(err)))
    return costs

if __name__=='__main__':
    assert __debug__
    rows=[]
    cases=json.loads((X/'receipt_contacts.json').read_bytes())['rows']
    for n in range(3,7):
        s=small_setup(n)
        starts=[c['t'] for c in cases if c['n']==n]
        for t in (starts[0],starts[-1]):
            for r,y in ((7,7),(31,7),(31,31)):
                data=box(s,t,r,y)
                rows.append(data)
                print(n,t,r,y,data['base'],int(Q(data['unit_only'])),int(Q(data['p_only'])),
                    int(Q(data['joint'])),data['retained'],flush=True)
    receipt=dict(rows=rows,scales=scales(),all_checks_ok=True,
        native_operator_receipts=dict(addresses=sum(x['base'] for x in rows),
            coordinate_sweeps=sum(x['labels'] for x in rows),boxes=len(rows)))
    (HERE/'receipt_axes.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
