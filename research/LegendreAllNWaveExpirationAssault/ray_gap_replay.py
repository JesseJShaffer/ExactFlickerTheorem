"""Flicker on exact, ordered pairs of exterior owners. Both hits share j."""
from collections import Counter,defaultdict
from math import isqrt,prod
from transfer_replay import collect,price,K,physical_area


def run(frozen,pulse,registers):
    S=100000000*K
    out=[]
    for N,heads in [(2310,(4,8)),(60060,(4,16)),(510510,(16,64))]:
        bank=frozen(N)
        X=N*N
        L=N//3
        H=2*N-L
        by=defaultdict(list)
        primes={}
        for x,p,f in collect(N,bank,pulse):
            if p<=1 or x==p or min(f)<=min(heads):
                continue
            k,sq,_,cb,_,_,_=registers(f)
            if sq or cb:
                continue
            j=x//p
            h=min(x-X,L)-max(0,x-X-H)
            if not h:
                continue
            assert k==len(f) and x==prod(f) and x==p*j
            lo=h*price(p)
            by[j].append((p,lo*69314718,(lo+h)*69314719))
            primes[j]=tuple(t for t in f if t!=p)
        for z in heads:
            D=z*z
            J=(N+2)//D
            T=2*N//(z+1)
            width=isqrt(z)
            # Mark square divisors by their actual power pulses on the gap axis.
            squares=[a*a for a in range(width+1,isqrt(T)+1)]
            sqhit=[any(pulse(a,t) for a in squares) for t in range(1,T+1)]
            stats=Counter()
            trace={}
            for j in sorted(by):
                if j>J or min(primes[j])<=z:
                    continue
                G=physical_area(X,H,L,j)*S
                rows=[v for v in by[j] if v[0]>D*N]
                assert rows==sorted(rows)
                freq=Counter()
                mass=[0]*8
                top=(2*N-1)//j
                shared=[any(pulse(q,t) for q in primes[j]) for t in range(1,top+1)]
                for i,(p,lo,hi) in enumerate(rows):
                    for r,rl,rh in rows[:i]:
                        t=p-r
                        delta=t*j
                        assert 0<delta<2*N
                        typ=0 if delta*z<2*N else 1 if shared[t-1] else 2 if sqhit[t-1] else 3
                        if len(rows)<=8:
                            for q in primes[j]:
                                assert pulse(q*q,delta)==pulse(q,t)
                                assert delta%(q*q)==delta%q+q*((delta//q)%q)
                        if typ==1 and not trace:
                            q=next(q for q in primes[j] if pulse(q,t))
                            assert pulse(q*q,delta) and not pulse(q*q,p*j) and not pulse(q*q,r*j)
                            trace=dict(j=j,k=len(primes[j])+1,q=q,t=t,first=r*j,second=p*j,
                                 p=p,r=r,divisor=q*q,firstWave=r*j//(q*q),secondWave=p*j//(q*q),
                                 slot=r*j%(q*q),residual=p*j%(q*q))
                            assert trace['slot']==trace['residual']
                        freq[typ]+=2
                        mass[2*typ]+=2*lo*rl
                        mass[2*typ+1]+=2*hi*rh
                assert sum(freq.values())==len(rows)*(len(rows)-1)
                for i in (0,1):
                    ws=[a[1+i] for a in rows]
                    assert sum(mass[i::2])==sum(ws)*sum(ws)-sum(w*w for w in ws)
                    for typ in range(4):
                        stats[typ,i]+=(mass[2*typ+i]+i*(G-1))//G
                stats.update(freq)
            def clip(typs):
                den=S*L*H
                return [(1000000*sum(stats[t,i] for t in typs)+i*(den-1))//den for i in (0,1)]
            out.append(dict(N=N,z=z,D=D,J=J,counts=[stats[t] for t in range(4)],
                  eft_off=clip(range(4)),eft_on=clip([3]),parts=[clip([t]) for t in range(4)],trace=trace))
    return dict(rows=out,scope='Ordered distinct prime pairs on one cofactor per million LH. First applicable channel in order: gap below 2N/z, a shared cofactor source repeats on the physical displacement, an exterior difference has a square divisor with base above floor(sqrt(z)), retained. No change to either input address.')
