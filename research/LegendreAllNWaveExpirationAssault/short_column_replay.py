"""Both hands of #026 on the #171 physical shell. Count short faces once at each d."""
from math import isqrt,prod
from collections import Counter
from rank_replay import collect
from transfer_replay import price,K


def run(frozen,pulse,registers):
    runs=[]
    for N in (210,2310,10000,60060,120120,510510):
        bank=frozen(N)
        X=N*N
        U=X+2*N
        T=isqrt(N)
        L=N//3
        H=2*N-L
        levels=[z for z in (2,4,16,256) if z<=T]
        spectrum=Counter()
        visits=Counter()
        transposed=Counter()
        selected={}
        trace={}
        for x,P,f in collect(N,bank,pulse):
            k,sq,_,cb,_,_,_=registers(f)
            hold=min(x-X,L)-max(0,x-X-H)
            least=min(f)
            selected[x]=(least,P,k if not sq and not cb else 0,hold)
            if P<=1 or sq or cb or k<2:
                continue
            j=x//P
            assert j>1 and j<=N and all(i==1 for i in f.values())
            assert prod(f)==x and k==len(f)
            faces=[1]
            for q in f:
                if q<P:
                    faces+=[q*u for u in faces]
            short=[a for a in faces if a*a<=j]
            assert len(short)*2==len(faces)==1<<(k-1)
            for z in levels:
                if z>=least:
                    break
                if not trace and k>=4 and least>4:
                    trace=dict(N=N,z=z,x=x,wave=x//30,slot=x%30,P=P,j=j,rem=x-P*j,
                               k=k,powers=sorted(f.items()),short=sorted(short),hold=hold)
                spectrum[z,k,'count']+=1
                spectrum[z,k,'hold']+=hold
                spectrum[z,k,'price']+=hold*price(P)
                for a in short:
                    visits[z,a]+=1
        checks=[]
        for z in levels:
            active=[p for p in bank if p<=z]
            coarse=naive=exact=fitted=0
            residual=0
            for d in range(1,T+1):
                labels=range(X//d+1,U//d+1)
                naive+=len(labels)
                if any(pulse(p,d) for p in active):
                    continue
                coarse+=len(labels)
                cleared=0
                for u in labels:
                    x=d*u
                    least,P,k,hold=selected[x]
                    if least<=z:
                        continue
                    cleared+=1
                    if k>=2 and P>1 and d*d*P<=x:
                        assert pulse(d,x//P)
                        transposed[z,d]+=1
                assert transposed[z,d]==visits[z,d]
                exact+=cleared
                fitted+=transposed[z,d]
                residual=max(residual,d*cleared)
            by_rank={k:[spectrum[z,k,s] for s in ('count','hold','price')] for k in range(2,24) if spectrum[z,k,'count']}
            assert fitted==sum((1<<(k-2))*v[0] for k,v in by_rank.items())
            assert fitted<=exact<=coarse<=naive
            checks.append(dict(z=z,off=naive,unit_d=coarse,unit_x=exact,short_hits=fitted,
                               max_d_count=residual,species=by_rank))
        runs.append(dict(N=N,levels=checks,trace=trace))
    return dict(rows=runs,scope='Each rank gives [address count, held shifts, held price in 1/'+str(K)+' binary log units rounded down at each p]. OFF counts every short channel. Unit d restricts d, unit x filters each address, short hits require a pure proper owner and the smaller divisor of its cofactor.')
