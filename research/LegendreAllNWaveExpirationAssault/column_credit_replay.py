"""Exact #088 exterior ownership. Reallocate the held grid by #026 pure cofactor incidence."""
from math import prod
from collections import Counter
from transfer_replay import collect,price,K,physical_area


def run(frozen,pulse,registers):
    S=K*100000000
    runs=[]
    for N in (210,2310,10000,60060,120120,510510):
        X=N*N
        L=N//3
        H=2*N-L
        volume=L*H
        bank=frozen(N)
        cuts=[z for z in (2,4,16,256) if z<=N]
        owners=[]
        powers={}
        sources={}
        grid=[0]+[physical_area(X,H,L,j) for j in range(1,N+1)]
        for x,p,f in collect(N,bank,pulse):
            if p<=1 or x==p:
                continue
            k,sq,_,cb,_,_,_=registers(f)
            if sq or cb or min(f)<=cuts[0]:
                continue
            j=x//p
            assert k==len(f) and k>=2 and prod(f)==x and pulse(p,x)
            if j not in powers:
                faces=[1]
                for t in f:
                    if t!=p:
                        faces+=[d*t for d in faces]
                del faces[0]
                assert len(faces)+1==1<<(k-1)
                powers[j]=tuple(faces)
                sources[j]=sorted(t for t in f if t<p)
            h=min(x-X,L)-max(x-X-H,0)
            owners.append((j,p,k,min(f),h,price(p)))
        for z in cuts:
            active=[p for p in bank if p<=z]
            eligible=[j for j in range(2,N+1) if all(not pulse(p,j) for p in active)]
            entries=[e for e in owners if e[3]>z]
            mult=Counter(e[0] for e in entries)
            taken=Counter()
            for j,v in mult.items():
                for d in powers[j]:
                    taken[d]+=v
            floor={}
            unused=0
            for d in eligible:
                # Independent transpose. The progression is in the quotient j/d.
                assert taken[d]==sum(mult[d*s] for s in range(1,N//d+1))
                if taken[d]:
                    floor[d]=S*grid[d]//taken[d]
                else:
                    unused+=grid[d]
            assert len(floor)==len(taken)
            assigned=sum(floor[d]*t for d,t in taken.items())
            total=S*sum(grid[d] for d in eligible)
            slack=total-unused*S-assigned
            assert 0<=slack<=sum(taken.values())
            signed=Counter()
            cnt=Counter()
            pos=Counter()
            trace={}
            exceptions=[]
            bins=Counter()
            clusters=set()
            on_lo=on_hi=0
            bare=bare_hi=0
            for j,p,k,m,h,w in entries:
                cost=sum(floor[d] for d in powers[j])
                a=69314718*h*w-cost-len(powers[j])
                b=69314719*h*(w+1)-cost
                for tag,g in zip(('lpf','gpf'),(sources[j][0],sources[j][-1])):
                    assert pulse(g,j) and p>g
                    clusters.add((tag,g))
                    bins[tag,g,0]+=a
                    bins[tag,g,1]+=b
                    bins[tag,g,2]+=1
                    if k>=3:
                        bins[tag,g,3]+=a
                        bins[tag,g,4]+=b
                        bins[tag,g,5]+=1
                signed[k,0]+=a
                signed[k,1]+=b
                cnt[k]+=1
                pos[k,0]+=int(a>0)
                pos[k,1]+=int(b>0)
                bare+=max(0,69314718*h*w-S*grid[j]//mult[j]-1)
                bare_hi+=max(0,69314719*h*(w+1)-S*grid[j]//mult[j])
                on_lo+=max(0,a)
                on_hi+=max(0,b)
                if k==3 and b>0 and len(exceptions)<3:
                    exceptions.append(dict(p=p,j=j,x=j*p,slot=j*p%30,wave=j*p//30,rem=0,h=h,lo=a,hi=b,allocation=[[d,taken[d],grid[d]] for d in powers[j]]))
                if not trace and b<0 and k>2 and m>z:
                    trace=dict(x=j*p,p=p,j=j,wave=j*p//30,slot=j*p%30,rem=0,k=k,
                               holds=h,divisors=sorted(powers[j]),lower=a,upper=b)
            direct=[sum((w+i)*h*(69314718+i) for _,_,_,_,h,w in entries)-total for i in (0,1)]
            assert sum(signed[k,0] for k in cnt)-S*unused<=direct[0]<=direct[1]<=sum(signed[k,1] for k in cnt)-S*unused
            def per(v):
                return 1000000*v//(S*volume)
            def cap(v):
                return -per(-v)
            ranks={k:dict(rows=cnt[k],positive=[pos[k,0],pos[k,1]],
                          signed=[per(signed[k,0]),cap(signed[k,1])]) for k in sorted(cnt)}
            split={}
            for tag in ('lpf','gpf'):
                local=[g for t,g in clusters if t==tag]
                assert sum(bins[tag,g,2] for g in local)==len(entries)
                assert sum(bins[tag,g,3] for g in local)==sum(signed[k,0] for k in cnt if k>=3)
                split[tag]=dict(positive_groups=[sum(bins[tag,g,i]>0 for g in local) for i in range(2)],
                         groups=len(local),nonsemis=sum(bins[tag,g,5]>0 for g in local),
                         positive_higher=[sum(bins[tag,g,i]>0 for g in local) for i in (3,4)],
                         bill=[per(sum(max(0,bins[tag,g,0]) for g in local)),cap(sum(max(0,bins[tag,g,1]) for g in local))],
                         sample={g:[bins[tag,g,i] for i in range(6)] for g in (19,29,16651) if g in local})
            runs.append(dict(N=N,z=z,trace=trace,edge=exceptions,fold=split,unused=per(S*unused),ranks=ranks,
                             direct=[per(direct[0]),cap(direct[1])],off_positive=[per(bare),cap(bare_hi)],on_positive=[per(on_lo),cap(on_hi)]))
    return dict(scale=S,rows=runs,scope='Outward price and per-face deposit bounds. Signed and direct figures use millionths of LH. OFF prices a pure owner only against its own cofactor column. ON splits each column over every pure occurrence, retaining unused credit separately.')
