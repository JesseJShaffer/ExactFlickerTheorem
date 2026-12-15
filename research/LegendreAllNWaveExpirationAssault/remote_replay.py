"""Remote #088 owners. Reprice each eligible divisor exactly once under four demand rules."""
from math import prod
from collections import Counter
from transfer_replay import collect,price,K,physical_area


def run(frozen,pulse,registers):
    S=K*100000000
    runs=[]
    for N in (2310,60060,510510):
        X=N*N
        L=N//3
        H=2*N-L
        volume=L*H
        bank=frozen(N)
        cuts=[z for z in (2,4,16,256) if z<=N]
        pool=[]
        powers={}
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
            h=min(x-X,L)-max(x-X-H,0)
            pool.append((j,p,k,min(f),h,price(p)))
        for z in cuts:
            active=[p for p in bank if p<=z]
            eligible=[j for j in range(2,N+1) if all(not pulse(p,j) for p in active)]
            entries=[e for e in pool if e[3]>z]
            mult=Counter(e[0] for e in entries)
            taken=Counter()
            for j,v in mult.items():
                for d in powers[j]:
                    taken[d]+=v
            for D in (2,16,256):
                J=(N+2)//D
                chosen=[e for e in entries if e[1]>N*D]
                exposed=[d for d in eligible if d<=J]
                owners=Counter()
                holds=Counter()
                many=Counter()
                for j,p,k,m,h,w in chosen:
                    assert j<=J and pulse(j,p*j) and p*j<=X+2*N
                    for d in powers[j]:
                        owners[d]+=1
                        holds[d]+=h
                        if k>=3:
                            many[d]+=h
                assert all(owners[d]<=taken[d] and holds[d]<=L*owners[d] for d in owners)
                def per(v):
                    return 1000000*v//(S*volume)
                def box(a,b):
                    return [per(a),-per(-b)]
                total=sum(S*grid[d] for d in exposed)
                signed=box(sum(69314718*h*w for _,_,_,_,h,w in chosen)-total,
                           sum(69314719*h*(w+1) for _,_,_,_,h,w in chosen)-total)
                data={}
                for tag,count in [('all',taken),('local',owners),('held',holds),('priority',many)]:
                    denom=Counter()
                    used=Counter()
                    pos=Counter()
                    bill=Counter()
                    allocated=0
                    high=Counter()
                    debit=Counter()
                    for j,p,k,m,h,w in chosen:
                        fv=powers[j]
                        pay=0
                        for d in fv:
                            mult=1 if tag in ('all','local') else h
                            if tag=='priority' and k==2:
                                mult=0
                            if mult:
                                assert count[d]>=mult
                                denom[d]+=mult
                                given=S*grid[d]*mult//count[d]
                                used[d]+=given
                                pay+=given
                        allocated+=pay
                        lo=69314718*h*w-pay-len(fv)
                        hi=69314719*h*(w+1)-pay
                        for i,val in enumerate((lo,hi)):
                            pos[i]+=max(val,0)
                            bill[i]+=val
                            if k>=3:
                                high[i]+=int(val>0)
                                debit[i]+=max(val,0)
                    for d in exposed:
                        assert used[d]<=S*grid[d]
                        if tag!='all':
                            assert denom[d]==count[d]
                    assert sum(used.values())==allocated<=total
                    assert per(bill[0]+allocated-total)<=signed[0]<=signed[1]<=-per(total-allocated-bill[1])
                    data[tag]=dict(positive=box(pos[0],pos[1]),higher=[high[0],high[1]],
                                   high_price=box(debit[0],debit[1]),unused_up=-per(allocated-total))
                runs.append(dict(N=N,z=z,D=D,remote=signed,owners=len(chosen),cells=len(exposed),allocation=data))
    return dict(rows=runs,scope='Per million LH. All includes the near band in the denominator. Local splits only on p>ND. Held weights those owners by their true shift multiplicities. Priority routes to ranks at least 3. Each rule uses each column at most once. Integer rounding is outward.')
