"""Exact simultaneous Pven frame sets on finite local bilateral bands."""
from bisect import bisect_right
from common import root,ceildiv

def run(P):
    rows=[]
    E=518400
    for A in (30,120,210,840):
        for d in (0,1):
            j0=ceildiv(30031-d,A);j1=j0+15;J=set(range(j0,j1+1));H=[p for p in P if p<=A and A%p==0]
            slots=[a for a in range(A) if all((d+a)%p and (E-d-a)%p for p in H)]
            dead=J.copy();live=[0]*len(J);owners=0
            for a in slots:
                T=[]
                for arm in (0,1):
                    hits=set();limit=root((j1*A+d+a) if arm==0 else E-(j0*A+d+a))
                    for q in P[:bisect_right(P,limit)]:
                        if q in H:continue
                        inv=pow(A%q,q-2,q)
                        r=((-(d+a)) if arm==0 else (E-d-a))*inv%q
                        lo=max(j0,ceildiv(q*q-d-a,A)) if arm==0 else j0
                        hi=j1 if arm==0 else min(j1,(E-d-a-q*q)//A)
                        hit=set(range(lo+(r-lo)%q,hi+1,q));owned=hit-hits;owners+=len(owned);hits|=owned
                    T.append(hits)
                blocked=T[0]|T[1];dead&=blocked
                for j in J-blocked:live[j-j0]+=1
            Pairs=sum(live);D=len(dead);C=sum(max(0,n-1) for n in live)
            assert D+Pairs==len(J)+C
            rows.append({'E':E,'A':A,'delta':d,'j0':j0,'j1':j1,'slots':len(slots),'pair_supply':Pairs,'dead_frames':sorted(dead),'live_counts':live,'positive_collision_balance':True,'first_owned_arm_hits':owners,'target_label_queries':0})
    return rows
