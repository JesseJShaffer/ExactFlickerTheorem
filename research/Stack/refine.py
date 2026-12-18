from math import isqrt,prod
import csv,sys
from pathlib import Path
sys.path.insert(0,str(Path(sys.argv[1])/'research/LegendreHardeningLab_v364'))
from eft_set_spec import recursive_prime_wave_bank
def ap(x,P,M,res):
    h=isqrt(x)
    V=[x//i for i in range(1,h+1)]+list(range(x//h-1,0,-1))
    G={v:[(v-r)//M+1-int(r==1) for r in res] for v in V}
    updates=0
    index={r:i for i,r in enumerate(res)}
    for p in P:
        if p>h:break
        if M%p==0:continue
        inv=pow(p,-1,M)
        ix=[index[r*inv%M] for r in res]
        base=G[p-1]
        for v in V:
            if v<p*p:break
            a=G[v//p]
            G[v]=[G[v][i]-(a[j]-base[j]) for i,j in enumerate(ix)]
            updates+=len(res)
    return dict(zip(res,G[x])),updates
def counts(l,r,P,M,res):
    a,i=ap(l-1,P,M,res);b,j=ap(r,P,M,res)
    return {t:b[t]-a[t] for t in res},i+j
def produce():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('N W tag H R D E crt mod30 mod210 K margin live_floor dead_pair_ceiling rank_updates'.split())
    for row in csv.DictReader(open('ledger.csv')):
        n,w,h,r,d,e,lo,hi,t=[int(row[k]) for k in 'N W height rough D E lo hi T'.split()]
        p=recursive_prime_wave_bank(n)
        ts=[];updates=0
        for m in (30,210):
            res=[i for i in range(1,m) if all(i%q for q in (2,3,5,7) if m%q==0)]
            if not e:ts.append(0);continue
            a,i=counts(lo,hi,p,m,res);b,j=counts(lo+2,hi+2,p,m,res)
            ts.append(sum(min(a[x],b.get((x+2)%m,0)) for x in res))
            updates+=i+j
        assert ts[1]<=ts[0]
        K=d+min(e,*ts)
        f=max(0,r-K)
        phi=prod(x-1 for x in p if w%x==0)
        L=(f+phi-1)//phi
        assert L<=h
        out.writerow([n,w,row['tag'],h,r,d,e,t,*ts,K,r-K,L,max(0,h-L-1),updates])
if __name__=='__main__':produce()
