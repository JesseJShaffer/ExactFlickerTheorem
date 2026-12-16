"""Clip the #053 read on the shell. Compare raw, successive and all replacements."""
from pathlib import Path
from itertools import combinations
from math import prod,comb
import sys
HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/'OppositeRails'))
from replay_rails import frozen,pulse,towers,src,U,LARGE,CASES,Counter,Q,json,sha256
src.cells.replay_fold.HERE=HERE

def independent(n,b,h,cols,ops,examples):
    bank=frozen(n)
    starts=[p for p in bank if p>b]
    L=n*n
    end=L+2*n
    counts=Counter()
    col=Counter()
    for x in range(L+1,end+1):
        if any(pulse(p,x) for p in bank if p<=b): continue
        hits=[p for p in starts if pulse(p,x)]
        assert hits==[p for p,top in towers(x,bank) if p<=n]
        ops['direct_address_reads']+=1
        for p in starts:
            w=p-1 if p in hits else -1
            assert w==p*(x//p-(x-1)//p)-1
            col[p]+=w
        counts[len(hits)]+=1
        for j in range(len(hits)+1):
            for S in combinations(hits,j):
                d=prod(S)
                counts[6+j]+=1
                assert pulse(d,x)
                if j!=2:continue
                rem=end//d
                t=[p for p in starts if p not in S]
                rank=2+max(i for i in range(min(3,len(t))+1) if prod(t[:i])<=rem)
                counts[18+rank]+=1
                if n<=160:
                    opt=max(i+2 for i in range(4) for group in combinations(t,i)
                            if prod(group)<=rem)
                    assert opt==rank
                    ops['subset_suprema']+=1
                if rank not in examples and S[1]!=starts[starts.index(S[0])+1]:
                    examples[rank]=dict(n=n,b=b,W=30,wave=x//30,slot=x%30,x=x,labels=hits,
                        pair=S,d=d,u=x//d,fill=t[:rank-2],next=t[rank-2],remaining=rem)
    assert [counts[k] for k in range(12)]==h[:12]
    assert [counts[k] for k in range(18,24)]==h[18:24]
    assert all(col[p]==p*c-h[6] for p,c in zip(starts,cols,strict=True))

def solve(read):
    ops,stats=Counter(),Counter()
    samples,examples,minimum={},{},{}
    failures=[]
    ns=[]
    for line in read.splitlines():
        n,b,*r=map(int,line.split())
        ns.append(n)
        assert b**19<=n**7<(b+1)**19 and b*b<=n<(b+1)**3 and b>=3
        primes=r[78::4]
        assert all(b<p<=n for p in primes)
        lo=sum(U//p for p in primes)
        hi=lo+len(primes)
        if n<=160 or n in (210,661,1030,2310,3500,10000):
            independent(n,b,r[:78:3],r[79::4],ops,examples)
        item={}
        for i,key in enumerate(CASES):
            t=r[i:78:3]
            hist=t[:6]
            V=t[6:12]
            P=hist[0]
            m,H,V2,V3,V4,V5=V
            assert not i or not P
            assert P==m-H+V2-V3+V4-V5
            assert V==[sum(comb(k,j)*t[k] for k in range(6)) for j in range(6)]
            assert H==sum(r[79+i::4])
            assert sum(t[14:18])==sum(t[20:24])==V2
            credits=[sum(Q(2*t[a+j],j) for j in range(2,6)) for a in (12,18)]
            assert Q(2*V2,5)<=credits[0]<=credits[1]
            drift=Q(H)-Q(lo*m,U)
            abs_loss=Q(sum(abs(h*U-m*(U//p))+m for h,p in zip(r[79+i::4],primes,strict=True)),U)
            assert abs(drift)<=abs_loss
            marks={'flat':m-H,'successive':m-H+Q(2*t[24],5),'all':m-H+Q(2*V2,5),
                   'powers':m-H+credits[0],'skipped':m-H+credits[1],
                   'unsigned':(1-Q(hi,U))*m-abs_loss+credits[1]}
            assert all(v<=P for v in marks.values())
            for label,v in marks.items():
                stats[key+'_'+label]+=int(v>0)
                if i:assert v<=0
                elif label not in minimum or Q(v,P)<minimum[label][0]:minimum[label]=(Q(v,P),n)
            if not i and m<=H:failures.append(n)
            stats[key+'_signed_positive']+=int(drift-Q(len(primes)*m,U)>0)
            stats[key+'_full_proxy']+=int(drift-credits[1]<Q(m,2000) and Q(hi,U)<=Q(999,1000))
            ops['physical_or_control_ledger']+=1
            item[key]=dict(hist=hist,moments=V,power_caps=t[14:18],unused_caps=t[20:24],
                    adjacent=t[24],above_seam=t[25],drift_upper=str(drift),credit=str(credits[1]),
                    floors={a:str(v) for a,v in marks.items()})
        if n in LARGE+[73,80,95,210,622,661,1030,3500]:
            samples[n]=dict(b=b,rate=[str(Q(lo,U)),str(Q(hi,U))],cases=item)
    assert ns==list(range(30,3501))+LARGE
    return dict(all_checks_ok=True,native_operator_receipts=ops,counts=stats,
        samples=samples,smallest={k:(str(v),n) for k,(v,n) in minimum.items()},
        flat_failures=failures,examples=examples,digest=sha256(read).hexdigest(),
        shells=len(ns),scope='Finite full-bank branch only. No large-onset bound used. Rate brackets use 2^60.')
if __name__=='__main__':
    assert __debug__
    print(json.dumps(solve(src.cells.replay_fold.sweep('height_scan.cpp')),sort_keys=True,separators=(',',':')))
