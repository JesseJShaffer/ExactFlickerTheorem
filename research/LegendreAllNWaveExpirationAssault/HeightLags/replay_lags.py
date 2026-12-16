"""Transpose the prime-marked columns into shifts on the same three physical ledgers."""
from pathlib import Path
from itertools import combinations
from math import prod,comb
import sys
HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/'OppositeRails'))
from replay_rails import frozen,pulse,towers,src,U,LARGE,CASES,Counter,Q,json,sha256,isqrt
src.cells.replay_fold.HERE=HERE


def walk(n,b,fields,bins,ops,examples):
    bank=frozen(n)
    cells=src.cells.direct(n)
    marks={}
    counts=Counter()
    cap=n*n+2*n
    s=isqrt(n)
    for x in range(n*n+1,cap+1):
        if any(pulse(p,x) for p in bank if p<=b):continue
        hits=[p for p,h in towers(x,bank) if p<=n]
        rail=x%12 if x%12!=1 else 5
        B=[p for p in bank if p>b and (p<=s or p%12 not in (1,rail))]
        S=[p for p in B if pulse(p,x)]
        counts['m']+=1
        counts['G']+=not S
        for j in range(6):counts[j]+=comb(len(S),j)
        for pair in combinations(S,2):
            left=[p for p in B if p not in pair]
            k=2+max(j for j in range(min(len(left),3)+1) if prod(left[:j])*prod(pair)<=cap)
            counts['credit']+=60//k
        if any(p<=s for p in hits): continue
        f=sum(Q(2*a*c,x).denominator==x for a,c in cells.get(x,[]))
        assert bool(f)==(not S)
        if not f: continue
        t=(5,7,11).index(rail)
        counts[10+t]+=f
        marks[x]=(t,hits,f)
        ops['direct_primitive_cell_reads']+=1
    assert [counts[j] for j in range(6)]==fields[18:24]
    assert [counts[k] for k in ['m','G','credit',10,11,12]]==[fields[j] for j in [0,1,9,10,11,12]]
    independent=Counter()
    for x,(t,h,f) in marks.items():
        c=(4,12,12)[t]
        for p in h:
            assert x==p*(x//p)
            for lag in range(1,min(s//2,(cap-x)//(c*p))+1):
                y=x+p*c*lag
                if y not in marks or marks[y][0]!=t:continue
                _,other,g=marks[y]
                assert set(h).intersection(other)=={p}
                assert y//p==x//p+c*lag and pulse(p,y)
                assert not any(pulse(a,x//p) and pulse(a,y//p) for a in bank)
                ops['direct_shift_contacts']+=1
                if p+1<=2*fields[10+t]:
                    independent[t,lag]+=2*(p+1)*f*g
                    tag='same' if x%12==y%12 else 'flip'
                    if tag not in examples or n==210 and examples[tag]['N']<210:
                        examples[tag]=dict(N=n,head=b,chart=(5,7,11)[t],W=30,p=p,lag=lag,
                            rows=[dict(address=v,wave=v//30,slot=v%30,cofactor=v//p,
                                    factors=towers(v,bank),weight=marks[v][2]) for v in [x,y]])
    assert independent==bins


def read(n,row,cols,full,stats,ops,examples,minima):
    b,s,pair_count,*r=row
    assert 3<=b<=s==isqrt(n) and b**19<=n**7<(b+1)**19
    assert (len(r)-72)%5==0 and (len(cols)-27)%19==0
    F=cols[9:18]
    B=cols[18:27]
    raw=[0]*9
    err=[0]*9
    diagonal=[0]*9
    base=[0]*3
    nr=[0]*3
    for idx in range(27,len(cols),19):
        p=cols[idx]
        if p<=s:continue
        for a in src.SPLIT[p%12]:
            base[a]+=2*U//(p+1)
            nr[a]+=1
            for i in range(3):
                j=3*a+i
                h,d=cols[idx+1+j],cols[idx+10+j]
                err[j]+=abs(h*U-2*U*F[j]//(p+1))+1
                if (4 if not a else 12)*p>=2*n:assert h*h==d
                if p+1>2*F[j]:continue
                raw[j]+=(p+1)*(h*h-d)
                diagonal[j]+=(p+1)*d
    rate=Q(max(a+w for a,w in zip(base,nr)),U)
    rate_lo=Q(max(base),U)
    assert full[0]==b
    small=[p for p in full[79::4] if p<=s]
    lo=sum(U//p for p in small)
    out={}
    for i,name in enumerate(CASES):
        fields=r[i:72:3]
        M,G,P,e,bad,E2,high,L2,L3,c30,f0,f1,f2,rawQ,first,top,same,flip,*V=fields
        assert [f0,f1,f2]==F[i::3] and [M,e+bad]==V[:2]
        assert G==sum((-1)**j*v for j,v in enumerate(V))
        assert M==full[19+i] and P==full[1+i] and e==sum(full[80+i::4][:len(small)])
        assert G<=M and 2*G<=sum(F[i::3])+P+1 and (not i or P==0)
        flat=M-V[1]
        two=flat+Q(2*V[2],5)
        J=flat+Q(c30,30)
        assert flat<=two<=J<=G
        by=Counter()
        for k in range(72,len(r),5):
            a,lag=r[k:k+2]
            w=r[k+2+i]
            assert 1<=lag<=s//2 and a<3 and w>=0
            if w:by[a,lag]+=w
        if not i and (n<=160 or n in [210,511,661,1030,2310,3500]):walk(n,b,fields,by,ops,examples)
        assert rawQ==sum(by.values())==sum(raw[i::3])==same+flip
        assert flip==sum(w for (a,l),w in by.items() if not a and l%3)
        assert first==sum(w for (a,l),w in by.items() if l==1)
        assert [sum(w for (a,l),w in by.items() if a==j) for j in range(3)]==raw[i::3]
        costs={(a,l):Q(w,2*F[3*a+i]) for (a,l),w in by.items()}
        cost=sum(costs.values(),Q(0))
        short=sum(v for (a,l),v in costs.items() if l<=4)
        equal=sum(v for (a,l),v in costs.items() if a or l%3==0)
        d=sum(B[i::3])-Q(sum(base[j]*F[3*j+i] for j in range(3)),U)
        absolute=Q(sum(err[i::3]),U)
        def reserve(y):
            return (2*y-1)*(1-(rate if 2*y>=1 else rate_lo))
        checks={label:rate<=1 and reserve(y)>d for label,y in
                [('raw',flat),('two',two),('refund',J),('clear',G)]}
        checks.update(unsigned=rate<=1 and reserve(J)>absolute,
                      test_unpaid_cost_only=3*cost+Q(17*M,1000)<4*(2*J-1),
                      test_two_unevaluated=J>Q(M,3)+Q(1,2) and 5*cost<=4*M,
                      test_rate=3*V[1]<2*M, test_price=5*cost<=4*M)
        for tag,ok in checks.items():
            stats[name+'_'+tag]+=int(ok)
            if i and tag in ('raw','two','refund','clear','unsigned'):assert not ok
        early=e-Q(M*lo,U)
        stats[name+'_early_positive']+=int(early>Q(len(small)*M,U))
        if not i:
            for k,v in [('signed',(reserve(J)-d)/M),('railFloor',J/M),('reserve_after_3Q',
                (4*(2*J-1)-3*cost-Q(17*M,1000))/M),('price_slack',Q(4,5)-cost/M)]:
                if k not in minima or minima[k][0]>v:minima[k]=(v,n)
        ops['lag_and_column_equality']+=1
        out[name]=dict(M=M,G=G,primes=P,V=V,early=e,inert=bad,early_pairs=E2,
           early_delta=[str(early-Q(M*len(small),U)),str(early)],early_clear_inert=high,
           two_late=L2,depth3=L3,J=str(J),chart=F[i::3],rate_upper=str(rate),excess_upper=str(d),
           margin_lower=str(reserve(J)-d),cost=str(cost),through_4=str(short),same_rail=str(equal),
           flip=str(cost-equal),raw_lag1=first,raw_top=top,raw_sum=rawQ,checks=checks)
    return dict(b=b,s=s,unordered_pairs=pair_count,cases=out)


def main():
    ns=list(range(30,3501))+LARGE
    cuts=[max(b for b in range(1,isqrt(n)+1) if b**19<=n**7) for n in ns]
    (HERE/'.work/cuts.txt').write_text(''.join(f'{n} {b}\n' for n,b in zip(ns,cuts)))
    sweep=src.cells.replay_fold.sweep
    lag=sweep('lag_scan.cpp')
    gram=sweep('../ProjectiveGram/gram_scan.cpp')
    full=sweep('../KorialHeight/height_scan.cpp')
    def check(raw,path,name):
        h=sha256(raw).hexdigest()
        assert h==json.loads((HERE.parent/path).read_text())[name]
        return h
    G=check(gram,'ProjectiveGram/receipt_pairs.json','sha256')
    H=check(full,'KorialHeight/receipt_height.json','digest')
    samples,examples,minima={},{},{}
    stats,ops=Counter(),Counter()
    for n,x,y,z in zip(ns,lag.splitlines(),gram.splitlines(),full.splitlines(),strict=True):
        a,*r=map(int,x.split())
        b,*c=map(int,y.split())
        d,*v=map(int,z.split())
        assert a==b==d==n
        w=read(n,r,c,v,stats,ops,examples,minima)
        if n in LARGE+[30,60,210,661,1030,2310,3500]: samples[n]=w
    return dict(all_checks_ok=True,shells=len(ns),native_operator_receipts=ops,
        samples=samples,examples=examples,stats=stats,minima={a:[str(x),n] for a,(x,n) in minima.items()},
        digests=dict(lag=sha256(lag).hexdigest(),gram=G,full=H),unit=U,
        scope="The signed gate uses the exact finite head. test_* ignores the onset and is diagnostic only.")
if __name__=='__main__':
    assert __debug__
    print(json.dumps(main(),sort_keys=True,separators=(',',':')))
