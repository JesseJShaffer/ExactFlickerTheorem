"""Full-domain log-majorant primal witnesses from opened physical profiles."""
from pathlib import Path
from collections import Counter
from fractions import Fraction
import os,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from exact import Support,standard,primes,ln,S,T,ROOT,divisors,dump,ceildiv
from math import gcd,prod
def case(n):
    raw=Support(n);q=2*n;L=n*n;U=L+q
    tail=list(range(L+1,U+1));heads=[1]*q;fs=[[] for _ in range(q)]
    for p in primes(n):
        for i in range((-L-1)%p,q,p):
            while tail[i]%p==0:
                tail[i]//=p;heads[i]*=p;fs[i].append(p)
    fac={h:tuple(f)for h,f in zip(heads,fs)}
    counts=Counter(heads)
    marks=Counter()
    for h,v in counts.items():
        assert (h<=n or L<h<=U) and prod(fac[h])==h
        for d in divisors(fac[h],q):marks[d]+=v
    omitted=set(primes(q))-set(primes(n))
    for d in range(1,q+1):
        if d not in omitted:assert marks[d]==raw.row(d)
    witness=[[h,v]for h,v in sorted(counts.items())]
    out=[]
    for b in (1,2,6,30):
        den,aa,law,M,H=standard(raw,b);weight=0;K0=K1=0
        for h,v in counts.items():
            ws=v*sum(aa.get(d,0)for d in divisors(fac[h],q))**2 if gcd(h,b)==1 else 0
            weight+=ws;ll,hh=ln(h);K0+=ll*ws;K1+=hh*ws
        assert M==weight
        lo,hi=ln(L);low=Fraction(M*lo-K1,S)/H;high=Fraction(M*hi-K0,S)/H
        out.append(dict(N=n,base=b,physical_ratio_ticks_2_66=[str(low*T//1),str(-(-high*T//1))],
                        valid_optimum_upper_all_7_collars_ticks66=str(-(-high*T//1))))
    dump(HERE/'physical_laws'/f'{n}.json',dict(evidence_class='RETROSPECTIVE_CONTROL',N=n,all_head_profiles=witness,
        all_required_moment_rows=q-len(omitted),window_members=q,rows=out))
    return out
def main():
    files=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines();assert len(files)==8
    from hashlib import sha256
    for line in files:
        h,p=line.split();assert sha256((ROOT/p).read_bytes()).hexdigest()==h
    rows=sum((case(1<<e)for e in range(7,16)),[])
    dump(ROOT/'receipts/selberg_physical_primal.json',dict(evidence_class='RETROSPECTIVE_CONTROL',covered_collar_optimizations=7*len(rows),rows=rows))
if __name__=='__main__':main()
