"""Recover pointwise Geode losses and shell proof reach from the complete W+ rank tables."""
import csv
import gzip
import json
from math import comb,prod
from pathlib import Path
ROOT=Path(__file__).resolve().parent
DEGREES=(5,6,7)
def geode(d,r):
    t=comb(d+1,2)
    return sum((-1)**j*comb(r,j)*c for j,c in
               enumerate([t]*(d-1)+[t-1,t-d]))
def run():
    # Smallest product of eight distinct split primes is above the physical ceiling.
    least8=prod([5,13,17,29,37,41,53,61])
    assert least8>(250001**2-1)
    assert [geode(7,r) for r in range(8)]==[28,0,0,0,0,0,-1,0]
    assert [geode(6,r) for r in range(8)]==[21,0,0,0,0,1,0,0]
    assert [geode(5,r) for r in range(8)]==[15,0,0,0,-1,0,0,-20]
    loss={d:[abs(geode(d,r)) if r else 0 for r in range(13)] for d in DEGREES}
    stats={};top=0
    with gzip.open(ROOT/'b/tomography_by_shell.csv.gz','rt') as f:
        reader=csv.reader(f);columns=next(reader)
        idx=columns.index('rank_0');species=columns.index('P-A')
        for row in reader:
            n,j=int(row[0]),int(row[1]);top=max(n,top)
            if n<2:continue
            ranks=list(map(int,row[idx:idx+13]));p=int(row[species]);assert p==ranks[0]
            if j>=0:assert not any(ranks[8:])
            rankmax=max((r for r,count in enumerate(ranks) if count),default=0)
            d5=sum(x*y for x,y in zip(loss[5],ranks))//15
            d6=sum(x*y for x,y in zip(loss[6],ranks))//21
            d7=sum(x*y for x,y in zip(loss[7],ranks))//28
            if j>=0:
                assert (d5,d6,d7)==((ranks[4]+20*ranks[7])//15,ranks[5]//21,ranks[6]//28)
            for lim in (10000,100000,250000):
                if n>lim:continue
                v=stats.setdefault((j,lim),dict(shells=0,hit=0,G5_positive=0,G7_positive=0,
                    G5_matches_exact=0,U6_matches_exact=0,G7_matches_exact=0,
                    maximum_rank=0,largest_rank6_population=0,largest_rank5_population=0,
                    rank6_population_argmax=0))
                v['shells']+=1;v['hit']+=p>0;v['G5_positive']+=p>d5;v['G7_positive']+=p>d7
                v['G5_matches_exact']+=p==0 or d5==0
                v['G7_matches_exact']+=p==0 or d7==0
                v['U6_matches_exact']+=d6==0 or p==sum(ranks)
                v['maximum_rank']=max(v['maximum_rank'],rankmax)
                if ranks[6]>v['largest_rank6_population']:
                    v['largest_rank6_population']=ranks[6];v['rank6_population_argmax']=n
                v['largest_rank5_population']=max(v['largest_rank5_population'],ranks[5])
    out={'max_N':top,'minimum_eight_distinct_split_prime_product':least8,'aggregates':
         [dict(J=j,max_N=lim,**v) for (j,lim),v in sorted(stats.items()) if v['shells']==lim-1]}
    (ROOT/'rank_and_hit_audit.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':run()
