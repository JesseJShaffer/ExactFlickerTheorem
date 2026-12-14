"""Independent Pven species and harmonic-partition checks from integer trial division."""
import itertools,json,sys
from fractions import Fraction as F
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'species_lp'))
from groups import heron,species,NAMES
def factors(d):
    x=d;f=[];s=2
    while s*s<=x:
        while x%s==0:
            f.append(s);x//=s
        s=3 if s==2 else s+2
    if x>1:f.append(x)
    return f
def main():
    tags=species(32768);counts={n:0 for n in NAMES};small=[]
    for d in range(2,32769):
        f=factors(d)
        if len(f)==1:
            tag='P2' if d==2 else 'P_pven'
            if d>2 and len(small)<11:small.append(d)
        elif f[0]==f[-1]:
            tag='PP'
        else:
            tag='Even_comp' if f[0]==2 else 'Pven_comp'
        assert tags[d]==tag
        counts[tag]+=1
    tests=0
    for n in range(1,len(small)+1):
        primes=tuple(small[:n])
        for k in range(1,min(6,n)+1):
            mean=sum(F(1,p)for p in primes)/k
            def loss(g):return max(abs(sum(F(1,p)for p in block)-mean)for block in g)
            other=min(loss([primes[a:b]for a,b in zip((0,)+cuts,cuts+(n,))]) for cuts in itertools.combinations(range(1,n),k-1))
            assert loss(heron(primes,k))==other
            tests+=1
    (HERE/'group_audit.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,
          independently_factored_multipliers=sum(counts.values()),species_counts=counts,brute_force_partition_tests=tests),
          sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
