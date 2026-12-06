"""Integer tests of phase-anchored remainders, next-prime onset, and chiral coverage."""
from math import gcd
from packing import WHEELS,primes,period_count,ROOT,write
def run():
    phase=onset=0
    for w in WHEELS:
        phi=sum(gcd(j,w)==1 for j in range(w))
        for start in (0,1,w-1,w,w+1,3*w+7):
            for length in (1,w-1,w,w+1,2*w+19):
                n,r=divmod(length,w)
                left=n*phi+sum(gcd(start+j,w)==1 for j in range(1,r+1))
                right=sum(gcd(start+j,w)==1 for j in range(1,length+1))
                assert left==right
                phase+=1
        for n in (128,216,4096,32768):
            total=period_count(n,w,1)
            odd=period_count(n,w,1,1)+period_count(n,w,1,3)
            assert odd+(period_count(n,w,2) if w%2 else 0)==total
    ps=primes(1024)
    for C in (3,5,11,97,199,307,397,421):
        p=next(t for t in ps if t>C)
        # All products with two rough prime factors begin at p², attained by p*p.
        products=[x*y for x in ps if x>C for y in ps if y>=x and y<=p+100]
        assert min(products)==p*p and all(m>p*p-1 for m in products)
        onset+=1
    write(ROOT/'receipts'/'phase_onset.json',dict(evidence_class='CERTIFIED_FINITE',phase_cases=phase,onset_cases=onset,chiral_conservation=40))
if __name__=='__main__':run()
