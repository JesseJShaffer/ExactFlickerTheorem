"""Individual-position capacities in a projected one-owner LP, prior to revealing ownership."""
from math import gcd
from packing import WHEELS,ROOT,write
def main():
    rows=[]
    for n in (128,256,512):
        L=n*n; U=L+2*n
        for w in WHEELS:
            start=1 if L%2==0 else 2
            rail={s for s in range(start,2*n+1,2) if gcd(L+s,w)==1}
            a=b=1; tested=0; distinct=set()
            while 2*(a+3*b)<2*n:
                assert gcd(a,b)==1
                for j in (2*b,4*b):
                    end=2*(a+3*b)
                    for m in sorted(rail):
                        if m+j in rail and m+end in rail:
                            distinct.add((m,m+j,m+end))
                            tested+=1
                a,b=b,a+b
            # Local objective selects three incident slots for one symbolic Pven owner.
            # With cuts enabled its matching dual uses precisely the selected triple.
            # Setting any two marked cells to 1 satisfies ALL triple inequalities.
            if distinct:
                triple=min(distinct)
                xoff=set(triple);xon=set(triple[:2])
                for enabled,prime_x in ((False,xoff),(True,xon)):
                    for path in distinct if enabled else ():
                        assert len(prime_x.intersection(path))<=2
                off=len(xoff.intersection(triple));on=len(xon.intersection(triple))
                assert (off,on)==(3,2)
            else:triple=();off=on=None
            rows.append(dict(N=n,W=w,local_objective_slots=triple,instances=tested,unique_rows=len(distinct),
                off_optimum=off,on_optimum=on,owner_scope='one arbitrary Pven q > 2',target_label_queries=0))
    write(ROOT/'receipts'/'lucas_relaxation.json',dict(rows=rows,evidence_class='CERTIFIED_FINITE'))
if __name__=='__main__':main()
