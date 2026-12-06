"""Maximal fully supported principal index sets (Bron–Kerbosch with pivoting)."""
from math import lcm
def maximal(ns,b,m,Q):
    neighbours=[sum(1<<j for j,f in enumerate(ns) if i!=j and lcm(b*lcm(e,f),m)<=Q) for i,e in enumerate(ns)]
    def visit(active,possible,excluded):
        if possible==0 and excluded==0:
            yield active;return
        both=possible|excluded
        if not both:return
        pivot=max((j for j in range(len(ns)) if both>>j&1),key=lambda j:(possible&neighbours[j]).bit_count())
        take=possible&~neighbours[pivot]
        while take:
            bit=take&-take;j=bit.bit_length()-1;take^=bit
            yield from visit(active|bit,possible&neighbours[j],excluded&neighbours[j])
            possible^=bit;excluded|=bit
    return visit(0,(1<<len(ns))-1,0)
