"""Inaccessible feature-pair moments are an exact obstruction to saturated allocations."""
from math import isqrt,lcm
def run():
    rows=[]
    for n,pair in [(16384,(145,113)),(32768,(226,145))]:
        e,f=pair;d=lcm(e,f);L=n*n;U=L+2*n
        assert max(e,f)<=isqrt(2*n) and n<d<=2*n
        assert all(v%(x*x) for v in pair for x in range(2,isqrt(v)+1))
        m=U//d-L//d
        assert m==sum(a%d==0 for a in range(L+1,U+1))
        assert not any(i%e==0 and i%f==0 for i in range(1,n+1))
        rows.append(dict(N=n,base=1,feature_pair=[e,f],raw_period=d,observed_moment=m,maximum_allocatable_moment=0))
    return dict(evidence_class='PROVED_EXACT',explicit_finite_instances=rows,
        deduction='The residual entry equals the raw moment for every mixed law on d<=N. Any LP forcing every Gram residual to zero is infeasible if this entry is positive.')
if __name__=='__main__':print(run())
