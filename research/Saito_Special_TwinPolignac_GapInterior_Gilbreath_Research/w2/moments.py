"""Finite divisor moment engine. Every queried two-arm product is at most Q."""
from fractions import Fraction
from math import comb, prod, gcd
from itertools import combinations
import subprocess
SHAPES=[(i,j) for i in range(8) for j in range(8-i)]
DEGREES={'P3':3,'Bonf3':3,'P5':5,'Bonf5':5,'P7':7,'Bonf7':7}
def polys(a,b):
    r=a+b
    bon=lambda k:sum((-1)**i*comb(r,i)for i in range(k+1))
    return {'P3':(4-r)*((1-r)*(5-r)+2*a*b)//2,'Bonf3':bon(3),
            'P5':9*bon(5)+comb(a,2)*comb(b,2)*(r-5),'Bonf5':bon(5),
            'P7':16*bon(7)+comb(a,3)*comb(b,3)*(r-7),'Bonf7':bon(7)}
def coefficients():
    def diff(name,i,j):
        return sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*polys(a,b)[name]
                   for a in range(i+1)for b in range(j+1))
    coeff={n:{(i,j):diff(n,i,j) for i,j in SHAPES if i+j<=deg}for n,deg in DEGREES.items()}
    for a in range(13):
        for b in range(13):
            for name,cs in coeff.items():
                price=sum(v*comb(a,i)*comb(b,j)for(i,j),v in cs.items())
                assert price==polys(a,b)[name]
                if a+b:assert price<=0
    assert polys(3,3)['P5']==0 and polys(3,3)['Bonf5']==-1
    return coeff
def atom_counts(tot,p,d):
    """All compatible subset pairs. t[1] weights a pair by gcd(d1,d2)."""
    out={k:v[:] for k,v in tot.items()}
    for (i,j),(v,w) in tot.items():
        for di,dj,h in ((1,0,1),(0,1,1),(1,1,p if d%p==0 else 0)):
            t=(i+di,j+dj)
            if sum(t)<=7 and h:
                out[t][0]+=v;out[t][1]+=h*w
    return out
def all_moments(exe,wick):
    co=coefficients()
    headers=[];wmap={}
    for (L,Q,d),lines in wick.items():
        if L!=1000000:continue
        headers.append(f'{Q} {d} {lines[-1][0]}')
        for p,end,s,cen,t,tc,n,maxq in lines:wmap[Q,d,p]=s
    output=subprocess.check_output([exe],input=('\n'.join(headers)+'\n').encode()).splitlines()
    full=[];rows=[];summary=[];last=None;checks=0
    for raw in output:
        q,d,p,*values=map(int,raw.split()); assert len(values)==3*len(SHAPES)
        if (q,d)!=last:
            moments={k:[0,0,0] for k in SHAPES};moments[0,0]=[q,1,1]
            tot={k:[0,0] for k in SHAPES};tot[0,0]=[1,1]
            first={};prime_list=[]
            cell={'Q':q,'d':d,'first_clipped_active_prime':first,
                  'strictly_better_than_equal_degree_Bonferroni':{k:[]for k in ('P3','P5','P7')},
                  'strictly_better_than_signed_Wick':{k:[]for k in ('P3','P5','P7')}}
            summary.append(cell);last=(q,d)
        tot=atom_counts(tot,p,d);prime_list.append(p)
        for k,key in enumerate(SHAPES):
            for h in range(3):moments[key][h]+=values[3*k+h]
        # Max number of distinct head primes on each arm by the squarefree minimum product.
        def cap(U):
            t=1
            for a,r in enumerate(prime_list):
                if t*r>U:return a
                t*=r
            return len(prime_list)
        A,B=cap(1000000+q),cap(1000000+q+d)
        upper={}
        for i,j in sorted(SHAPES,key=sum):
            hit,visible_w,seen=moments[i,j];ways,total_w=tot[i,j]
            assert total_w>=visible_w and ways>=seen
            # For an omitted atom raw=u*v>Q with common factor g, the
            # single admissible CRT class has physical count at most g.
            hi=hit+total_w-visible_w
            if i:hi=min(hi,upper[i-1,j]*max(0,A-i+1)//i)
            if j:hi=min(hi,upper[i,j-1]*max(0,B-j+1)//j)
            upper[i,j]=hi;assert hi>=hit
        candidate={}
        for name,cs in co.items():
            degree=DEGREES[name]
            missing=sum(tot[k][0]-moments[k][2] for k,v in cs.items() if v)
            known=sum(v*moments[k][0] for k,v in cs.items())
            lower=known+sum(min(v,0)*(upper[k]-moments[k][0]) for k,v in cs.items())
            higher=known+sum(max(v,0)*(upper[k]-moments[k][0]) for k,v in cs.items())
            denom=cs[0,0];floor= -(-lower//denom)
            candidate[name]=[known,lower,higher,denom,floor,missing]
            if missing and name not in first:first[name]=p
        for name in ('P3','P5','P7'):
            deg=DEGREES[name];bound=candidate[name][4]
            if bound>candidate['Bonf'+str(deg)][4]:cell['strictly_better_than_equal_degree_Bonferroni'][name].append(p)
            if bound>wmap[q,d,p]:cell['strictly_better_than_signed_Wick'][name].append(p)
        if len(prime_list)<=6:
            # Independent fixed-subset enumeration; uses a fresh CRT inverse on
            # each (u,v), with no access to physical primality or per-slot ranks.
            for i,j in SHAPES:
                if i+j>7:continue
                total=0;terms=0;wt=0
                for aa in combinations(prime_list,i):
                    u=prod(aa)
                    for bb in combinations(prime_list,j):
                        v=prod(bb);g=gcd(u,v)
                        if d%g or u*v>q:continue
                        h=v//g;k=(-d//g*pow(u//g,-1,h))%h if h>1 else 0
                        period=u*h;addr=u*k
                        total+=(1000000+q-addr)//period-(1000000-addr)//period
                        terms+=1;wt+=g
                assert [total,wt,terms]==moments[i,j];checks+=1
        rows.append({'Q':q,'d':d,'p':p,'signed_Wick_uniform':wmap[q,d,p],'prices':candidate})
        if p==int(next(h for h in headers if h.startswith(f'{q} {d} ')).split()[2]):
            cell['last_prefix_prime']=p
    return dict(evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,L=1000000,
           raw_support='d1*d2 <= Q; common compatible factors included on both arms',
           remainder='Missing compatible atom mass <= gcd(d1,d2) when d1*d2>Q. Rank caps propagate total moments. Positive coefficients use a zero missing lower endpoint; negative ones use certified missing upper endpoints.',
           output_columns=['observed_numerator','lower_with_omitted_terms','upper_with_omitted_terms','denominator','ceil_certified_lower','number_omitted_compatible_atoms'],
           coefficient_table={n:[[i,j,v]for(i,j),v in co[n].items()if v]for n in co},
           parity_nonzero_faces=168,independent_subset_moment_checks=checks,comparison=summary,rows=rows)
