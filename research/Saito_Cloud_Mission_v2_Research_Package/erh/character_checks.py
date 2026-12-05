"""Exact finite character, twisted factorial and two-sided channel checks."""
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path
import json

TICK = 10**18

def primes_to(n):
    b = bytearray(b'\1') * (n+1)
    b[:2] = b'\0\0'
    for p in range(2,isqrt(n)+1):
        if b[p]:
            b[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if b[p]]

def primes_band(lo,hi):
    basis=primes_to(isqrt(hi))
    for start in range(lo+1,hi+1,2**19):
        end=min(start+2**19-1,hi)
        mask=bytearray(b'\1')*(end-start+1)
        for p in basis:
            first=max(p*p,((start+p-1)//p)*p)
            if first<=end:
                mask[first-start::p]=bytes((end-first)//p+1)
        i=mask.find(b'\1')
        while i!=-1:
            yield start+i
            i=mask.find(b'\1',i+1)

def class_number(D):
    """Reduced primitive binary quadratic forms of fundamental discriminant -D."""
    count=0
    for a in range(1,isqrt(D//3)+1):
        for b in range(-a,a+1):
            c,r=divmod(b*b+D,4*a)
            if r or c<a or gcd(gcd(a,b),c)!=1:
                continue
            if b<0 and (abs(b)==a or a==c):
                continue
            count+=1
    return count

def character(D):
    assert D%4==3 and D in primes_to(D)
    res=[-1]*D
    for a in range(1,D):
        res[a*a % D]=1
    res[0]=0
    return res

def band(D):
    sig=character(D)
    lo,hi=D*D,2*D*D
    rows={r:[[0,0,0],[0,0,0]] for r in (1,5,7,11)}
    for p in primes_band(lo,hi):
        a=rows[p%12][int(sig[p%D]<0)]
        t=TICK//p
        a[0]+=1
        a[1]+=t
        a[2]+=t+int(TICK%p!=0)
    groups=[]
    for r1,r2 in ((1,11),(5,7)):
        s=[sum(rows[r][0][i] for r in (r1,r2)) for i in range(3)]
        t=[sum(rows[r][1][i] for r in (r1,r2)) for i in range(3)]
        # sharp gap = 2 min(split,inert)/(split+inert)
        lower=2*min(s[1],t[1])*TICK//(s[2]+t[2])
        groups.append(dict(residues=[r1,r2],split_count=s[0],inert_count=t[0],
                           split_mass_ticks=s[1:],inert_mass_ticks=t[1:],gap_lower_ticks=lower))
    split=[sum(a['split_mass_ticks'][i] for a in groups) for i in range(2)]
    h=class_number(D)
    return dict(D=D,reduced_form_count=h,L1_over_pi_squared=str(Fraction(h*h,D)),
                strict_lower_endpoint=lo,inclusive_upper_endpoint=hi,tick=TICK,
                split_harmonic_ticks=split,reversal_even_channels=groups,
                two_sided_relative_gram_gap_lower_ticks=min(a['gap_lower_ticks'] for a in groups))

def check_projection(D,heads,groups,Y,Z):
    """Compare every formal prime-log coefficient; no transcendental comparison."""
    W=prod(heads)
    mu={1:1}
    for p in heads:
        mu.update({d*p:-v for d,v in list(mu.items())})
    phi=lambda g:prod(p-1 for p in heads if g%p==0)
    b={d:Fraction(mu[d])-sum(Fraction(phi(g)*mu[d//g],len(groups)) for g in groups if d%g==0) for d in mu}
    sig=character(D)
    chi=lambda n:sig[n%D]
    a=lambda j:sum(v for d,v in b.items() if j%d==0)
    assert sum(v/d for d,v in b.items())==0
    period=W*D//gcd(W,D)
    assert sum(chi(j)*a(j) for j in range(1,period+1))==0
    sp=primes_to(Z)
    factor=[0]*(Z+1)
    for p in sp:
        for m in range(p,Z+1,p):
            if factor[m]==0:
                factor[m]=p
    lhs={p:Fraction(0) for p in sp}
    for d,v in b.items():
        for m in range(Y//d+1,Z//d+1):
            h=m
            coeff=v*chi(d*m)/(d*m)
            while h>1:
                p=factor[h]
                lhs[p]+=coeff
                h//=p
    jumps=[chi(j)*a(j)/j for j in range(1,Z+1)]
    prefix=[Fraction(0)]
    for t in jumps:
        prefix.append(prefix[-1]+t)
    rhs={}
    for p in sp:
        r=p
        v=Fraction(0)
        while r<=Z:
            v+=Fraction(chi(r),r)*(prefix[Z//r]-prefix[Y//r])
            r*=p
        rhs[p]=v
    assert lhs==rhs
    return dict(D=D,W=W,groups=groups,Y=Y,Z=Z,period=period,balanced=True,
                checked_prime_log_coefficients=len(sp),nonzero_coefficients=sum(v!=0 for v in rhs.values()))

def rough_species_check(D):
    from array import array
    Y,Z=D*D,D**8
    if D==4:
        chi=lambda n:0 if n%2==0 else (1 if n%4==1 else -1)
    else:
        sign=character(D)
        chi=lambda n:sign[n%D]
    sp=primes_to(Z)
    lpf=array('I',[0])*(Z+1)
    for p in reversed(sp):
        lpf[p::p]=array('I',[p])*(Z//p)
    lo=hi=hlo=hhi=0
    counts={}
    q3_counts={}
    examples={}
    subwindow_primes=set()
    subwindow_split=set()
    subwindow_q3=0
    for n in range(Y+1,Z+1):
        if lpf[n]<=Y: continue
        m=n
        fs=[]
        while m>1:
            p=lpf[m]
            fs.append(p)
            m//=p
        rank=len(fs)
        distinct=len(set(fs))
        assert 1<=rank<=3
        first,co=fs[0],n//fs[0]
        octant=(chi(first),chi(co))
        pigments=[chi(p) for p in fs]
        assert chi(n)==prod(pigments)==prod(octant)
        all_inert=all(v==-1 for v in pigments)
        all_split=all(v==1 for v in pigments)
        if n<=Y*Y:
            assert rank==1
            subwindow_primes.add(n)
            if chi(n)==1:
                assert octant==(1,1)
                subwindow_split.add(n)
            if octant==(-1,-1):
                subwindow_q3+=1
        if all_inert:
            assert chi(first)==-1
            if chi(n)==1:
                assert octant==(-1,-1) and rank==2
                assert (1<<rank)-4==0
                assert (1<<distinct)-4==(-2 if first==co else 0)
        if octant==(-1,-1):
            species=("two_distinct_inert" if rank==2 and distinct==2 else
                     "inert_square" if rank==2 and distinct==1 else
                     "rank3_squarefree" if rank==3 and distinct==3 else
                     "rank3_repeated")
            assert rank==2 or (rank==3 and pigments.count(-1)==2 and pigments.count(1)==1)
            assert not all_split
            if species not in q3_counts:
                q3_counts[species]={"count":0, "Omega":rank,"omega":distinct,
                                     "two_pow_Omega_minus_4":(1<<rank)-4,
                                     "two_pow_omega_minus_4":(1<<distinct)-4, "r_PX":0}
            q3_counts[species]["count"]+=1
            if species not in examples:
                examples[species]={"physical_n":n,"factors":fs,"character_signs":pigments,
                                   "lpf_sign":octant[0],"cofactor_sign":octant[1]}
        if not all_split:
            continue
        key=f"rank{len(fs)}_distinct{len(set(fs))}"
        counts[key]=counts.get(key,0)+1
        w=1<<len(set(fs))
        lo+=w*TICK//n
        hi+=(w*TICK+n-1)//n
        if len(fs)==1:
            hlo+=TICK//n
            hhi+=(TICK+n-1)//n
    h1=Fraction(hhi,TICK)
    upper=2*h1+2*h1*h1+Fraction(4,3)*h1**3+Fraction(2,3)*h1/(Y*Y)
    assert 2*hlo <=hi and Fraction(lo,TICK)<=upper
    independent=set(primes_band(Y,Y*Y))
    assert subwindow_primes==independent and subwindow_q3==0
    assert subwindow_split=={p for p in independent if chi(p)==1}
    assert all(kind in examples for kind in ("two_distinct_inert","inert_square","rank3_squarefree"))
    split_powers={p:[] for p in sp if Y<p and p*p<=Z and chi(p)==1}
    for p,expected in split_powers.items():
        t=p
        while t<=Z:
            # Local lambda(p^a)−lambda(p^(a−2)), at every positive exponent.
            exponent=len(expected)+1
            px=sum(chi(p)**u for u in range(exponent+1))-sum(chi(p)**u for u in range(exponent-1))
            assert px==2
            expected.append(px)
            t*=p
    return dict(D=D,Y=Y,Z=Z,split_harmonic_ticks=[hlo,hhi],rough_PX_harmonic_ticks=[lo,hi],
                species_counts_with_all_factors_split=counts,cubic_upper_ticks=-((-upper*TICK)//1),
                Q3_actual_counts_and_moments=q3_counts,Q3_actual_witnesses=examples,
                strict_square_subwindow={"lower_open":Y,"upper_closed":Y*Y,
                  "rough_addresses":len(subwindow_primes),"split_Q1_prime_addresses":len(subwindow_split),
                  "Q3_count":subwindow_q3,"independent_segmented_prime_set_match":True},
                split_prime_power_local_PX={"bases_tested_to_second_power":len(split_powers),
                  "max_exponent_tested":max(map(len,split_powers.values())),
                  "all_positive_exponents_value":2})

def main():
    data={'split_mass_coverage':'True split-prime harmonic mass on (D^2,2D^2], a rigorous partial lower bound for (D^2,D^8].',
          'finite_contraction':'Selected mod-12 reversal-even harmonic prime Gram. This is a diagnostic with physical masses as input.',
          'projection_checks':[check_projection(7,[2,3,5],[6,5],49,1024),
                               check_projection(7,[2,3,5,7],[14,15],49,1024)],
          'inert_square':{'D':4,'p':19,'n':19*19,'chi_p':-1,'chi_n':1,'Omega':2,'omega':1,'Omega_moment':0,'Phi_odd':-2,'r_PX':0},
          'rough_species_checks':[rough_species_check(D) for D in (4,7)],
          'bands':[band(D) for D in (163,907,2683,5923)]}
    Path(__file__).with_name('character_receipt.json').write_text(json.dumps(data,indent=2)+'\n')
    print([(r['D'],r['split_harmonic_ticks'],r['two_sided_relative_gram_gap_lower_ticks']) for r in data['bands']])
if __name__=='__main__':
    main()
