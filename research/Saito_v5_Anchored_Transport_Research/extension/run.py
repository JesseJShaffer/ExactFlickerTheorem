"""Exact rough-species boundaries, split PrimeEX onsets and square-shell indices."""
import argparse, json
from bisect import bisect_right, bisect_left
from math import gcd, isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

def next_prime(n,accept=lambda x: True):
    x=n+1
    while not (prime(x) and accept(x)): x+=1
    return x

def jacobi(a,b):
    result=1; a%=b
    while a:
        while a%2==0:
            a//=2
            if b%8 in (3,5): result=-result
        if a%4==b%4==3: result=-result
        a,b=b%a,a
    return result if b==1 else 0

def build():
    rows=[]; cutoff=next_prime(43)*43**2
    lpf=list(range(cutoff+1))
    for p in range(2,isqrt(cutoff)+1):
        if lpf[p]==p:
            for n in range(p*p,cutoff+1,p):
                if lpf[n]==n:lpf[n]=p
    ps=[p for p in range(2,cutoff+1) if lpf[p]==p]
    for p in ps[:bisect_right(ps,43)]:
        q=next_prime(p); r=next_prime(q)
        first=p*q; stop=p*p*q
        composites=[z for z in range(p,stop+1) if p<=lpf[z]<z]
        assert composites[:2]==[p*p,p*q]
        def rank(z):
            k=0
            while z>1:
                z//=lpf[z]; k+=1
            return k
        assert [z for z in composites if rank(z)>=3]==[p**3,stop]
        band=[z for z in composites if p*q<=z<q*q]
        products=[p*b for b in ps if q<=b<=(q*q-1)//p]
        assert sorted(set(band)-set(products)) == ([8] if p==2 else [])
        assert len(products)==bisect_right(ps,(q*q-1)//p)-bisect_left(ps,q)
        for u in [p*p,p*q-1,p*q,q*q-1,p**3,stop-1]:
            semis=sum(bisect_right(ps,u//a)-bisect_left(ps,a) for a in ps[bisect_left(ps,p):bisect_right(ps,isqrt(u))])
            assert semis==sum(rank(z)==2 for z in composites if z<=u)
            rough=sum(lpf[z]>=p for z in range(2,u+1))
            assert rough-semis-int(u>=p**3)==bisect_right(ps,u)-bisect_left(ps,p)
        rows.append(dict(p=p,q=q,r=r,first_distinct_two=p*q,first_mixed_three=stop,first_distinct_three=p*q*r,
                         band_semiprimes=len(products),exceptional_band_cubes=int(p==2),
                         full_initial_shells_after_p_squared=isqrt(p*q)-p,first_hit_shell=isqrt(p*q)))
    seams=[]
    for d in (7,11,163,427,907,1483,2683,5923):
        y=d*d;p=next_prime(y);q=next_prime(p)
        s=next_prime(y,lambda a:jacobi(a,d)==1)
        t=next_prime(s,lambda a:jacobi(a,d)==1)
        seams.append(dict(D=d,Y=y,old_square=y*y,p=p,q=q,first_rough_square=p*p,
                          distinct_rough=p*q,p_split=jacobi(p,d)==1,s=s,t=t,
                          first_active_square=s*s,first_active_distinct=s*t,
                          extra_through=s*t-1-y*y))
    return dict(roughness='LPF≥p, exclude 1; p first unsifted prime',small=rows,primeEX=seams)

if __name__=='__main__':
    pa=argparse.ArgumentParser(); pa.add_argument('--write',action='store_true');opts=pa.parse_args()
    result=build(); path=HERE/'onsets.json'
    if opts.write:path.write_text(json.dumps(result,indent=2)+'\n')
    else: assert json.loads(path.read_text())==result
    print('Verified rough onset, reciprocal semiprime counts and all eight character-specific seams.')
