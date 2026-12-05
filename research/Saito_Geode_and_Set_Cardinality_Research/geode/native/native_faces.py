"""Native cubic subfaces of a projected V13 row. Production uses clipped CRT moment sums."""
import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import isqrt, gcd
from pathlib import Path

SCALE=10**50
ZERO=(0,0,0)

def primes_upto(n):
    sieve=bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if sieve[p]]

def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

def cubert(n):
    a,b=0,1
    while b**3<=n:
        b*=2
    while b-a>1:
        c=(a+b)//2
        if c**3<=n:
            a=c
        else:
            b=c
    return a

def moments(a,d,b):
    if b<a:
        return ZERO
    n=1+(b-a)//d
    s=n*(n-1)//2
    q=n*(n-1)*(2*n-1)//6
    return (n,n*a+d*s,n*a*a+2*a*d*s+d*d*q)

def clip(a,d,b,m,r):
    g=gcd(d,m)
    if (r-a)%g:
        return None
    m_reduced=m//g
    h=(r-a)//g*pow(d//g,-1,m_reduced)%m_reduced if m_reduced>1 else 0
    first=a+d*h
    return (first,d*m_reduced,b) if first<=b else None

def sub(left,right):
    return tuple(x-y for x,y in zip(left,right))

def clear_moments(a,d,b,forbidden,depth):
    if a>b:
        return ZERO
    if a+d>b:
        return (1,a,a*a) if all(a%p not in fs for p,fs in forbidden[:depth]) else ZERO
    total=moments(a,d,b)
    for i in range(depth):
        p,fs=forbidden[i]
        for r in fs:
            hit=clip(a,d,b,p,r)
            if hit is not None:
                total=sub(total,clear_moments(*hit,forbidden,i))
        if total[0]==0:
            break
    return total

def row(M,ell):
    E=2*M
    z=cubert(E)
    A,U=max(ell,M//ell+1),(E-3)//ell
    if not (prime(ell) and ell>isqrt(M-1) and ell>z and A<=U and z>=3 and A>isqrt(U)):
        raise ValueError('Requires nonempty prime-owner V13 row, ell>sqrt(M-1), ell>z>=3 and A>sqrt(U)')
    primes=primes_upto(max(isqrt(M-1),z,isqrt(U)))
    forbidden=[]
    for q in primes:
        if q>max(z,isqrt(U)):
            break
        residues={0} if q<=isqrt(U) else set()
        if q<=z:
            residues.add((E*pow(ell,-1,q))%q)
        forbidden.append((q,tuple(sorted(residues))))
    cells=defaultdict(lambda:[0]*6)
    for p in primes:
        if p<=z:
            continue
        b=min(U,(E-p*p)//ell)
        if b<A:
            break
        # p <= sqrt(M-1) < ell; inverse exists.
        a=A+(E*pow(ell,-1,p)-A)%p
        if a>b:
            continue
        for k4 in (1,3):
            ap=clip(a,p,b,4,k4)
            if not ap:
                continue
            first,d,top=ap
            last=first+(top-first)//d*d
            m=clear_moments(first,d,last,forbidden,len(forbidden))
            if not m[0]:
                continue
            # Proper lower-SQ and upper-SQ diagonals each fix a single value of k.
            special=set()
            if (E-p*p)%ell==0:
                special.add((E-p*p)//ell)
            special.add(ell)
            data=[]
            for k in sorted(special):
                if first<=k<=last and (k-first)%d==0 and all(k%q not in fs for q,fs in forbidden):
                    one=(1,k,k*k)
                    m=sub(m,one)
                    data.append(('SQ_A' if E-ell*k==p*p else 'P_B','SQ_A' if k==ell else 'P_B',one,k,k))
            if m[0]:
                data.append(('P_B','P_B',m,first,last))
            hi4=ell*k4%4;lo4=(E-hi4)%4
            sign=(1 if lo4==1 else -1)*(1 if hi4==1 else -1)
            for lower,upper,(n,s,q),lo,hi in data:
                dest=cells[(lower,upper,lo4,hi4)]
                dest[0]+=n;dest[1]+=s;dest[2]+=q
                dest[3]+=E*ell*s-ell*ell*q
                denlo=(ell*hi*(E-ell*hi))**2
                denhi=(ell*lo*(E-ell*lo))**2
                low=n*SCALE//denhi
                high=-(-n*SCALE//denlo)
                dest[4]+=low if sign>0 else -high
                dest[5]+=high if sign>0 else -low
    output={k:v for k,v in sorted(cells.items())}
    return z,output

def brute(M,ell):
    E=2*M;A=max(ell,M//ell+1);U=(E-3)//ell;z=cubert(E)
    data=defaultdict(lambda:[0,0,0,0,Fraction(0)])
    for k in range(A,U+1):
        if not prime(k):continue
        x=E-ell*k
        if x<z+1: continue
        p=next((p for p in range(2,isqrt(x)+1) if x%p==0),None)
        if p is None or p<=z:continue
        assert prime(x//p) and x<=M
        y=ell*k
        s=x*y
        key=('SQ_A' if p*p==x else 'P_B','SQ_A' if k==ell else 'P_B',x%4,y%4)
        dest=data[key]
        for i,t in enumerate((1,k,k*k,s)):dest[i]+=t
        dest[4]+=Fraction((1 if x%4==1 else -1)*(1 if y%4==1 else -1),s*s)
    return data

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--midpoint',action='append',required=True,type=int)
    cli.add_argument('--owners',type=int,default=3)
    cli.add_argument('--oracle',action='store_true')
    cli.add_argument('--output',type=Path)
    a=cli.parse_args()
    if a.owners<=0:cli.error('positive owner count required')
    rows=[]
    for M in a.midpoint:
        ell=isqrt(M-1);done=0
        while done<a.owners:
            ell+=1
            if not prime(ell):continue
            done+=1
            z,cs=row(M,ell)
            if a.oracle:
                literal=brute(M,ell)
                assert cs.keys()==literal.keys()
                for key,v in cs.items():
                    assert v[:4]==literal[key][:4]
                    assert v[4]<=SCALE*literal[key][4]<=v[5]
            entries=[{'face':list(k),'moments':v[:4],'signed_Catalan_interval':v[4:]} for k,v in cs.items()]
            rows.append({'M':M,'ell':ell,'z':z,'count':sum(v[0] for v in cs.values()),'faces':entries})
    totals=defaultdict(int)
    mur=0
    for r in rows:
        for f in r['faces']:
            totals['/'.join(f['face'][:2])]+=f['moments'][0]
            mur+=f['moments'][3]
    doc={'scale':SCALE,'face_order':['lower_species','upper_species','x_mod4','upper_mod4'],
         'moments':['card','sum_k','sum_k_square','sum_M_square_minus_radius_square'],
         'oracle':a.oracle,'count':sum(totals.values()),'totals_by_species':dict(totals),
         'total_MUR_moment':mur,'rows':rows}
    result=json.dumps(doc,indent=2)+'\n'
    if a.output:a.output.write_text(result)
    else:print(result,end='')

if __name__=='__main__':
    main()
