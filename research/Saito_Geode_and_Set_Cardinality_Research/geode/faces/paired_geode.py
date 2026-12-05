"""Paired native subcubic species cells, polynomial radial mass, and Geode lifts."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from math import comb, gcd, isqrt
from pathlib import Path
import json

KINDS=('P_A','P_B','SQ_A')

def primes(n):
    return [p for p in range(2,n+1) if all(p%k for k in range(2,isqrt(p)+1))]

def intersect(first,second):
    lo,hi,h,r=first
    low,high,k,s=second
    lo,hi=max(lo,low),min(hi,high)
    d=gcd(h,k)
    if lo>hi or (s-r)%d:
        return None
    mod=h*(k//d)
    t=0 if k==d else (s-r)//d*pow(h//d,-1,k//d)%(k//d)
    residue=(r+h*t)%mod
    a=lo+(residue-lo)%mod
    if a>hi:
        return None
    return a,hi,mod,residue

def progression_moments(ap):
    a,b,h,r=ap
    a+=(r-a)%h
    n=max(0,1+(b-a)//h)
    i=n*(n-1)//2
    i2=n*(n-1)*(2*n-1)//6
    return (n,n*a+h*i,n*a*a+2*a*h*i+h*h*i2,
            n*a**3+3*a*a*h*i+3*a*h*h*i2+h**3*i*i)

def add(dst,src,sign):
    for i,v in enumerate(src):
        dst[i]+=sign*v

class PairedFaces:
    def __init__(self,M,z):
        if z<2 or 2*M>=(z+1)**3 or M<=z:
            raise ValueError("Require 2<=z<M and 2M<(z+1)^3")
        self.M,self.z=M,z
        self.base=(0,M-z-1,1,0)
        self.head=tuple((p,tuple(sorted({M%p,(-M)%p}))) for p in primes(z))
        self.small=primes(isqrt(2*M))
        self.channels={(side,k):self.terms(side,k) for side in [-1,1] for k in KINDS}

    def terms(self,side,kind):
        # At a rough endpoint every composite has exactly one proper LPF.
        # r -> M+side*r is the lower coordinate for side=-1, upper for side=1.
        M,z=self.M,self.z
        low,high=(z+1,M) if side==-1 else (M,2*M-z-1)
        def clip(a,b,h,r):
            lo,hi=(M-b,M-a) if side==-1 else (a-M,b-M)
            return lo,hi,h,r
        sq=[];pb=[]
        for p in self.small:
            pp=p*p
            if p<=z or pp>high:
                continue
            if low<=pp:
                sq.append((1,clip(pp,pp,1,0)))
            if max(low,pp+1)<=high:
                pb.append((1,clip(max(low,pp+1),high,p,(-M*side)%p)))
        if kind=='SQ_A':return sq
        if kind=='P_B':return pb
        return [(1,self.base)]+[(-s,t) for s,t in sq+pb]

    @lru_cache(maxsize=8192)
    def rough_moments(self,ap,depth):
        if depth==0:
            return progression_moments(ap)
        p,residues=self.head[depth-1]
        total=list(self.rough_moments(ap,depth-1))
        for r in residues:
            sub=intersect(ap,(ap[0],ap[1],p,r))
            if sub is not None:
                add(total,self.rough_moments(sub,depth-1),-1)
        return tuple(total)

    def moment(self,lower,upper,subface=None):
        total=[0,0,0,0]
        carrier=self.base if subface is None else intersect(self.base,subface)
        if carrier is None:
            return total
        for s,a in self.channels[-1,lower]:
            row=intersect(carrier,a)
            if row is None: continue
            for t,b in self.channels[1,upper]:
                key=intersect(row,b)
                if key is not None:
                    add(total,self.rough_moments(key,len(self.head)),s*t)
        return total

def layers(limit):
    # Solve S=1+t*S^3 coefficientwise; G=S^3 by the native cubic specialization.
    s=[1]
    for n in range(1,limit+2):
        s.append(sum(s[i]*s[j]*s[n-1-i-j] for i in range(n) for j in range(n-i)))
    assert all(x==(comb(3*n,n)//(2*n+1)) for n,x in enumerate(s))
    return s[:-1],s[1:]

def literal(face):
    def factors(n):
        ret=[]
        for p in face.small:
            while n%p==0:
                ret.append(p); n//=p
        if n>1:ret.append(n)
        return ret
    def kind(f):
        if len(f)==1:return 'P_A'
        assert len(f)==2
        return 'SQ_A' if f[0]==f[1] else 'P_B'
    out={k:[] for k in product(KINDS,repeat=2)}
    for r in range(face.base[1]+1):
        lo,hi=factors(face.M-r),factors(face.M+r)
        if min(lo)>face.z and min(hi)>face.z:
            out[kind(lo),kind(hi)].append(r)
    return out

def compute(M,z,check=False):
    face=PairedFaces(M,z)
    # Only this optional test oracle enumerates physical positions.
    oracle=literal(face) if check else None
    s,g=layers(5)
    record={}
    for pair in product(KINDS,repeat=2):
        n,sumr,r2,r3=face.moment(*pair)
        if oracle is not None:
            assert [n,sumr,r2,r3]==[sum(r**e for r in oracle[pair]) for e in range(4)]
        q=M*M*n-r2
        low_cubes=M**3*n-3*M*M*sumr+3*M*r2-r3
        high_cubes=M**3*n+3*M*M*sumr+3*M*r2+r3
        numerator=low_cubes+high_cubes+6*M*q
        recovered,remainder=divmod(numerator,(2*M)**3)
        assert remainder==0 and recovered==n
        if oracle is not None:
            assert q==sum((M-r)*(M+r) for r in oracle[pair])
            assert low_cubes==sum((M-r)**3 for r in oracle[pair])
            assert high_cubes==sum((M+r)**3 for r in oracle[pair])

        split=[face.moment(*pair,(0,face.base[1],4,t)) for t in range(4)]
        assert [sum(a[i] for a in split) for i in range(4)]==[n,sumr,r2,r3]
        # Frozen r-set evaluated at a second algebraic center; no frame membership assumption.
        q2=(M+2)**2*n-r2
        assert q2-q==(4*M+4)*n
        record['/'.join(pair)]={'card':n,'sum_r2':r2,'MUR_mass':q,'lower_cubic_sum':low_cubes,'upper_cubic_sum':high_cubes,'recovered_card_from_cubes_and_MUR':recovered,'mod4_subface_cards':[a[0] for a in split],
                                'uv_S_card':2*s[2]*n,'uv_G_card':2*g[2]*n,'uv_G_MUR_mass':2*g[2]*q}
    total=face.rough_moments(face.base,len(face.head))
    assert sum(v['card'] for v in record.values())==total[0]
    assert sum(v['MUR_mass'] for v in record.values())==M*M*total[0]-total[2]
    return {'E':2*M,'M':M,'z':z,'carrier_card':total[0],'native_ternary_S':s,'native_ternary_G':g,'cells':record}

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--M',type=int,default=1123)
    p.add_argument('--z',type=int,default=13)
    p.add_argument('--output',type=Path)
    p.add_argument('--check',action='store_true',help='Compare with a separate direct, address-by-address small-input oracle')
    args=p.parse_args()
    data=compute(args.M,args.z,args.check)
    mat=json.dumps(data,indent=2)+'\n'
    if args.output:args.output.write_text(mat)
    else:print(mat)
