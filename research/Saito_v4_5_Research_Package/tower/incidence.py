"""Physical-address fourth-root census, with directed logarithm and length bounds."""
from functools import lru_cache
from itertools import combinations
from math import isqrt,prod
from collections import defaultdict

TICK=10**12
PREC=10**16
PERIOD=210
FACES=("M0","M1","M2","Q","K")
CREDITS=(2,4,8,16,32)
COLUMNS=FACES+tuple(f"sfthree_lpf_{b}" for b in CREDITS)
WIDTH=len(COLUMNS)

def ceil(a,b): return -(-a//b)

@lru_cache(None)
def log_table(i):
    u,v=i,2048+i
    a,b=PREC*u//v,ceil(PREC*u,v)
    lo,hi=2*a,2*b
    for k in range(3,48,2):
        a=a*u*u//(v*v)
        b=ceil(b*u*u,v*v)
        lo+=2*a//k
        hi+=ceil(2*b,k)
    return lo,hi+1

def logint(q):
    e=q.bit_length()-1
    unit=1<<e
    mant,rem=divmod(1024*q,unit)
    den=mant*unit
    lo,hi=log_table(mant-1024)
    base_l,base_h=log_table(1024)
    power,denom=rem,den
    for k in range(1,6):
        if k%2:
            if k<5: lo+=PREC*power//(k*denom)
            hi+=ceil(PREC*power,k*denom)
        else:
            lo-=ceil(PREC*power,k*denom)
            hi-=PREC*power//(k*denom)
        power*=rem
        denom*=den
    return lo+e*base_l,hi+e*base_h

def eighth(n): return isqrt(isqrt(isqrt(n)))

def primes_to(limit):
    a=bytearray(b'\1')*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if a[p]:
            a[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if a[p]]

def points(N):
    L,U=N*N,N*N+2*N
    T=eighth(N**9)
    z=isqrt(isqrt(T))
    primes=primes_to(isqrt(U))
    for first in range(L+1,U+1,32768):
        last=min(first+32767,U)
        rem=list(range(first,last+1))
        atoms=[[] for _ in rem]
        for p in primes:
            if p*p>last: break
            for i in range((-first)%p,len(rem),p):
                v=rem[i]
                while v%p==0:
                    if p>z: atoms[i].append(p)
                    v//=p
                rem[i]=v
        for i,(large,fs) in enumerate(zip(rem,atoms)):
            if large>z: fs.append(large)
            m=first+i
            for rank in range(1,min(3,len(fs))+1):
                for vs in set(combinations(fs,rank)):
                    n=prod(vs)
                    if n<=T: continue
                    j=m//n
                    if j<2 or (rank>1 and j*vs[0]**4<=U): continue
                    yield j,n,m,vs

def ledger(N):
    U=N*N+2*N
    rows=defaultdict(lambda:[0]*(2*WIDTH))
    for j,n,m,atoms in points(N):
        row=rows[j]
        if len(atoms)==1:
            marks=(1,0,0,0,1)
        else:
            h=sum(p*p<=n for p in set(atoms))
            pair=h*(h-1)//2
            rep=int(len(atoms)==3 and h==2)
            marks=(1,h,pair,rep,0)
        assert 3*marks[4]==3*(marks[0]-marks[1])+2*marks[2]+marks[3]
        eligible=len(atoms)==3 and len(set(atoms))==3
        marks+=tuple(int(eligible and j*atoms[0]**4<=f*U) for f in CREDITS)
        dist=U-m
        for i,v in enumerate(marks):
            if v:
                row[i]+=v
                row[WIDTH+i]+=v*dist
    return rows

def histogram(N):
    L,U=N*N,N*N+2*N
    rows=ledger(N)
    length=[[0,0] for _ in range(PERIOD)]
    # Per residue, per mark: count, lower log ticks, upper log ticks.
    cells=[[[0,0,0] for _ in COLUMNS] for _ in range(PERIOD)]
    log_u=logint(U)
    cutoff=eighth(N**9*TICK**8)
    top=U*TICK//cutoff
    for j in range(2,top+1):
        r=j%PERIOD
        el=max(0,U*TICK//j-max(ceil(L*TICK,j),cutoff+1))
        eu=max(0,ceil(U*TICK,j)-max(L*TICK//j,cutoff))
        length[r][0]+=el
        length[r][1]+=eu
        if j not in rows: continue
        row=rows[j]
        lj=logint(j)
        for col,k in enumerate(row[:WIDTH]):
            if not k: continue
            dist_sum=row[WIDTH+col]
            # log(n) = log(U/j) - z + error, z=(U-j*n)/U.
            # -z^2/(2(1-z)) <= error <= 0.
            lo=((log_u[0]-lj[1])*k*TICK//PREC
                -ceil(dist_sum*TICK,U)-ceil(k*2*N*N*TICK,U*L))
            hi=ceil((log_u[1]-lj[0])*k*TICK,PREC)-dist_sum*TICK//U
            c=cells[r][col]
            c[0]+=k
            c[1]+=lo
            c[2]+=hi
    return cells,length

def brute(N):
    L,U=N*N,N*N+2*N
    T=eighth(N**9)
    rows=defaultdict(lambda:[0]*(2*WIDTH))
    for j in range(2,U//(T+1)+1):
        head=isqrt(isqrt(U//j))
        for n in range(max(T,L//j)+1,U//j+1):
            rem=n; p=2; fs=[]
            while p*p<=rem:
                while rem%p==0: fs.append(p);rem//=p
                p+=1
            if rem>1: fs.append(rem)
            if len(fs)>1 and fs[0]<=head: continue
            h=len({p for p in fs if p*p<=n})
            marks=(1,h,h*(h-1)//2,int(len(fs)==3 and h==2),int(len(fs)==1))
            eligible=len(fs)==3 and len(set(fs))==3
            marks+=tuple(int(eligible and j*fs[0]**4<=f*U) for f in CREDITS)
            for i,k in enumerate(marks):
                rows[j][i]+=k
                rows[j][i+WIDTH]+=k*(U-j*n)
    return rows
