"""Complete physical sums for both small conductors and all rough species."""
from array import array
from bisect import bisect_right, bisect_left
from fractions import Fraction as F
from math import isqrt
from common import S, ceildiv, interval, jacobi, log_lo, prime_range
from banks import int_root

K=10**15

def lpfx(top):
    # λ flip for each prime power, all horizons derived from the physical endpoint.
    parity=bytearray(top+1)
    for p in prime_range(1,top):
        q=p
        while q<=top:
            for i in range(q,top+1,q):parity[i]^=1
            q*=p
    return parity

def small(d):
    y,a,z=d*d,d**4,d**8
    v=int_root(d**11,8)
    jmax=int_root(d**5,16)
    top=z//(v+1)
    parity=lpfx(top)
    periods=[jacobi(i,d) for i in range(d)]
    coeffs=[array('q',[0]),array('q',[0])]
    for j in range(1,top+1):
        coeffs[0].append(coeffs[0][-1]+periods[j%d]*K//j)
        coeffs[1].append(coeffs[1][-1]+(1-2*parity[j])*K//j)
    del parity
    limit=z//2
    ends={v,limit,y,a,z}
    for num in (y,a,z):
        p=v+1
        while p<=limit and p<=num:
            right=min(limit,num//(num//p))
            ends.add(right)
            p=right+1
    t=v
    while t<limit:
        t=min(limit,t+max(1,t//512))
        ends.add(t)
    base=list(prime_range(y,z//(y+1)))
    splits=[p for p in base if periods[p%d]==1]
    harmonic=[0]
    for p in splits:
        harmonic.append(harmonic[-1]+K//p)
    del base
    cards={k:0 for k in ('square','two_distinct','cube','repeat_low','repeat_high','three_distinct')}
    species={k:[0,0] for k in cards}
    def atom(k,n,count=1):
        cards[k]+=count
        species[k][0]+=count*K//n
        species[k][1]+=ceildiv(count*K,n)
    def family(k,i,end,den):
        j=bisect_right(splits,end)
        if j<=i:return
        n=j-i
        low=harmonic[j]-harmonic[i]
        cards[k]+=n
        species[k][0]+=low//den
        species[k][1]+=ceildiv(low+n,den)
    for i,p in enumerate(splits):
        if p*p>z:break
        atom('square',p*p)
        family('two_distinct',i+1,z//p,p)
        if p**3>z:continue
        atom('cube',p**3)
        family('repeat_low',i+1,z//(p*p),p*p)
        for j in range(i+1,len(splits)):
            q=splits[j]
            if p*q*q>z:break
            atom('repeat_high',p*q*q)
            family('three_distinct',j+1,z//(p*q),p*q)
    # Query the complete prime band and T with one stream at floor breakpoints.
    stream=iter(prime_range(v,z))
    p=next(stream,None)
    anchored=[[[[0,0] for _ in range(2)] for _ in range(2)] for _ in range(3)]
    sums=[[0,0],[0,0]]
    last=v
    for end in sorted(e for e in ends if e>v):
        mass={-1:[0,0],1:[0,0]}
        while p is not None and p<=end:
            sign=periods[p%d]
            w=K//p
            row=mass[sign]
            row[0]+=w;row[1]+=w+1
            if sign==1 and p>y:
                row=sums[int(p>a)]
                row[0]+=w;row[1]+=w+1
            p=next(stream,None)
        if end<=limit and any(row[1] for row in mass.values()):
            # The geometric bins enclose log p for every p in the bin.
            ln=log_lo(last+1);un=log_lo(end)+2
            pos=mass[1]; neg=mass[-1]
            prime_w=[(pos[0]*ln-neg[1]*un,pos[1]*un-neg[0]*ln),
                     (-(pos[1]+neg[1])*un,-(pos[0]+neg[0])*ln)]
            for k,(left,right) in enumerate(((y,a),(a,z),(y,z))):
                low=max(left//end,1); hi=right//end
                assert low==max(left//(last+1),1) and hi==right//(last+1)
                for part,high in enumerate([hi,min(hi,jmax)]):
                    if high<=low:continue
                    for char in range(2):
                        m=coeffs[char][high]-coeffs[char][low]
                        M=m+high-low
                        h,l=prime_w[char]
                        allv=[m*h,m*l,M*h,M*l]
                        acc=anchored[k][part][char]
                        acc[0]+=min(allv)
                        acc[1]+=max(allv)
        last=end
    def toF(t):return F(t,K)
    ranks={k:dict(count=cards[k],mass=interval(toF(l),toF(u))) for k,(l,u) in species.items()}
    powers={'square':2,'two_distinct':4,'cube':2,'repeat_low':4,'repeat_high':4,'three_distinct':8}
    tpx0=[2*q for q in sums[0]]
    tpx1=[2*q+sum(powers[k]*row[e] for k,row in species.items()) for e,q in enumerate(sums[1])]
    return dict(D=d,J=jmax,
           finite_T={str(k):{pname:{cname:interval(F(lo,K*K*S),F(hi,K*K*S))
                 for cname,(lo,hi) in zip(('chi','liouville'),ch)}
                 for pname,ch in zip(('all_cofactors','short_cofactors'),par)}
                    for k,par in zip(('lower','upper','unsplit'),anchored)},
           h=[interval(toF(l),toF(u)) for l,u in sums],
           primeEX_lower=interval(*map(toF,tpx0)),primeEX_upper=interval(*map(toF,tpx1)),
           one_plus_T_PX=interval(1+toF(tpx0[0]+tpx1[0]),1+toF(tpx0[1]+tpx1[1])),
           upper_unweighted_allsplit_composite_species=ranks)
