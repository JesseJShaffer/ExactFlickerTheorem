"""Directed gamma-bin enclosures of the crossings, with a rigorous tail on the right."""
from common19 import *
from balls16 import *
H=512;S=1<<200
def mass_bins():
    s=[]
    for i in range(-40*H,5*H+1):
        vals=[]
        for upper in (False,True):
            with gp.context(precision=230,round=gp.RoundDown if upper else gp.RoundUp):
                t=gp.exp(gp.mpfr(i)/(2*H))
            with gp.context(precision=230,round=gp.RoundUp if upper else gp.RoundDown):
                z=gp.erfc(t)*S;vals.append(int(gp.ceil(z) if upper else gp.floor(z)))
        s.append(vals)
    return [(i-40*H,max(0,a[0]-b[1]),a[1]-b[0]) for i,(a,b) in enumerate(zip(s,s[1:]))],S-s[0][0]
def crossings():
    bins,left=mass_bins();out=[]
    for m in (2,4,6,8,16,32,64):
        @functools.lru_cache(None)
        def sign(A):
            assert A>=(m+2)*H
            v=[]
            for k in (m,m+2):
                lo=sum(l*(A+j)**k for j,l,u in bins if A+j>0)
                hi=sum(u*(A+j+1)**k for j,l,u in bins if A+j+1>0)
                hi+=left*max(0,A-40*H)**k+(S>>170)*A**k
                v.append((lo,hi))
            fact=4*(m+1)*(m+2)*H*H
            return v[1][0]-fact*v[0][1],v[1][1]-fact*v[0][0]
        def search(which):
            a=(m+2)*H;b=(3*m+7)*H
            assert sign(a)[1]<0<sign(b)[0]
            while b-a>1:
                mid=(a+b)//2
                if sign(mid)[which]>0:b=mid
                else:a=mid
            return b if which==0 else a
        lo=search(1);hi=search(0);assert sign(lo)[1]<0<sign(hi)[0]
        A=hull(Q(lo,H),Q(hi,H));x=iv.exp(-A);Dceil=4*iv.pi**2/x**2
        offset=A-2*iv.sqrt(I((m+1)*(m+2)))
        out.append(dict(m=m,minus_log_x=[lo,hi,H],x=outer(x,10**80),D=outer(Dceil,1),log_offset=outer(offset),ratio=outer(iv.exp(-offset))))
    return out
if __name__=='__main__':run_mode('t3_ladder',crossings)

