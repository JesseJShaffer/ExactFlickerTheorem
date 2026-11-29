"""Physical one-sided Mellin enclosures at sigma=3/4, separately normalized for each wheel."""
from shared import *
from balls16 import iv,I,pt,ends,hull,outer
from fractions import Fraction as F
from verify_cert import classnumber
from itertools import combinations
def run():
    inputs=read(B20/'t3_adaptive.json');rows=[r for r in inputs['rows'] if r['physical_fundamental'] and r['medium']=='physical' and r['label']=='ordinary']
    laws=read(HERE/'transport.json');ks={(r['D'],r['threshold']):r['k'] for r in laws['adaptive']}
    ans=[];zeta_lo=sum(I(i)**-1.5 for i in range(1,2001))
    zeta=hull(ends(zeta_lo+2/iv.sqrt(I(2001)))[0],ends(zeta_lo+2/iv.sqrt(I(2000)))[1])
    for r in rows:
        D=r['D'];h=classnumber(D);x=2*iv.pi/iv.sqrt(I(D))
        L=2*iv.pi*h/(2*iv.sqrt(I(D)))
        for threshold in ('1/8','1/4','1/3'):
            k=ks[D,threshold]
            # Bound the normalized ordinary debit divided by the pole amplitude at v=1,
            # and pointwise by C*v at all 0<v<=1. Exponential tilt at lambda=1.
            B=I(r['critical'][k][1])/inputs['scale']/L
            C=iv.sqrt(iv.pi)*zeta**2/(4*2**k*iv.sqrt(x)*L)
            for label,W in (('ordinary',1),('W30',30),('W210',210),('PX',0)):
                if W:
                    terms=laws_terms(W)
                    p1=sum(m*I(b)**-1.5 for b,m in terms);p2=sum(pt(F(m,b*b)) for b,m in terms)
                    neg=pos=I(0)
                    for b,m in terms:
                        if b==1:continue
                        U1=B*(I(b)**.5-1)*4
                        U2=C*(1-I(b)**-1.5)*pt(F(4,3))
                        hi=min(ends(U1)[1],ends(U2)[1]);cap=I(b)**-1.5*pt(hi)
                        if m>0:pos+=cap
                        else:neg+=cap
                else:
                    p1=1/zeta;p2=6/iv.pi**2
                    # All non-unit Möbius terms enclosed absolutely, uniformly in the upper integration limit.
                    neg=pos=(zeta-1)*C*pt(F(4,3))
                pole=4*(p1-p2)
                # The debit enters M with a minus sign. Each operator divides by its own pole multiplier.
                collar=hull(ends((pole-pos)/p2)[0],ends((pole+neg)/p2)[1])
                ans.append(dict(D=D,h=h,k=k,threshold=threshold,operator=label,
                    L1=outer(L),own_pole_collar=outer(pole/p2),own_mellin=outer(collar)))
    return dict(scale=10**9,sigma='3/4',normalization='2^k * 2h * P_operator(2)',rows=ans)
def laws_terms(W):
    ps=[p for p in (2,3,5,7) if W%p==0]
    return [(math.prod(s),(-1)**len(s)) for j in range(len(ps)+1) for s in combinations(ps,j)]
if __name__=='__main__':emit('mellin',run())

