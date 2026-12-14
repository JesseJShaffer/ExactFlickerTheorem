from fractions import Fraction as F
from itertools import product
from math import isqrt
from prices import W
D=[(W[r],W[(r+1)%6]) for r in range(6)]
def q3(x,y):return 4*(x*x-x*y+y*y)
def dot(v):
    return tuple(sum(p*a[d] for p,a in zip(v,D)) for d in range(2))
def sub(a,b):return [i-j for i,j in zip(a,b)]
def sqhi(a):
    # Upper dyadic 2^-36 square root, including in the 2x2 eigenvalue.
    a=F(a); assert a>=0
    scale=1<<36
    v=(a.numerator*scale*scale+a.denominator-1)//a.denominator
    k=isqrt(v)
    return F(k+(k*k<v),scale)
def ellipse(u,source,total):
    U=sum(u);v=dot(u)
    m00=sum(a*d[0]*d[0] for a,d in zip(u,D));m01=sum(a*d[0]*d[1] for a,d in zip(u,D))
    m11=sum(a*d[1]*d[1] for a,d in zip(u,D))
    a=F(1,2) if total is None else F(total)/U
    if total is None: spread=U/4
    else:
        assert 0<=a<=1
        m00-=v[0]*v[0]/U;m01-=v[0]*v[1]/U;m11-=v[1]*v[1]/U
        spread=total*(1-a)
    # Largest eigenvalue of Q M via trace and determinant; the signed mixed moment is carried.
    trace=F(4,3)*(m00-m01+m11);det=F(4,3)*(m00*m11-m01*m01)
    eig=(trace+sqhi(trace*trace-4*det))/2
    dx,dy=(a*b-c for b,c in zip(v,source))
    return sqhi(q3(dx,dy)/3)+sqhi(eig*spread)
def poly(u,source,total):
    # Integer phase caps from each actual incomplete-frame Gram, with optional total-plane slice.
    caps=[int(c) for c in u]
    best=0
    if total is None:
        vertices=product(*[(0,c) for c in caps])
    else:
        def sliced():
            for i in range(6):
                for v in product(*[(0,caps[j]) for j in range(6) if i!=j]):
                    free=total-sum(v)
                    if 0<=free<=caps[i]:yield (*v[:i],free,*v[i:])
        vertices=sliced()
    for t in vertices:
        x,y=sub(dot(t),source);best=max(best,q3(x,y))
    return sqhi(F(best,3))
