"""Folded absorber finite spectral controls. Synthetic points, not zeta zeros."""
from fractions import Fraction as F
from math import comb
def norm(x):return x[0]**2+x[1]**2
def mul(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def inv(x):
    d=norm(x);return x[0]/d,-x[1]/d
def u(x):
    a,b=inv(x);return 1-a,-b
from collections import Counter
Z=(F(0),F(0));ONE=(F(1),F(0))
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def scale(x,c):return x[0]*c,x[1]*c
def conj(x):return x[0],-x[1]
def power(z,k):
    r=ONE
    for _ in range(k):r=mul(r,z)
    return r

def folded(s):
    A=mul(s,(1-s[0],-s[1]));return inv(scale(A,4))

def moment(atoms,k):
    r=Z
    for z,w in atoms:r=add(r,scale(power(z,k),w))
    assert r[1]==0
    return r[0]

def mulpoly(a,b):
    out=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]=add(out[i+j],mul(x,y))
    return out

def evalpoly(poly,z):
    r=Z
    for c in reversed(poly):r=add(mul(r,z),c)
    return r

def excluding(atoms,excluded):
    r=[ONE]
    for z,w in atoms:
        if z not in excluded:r=mulpoly(r,[scale(z,-1),ONE])
    assert all(c[1]==0 for c in r)
    return r

def quadratic_witness(atoms):
    # Analytic moment functional: L(f)=sum positive multiplicity * v*f(v).
    # Weight v itself may be complex off the line. Do not replace by |v|.
    for z,w in atoms:
        a,b=z
        if b>0:
            Q=excluding(atoms,{z,conj(z)});qv=evalpoly(Q,z)
            c,d=mul(z,mul(qv,qv))
            assert c or d
            alpha,beta=(F(0),F(1)) if c>0 else ((F(1),F(0)) if c<0 else (F(1),F(1 if d>0 else -1)))
            # L(z)=alpha+i*beta. The product polynomial has real coefficients.
            line=[(alpha-beta*a/b,F(0)),(beta/b,F(0))]
            f=mulpoly(Q,line);g=[ONE]
            typ='nonreal_pair'
            break
        if b==0 and not 0<a<=1:
            f=excluding(atoms,{z});g=[ONE] if a<0 else [ONE,(-F(1),F(0))]
            typ='real_outside_interval';break
    else:return None
    ff=mulpoly(mulpoly(f,f),g)
    assert all(c[1]==0 for c in ff)
    val=sum(c[0]*moment(atoms,k+1) for k,c in enumerate(ff))
    direct=Z
    for z,w in atoms:direct=add(direct,scale(mul(z,evalpoly(ff,z)),w))
    assert direct==(val,0) and val<0
    return {'kind':typ,'degree':len(f)-1,'weight_poly':[x[0] for x in g],'witness_coeffs':[x[0] for x in f],'negative_value':val}

def bernstein(atoms,n,k,ms):
    v=comb(n,k)*sum((-1)**j*comb(n-k,j)*ms[k+j+1] for j in range(n-k+1))
    # Direct atom evaluation independent of finite difference formula.
    r=Z
    for z,w in atoms:r=add(r,scale(mul(power(z,k+1),power(sub(ONE,z),n-k)),comb(n,k)*w))
    assert r==(v,0)
    return v

def cases():
    samples=[];checks=Counter()
    for s in [(F(1,2),F(t)) for t in (0,1,7,10**24)]+[(F(a,8),F(t)) for a in (1,3,5,7) for t in (0,1,7,10**24)]:
        z=u(s);v=folded(s);zr=u((1-s[0],-s[1]))
        assert v==scale(sub(sub((F(2),F(0)),z),inv(z)),F(1,4))
        assert folded((1-s[0],-s[1]))==v and mul(z,zr)==ONE
        assert (v[1]==0 and 0<v[0]<=1)==(s[0]==F(1,2))
        checks['folded_support_and_reflection']+=1
    good=[(folded((F(1,2),F(t))),w) for t,w in ((0,1),(1,2),(7,1))]
    cases=[('critical_line',good),('real_offline',[(folded((F(3,4),F(0))),2)]),('complex_offline',[(folded((F(3,4),F(2))),1),(folded((F(3,4),F(-2))),1)]),('complex_mixed',good+[(folded((F(5,8),F(7))),2),(folded((F(5,8),F(-7))),2)]),('cosmic_offline',[(folded((F(3,4),F(10**24))),1),(folded((F(3,4),F(-10**24))),1)])]
    # All are actual algebraic controls of the transform; no hypothesis about spectral zeros.
    for name,atoms in cases:
        ms={i:moment(atoms,i) for i in range(1,19)}
        # Exact folded product coefficients, independent recovery via F'=-F*M.
        poly=[ONE]
        for z,w in atoms:
            for _ in range(w):poly=mulpoly(poly,[ONE,scale(z,-1)])
        assert all(c[1]==0 for c in poly) and poly[0]==ONE
        a=[c[0] for c in poly]+[F(0)]*19
        recovered={}
        for n in range(18):
            recovered[n+1]=-(n+1)*a[n+1]-sum(a[j]*recovered[n-j+1] for j in range(1,n+1))
        assert recovered==ms
        checks['signed_coefficient_recovery']+=len(ms)
        neg=[]
        for n in range(17):
            total=F(0)
            for k in range(n+1):
                v=bernstein(atoms,n,k,ms);total+=v
                if v<0:neg.append([n,k])
                checks['bernstein_coefficients']+=1
            assert total==ms[1]
        witness=quadratic_witness(atoms)
        if name=='critical_line':assert not neg and witness is None
        else:assert witness is not None
        samples.append({'case':name,'atoms':atoms,'finite_bernstein_degree':16,'folded_product_coefficients':[c[0] for c in poly],'negative_count':len(neg),'first_negative':neg[0] if neg else None,'isolating_polynomial_witness':witness})
    # Cosmic height can pass a finite Bernstein grid even though an exact low-degree
    # Hankel witness rejects it. Positivity at tested degrees is not all-degree proof.
    assert samples[-1]['negative_count']==0
    return {'cases':samples,'checks':dict(checks),'uniform_actual_spectral_moments_produced':False}

if __name__=="__main__":
    import sys
    from exact_io import dump
    dump(cases(),sys.stdout)
