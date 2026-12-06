"""The all-split upper envelope and the explicitly conditional benchmark."""
import heapq,json,sys
from math import factorial
from fractions import Fraction as F
from pathlib import Path
from mpmath import iv
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'pole_engine'))
from arch import number,span,exact_end,box,special
I=number

def product(p,q):
    return [sum((p[k]*q[j-k] for k in range(j+1)),I(0)) for j in range(len(p))]

def moments(s,depth=3):
    """T_j sums log(n)^j/n^s, Euler-Maclaurin remainder differentiated j times."""
    n=32;order=5
    L=iv.ln(n)
    size=depth+1
    rising=[I(1)]+[I(0)]*depth
    expjet=[iv.exp(-s*L)*(-L)**j/factorial(j) for j in range(size)]
    inv=[(-1)**j/(s-1)**(j+1) for j in range(size)]
    integ=product(expjet,inv)
    total=[n*x+y/2 for x,y in zip(integ,expjet)]
    for m in range(1,n):
        l=iv.ln(m);v=iv.exp(-s*l)
        for j in range(size):total[j]+=v*(-l)**j/factorial(j)
    bern={2:F(1,6),4:F(-1,30),6:F(1,42),8:F(-1,30),10:F(5,66)}
    for k in range(1,2*order+1):
        rising=product(rising,[s+k-1,I(1)]+[I(0)]*max(0,depth-1))
        if k%2==1:
            q=product(rising,expjet)
            f=I(bern[k+1])/(factorial(k+1)*n**k)
            for j in range(size):total[j]+=f*q[j]
    # Absolute Taylor coefficients of the remainder under the integral.
    eabs=[abs(x) for x in expjet]
    iabs=[1/(s+2*order-1)**(j+1) for j in range(size)]
    rem=product(rising,product(eabs,iabs))
    fac=I(abs(bern[2*order]))/(factorial(2*order)*n**(2*order-1))
    return [(-1)**j*factorial(j)*v+span(-1,1)*factorial(j)*fac*rem[j] for j,v in enumerate(total)]

def max_supply(s):
    t=moments(s)
    m1,m2,m3=[v/t[0] for v in t[1:]]
    var=m2-m1*m1
    return m1+(s-I(F(1,2)))*var, m3-3*m1*m2+2*m1**3

def envelope(a):
    s=a+I(F(1,2));ps,tr=special(exact_end(s,0))[0],special(exact_end(s,0))[1]
    psi_hi,tri_hi=special(exact_end(s,1))
    psi,tr=span(ps,psi_hi),span(tri_hi,tr)
    w,k3=max_supply(s)
    A=1/(s-1)+1/s-iv.ln(2*iv.pi)+psi+a*(1/(s-1)**2+1/s**2-tr)
    E=2*(4/a-A+2*w)
    # psi''<0 is enough for an upper bound on E' / 2.
    du=-4/a**2+a*(2/(s-1)**3+2/s**3)-2*a*k3
    return E,du

def horizon():
    a0=iv.sqrt(I(F(1,2)))
    exact,_=envelope(a0)
    todo=[(exact_end(a0,0),F(1))]
    cover=[]
    while todo:
        l,r=todo.pop()
        _,d=envelope(span(l,r))
        if d.b<0:
            cover.append([str(l),str(r),box(d,10**6)[1]])
        else:
            assert r-l>F(1,10**6),(l,r,d)
            m=(l+r)/2;todo.extend([(l,m),(m,r)])
    # For a >=1, 4/a<=4, psi(s)>-1, a*tri(s)<2, W(a)<=W(1).
    far=2*(4+iv.ln(2*iv.pi)+3+2*max_supply(I(F(3,2)))[0])
    assert far.b<exact.a
    restricted,_=envelope(I(F(7072,10000)))
    return dict(log_D_ceiling_times_1e12=box(exact,10**12),D_ceiling_integers=box(iv.exp(exact),1),
                mission_log_D_ceiling_times_1e12=box(restricted,10**12),mission_D_ceiling_integers=box(iv.exp(restricted),1),
                large_a_logD_upper_times_1e6=box(far,10**6)[1],derivative_cover=sorted(cover))

def model(th,op,eta):
    u=eta/2
    if op=='K1':return eta*(1/(u+iv.exp(-th*eta))-1)
    v=u+(2+th*eta)*iv.exp(-th*eta)
    return eta*((1+iv.sqrt(1+4*v))/(2*v)-1)

def optimize(th,op):
    if th==F(1,2):return [0,0]
    best=F(0);heap=[];idx=0
    def add(l,r):
        nonlocal best,idx
        mid=(l+r)/2
        best=max(best,exact_end(model(I(th),op,I(mid)),0))
        upper=exact_end(model(I(th),op,span(l,r)),1)
        if upper>=best:
            idx+=1;heapq.heappush(heap,(-upper,idx,l,r))
    add(F(0),F(4))
    while heap and -heap[0][0]-best>F(1,20000):
        _,_,l,r=heapq.heappop(heap);m=(l+r)/2;add(l,m);add(m,r)
    return box(span(best,max(best,-heap[0][0]) if heap else best),10**6)
def main():
    result=dict(evidence_class='CERTIFIED_FINITE',horizon=horizon(),benchmark=[])
    for t in range(1,7):
        th=F(t,2)
        row={'theta':str(th),'K1':optimize(th,'K1'),'boundary_hybrid':optimize(th,'hybrid')}
        if t>1:assert row['boundary_hybrid'][0]>row['K1'][1]
        result['benchmark'].append(row)
    (HERE/'asymptotic.json').write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
