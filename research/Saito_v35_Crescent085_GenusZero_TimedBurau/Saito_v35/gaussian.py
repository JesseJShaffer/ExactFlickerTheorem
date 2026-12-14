"""Exact Gaussian timing clock construction for ramified, inert and split source powers.
No numerical norms used to merge source marks. The HNF equivalence is algebraic;
finite lattice checks independently validate the concrete clock rows.
"""
from collections import Counter

def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def power(z,e):
    r=(1,0)
    for _ in range(e):r=mul(r,z)
    return r
def norm(z):return z[0]**2+z[1]**2
def divides(z,w):
    a,b=z;x,y=w;D=norm(z);return (a*x+b*y)%D==0 and (a*y-b*x)%D==0
def ipow_mod(b,e,m):
    r=1%m;b%=m
    while e:
        if e%2:r=r*b%m
        b=b*b%m;e//=2
    return r

def clock(z,e,kind):
    a,b=power(z,e);D=a*a+b*b
    if e==0:return (1,1,0)
    if kind=='inert':m=abs(z[0])**e;return m,m,0
    if kind=='ramified':m=2**(e//2);return (m,m,0) if e%2==0 else (2*m,m,m)
    p=norm(z);assert b%p!=0
    b_inv=ipow_mod(b,D-D//p-1,D);assert b*b_inv%D==1
    return D,1,a*b_inv%D

def pulse(clk,x,y):
    P,R,A=clk;return y%R==0 and (x-A*(y//R))%P==0

def run():
    sources=[((1,1),'ramified'),((3,0),'inert'),((7,0),'inert'),((1,2),'split'),((2,1),'split'),((2,3),'split'),((3,2),'split'),((1,4),'split'),((4,1),'split')];C=Counter();out=[]
    for pi,kind in sources:
        prev=None
        for e in range(9):
            z=power(pi,e);D=norm(z);P,R,A=clock(pi,e,kind)
            assert P*R==D and P>0 and R>0 and 0<=A<P
            # Both basis vectors belong to source lattice. Equal determinant => identical sublattices.
            assert divides(z,(P,0)) and divides(z,(A,R))
            C['determinant_basis']+=1
            if prev:
                p,r,a=prev;assert P%p==0 and R%r==0 and (A-a*(R//r))%p==0;C['native_advance_congruence']+=1
            for x in range(-32,33):
                for y in range(-32,33):
                    v=pulse((P,R,A),x,y);assert v==divides(z,(x,y));C['grid_pulse_iff']+=1
                    if prev and v:assert pulse(prev,x,y);C['nested_pulse']+=1
            # Construct exact signed lattice witnesses, then perturb by unit steps.
            for i in (-10**24,-13,0,17,10**24):
                for j in (-10**24,-1,0,2,10**24):
                    x=P*i+A*j;y=R*j
                    for dx,dy in ((0,0),(1,0),(0,1),(-1,-1)):
                        assert pulse((P,R,A),x+dx,y+dy)==divides(z,(x+dx,y+dy));C['signed_cosmic_perturbations']+=1
            out.append({'source':pi,'kind':kind,'depth':e,'source_power':z,'norm_squared':D,'clock':[P,R,A]});prev=P,R,A
    assert mul(mul((1,2),(2,1)),(0,-1))==(5,0)
    assert clock((1,2),1,'split')!=clock((2,1),1,'split')
    # Chirality retained, not norm quotient. Conjugation sends lattice to conjugate lattice.
    for x in range(-32,33):
        for y in range(-32,33):
            assert divides((1,2),(x,y))==divides((2,1),(x,-y));C['conjugation_transport']+=1
    return {'clocks':out,'checks':dict(C),'native_hnf_basis_identity':'both basis vectors in source lattice and determinant equals source norm; equality follows from finite index','full_native_lean_clock_equivalence_compiled':False,'explicit_carrier_gcd_calls':0}
if __name__=='__main__':
    from exact_io import dump
    import sys
    dump(run(),sys.stdout)
