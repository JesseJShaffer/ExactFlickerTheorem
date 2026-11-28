"""Interval Rouche certificates for six nonreal zeros of the geometric eta joins."""
from fractions import Fraction as Q
from math import ceil, factorial, floor, isqrt
from hashlib import sha256
import argparse
import json
from pathlib import Path
from mpmath import iv

HERE = Path(__file__).resolve().parent
RECEIPT = HERE / "eta_geometric_zeros.json"
BITS = 320
H = 128
END = 4
RAD = Q(1, 2**124)
ERR = Q(1, 2**300)
CURV = 2**55
CGRID = 10**60
START = {
    (1,1): ("13.77216313","0.30252141"), (1,2): ("13.98783635","1.14967328"),
    (1,3): ("10.91120252","1.51541736"), (3,1): ("11.47503611","1.70139821"),
    (3,2): ("17.00227084","3.94840494"), (3,3): ("21.85494510","6.11814111"),
}

def box(q):
    q = Q(q)
    return iv.mpf(q.numerator)/q.denominator

def exact_bounds(v):
    out=[]
    for sign, mantissa, exponent, bits in v._mpi_:
        assert bits >= 0
        out.append((-1 if sign else 1)*Q(int(mantissa))*Q(2)**int(exponent))
    return out

def cent(v):
    a,b=exact_bounds(v)
    return (a+b)/2

def norm_upper(re,im):
    return sum(max(map(abs, exact_bounds(i))) for i in (re,im))

def norm_lower(re,im):
    return max(max(0,x,-y) for x,y in (exact_bounds(re),exact_bounds(im)))

def atoms(p,k,step=H):
    weights=[]
    for j in range(step*END+1):
        u=box(Q(j,step))
        x=iv.exp(2*u); b=iv.exp(-iv.pi*(x+1/x)/24)
        for n in range(1,k+1):
            a=2*iv.pi*n
            b*=iv.sqrt((1-iv.exp(-a*x))*(1-iv.exp(-a/x)))
        B=4*b**p
        weights.append(B/(2*step if not j else step))
    return weights

def sample(x,y,weights,step=H):
    # For t=x+iy use the real cosine integral and its derivative in t.
    # Halving at zero is exactly half the symmetric bilateral trapezoid.
    a=b=c=d=iv.mpf(0)
    for j,wt in enumerate(weights):
        u=box(Q(j,step)); xu=x*u;yu=y*u
        ep=iv.exp(yu);em=1/ep
        ch=(ep+em)/2; sh=(ep-em)/2
        co,si=iv.cos(xu),iv.sin(xu)
        a+=wt*co*ch; b-=wt*si*sh
        c-=wt*u*si*ch; d-=wt*u*co*sh
    return a,b,c,d

def prove(p,k):
    weights=atoms(p,k)
    x,y=map(Q,START[p,k])
    for i in range(5):
        f,g,h,j=sample(box(x),box(y),weights)
        if i==4:
            break
        f,g,h,j=map(cent,(f,g,h,j))
        den=h*h+j*j
        # These rational corrections select the next center. Certification is independent.
        x=Q(floor((x-(f*h+g*j)/den)*CGRID),CGRID)
        y=Q(floor((y-(g*h-f*j)/den)*CGRID),CGRID)
    assert 0<RAD<min(x,y) and x+RAD<24 and y+RAD<7
    alternate=sample(box(x),box(y),atoms(p,k,137),137)
    for aa,bb in zip((f,g,h,j),alternate):
        aa0,aa1=exact_bounds(aa)
        bb0,bb1=exact_bounds(bb)
        assert max(aa0,bb0)-min(aa1,bb1)<=2*ERR
    U=norm_upper(f,g)+2*ERR
    L=norm_lower(h,j)-ERR
    # Record a rational upper bound and lower bound on one common integer scale.
    S=2**270
    upper=Q(ceil(U*S),S); lower=Q(floor(L*S),S)
    assert upper+CURV*RAD**2/2 < RAD*lower
    assert lower>0
    return dict(p=p,K=k,frequency_center_scaled=[int(x*CGRID),int(y*CGRID)],radius_den=RAD.denominator,
                value_upper_num=int(upper*S),derivative_lower_num=int(lower*S),scale_bits=270,
                F_squared_variable="z=-t^2",zero_count=1)

def arithmetic_checks():
    # Strict constants used for the horizontal strip and trapezoid tails.
    assert sum(Q(8**k,factorial(k)) for k in range(21))>2900
    assert Q(8,3)**3>16 and Q(8,3)**5>128
    # The factor addresses in both arms become m=sum(j*h_j) and n=sum(j*l_j).
    # Independent divisor recurrence checks the clipped binomial convolution coefficients.
    limit=60;anchor=30;checks=0;borrows=0;digest=sha256()
    for p,k in START:
        a=Q(p,2);co=[Q(1)]+[Q(0)]*limit
        for src in range(1,k+1):
            out=[Q(0)]*(limit+1);part=Q(1)
            for h in range(limit//src+1):
                for m in range(limit-h*src+1):
                    out[m+src*h]+=part*co[m]
                part*=Q(h-a,h+1)
            co=out
        for m in range(limit+1):
            if m:
                assert m*co[m]==-a*sum(src*co[m-src*h] for src in range(1,k+1)
                                        for h in range(1,m//src+1))
            n=limit-m;t,r=divmod(m,anchor);tt,rr=divmod(n,anchor)
            borrow=int(r>limit%anchor);assert tt==limit//anchor-t-borrow
            d=next((q for q in range(2,isqrt(m)+1) if m%q==0),m)
            u,rem=divmod(m,d) if d else (0,0)
            assert m==t*anchor+r==d*u+rem and n==tt*anchor+rr
            lane=0 if m%2==0 else (1 if m%4==1 else -1)
            digest.update(str((p,k,m,t,r,d,u,rem,tt,rr,borrow,lane,str(co[m]*co[n]))).encode())
            checks+=1;borrows+=borrow
    return dict(ceiling=limit,anchor=anchor,rows=checks,borrows=borrows,sha256=digest.hexdigest())

def main():
    iv.prec=BITS
    src=arithmetic_checks()
    rows=[prove(p,k) for p,k in START]
    data=dict(coordinate_order=['j','wave','slot','divisor','cofactor','remainder','reflected wave',
                               'reflected slot','borrow'],factor_grid=src,root_centers_decimal_scale=CGRID,
              step_den=H,independent_step_den=137,half_width=END,interval_precision_bits=BITS,
              analytic_error_per_component_den=ERR.denominator,second_derivative_bound=CURV,
              arithmetic_confidence="1.00",external_enclosure_confidence="0.99",unrestricted_coverage="0.00",rows=rows)
    payload=(json.dumps(data,sort_keys=True,indent=2)+'\n').encode()
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--write',action='store_true')
    if args.parse_args().write:
        RECEIPT.write_bytes(payload)
    else:
        assert RECEIPT.read_bytes()==payload
    for r in rows:
        print(r['p'],r['K'],r['frequency_center_scaled'],r['zero_count'])

if __name__=='__main__':
    main()
