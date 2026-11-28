"""Check physical cube corrections, signed critical margins, and three circle transfers."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb, factorial, floor, isqrt
from functools import lru_cache
from pathlib import Path
from sympy import Poly,Rational,symbols

from critical_windows import polynomial_range
from signed_lobe_packet import B,FAMS,M,CONDUCTORS,SCALE,enc,exp_pt,pibox
from uniform_jensen_disks import boundary,disk_count

HERE=Path(__file__).resolve().parent
T=symbols('t')


def boxed_eval(coeff,x):
    return polynomial_range(coeff,(x,x))


def certified_critical(box,d):
    dep=[(comb(d-1,j)*a,comb(d-1,j)*b) for j,(a,b) in enumerate(box[:d])]
    full=[(comb(d,j)*a,comb(d,j)*b) for j,(a,b) in enumerate(box[:d+1])]
    center_poly=Poly.from_list([a+b for a,b in dep],gens=T)
    roots=center_poly.intervals(eps=Rational(1,2**100))
    assert len(roots)==d-1 and all(mult==1 for _,mult in roots)
    result=[]
    for i,((a,b),_) in enumerate(roots):
        middle=F(round(F((a+b)/2)*2**96),2**96)
        sign=(-1)**(d-1-i)
        for bits in range(93,5,-1):
            rad=F(1,2**bits);l=middle-rad;r=middle+rad
            s1=boxed_eval(dep,l);s2=boxed_eval(dep,r)
            if (max(sign*v for v in s2)<0 and min(sign*v for v in s1)>0):break
        else:raise ValueError(f'Unresolved critical {d}/{i}')
        assert r<0 and (not result or result[-1][-1]<l)
        pp=polynomial_range(dep,(l,r));extra=d*rad*max(map(abs,pp))
        b0,b1=boxed_eval(full,middle);b0-=extra;b1+=extra
        # At first (leftmost) critical, sign A=(-1)^(d-1), opposite derivative slope.
        margin=min(sign*b0,sign*b1)
        assert margin>0,(d,i,margin)
        result.append((margin,i+1,l,r))
    # Normalize each signed critical value by the positive top gamma_d in its own family.
    record=min(result)
    units=10**20
    return dict(count=d-1,min_relative_floor=floor(units*record[0]/box[d][1]),
                binding_index=record[1],binding_address=[str(record[2]),str(record[3])],
                relative_floors=[floor(units*r[0]/box[d][1]) for r in result],
                squared_frequency_bound= -d/result[-1][-1])


def first_source(q,m,span):
    pi=pibox();X=F(pi[0]*m*m,q*B);alpha=F(9,2) if q==1 else F(3,2) if q==4 else F(1,2)
    A=1/(1-F(3,2)/X) if q==1 else 1
    # Using the dimensionless variable v=X0*u makes the estimates monotone in X0.
    alpha_ratio=alpha/X;lam0=2-alpha_ratio; freq=span/X**2
    assert X>=18 and 0<freq<lam0**2
    loss=A*freq/(lam0*(lam0**2-freq))
    r=F(4,3)*(1+F(1,m))**4*F(exp_pt(-int(F(pi[0],B)*(2*m+1)/q*B))[1],B)
    eps=r/(1-r)
    after=F(7,18)-loss-eps*A*lam0/(lam0**2-freq)
    assert after>0
    return dict(frequency_over_X_squared_upper=(freq*10**8).__ceil__(),
                dimensionless_signed_corrected_lower=(after*10**8).__floor__(),
                sign=1 if q==1 else -1,first_cube=m,stable_for_all_smaller_frequencies=True)


def times(x,y):
    v=[a*b for a in x for b in y]
    return min(v),max(v)


def plus(x,y):
    return x[0]+y[0],x[1]+y[1]


def scale(x,c):
    v=[x[0]*c,x[1]*c]
    return min(v),max(v)


def ex(x):
    return F(exp_pt(floor(B*x[0]))[0],B),F(exp_pt((B*x[1]).__ceil__())[1],B)


def source_jet(q,u):
    # Bound the whole signed theta source sum and its first derivative on this physical interval.
    X=ex(scale(u,2)); pi=tuple(F(p,B) for p in pibox())
    half=ex(scale(u,F(1,2))); x0=scale(times(pi,X),F(1,q))
    v=(0,0);dv=(0,0)
    assert 0<=u[0]<=u[1]<=2
    for m in range(1,300):
        x=scale(x0,m*m)
        if x[0]>=256:break
        if q==4 and m%2==0 or q==12 and (m%2==0 or m%3==0):continue
        g=ex(scale(x,-1))
        if q==1:
            k=times(x,plus(scale(x,4),(-6,-6)))
            kp=times(scale(x,2),plus(scale(x,8),(-6,-6)))
            base=scale(times(half,g),2)
            derivative=times(base,plus(times(k,plus((F(1,2),F(1,2)),scale(x,-2))),kp))
            source=times(base,k)
        else:
            c=4*(m if q==4 else 1)
            signed=c if (q==4 and m%4==1 or q==12 and m%12 in (1,11)) else -c
            base=times(half,times(half,half)) if q==4 else half
            source=scale(times(base,g),signed)
            power=F(3,2) if q==4 else F(1,2)
            derivative=times(source,plus((power,power),scale(x,-2)))
        v=plus(v,source);dv=plus(dv,derivative)
    else:raise AssertionError('theta tail')
    tail=F(1,2**165)
    return plus(v,(-tail,tail)),plus(dv,(-tail,tail))


@lru_cache(None)
def laguerre(d):
    n=d-1;row=[F(1)]
    for k in range(n):row.append(-row[-1]*F(2*(n-k),(k+1)*(2*k+1)))
    pol=Poly.from_list(row[::-1],gens=T)
    roots=pol.intervals(eps=Rational(1,2**40))
    assert len(roots)==n and all(m==1 and a>0 for (a,b),m in roots)
    return row,[(F(a),F(b)) for (a,b),m in roots]


def lobe_slices(d,q,bracket):
    lo,hi=map(F,bracket); c=(F(-1,4*lo),F(-1,4*hi))
    polys,roots=laguerre(d);hits=[]
    for j in range(len(roots)):
        a=roots[j-1][1] if j else F(0);b=roots[j][0]
        for ratio in (F(1,2),F(1,4),F(3,4)):
            y0=a+(b-a)*ratio;usq=y0*2/(c[0]+c[1]);unit=1<<15
            k=isqrt((usq*unit**2).__floor__())
            u=(F(k,unit),F(k+1,unit))
            if u[1]>2:continue
            y=times(c,times(u,u))
            if y[0]<=a or y[1]>=b:continue
            Q=polynomial_range([(z,z) for z in reversed(polys)],y)
            if min(((-1)**j)*e for e in Q)<=0:continue
            phi,dp=source_jet(q,u)
            debit=times(Q,plus(times(phi,y),times(scale(u,F(1,2)),dp)))
            if debit[0]<=0<=debit[1]:continue
            sign=1 if debit[0]>0 else -1; area=min(map(abs,debit))/unit
            bit=area.numerator.bit_length()-area.denominator.bit_length()-1
            assert F(2)**bit<=area
            hits.append([j,k,sign,bit])
            break
        if len({v[2] for v in hits})==2:return hits
    raise ValueError(f'No opposite lobe slices found in family {q} degree {d}')

def arithmetic_tail(tag,R,full):
    # Dirichlet coefficients on the positive real axis improve the generic zeta majorant.
    q=CONDUCTORS[FAMS.index(tag)];par=int(q==4);lp=F(pibox()[0],B)
    candidates=[]
    for s in range(6+par,121,2):
        Y=F(2*s-1,2)**2
        if Y<=R:continue
        power=(s+par)//2
        chi=lambda n: 1 if q==1 else (0 if n%2==0 else (1 if n%4==1 else -1)) if q==4 else (1 if n%12 in (1,11) else -1 if n%12 in (5,7) else 0)
        L=sum(F(chi(n),n**s) for n in range(1,33))+F(1,(s-1)*32**(s-1))
        major=F(q,lp)**power*factorial(power-1)*L
        if q==1:major*=F(s*(s-1),2)
        remain=major-sum(l*Y**k for k,(l,u) in enumerate(full))
        assert remain>0
        candidates.append((remain*(R/Y)**len(full),s))
    return min(candidates)


def cube_identity():
    # Strip the common eta exponential and compute the genuine signed cube coefficients.
    limit=(27*27-1)//8
    a=[0]*(limit+1);c=[0]*(limit+1)
    for n in range(1,126,2):
        if n%3:
            j=(n*n-1)//24
            if j<=limit:a[j]=1 if n%12 in (1,11) else -1
        j=(n*n-1)//8
        if j<=limit:c[j]=n if n%4==1 else -n
    def conv(x,y):
        return [sum(x[t]*y[i-t] for t in range(i+1)) for i in range(limit+1)]
    assert conv(conv(a,a),a)==c and c[-1]==-27
    return dict(checked_powers=limit+1,last_Q_power=limit,conductor_four_source=27,last_coefficient=-27)

def circle(tag,boxes,packet,R):
    W=1<<156
    full=[(F(a,SCALE*factorial(k)),F(b,SCALE*factorial(k))) for k,(a,b) in enumerate(boxes)]
    coeff=[F((a+b)*R**k,2*SCALE*factorial(k)) for k,(a,b,err) in enumerate(packet)]
    ints=[round(c*W) for c in coeff]
    coefferr=sum(max(abs(F(n,W)-l*R**k),abs(F(n,W)-u*R**k)) for k,(n,(l,u)) in enumerate(zip(ints,full)))
    tail,s=arithmetic_tail(tag,R,full)
    debit=sum(comb(k,2)*max(abs(a),abs(b))*R**k for k,(a,b) in enumerate(full))
    D=1<<88
    eps=tail+coefferr+debit/D
    minimum=2*eps
    errbits=(minimum*(1<<100)).__ceil__();low=F(errbits,1<<100)
    # Rational cyclic Bernstein proof of |P|>low. Keep head/power scaling integral.
    negative_axis=abs(F(sum(c*(-1)**k for k,c in enumerate(ints)),W))
    if negative_axis<=tail:
        return dict(radius=R,tail_dominates_negative_axis=True,positive_majorant_s=s,
                   head_upper_units_2m100=(negative_axis*(1<<100)).__ceil__(),
                   tail_lower_units_2m100=(tail*(1<<100)).__floor__())
    b=boundary([[F(v,W)] for v in ints],low)
    inside=disk_count([F(v,W) for v in ints])
    # Find alternating test signs on the diameter, with room for every d>=D.
    last=0;witness=[]
    for j in range(513):
        x=F(-j,512);v=F()
        for c in reversed(ints):v=v*x+F(c,W)
        sign=1 if v>eps else -1 if v< -eps else 0
        if sign and sign!=last:
            last=sign;witness.append([j,sign,(abs(v)*(1<<90)).__floor__()])
    assert len(witness)==inside+1 and inside>0,(tag,R,inside,witness)
    return dict(radius=R,count=inside,starting_degree=D,boundary_lower_units_2m100=errbits,
                total_error_upper_units_2m100=(eps*(1<<100)).__ceil__(),cells=b,
                positive_majorant_s=s,negative_nodes_over_512=witness,
                error_parts_upper_units_2m100=[(v*(1<<100)).__ceil__() for v in (coefferr,tail,debit/D)])


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');args=ap.parse_args()
    if not __debug__:raise SystemExit('Enable integer verification checks')
    V=F(7,4);s0=F(1,4);b=F(12,11)
    assert F(7,18)-b*(s0/V+V/15)/(V**2-s0)==F(3329,11550)>F(1,4)
    assert sum(F(9,4)**k/factorial(k) for k in range(5))>8
    assert (F(8,3)**128)>300*2**165 and (F(8,3)**64)>1000*256**3
    assert F(8,3)**384>300*2**(480+17) and F(8,3)**146>2**(175+18)
    assert sum(F(8)**k/factorial(k) for k in range(33))>8*(60*4+130)
    assert sum(F(3,2)**k/factorial(k) for k in range(6))>4
    src=(HERE/'signed_lobe_packet.json').read_bytes();doc=json.loads(src);result={}
    for tag,q,m,rs in zip(FAMS,CONDUCTORS,M,((1190,1550,1800,2000),(575,740,820,920),(355,410,475,510,600))):
        raw=doc['moments'][tag];box=[(a-e,b+e) for a,b,e in raw]
        windows={}
        for d in range(13,25):
            win=certified_critical(box,d);span=win.pop('squared_frequency_bound')
            win['squared_frequency_upper']=span.__ceil__()
            win['first_signed_source']=first_source(q,m,span)
            win['certified_lobe_slices']=lobe_slices(d,q,win['binding_address'])
            windows[d]=win
        result[tag]=dict(critical=windows,circles=[circle(tag,box,raw,R) for R in rs])
        print(tag,'critical',sum(v['count'] for v in windows.values()),'disks',[(r['radius'],r.get('count')) for r in result[tag]['circles']],flush=True)
    data=dict(source_hash=sha256(src).hexdigest(),critical_scale=10**20,source_bound_scale=10**8,eta_cube=cube_identity(),rows=result)
    raw=enc(data);path=HERE/'signed_lobe_margins.json'
    if args.check:assert raw==path.read_bytes()
    else:path.write_bytes(raw)
    print(path.name,len(raw),sha256(raw).hexdigest(),flush=True)

if __name__=='__main__':main()
