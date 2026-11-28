"""Exact Walsh block tests for actual completion factors. Replay with python3 -B."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import ceil, comb, factorial, floor, isqrt
from pathlib import Path

from matched_zero_factors import first_rotated_shift, rotated_shift_conditions
from prime_laguerre_blocks import UNIT, logarithm
from signed_lobe_packet import source_profiles
from ranked_donors import PARAMETERS, count_controls
from uniform_jensen_disks import tail_bound
from sympy import Poly, Rational, Symbol, cancel, discriminant

HERE = Path(__file__).resolve().parent
Y = Symbol("y")


def sector(q, height, c):
    lo, hi = [Q(bound,UNIT) for bound in logarithm(q*height)]
    def value(t):
        alpha = Q(1,2) - 1/(c*t)
        return floor(((height/alpha + alpha/height)/2)**2)
    assert lo > 2 and c > 4 and value(lo) == value(hi)
    return value(hi)


def quartic_signs(d, h, beta, u1, u2, y):
    # Here u_j = h*(1-a/lambda_j) is the negative of the signed v_j in (D2).
    y, beta, u1, u2 = map(Q, (y, beta, u1, u2))
    delta, eta = Q(h, d), Q(h*h, d)
    base = y*y + beta
    slope = -(1-u1/h)*eta
    l1 = -u1 + 2*delta + slope*y
    l2 = -u2 + 3*delta - (1-u2/h)*eta*y
    shear = 1-delta*y
    first = shear*2*y + l1*base
    first_derivative = 2-4*delta*y + slope*base + l1*2*y
    return first, shear*first_derivative + l2*first


def two_donor_gate(d,h):
    low,high=Q(3,4),Q(7,5)
    # A single close donor already repairs the pair; the unused factor preserves reality.
    assert h < d and low + Q(h*(h+2),d-h) < 1 and 8*h < d
    margin=None
    for b,u1,u2 in product((0,1),(low,high),(low,high)):
        left1,left2=quartic_signs(d,h,b,u1,u2,-2)
        _,middle=quartic_signs(d,h,b,u1,u2,Q(3,2))
        _,right=quartic_signs(d,h,b,u1,u2,8)
        spare=min(-left1,left2,-middle,right)
        assert spare > 0
        margin=spare if margin is None else min(spare,margin)
    return high,margin


def assigned_depth(T,x,y,h,cap,threshold):
    strip=1/(4*(T+x)**2)
    phase=(1-strip)/(1+strip)**2
    def eligible(depth):
        relative=((T-depth)/(T+y))**2*phase
        return h*(1-relative) <= threshold
    if not eligible(0):
        return -1
    if eligible(cap):
        return cap
    a,b=0,cap
    while b-a>1:
        mid=(a+b)//2
        if eligible(mid):
            a=mid
        else:
            b=mid
    return a


def components(indices):
    runs=[]
    for i in sorted(indices):
        if runs and runs[-1][1] == i:
            runs[-1][1]=i+1
        else:
            runs.append([i,i+1])
    return runs


def load_bound(ids,step,upper,error):
    # Half-open height bins (T+x,T+y] make ties and zero-count endpoints unambiguous.
    return sum(floor(((j-i)*step*upper+2*error)/2) for i,j in components(ids))


def materials(family,H,bins):
    _,q,T,c,_=family
    d=sector(q,T+H,c)
    cap=3*H
    lower,upper,error=count_controls(q,T,cap)
    step=Q(H,bins)
    gates=[[],[]]
    signs=[]
    for i in range(bins):
        x=i*step
        D=sector(q,T+x,c)
        h=isqrt(floor(Q(d*(d-D),D-1)))+1
        one=1-Q(h*(h+2),d-h)-Q(1,10**8)
        two,slack=two_donor_gate(d,h)
        signs.append(slack)
        for deadlines, threshold in zip(gates,(one,two)):
            deadlines.append(assigned_depth(T,x,x+step,h,cap,threshold))
    return d,lower,upper,error,step,gates,min(signs)


def evaluate(data, doubled):
    _,lower,upper,error,step,gates,_=data
    n=len(gates[0])
    deadlines=[gates[int(i in doubled)][i] for i in range(n)]
    grouped = defaultdict(set)
    for i,limit in enumerate(deadlines):
        grouped[limit].add(i)
    selected = set()
    worst = None
    for depth, newly_active in sorted(grouped.items()):
        selected.update(newly_active)
        need = load_bound(selected, step, upper, error)
        need += load_bound(selected & doubled, step, upper, error)
        have = max(0, ceil(depth*lower-2*error))
        if worst is None or have-need < worst[0]:
            worst = (have-need, depth, need, have)
    return worst,deadlines


def inventory(family,H,doubled,bins=96):
    name,q,T,c,old=family
    data=materials(family,H,bins)
    d,lower,upper,error,step,_,slack=data
    worst,deadlines=evaluate(data,doubled)
    def run_sizes(selected):
        lengths = []
        size = 0
        for i in range(bins+1):
            if i in selected:
                size += 1
            elif size:
                lengths.append(size)
                size = 0
        return lengths

    # Reconstruct every upper-count comparison directly from its membership bits.
    independent = []
    for depth in sorted(set(deadlines)):
        selected = {i for i,limit in enumerate(deadlines) if limit <= depth}
        lengths = run_sizes(selected) + run_sizes(selected & doubled)
        need = sum(floor((length*step*upper + 2*error)/2) for length in lengths)
        have = max(0, ceil(depth*lower-2*error))
        independent.append((have-need, depth, need, have))
    assert min(independent) == worst
    one = evaluate(data,set())[0][0]
    two = evaluate(data,set(range(bins)))[0][0]
    oldd=sector(q,T+old,c)
    digest=sha256(json.dumps(deadlines,separators=(',',':')).encode()).hexdigest()
    return dict(family=name,bins=bins,double_bins=components(doubled),horizon=H,degree=d,
                old_horizon=old,old_degree=oldd,degree_gain=d-oldd,
                hall_minimum=worst[0],single_only_margin=one,double_only_margin=two,binding_depth=worst[1],binding_need=worst[2],
                binding_supply=worst[3],slope_lower=str(lower),slope_upper=str(upper),
                count_error=error,deadlines_sha256=digest,sign_margin_lower_e6=floor(slack*10**6))


def reduced_symbol(d, B, inverse_rates):
    # In x=t+d the exact residual after cancelling the known root at zero.
    f=Poly(Y**2+Rational(B),Y)
    for j,c in enumerate(inverse_rates):
        f=Poly((Y-d)*f.diff().as_expr()+(Rational(c)*(Y-d)+d-2-j)*f.as_expr(),Y)
    return f


def discriminant_real_roots(poly):
    square_free=poly.sqf_part()
    disc=square_free.discriminant()
    assert disc != 0
    return poly.degree() - (2 if disc < 0 else 0)


def exact_triple_contact():
    l=Symbol("l")
    d=3*l**3/2
    f=Y**2+3*l**2
    for j in range(3):
        f=Poly((Y-d)*f.diff(Y)+((1-1/l)*(Y-d)+d-2-j)*f,Y).as_expr()
    numerator=Poly(cancel(256*l**4*discriminant(f,Y)),l)
    shifted=numerator.shift(2)
    coeffs=shifted.all_coeffs()
    assert all(c.is_Integer and c>0 for c in coeffs)
    return dict(degree=shifted.degree(),positive_coefficients=len(coeffs),
                smallest_coefficient=str(min(coeffs)))


def root_controls():
    rows=[]
    # B=m*l² and c=1±1/l give exactly balanced neutral credit at any integer l.
    for m in (1,2,3,4,5):
        for direction in (-1,1):
            for multiplier in (1,2,8):
                for l in (32,128):
                    d=multiplier*l**3
                    f=reduced_symbol(d,m*l*l,[1+Q(direction,l)]*m)
                    real=sum(mult for _,mult in f.intervals())
                    assert real==discriminant_real_roots(f)
                    expected=(m>=4 or (m==3 and direction==-1 and multiplier>=2))
                    assert real==(m+2 if expected else m),(m,l,d,direction,real)
                    rows.append((m,direction,multiplier,l,real))
    # Distinct, repeated and mixed-side donors on both sides of the strict threshold.
    for velocities in ((Q(-6,5),),(Q(-6,5),)*2,(Q(6,5),Q(-6,5)),
                       (Q(3),Q(-2)),(Q(2),)*3,(Q(2),)*5,(Q(-2),Q(3),Q(5))):
        credit=sum(1/v**2 for v in velocities)
        for h in (64,128):
            d=h**4
            f=reduced_symbol(d,h*h,[1+v/h for v in velocities])
            real=sum(mult for _,mult in f.intervals())
            assert real==discriminant_real_roots(f)==len(velocities)+2*int(credit>1)
    repeated=Poly((Y+2)**2*(Y+1)**3*(Y**2+1),Y)
    assert discriminant_real_roots(repeated)==5
    return dict(neutral_profiles=rows,strict_profiles=14,balanced_triple_at_boundary=exact_triple_contact())


def uniform_packet_controls():
    """Degree-independent sign certificate with a polynomial error bound in packet size."""
    rows=[]
    for root_m in (2,4,8,16,32):
        m=root_m**2
        h=m*m
        d=10**6*m**8
        a=Q(3*root_m,4)  # all v=-a, so even the closest isolated donor is insufficient in the limit
        credit=m/a**2
        delta,eta=Q(h,d),Q(h*h,d)
        radius=2+(m+root_m)/a
        outer=radius+2*m/a
        local=(m+2)*delta/a+(eta/a+delta)*outer
        ideal=(outer+m/a)**2+1+m/a**2
        derivative=2*(outer+m/a)
        bound=2*m*(delta*outer*derivative/a+local*ideal)
        assert delta*outer<=1 and m*local<=Q(1,2) and h*radius<d
        assert bound<min(1,credit-1) and 1-a/h>0
        rows.append(dict(m=m,h=h,degree=d,credit=str(credit),error_upper_units_e12=ceil(bound*10**12)))
    return rows


def theta_donors():
    raw=(HERE/'signed_lobe_packet.json').read_bytes()
    packet=json.loads(raw)
    assert packet['addresses'] == source_profiles()
    grids={'xi':[192,200,440,448],'chi4':[32,40,104,112],'chi12':[8,16,40,48]}
    result={}
    d,h=10**6,Q(5,4)
    threshold,spare=two_donor_gate(d,h)
    for name,grid in grids.items():
        coeffs=[(Q(max(a-e,0),packet['scale']*factorial(k)),
                 Q(b+e,packet['scale']*factorial(k)))
                for k,(a,b,e) in enumerate(packet['moments'][name])]
        tail,anchor=tail_bound(name,max(grid),coeffs)
        signs=[]
        for x in grid:
            lo=hi=Q(0)
            for a,b in reversed(coeffs):
                lo,hi=a-x*hi,b-x*lo
            lo-=tail
            hi+=tail
            sign=1 if lo>0 else -1 if hi<0 else 0
            assert sign
            signs.append(sign)
        assert signs==[1,-1,-1,1],(name,grid,signs)
        low=h*(1-Q(max(grid),10000))
        high=h*(1-Q(min(grid),10000))
        assert 1<low<=high<=threshold and Q(3,4)<low
        delta,eta=h/d,h*h/d
        # Upper bound for the cubic discriminant. The omitted two terms are nonpositive.
        disc_upper=4*high**2 + 32*eta - 4*low**3*(low-2*delta)
        assert disc_upper<0
        result[name]=dict(squared_ordinates=grid,signs=signs,tail_anchor=anchor,
            tail_upper_units_e30=ceil(tail*10**30),cubic_discriminant_upper_units_e6=ceil(disc_upper*10**6))
    return dict(sha256=sha256(raw).hexdigest(),families=result,model_d=d,
                model_B='25/16',model_inverse_real_rate=10000,
                joint_sign_margin_lower_e6=floor(spare*10**6))


def bernstein_sign(poly, lo, hi):
    """Certify a strict negative sign on a full interval with rational subdivision."""
    n = poly.degree()
    shifted = poly.shift(Rational(lo))
    coeff = [Q(shifted.nth(j))*(hi-lo)**j for j in range(n+1)]
    control = [sum(coeff[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1))
               for i in range(n+1)]
    pending = [(control, 0)]
    leaves = 0
    margin = None
    while pending:
        row, depth = pending.pop()
        bound = -max(row)
        if bound > 0:
            leaves += 1
            margin = bound if margin is None else min(margin, bound)
            continue
        assert depth < 16
        left, right = [row[0]], [row[-1]]
        while len(row)>1:
            row = [(a+b)/2 for a,b in zip(row,row[1:])]
            left.append(row[0])
            right.append(row[-1])
        pending.extend(((left,depth+1),(right[::-1],depth+1)))
    return leaves,margin


def independent_quartic_chart(d,L,K,eps,wmax):
    # On y(y-theta)=2, substitute theta=y-2/y into the original operator.
    # Multiply by y² to obtain a polynomial. Both nonzero-y intervals are tested.
    y=Y
    theta=y-2/y
    c=1+theta/L
    t=L*y-d
    # Directly differentiate t^(d-2) p twice after removing the common power.
    tail=t**2
    leaves=0
    margins=[]
    for beta,w in product((Q(0),eps),(Q(0),wmax)):
        p=L**2*(y**2+Rational(beta))
        dp=p.diff(y)/L
        ddp=dp.diff(y)/L
        first=t*((d-2)*p+t*dp)
        second=(d-2)*(d-3)*p+2*(d-2)*t*dp+tail*ddp
        value=(c*c*tail*p+2*c*first+(1+Rational(w))*second)/d**2
        poly=Poly(cancel(y*y*value),y)
        for lo,hi in ((-Q(K),-Q(2,K)),(Q(2,K),Q(K))):
            cells,margin=bernstein_sign(poly,lo,hi)
            leaves+=cells
            margins.append(margin)
    return dict(leaves=leaves,weighted_margin_lower_e9=floor(min(margins)*10**9))


def neighboring_factors(family):
    """Certify consecutive physical completion factors, allowing either factor type."""
    name,q,T,c,_=family
    eps = Q(1,400 if q==1 else 160)
    D0 = sector(q,T,c)
    L = isqrt(floor((1+eps)*(D0-1)+1))
    d = L**2
    assert (d-1) <= (1+eps)*(D0-1) and d>D0
    outer = sector(q,T+T/20,c)
    assert outer>=d
    lower,upper,error = count_controls(q,T,T/10)
    gap = floor(2*error/lower)+1
    assert lower*gap>2*error and T/20>gap
    relative = 2*gap/T + (gap**2+1)/T**2
    A = ceil(L*relative)
    K = A+2
    u = Q(K,L)
    delta_l = Q(A*K+3,L)
    wmax = (1+eps)/(d-1)
    kappa_excess = d*wmax-1
    leading_loss = (eps+kappa_excess)*K*K + eps*kappa_excess
    constant_error = 2*((2+u)*u+wmax*(1+u)**2)
    linear_error = 2*K*(2*u*K+(1+u)*(Q(2*A*K+4,L)+wmax*(2*L+Q(4,L))))
    quadratic_error = (K*K+eps)*(2*K*delta_l+delta_l**2+Q(A,L)+(1+Q(A,L))*u+5*wmax)
    margin = 2-leading_loss-constant_error-linear_error-quadratic_error
    zero_lower = 2-eps*(1+Q(A,L)+Q(1,4*d))
    h = isqrt(floor(eps*d))+1
    one_margin = 1-h*relative-Q(h*(h+2),d-h)
    assert 0<margin and zero_lower>0 and one_margin>0
    n=10**6
    while not rotated_shift_conditions(d,n):
        n*=2
    shift=first_rotated_shift(d,n)
    return dict(family=name,sector_degree=D0,degree=d,all_shifts_through_degree=d-shift+1,
                tail_shift=shift,theta_bound=A,gap=gap,count_error=error,slope_lower=str(lower),
                eps=str(eps),square_root=L,ceiling_above_band=outer,
                independent_chart=independent_quartic_chart(d,L,K,eps,wmax),
                quartic_margin_lower_e6=floor(margin*10**6),
                origin_lower_e6=floor(zero_lower*10**6),cubic_margin_lower_e6=floor(one_margin*10**6))


def neighboring_controls():
    profiles=0
    for L in (10**4,10**6):
        d=L**2
        for theta,beta,beta2 in product((-9,0,9),(Q(1,400),Q(1,800)),(-1,0,Q(1,400))):
            c=1+Q(theta,L)
            w=Q(1+beta2,d-1)
            B=d*beta
            reference=reduced_symbol(d,B,[c,c])+Rational(w)*reduced_symbol(d,B,[0,0])
            assert sum(mult for _,mult in reference.intervals())==4
            for y in (-3,0,Q(3,2),7,10):
                y=Q(y)
                t=1-y/L
                l1=theta-c*y+Q(2,L)
                l2=theta-c*y+Q(3,L)
                val=2*(1+w)*t**2+2*y*t*(l1+l2-Q(1,L)+w*(-2*L+Q(4,L)))
                val+=(y*y+beta)*(l1*l2-c*t+w*(d-5+Q(6,d)))
                assert Rational(val)==reference.eval(L*Rational(y))/d**2
            profiles+=1
    return profiles


def run():
    cases=[]
    for family,H in zip(PARAMETERS,(12500,12500,245,168)):
        doubled=set(range(42,64))
        row=inventory(family,H,doubled,64)
        assert row['hall_minimum']>=0 and row['degree_gain']>0
        n=10**6
        while not rotated_shift_conditions(row['degree'],n):
            n*=2
        start=first_rotated_shift(row['degree'],n)
        row['tail_shift']=start
        row['all_shifts_through_degree']=row['degree']-start+1
        cases.append(row)
    return dict(neighboring_sturm_profiles=neighboring_controls(),inventories=cases,neighboring=[neighboring_factors(f) for f in PARAMETERS],
                exact_controls=root_controls(),
                growing_packet_controls=uniform_packet_controls(),theta_donors=theta_donors())


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True,separators=(',',':')))
