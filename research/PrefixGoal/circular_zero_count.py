"""Uniform theta-grid certificates for the circular logarithmic-derivative filter."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from math import ceil, factorial, floor, isqrt
from itertools import accumulate
from pathlib import Path

from signed_lobe_packet import B, expint, pibox, source_profiles
from tilted_zero_count import NAMES, UNIT, chi, logq, prime_addresses, theta_grid, transfer_exponent, wave_sum


def rounded_interval(lo, hi):
    return [floor(lo*10**6), ceil(hi*10**6)]


def sin_cos(x):
    """Alternating enclosures on [0, 2], through orders 41 and 40."""
    assert 0 <= x <= 2
    sn = sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(21))
    cs = sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(21))
    return (sn-x**43/factorial(43), sn), (cs-x**42/factorial(42), cs)


def circular_total(q, T, k, eta):
    pi0, pi1 = [Q(x,B) for x in pibox()]
    a = int(q==4)
    pole = int(q==1)
    h0, h1 = pi0/(2*k), pi1/(2*k)
    # Bound the decreasing cosine and increasing sine on this subinterval.
    # Keep short rational endpoints here before trigonometric powers are formed.
    R = 1<<90
    h0, h1 = Q(floor(h0*R),R), Q(ceil(h1*R),R)
    s0, c1 = sin_cos(h0)[0][0], sin_cos(h0)[1][1]
    s1, c0 = sin_cos(h1)[0][1], sin_cos(h1)[1][0]
    l0 = Q(logq(q*T/(2*pi1))[0],UNIT)
    l1 = Q(logq(q*T/(2*pi0))[1],UNIT)
    lo = l0-h1*c1/s0
    hi = l1-h0*c0/s1
    main = [T*b/(4*k*s)+pole+Q(a,4)-Q(1,8) for b in (lo,hi) for s in (s0,s1)]
    # Digamma expansion at (w+1/2+a+b)/2 with |w|=T and |b|<=eta.
    dmax = Q(1,2)+a+eta
    gamma = (dmax**2/(2*(1-dmax/T))+dmax+1)/(4*T)
    polar = pole*(eta+Q(1,2))/(T-eta-Q(1,2))
    source_bounds=[]
    for j in range(k):
        angle = pi0*(2*min(j,k-1-j)+1)/(2*k)
        x = Q(floor(angle*R),R)
        sn = sin_cos(x)[0][0]
        sigma = floor(Q(1,2)+T*sn-eta)
        assert sigma >= 4
        # log n <= n/2 and |Lambda(n)| <= log n.
        source_bounds.append(Q(1,2**sigma)*(1+Q(2,sigma-2)))
    # Along the horizontal shift, bound |Im(log completion)'| via Stirling.
    angle_rate = pi1/4+Q(1,2*T)+Q(1,2*T**2)+2*pole/(T-eta-Q(1,2))+max(source_bounds)
    assert angle_rate <= 1
    secant = 1/(1-eta**2/2)
    prime = T*sum(source_bounds)/(2*k)
    error = secant*(gamma+polar+prime+eta/4)
    # Round only outwards for all subsequent comparisons.
    return (Q(floor((min(main)-error)*R),R),Q(ceil((max(main)+error)*R),R)), {
        'main_e6':rounded_interval(min(main),max(main)),
        'gamma_pole_e6':ceil(10**6*(gamma+polar)), 'euler_e6':ceil(10**6*prime),
        'shift_upper_e6':ceil(10**6*(secant*(gamma+polar+prime+eta/4)-(gamma+polar+prime)))}


def shifted_grid(raw, eta):
    out=[]
    for j, value in enumerate(raw):
        x=eta*j*B/128
        assert x.denominator==1
        low,high = expint(int(x),int(x))
        # Reuse the certified exponential and its positive reciprocal.
        l,u = (low+B*B//high)//2, (high+(B*B+low-1)//low+1)//2
        assert u-l < B>>510
        out.append(value*(l+u)//(2*B))
    return out


def integer_convolution(a,b):
    """Pack nonnegative digits, multiply exactly, then undo both local offsets."""
    oa,ob = max(0,-min(a)),max(0,-min(b))
    bound=min(len(a),len(b))*(max(a)+oa)*(max(b)+ob)
    width=max(1,(bound.bit_length()+7)//8)
    def pack(seq,shift):
        pieces=b''.join((v+shift).to_bytes(width,'little') for v in seq)
        return int.from_bytes(pieces,'little')
    length=len(a)+len(b)-1
    if bound==0:
        # One shifted polynomial is zero. Its original constant digits can be nonzero.
        data=bytes(width*length)
    else:
        data=(pack(a,oa)*pack(b,ob)).to_bytes(width*length,'little')
    pa,pb=list(accumulate(a,initial=0)),list(accumulate(b,initial=0))
    out=[]
    for m in range(length):
        i,j=max(0,m-len(b)+1),min(len(a)-1,m)
        raw=int.from_bytes(data[m*width:(m+1)*width],'little')
        out.append(raw-ob*(pa[j+1]-pa[i])-oa*(pb[m-i+1]-pb[m-j])-oa*ob*(j-i+1))
    return out


def chirp_values(last,scale):
    def point(x):
        sn,cs=sin_cos(x)
        assert max(sn[1]-sn[0],cs[1]-cs[0])*scale<1
        return floor(cs[0]*scale),floor(sn[0]*scale)
    def multiply(x,y):
        return ((x[0]*y[0]-x[1]*y[1])//scale,
                (x[0]*y[1]+x[1]*y[0])//scale)
    first,step=point(Q(1,2048)),point(Q(1,1024))
    phase,delta=(scale,0),first
    vals=[phase]
    for _ in range(last):
        phase=multiply(phase,delta)
        delta=multiply(delta,step)
        vals.append(phase)
    return vals


def grid_convolution(grid):
    """Evaluate every fixed Fourier site by the quadratic-phase convolution."""
    unit=1<<256
    last=110*8
    J=len(grid)-1
    phases=chirp_values(max(last,J),unit)
    a=[(g*c//B,g*s//B) for g,(c,s) in zip(grid,phases)]
    b=[(phases[abs(v)][0],-phases[abs(v)][1]) for v in range(-J,last+1)]
    ar,ai=zip(*a); br,bi=zip(*b)
    rr=integer_convolution(ar,br)
    ii=integer_convolution(ai,bi)
    cross=integer_convolution([r+i for r,i in a],[r+i for r,i in b])
    assert sum(abs(g) for g in grid)<2**18*B
    out=[]
    for i,(c,s) in enumerate(phases[:last+1]):
        n=i+J
        v=(c*(rr[n]-ii[n])-s*(cross[n]-rr[n]-ii[n]))//(unit**2)
        out.append(v*(B//unit))
    return out


def weight(t,T,k):
    return 1/(1+(t/T)**(2*k))


def amplified(x, order):
    # Lower and upper values of S_h are monotone in a real interval.
    a,b=1+x,1-x
    return (a**order-b**order)/(a**order+b**order)


def soft_boxes(samples, order):
    boxes={}
    for t,center in samples.items():
        error=B>>160
        if abs(center)<=7*error:
            continue
        unit=1<<(abs(center)+error-1).bit_length()
        a,b=Q(center-error,unit),Q(center+error,unit)
        # Rounding before amplification is safe and keeps giant powers out of the ledger.
        small=1<<24
        lo,hi=Q(floor(a*small),small),Q(ceil(b*small),small)
        assert max(abs(lo),abs(hi))<=1 and min(abs(lo),abs(hi))>=Q(1,3)
        boxes[t]=(Q(floor(amplified(lo,order)*UNIT),UNIT),Q(ceil(amplified(hi,order)*UNIT),UNIT))
    return boxes


def compare(signs, T, k, cap, mesh_den, total,boxes):
    lo=hi=Q(0)
    crossings=[]
    prev,side = Q(0), signs[0]
    assert side==1
    for i in range(1,cap*mesh_den+1):
        t=Q(i,mesh_den)
        v=signs[t]
        if v==0:
            continue
        if v!=side:
            lo+=Q(floor(weight(t,T,k)*UNIT),UNIT)
            hi+=Q(ceil(weight(prev,T,k)*UNIT),UNIT)
            crossings.append((prev,t))
        prev,side=t,v
    # The signed-correlation receiver uses all consecutive retained sites of this fixed mesh.
    prev_box=boxes[Q(0)]
    soft=Q(0)
    for i in range(1,cap*mesh_den+1):
        t=Q(i,mesh_den)
        if t not in boxes:
            continue
        current=boxes[t]
        products=[x*y for x in prev_box for y in current]
        closest=max(min(products),min(Q(1,2),max(products)))
        soft+=Q(floor(UNIT*weight(t,T,k)*closest*(closest-1)/2),UNIT)
        prev_box=current
    assert soft<=lo+Q(cap*mesh_den+1,UNIT)
    inside=sum(b<=T for a,b in crossings)
    assert all(b<=T or a>=T for a,b in crossings)
    residual=rounded_interval(total[0]-hi,total[1]-lo)
    return dict(sites=cap*mesh_den+1, crossings=len(crossings),inside=inside,
                residual_e6=residual,complete=total[1]-lo<Q(1,2),
                pair_clear=total[1]-lo<1,amplitude_upper_e6=ceil((total[1]-soft)*10**6))


def pair_load(T,k,u,b):
    # Conjugate roots -u ± ib. On the real axis their entire factor is positive.
    re,im=1,0
    for _ in range(k):
        re,im=re*u-im*b,re*b+im*u
    power=T**(2*k)
    return Q(2*power*(power+re),(power+re)**2+im**2)


def disk_from_brackets(signs, T, cap, rate_upper, all_shift_degree):
    """Spend the certified residual reciprocal mass on unknown exterior sources."""
    brackets=[]
    last,side=Q(0),signs[0]
    for i in range(1,8*cap+1):
        t=Q(i,8)
        if not signs[t]:
            continue
        if side!=signs[t]:
            brackets.append((last**2,t**2))
        last,side=t,signs[t]
    assert all(a>=T*T or b<=T*T for a,b in brackets)
    residual=rate_upper-sum(1/b for _,b in brackets)
    assert residual>0
    cosine_floor=1-Q(1,T*T)
    full=None
    outer=None
    for i in range(1,8*T):
        t=Q(i,8)
        y=t*t
        if any(a<=y<=b for a,b in brackets):
            continue
        known=sum(y/min(abs(a-y),abs(b-y)) for a,b in brackets)
        K=ceil(known+y*residual/(cosine_floor*(1-y/(T*T))))
        degree=K*(K+1)
        assert K>0
        row=dict(ordinate=str(t),radius=str(y),S_ceiling=K,start=degree,
                 simple_negative=sum(b<y for a,b in brackets))
        if degree<=all_shift_degree+1:
            full=row
        if t>=Q(15,16)*T and (outer is None or degree<outer['start']):
            outer=row
    assert full is not None and outer is not None
    return dict(all_degrees=full,outer_fifteen_sixteenths=outer,brackets=len(brackets),
                unused_rate_upper_e12=ceil(residual*10**12))


def algebra_controls():
    from sympy import I, Poly, QQ, Rational, Symbol, invert
    x=Symbol('z')
    # A conjugate pair in the square-coordinate parabola, plus a double real zero.
    f=Poly((x+65)**2*((x+99)**2+8**2),x,domain=QQ)
    checks=0
    for k in range(1,13):
        R=121
        mod=Poly(x**k-(-1)**(k+1)*R**k,x,domain=QQ)
        trace=(Poly(x,x,domain=QQ)*f.diff()*invert(f,mod)).rem(mod).nth(0)
        real,imag=1,0
        for _ in range(k):
            real,imag=real*99-8*imag,imag*99+8*real
        den=R**k+real
        pair=Q(2*R**k*den,den*den+imag*imag)
        assert Q(trace)==Q(2*R**k,R**k+65**k)+pair and pair>=1
        checks+=1
    # A fixed mesh sees a split double root, even if its unsplit center is a grid point.
    crosses=[]
    for eta in (Q(0),Q(1,16)):
        signs={}
        for i in range(12*64+1):
            t=Q(i,64)
            re,im=eta**2-t*t,2*eta*t
            a,b=(re+25)**2-im**2, 2*(re+25)*im
            value=a*(re+81)-b*im
            signs[t]=(value>0)-(value<0)
        active=[s for s in signs.values() if s]
        crosses.append(sum(a!=b for a,b in zip(active,active[1:])))
    assert crosses==[1,3]
    for a,b in (([-4,2,0],[1,-3,2]),([-7,-7],[0,4]),([0,0],[1,10**60]),([8],[-3,8])):
        expect=[sum(a[j]*b[i-j] for j in range(len(a)) if 0<=i-j<len(b)) for i in range(len(a)+len(b)-1)]
        assert integer_convolution(a,b)==expect
    # Near a multiple root the test counts the full cluster, with no separation premise.
    T=12
    cap=10
    eps=Q(1,8)
    radius=eps/(16*(1+cap))
    # Five square zeros, all ten spectral zeros inside 4T. Bound the harmonic sum by bits.
    K=ceil(T*cap*(1/radius+2+2*(6*T+2).bit_length()))
    d=K*(K+1)
    doublet=Rational(5)+Rational(1,4096)
    u,v=Rational(1,4),Rational(9)
    poly=Poly((x+25)**2*(x+doublet**2)*((x-(u*u-v*v))**2+(2*u*v)**2),x)
    jensen=0
    falling=Q(1)
    for i in range(poly.degree()+1):
        jensen+=poly.nth(i)*Rational(falling.numerator,falling.denominator)*x**(2*i)
        falling*=Q(d-i,d)
    jp=Poly(jensen,x)
    box_radius=Rational(1,64)
    counts=[]
    for center,expected in ((5*I,3),(u+v*I,1),(-u+v*I,1)):
        dz=box_radius*(1+I)
        num=int(jp.count_roots(center-dz,center+dz))
        assert num==expected
        counts.append(num)
    # Restore the three real factors, retaining the other packet at every stage.
    # Include a second model with the off-line pair in the same ordinate band.
    def interval_restorations(pair_height,offset,initial_real):
        pair=Poly((x-(offset**2-pair_height**2))**2+(2*offset*pair_height)**2,x)
        partial=pair
        lower=-(5+box_radius)**2
        upper=-(5-box_radius)**2
        stage_counts=[]
        for j in range(4):
            falling=Rational(1)
            transformed=0
            for i in range(partial.degree()+1):
                transformed+=partial.nth(i)*falling*x**i
                falling*=Rational(d-i,d)
            zpoly=Poly(transformed,x)
            assert zpoly.eval(lower)*partial.eval(lower)>0
            assert zpoly.eval(upper)*partial.eval(upper)>0
            assert zpoly.gcd(zpoly.diff()).degree()==0
            stage_counts.append(int(zpoly.count_roots(lower,upper)))
            if j<3:
                partial*=Poly(x+(25 if j<2 else doublet**2),x)
        assert stage_counts==list(range(initial_real,initial_real+4))
        spectral=Poly(zpoly.as_expr().subs(x,x**2),x)
        band_count=int(spectral.count_roots(-1+(5-box_radius)*I,1+(5+box_radius)*I))
        assert band_count==3+2*int(pair_height==5)
        return dict(real_at_each_step=stage_counts,whole_final_band=band_count)
    return {'exact_quotient_ring_traces':checks,'double_root_before_after':crosses,
            'jensen_localization':dict(T=T,epsilon=str(eps),radius=str(radius),
                                       start=d,positive_cluster_counts=counts,
                                       separated=interval_restorations(v,u,0),
                                       mixed=interval_restorations(5,u,0),
                                       close_pair=interval_restorations(5,Rational(1,10**9),2))}


def harmonic_controls():
    # The limiting fixed-width chart k/T -> 1/4. Use positive enclosures for amplitudes.
    prime_rows=prime_addresses(31)
    pi0,pi1=(Q(p,B) for p in pibox())
    tail=Q(8,5*31**5)
    ans={}
    for q in NAMES:
        active=[]
        for n,p,m,*coord in prime_rows:
            if chi(q,p)==0:
                continue
            ln0,ln1=(Q(v,UNIT) for v in logq(n))
            lp0,lp1=(Q(v,UNIT) for v in logq(p))
            a,b=expint(floor(2*pi0*ln0*B),ceil(2*pi1*ln1*B))
            sinh0=(Q(a,B)-Q(B,a))/2
            sinh1=(Q(b,B)-Q(B,b))/2
            root=isqrt(n*B*B)
            lo=2*lp0/(Q(root+1,B)*sinh1)
            hi=2*lp1/(Q(root,B)*sinh0)
            active.append((n,lo,hi))
        n,first,_=active[0]
        spare=first-sum(v for _,_,v in active[1:])-tail
        assert spare>0
        ans[NAMES[q]]=dict(first=n,first_amplitude_e12=[floor(first*10**12),ceil(active[0][2]*10**12)],
            sup_upper_e12=ceil((sum(v for _,_,v in active)+tail)*10**12),
            sign_margin_lower_e12=floor(spare*10**12),
            mean_square_e16=[floor(sum(a*a for _,a,b in active)*10**16/2),
                             ceil((sum(b*b for _,a,b in active)+tail**2)*10**16/2)])
    return ans


def main():
    amplitudes=theta_grid()
    packet=json.loads(Path(__file__).with_name('signed_lobe_packet.json').read_bytes())
    assert packet['addresses']==source_profiles()
    out={}
    for q,raw in amplitudes.items():
        cases=[]
        for eta in (Q(0), Q(1,8)):
            coeff=shifted_grid(raw,eta)
            signs={}; samples={}
            for i in range(110*8+1):
                t=Q(i,8)
                center=wave_sum(t,coeff)
                samples[t]=center
                err=7*(B>>160)
                signs[t]=1 if center>err else -1 if center < -err else 0
            packed=grid_convolution(coeff)
            discrepancy=max(abs(value-packed[i]) for i,value in enumerate(samples.values()))
            assert discrepancy<B>>195
            boxes=soft_boxes(samples,32)
            rows=[]
            for T,k,cap in ((32,8,56),(64,16,88),(96,24,110)):
                total,budget=circular_total(q,T,k,eta)
                meshes={str(b):compare(signs,T,k,cap,b,total,boxes) for b in (1,2,4,8)}
                assert meshes['8']['complete'],(q,T,eta,meshes)
                extended=(1+Q(1,4*T*T))**(2*k)
                assert Q(meshes['2']['amplitude_upper_e6'],10**6)<min(Q(1,2),2/(1+extended))
                chart=dict(T=T,k=k,cap=cap,meshes=meshes,budget=budget,total_e6=rounded_interval(*total))
                if eta==0:
                    bound=transfer_exponent(q,T+1,packet)
                    K=bound*(1+8*(4*bound).bit_length())
                    chart.update(growth_bits=bound,jensen_start=K*(K+1))
                    # Use the signed interval on the very same physical mesh as the base function.
                    binding=meshes['2']['residual_e6']
                    near=pair_load(T,k,99,8)
                    remote=pair_load(T,k,10**8,1)
                    assert Q(binding[0],10**6)+near>1 and Q(binding[1],10**6)+remote<Q(1,2)
                    chart['inserted_pair_lower_e6']=floor(binding[0]+near*10**6)
                    # Turn the remaining nonreal-pair allowance into an all-shift cone.
                    R=T*T
                    spare=Q(meshes['8']['amplitude_upper_e6'],10**6)
                    cosine=1-Q(k*k,2)/(R-Q(1,4))
                    def clears(d):
                        return spare*(1+Q(d,R)**k)<2*cosine
                    lo,hi=R,2*R
                    while clears(hi):
                        hi*=2
                    while hi-lo>1:
                        mid=(lo+hi)//2
                        if clears(mid):
                            lo=mid
                        else:
                            hi=mid
                    assert clears(lo) and not clears(lo+1)
                    chart['all_shift_degree']=lo
                    if T==96:
                        a0,_,err0=packet['moments'][NAMES[q]][0]
                        _,b1,err1=packet['moments'][NAMES[q]][1]
                        chart['bracket_disk']=disk_from_brackets(signs,T,cap,Q(b1+err1,a0-err0),lo)
                rows.append(chart)
            cases.append(dict(eta=str(eta),charts=rows,grid_checks=len(packed),
                              convolution_match_bits=(B//max(1,discrepancy)).bit_length()-1,grid_sign_hash=sha256(bytes(s+1 for s in signs.values())).hexdigest()))
        out[NAMES[q]]=cases
    receipt=dict(families=out,controls=algebra_controls(),fixed_width=harmonic_controls(),source_profiles_sha256=sha256(str(source_profiles()).encode()).hexdigest())
    print(json.dumps(receipt,sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    main()
