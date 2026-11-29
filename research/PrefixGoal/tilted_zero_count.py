"""Positive-axis logarithmic moments and reflected theta sign brackets. Run with python3 -B."""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from math import ceil, comb, factorial, floor, isqrt
from pathlib import Path
import json

from signed_lobe_packet import B, ce, expint, mul as positive_mul, pibox, source_profiles

HERE = Path(__file__).resolve().parent
UNIT = 1 << 560
ZERO = (0, 0)
NAMES = {1: 'xi', 4: 'chi4', 12: 'chi12'}


def box(q):
    return floor(q * UNIT), ceil(q * UNIT)


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[1], x[1] - y[0]


def times(x, q):
    a, b = sorted(v * q for v in x)
    return floor(a), ceil(b)


def mul(x, y):
    c = [a*b for a in x for b in y]
    return min(c) // UNIT, ce(max(c), UNIT)


@lru_cache(None)
def reduced_log(x):
    assert 1 <= x <= 2
    t = box((x-1)/(x+1))
    square = mul(t, t)
    power, total = t, ZERO
    for j in range(185):
        total = plus(total, times(power, Q(2, 2*j+1)))
        power = mul(power, square)
    # 2 sum_{j>=185} (1/3)^{2j+1}/(2j+1) < 2^-560.
    return total[0], total[1]+1


@lru_cache(None)
def logq(x):
    x = Q(x)
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < Q(2)**k:
        k -= 1
    return plus(times(reduced_log(Q(2)), k), reduced_log(x/Q(2)**k))


def bernoulli(limit):
    seq = [Q(1)]
    for m in range(1, limit+1):
        seq.append(-sum(comb(m+1,j)*v for j,v in enumerate(seq))/(m+1))
    return seq


@lru_cache(None)
def gamma_jets(alpha, order):
    # Entries are (-1)^j psi^(j)(alpha) / j!, before the chain-rule powers of 2.
    shift, terms = 96, 40
    b = bernoulli(2*terms)
    a = alpha+shift
    material = [alpha+i for i in range(shift)]
    out = []
    for j in range(order):
        if j == 0:
            v = -1/(2*a)-sum(1/t for t in material)
            v -= sum(b[2*r]/(2*r*a**(2*r)) for r in range(1,terms))
            err = 2*abs(b[2*terms])/(2*terms*a**(2*terms))
            result = plus(logq(a), box(v))
        else:
            p = j+1
            v = sum(t**(-p) for t in material) + a**(1-p)/j + 1/(2*a**p)
            correction = [b[2*r]*comb(p+2*r-2,2*r-1)/(2*r*a**(p+2*r-1)) for r in range(1,terms+1)]
            result = box(-v-sum(correction[:-1]))
            err = 2*abs(correction[-1])
        debit = ceil(err*UNIT)
        out.append((result[0]-debit, result[1]+debit))
    return out


def prime_addresses(cap):
    rows = []
    for n in range(2,cap+1):
        p = next((a for a in range(2,isqrt(n)+1) if n%a == 0), n)
        v, m = n, 0
        while v%p == 0:
            v //= p
            m += 1
        if v == 1:
            wave, slot = divmod(n, 30)
            cof, rem = divmod(n, p)
            assert n == p**m == 30*wave+slot == p*cof+rem
            rows.append((n,p,m,wave,slot,cof,rem))
    return rows


def chi(q,p):
    if q == 1:
        return 1
    if q == 4:
        return (0,1,0,-1)[p%4]
    return 1 if p%12 in (1,11) else -1 if p%12 in (5,7) else 0


def inversion_weight(T,k,j):
    return T**(j+1)*comb(2*k-2-j,k-1-j)/2**(k-1-j)


def address_weight(s,k,n):
    # Absolute log n envelope for one address, exact for a prime.
    T = Q(2*s-1,2)
    ell = logq(n)
    term, value = ell, ZERO
    for j in range(k):
        value = plus(value,times(term,inversion_weight(T,k,j)/n**s))
        term = times(mul(term,ell),Q(1,j+1))
    return value


def integer_tail(s,k,first):
    weight = address_weight(s,k,first)
    eta = s-Q(k*UNIT,logq(first)[0])
    assert eta>1
    return ceil(weight[1]*(1+Q(first,1)/(eta-1)))


def tilted_moment(q, s, k, rows, cutoff=256):
    T = Q(2*s-1,2)
    pi = pibox()
    conductor = minus(logq(q), (logq(Q(pi[0],B))[0],logq(Q(pi[1],B))[1]))
    gamma = gamma_jets(Q(s+int(q==4),2), k)
    material = [times(v, Q(1,2**(j+1))) for j,v in enumerate(gamma)]
    material[0] = plus(material[0], times(conductor,Q(1,2)))
    for j in range(k):
        if q == 1:
            material[j] = plus(material[j], box(Q(1,s**(j+1))+Q(1,(s-1)**(j+1))))
    for n,p,m,*_ in rows:
        sign = chi(q,p)**m
        if sign == 0:
            continue
        # Keep n^-s exact until after the log-power recurrence.
        term, logn = logq(p), logq(n)
        for j in range(k):
            material[j] = minus(material[j],times(term,Q(sign,n**s)))
            term = times(mul(term,logn),Q(1,j+1))
    total = ZERO
    for j, entry in enumerate(material):
        weight = inversion_weight(T,k,j)
        total = plus(total, times(entry, weight))
    # z=T²(1-2v). The chosen Cauchy circle stays in the Euler half-plane.
    if cutoff == 256:
        inv_radius, weight = 4, 2
        first = cutoff + 1
    else:
        assert cutoff in (1,5)
        inv_radius, weight = 3, 3
        first = next(n for n in range(cutoff+1,16) if chi(q,n) and
                     any(p[0] == n for p in prime_addresses(16)))
    low_s = (1+isqrt((2*s-1)**2//weight))//2
    assert (2*low_s-1)**2*weight <= (2*s-1)**2 < (2*low_s+1)**2*weight
    if cutoff == 256:
        err = Q(k*inv_radius**k,(low_s-1)*cutoff**(low_s-1))
    else:
        err = Q(k*inv_radius**k,first**low_s)*(1+Q(first,low_s-1))
    debit = ceil(err*UNIT)
    return (total[0]-debit,total[1]+debit),err,total


def theta_grid():
    pi = pibox()
    groups = source_profiles()
    grids = {q:[] for q in NAMES}
    for j in range(513):
        half = expint(j*B//256,j*B//256)
        exp2 = positive_mul(positive_mul(half,half),positive_mul(half,half))
        for q,addresses in zip(NAMES,groups):
            total = [0,0]
            for m,_,_,_,_,_,_,sign in addresses:
                z = positive_mul(pi,exp2)
                z = (z[0]*m*m//q,ce(z[1]*m*m,q))
                if z[0] >= 512*B:
                    continue
                v = positive_mul(half,expint(-z[1],-z[0]))
                if q == 1:
                    v = positive_mul(v,positive_mul(z,(4*z[0]-6*B,4*z[1]-6*B)))
                    sign *= 2
                elif q == 4:
                    v = positive_mul(v,positive_mul(half,half))
                    sign *= 4*m
                else:
                    sign *= 4
                lo,hi=sorted([v[0]*sign,v[1]*sign]); total[0]+=lo; total[1]+=hi
            # Endpoint reflection is the trapezoidal half weight at zero.
            weight = 1 if j == 0 else 2
            grids[q].append(weight*(total[0]+total[1])//2)
            assert weight*(total[1]-total[0]+2) < (B>>500)
    return grids


@lru_cache(8192)
def step_cos(t):
    assert 0 <= t <= 110
    x = t*B/128
    assert x.denominator == 1
    sq = int(x)**2//B
    power = value = B
    for j in range(1,65):
        power = power*sq//(B*(2*j)*(2*j-1))
        value += (-1)**j*power
    return max(-B,min(value,B))


def wave_sum(t, grid):
    c = step_cos(t)
    prev, now = B, c
    acc = (grid[0]*prev+grid[1]*now)//B
    for v in grid[2:]:
        prev, now = now, 2*c*now//B-prev
        acc += v*now//B
    # The sum uses 256 times the positive-half Fourier integral.
    return acc


def sign_at(t, grid):
    acc = wave_sum(t, grid)
    return 1 if acc > (B>>170) else -1 if acc < -(B>>170) else 0


def wave_grid_values(grid,roots,cap):
    # Supply positions and signed intervals only. The receiver visits every adjacent pair.
    nodes = sorted({Q(i,4) for i in range(4*cap+1)} |
                   {t for pair in roots for t in pair})
    return {node:wave_sum(node,grid) for node in nodes}


def amplitude_grid(samples,extra=0):
    result = {}
    for node,center in samples.items():
        error = (B>>170) + extra
        scale = 1 << (abs(center)+error-1).bit_length()
        result[node] = (floor(Q((center-error)*UNIT,scale)),
                        ceil(Q((center+error)*UNIT,scale)))
    return result


def smooth_grid_count(amplitudes,end,A,k,moment_upper,allow_miss=False):
    nodes = [t for t in amplitudes if t<=end]
    values = [amplitudes[t] for t in nodes]
    weights = [box((2*A/(A+t*t))**k) for t in nodes[1:]]
    cap = moment_upper
    for step in range(8):
        lower = 0
        for x,y,weight in zip(values,values[1:],weights):
            lo,hi = mul(x,y)
            # Minimum of (z²-z)/2 on the complete interval, including neutral pairs.
            z = max(lo,min(UNIT//2,hi))
            phi = Q(z*(z-UNIT),2*UNIT**2)
            lower += times(weight,phi)[0]
        cap = moment_upper-lower
        if cap < UNIT:
            return dict(h=2**step,sites=len(nodes),residual_upper_e6=ceil(Q(cap*10**6,UNIT)),
                        previous_lower_sum_failed=step>0)
        new=[]
        for lo,hi in values:
            a = Q(2*lo*UNIT**2,UNIT**2+lo*lo)
            b = Q(2*hi*UNIT**2,UNIT**2+hi*hi)
            new.append((floor(a),ceil(b)))
        values=new
    if allow_miss:
        return dict(h=128,sites=len(nodes),residual_upper_e6=ceil(Q(cap*10**6,UNIT)),passed=False)
    raise ArithmeticError(('smooth grid',end,k,float(Q(cap,UNIT))))


def locate(q,grid,limit,stages):
    brackets = []
    previous = Q(0); sign = sign_at(previous,grid)
    assert sign > 0
    for i in range(1,4*limit+1):
        t = Q(i,4); current = sign_at(t,grid)
        if current == 0:
            continue
        if current != sign:
            lo,hi = previous,t
            while any(((2*A/(A+lo**2))**k-(2*A/(A+hi**2))**k)>Q(1,2**26) for A,k in stages):
                mid = (lo+hi)/2
                side = sign_at(mid,grid)
                if side == 0:
                    # The true value can be arbitrarily close to zero at a dyadic midpoint.
                    left,right = (3*lo+hi)/4,(lo+3*hi)/4
                    s1,s2 = sign_at(left,grid),sign_at(right,grid)
                    if (s1,s2)==(sign,-sign):
                        lo,hi = left,right
                        continue
                    raise ArithmeticError((q,lo,hi,'unresolved sign'))
                if side == sign:
                    lo = mid
                else:
                    hi = mid
            brackets.append((lo,hi))
        previous,sign = t,current
    return brackets


def theta_moment_check(q, s, k, sources, packet):
    # Independently translate the physical coefficient enclosures and take a formal log.
    from uniform_jensen_disks import tail_bound
    A = Q(2*s-1,2)**2
    coeff = [(Q(max(a-e,0),packet['scale']*factorial(j)),
              Q(b+e,packet['scale']*factorial(j))) for j,(a,b,e)
             in enumerate(packet['moments'][NAMES[q]])]
    tail,_ = tail_bound(NAMES[q],3*A/2,coeff)
    shifted = []
    for j in range(k+1):
        raw = [sum(row[b]*comb(i,j)*A**i for i,row in enumerate(coeff) if i>=j)
               for b in range(2)]
        lo,hi = sorted(v*(-2)**j for v in raw)
        shifted.append((box(lo-4**j*tail)[0],box(hi+4**j*tail)[1]))
    moments = [ZERO]
    const = shifted[0]
    assert const[0] > 0
    for j in range(1,k+1):
        v = times(shifted[j],-j)
        for i in range(1,j):
            v = minus(v,mul(shifted[i],moments[j-i]))
        quotients = [Q(a*UNIT,b) for a in v for b in const]
        moments.append((floor(min(quotients)),ceil(max(quotients))))
    eu,_,_ = tilted_moment(q,s,k,sources)
    assert max(eu[0],moments[k][0]) <= min(eu[1],moments[k][1])
    assert Q(moments[k][1]-moments[k][0],UNIT) < Q(1,10**12)
    return ceil(Q(moments[k][1]-moments[k][0],UNIT)*10**20)


def transfer_exponent(q,s,packet):
    # 8Y=4A. Round the positive s-coordinate up to an integer gamma argument.
    parity = int(q==4)
    m = 2*s+parity
    power = (m+parity)//2
    major = (Q(q*B,pibox()[0]))**power*factorial(power-1)*(1+Q(1,2**m)*(1+Q(2,m-1)))
    if q==1:
        major *= Q(m*(m-1),2)
    lo,_,e = packet['moments'][NAMES[q]][0]
    ratio = major*packet['scale']/(lo-e)
    exponent = max(1,ceil(ratio).bit_length())
    if 2**(exponent-1)>=ratio and exponent>1:
        exponent -= 1
    assert 2**exponent>=ratio
    return exponent


def main():
    sources = prime_addresses(256)
    assert sources[-1][0] == 256
    # Raw trapezoid is 128 times the full integral. Enclose analytic and sampling debits.
    assert Q(8,3)**164 > 2**230 and Q(8,3)**280 > 2**390
    assert Q(8,3)**243 > 2**335 and Q(8,3)**512 > 2**708
    assert factorial(130) > 2**710 and Q(3)**371 > 2**561
    assert sum(Q(8)**j/factorial(j) for j in range(26)) > 2800
    packet = json.loads((HERE/'signed_lobe_packet.json').read_bytes())
    assert packet['addresses'] == source_profiles()
    grids = theta_grid(); results = {}
    for q,grid in grids.items():
        stages = [(s,s-1) for s in (32,56,80)]
        radii = [(Q(2*s-1,2)**2,k) for s,k in stages]
        roots = locate(q,grid,88,radii)
        samples = wave_grid_values(grid,roots,88)
        amplitude_data = amplitude_grid(samples)
        (a0,b0,e0),(a1,b1,e1) = packet['moments'][NAMES[q]][:2]
        F0hi = Q(b0+e0,packet['scale'])
        Lambda = Q(b1+e1,a0-e0)
        assert 0<Lambda<1 and 0<F0hi<16
        cases = []
        for (s,k),(A,_) in zip(stages,radii):
            # The collar is eight height units beyond the positive-axis anchor.
            end = Q(2*s-1,2)+8
            included = [(lo,hi) for lo,hi in roots if hi <= end]
            assert all(hi**2<A or lo**2>A for lo,hi in included)
            raw,prime_tail,_ = tilted_moment(q,s,k,sources)
            lower = Q(raw[0],UNIT)-sum((2*A/(A+lo**2))**k for lo,hi in included)
            upper = Q(raw[1],UNIT)-sum((2*A/(A+hi**2))**k for lo,hi in included)
            assert 0<lower<=upper<1,(q,s,float(lower),float(upper))
            cases.append(dict(s=s,k=k,radius=str(A),inside=sum(hi**2<A for lo,hi in included),
                bracket_count=len(included),residual_e6=[floor(lower*10**6),ceil(upper*10**6)],
                euler_error_bits=(prime_tail.denominator//prime_tail.numerator).bit_length()-1,
                raw_width_e12=ceil(Q(raw[1]-raw[0],UNIT)*10**12)))
            comparisons = {}
            for clip,degree in ((1,s//4-1),(5,k)):
                weights = [row for row in sources if row[0] <= clip]
                rough,_,head = tilted_moment(q,s,degree,weights,clip)
                lo = Q(rough[0],UNIT)-sum((2*A/(A+x*x))**degree for x,y in included)
                hi = Q(rough[1],UNIT)-sum((2*A/(A+y*y))**degree for x,y in included)
                comparisons[str(clip)] = dict(k=degree,cauchy_residual_e6=[floor(lo*10**6),ceil(hi*10**6)],cauchy_certifies=hi<1)
                if clip==5:
                    first = address_weight(s,k,7)
                    rest = integer_tail(s,k,8)
                    assert first[0]>rest
                    omitted_sign = -chi(q,7)
                    signed = times((first[0]-rest,first[1]+rest),omitted_sign)
                    assert max(raw[0],head[0]+signed[0])<=min(raw[1],head[1]+signed[1])
                    tight = integer_tail(s,k,7)
                    refined = Q(head[1]+tight,UNIT)-sum((2*A/(A+y*y))**degree for x,y in included)
                    assert refined<1
                    comparisons[str(clip)].update(unsigned_tail_upper_e6=ceil(Q(tight*10**6,UNIT)),
                        refined_certifies=refined<1,refined_residual_upper_e6=ceil(refined*10**6),first_omitted_sign=omitted_sign,
                        dominance_lower_e6=floor(Q((first[0]-rest)*10**6,UNIT)))
                if degree == k:
                    assert max(raw[0],rough[0]) <= min(raw[1],rough[1])
            cases[-1]['short_clips'] = comparisons
            cases[-1]['transfer_exponent'] = transfer_exponent(q,s,packet)
            cases[-1]['amplitude_grid'] = smooth_grid_count(amplitude_data,end,A,k,raw[1])
            # A rational upper rate 1 replaces Lambda in the universal splitting schedule.
            splits = ceil(4*A)
            delta = Q(1,32*splits*16**(2*k))
            assert splits>=2*A*(1+Lambda) and splits*delta <= Q(1,16**(k+1))/(1+Lambda)
            coarse = amplitude_grid(samples,ceil(256*B*F0hi/16**k))
            coarse_check = smooth_grid_count(coarse,end,A,k,raw[1]+ceil(Q(UNIT*k,4**k)),True)
            cases[-1]['coarse_regularization_pass'] = coarse_check.get('passed',True)
            enlarged = amplitude_grid(samples,ceil(256*B*F0hi/16**(2*k)))
            raised = raw[1]+ceil(Q(UNIT*k,64**k))
            split_certificate=smooth_grid_count(enlarged,end,A,k,raised)
            cases[-1]['regularized'] = dict(m=splits,delta_denominator=str(delta.denominator),**split_certificate)
            # Removing the last recorded interior zero must expose at least one unit.
            near = max(hi for lo,hi in included if hi**2<A)
            missing = lower+(2*A/(A+near**2))**k
            assert missing>=1
            # Insert a conjugate pair at the square of 1/2+i(T-1/4).
            a,b = Q(1,4)-(Q(2*s-1,2)-Q(1,4))**2, Q(2*s-1,2)-Q(1,4)
            assert a*a+b*b<A*A
            real,imag = Q(1),Q(0)
            den=(A-a)**2+b*b
            u,v=2*A*(A-a)/den,2*A*b/den
            for _ in range(k):
                real,imag=real*u-imag*v,real*v+imag*u
            assert 2*real>=Q(7,4)
            cases[-1]['injected_pair_cost_lower_e6'] = floor(2*real*10**6)
            cases[-1]['one_omission_lower_e6'] = floor(missing*10**6)
            # Extract the largest hundredth-ordinate guaranteed by the rounded residual.
            tol = Q(ceil(upper*10**6),10**6)
            def full_to(h):
                return tol*((A+Q(h*h,10000)+Q(1,4))/(2*A))**k < 1
            left,right = 0,100*(s+32)
            while full_to(right):
                right *= 2
            while right-left>1:
                mid = (left+right)//2
                if full_to(mid):
                    left=mid
                else:
                    right=mid
            assert full_to(left) and not full_to(left+1)
            assert all(hi<=Q(left,100) or lo>=Q(left,100) for lo,hi in included)
            cases[-1]['all_ordinates_centi'] = left
            cases[-1]['all_through_count'] = sum(hi<=Q(left,100) for lo,hi in included)
        brackets=[]
        for lo,hi in roots:
            den=max(lo.denominator,hi.denominator)
            assert den & (den-1) == 0
            brackets.append([int(lo*den),den.bit_length()-1,int((hi-lo)*den)])
        checks = [theta_moment_check(q,16,k,sources,packet) for k in (1,4,8)]
        results[NAMES[q]]=dict(stages=cases,brackets=brackets,
            theta_check_width_e20=checks)
    # Sign of the single-address exponential rate by rational enclosure.
    rates = {}
    for c,n in ((Q(1),5),(Q(1),7),(Q(1,4),2)):
        lo,hi = logq(n)
        u_lo = isqrt(UNIT**2+floor((lo/c)**2))
        u_hi = isqrt(UNIT**2+ceil((hi/c)**2))+1
        bound = times(plus((UNIT-u_hi,UNIT-u_lo),
                           (logq(1+Q(u_lo,UNIT))[0], logq(1+Q(u_hi,UNIT))[1])),c)
        assert (bound[0]>0 if n==5 else bound[1]<0)
        rates[f'{c}:{n}']=[floor(Q(bound[0]*10**8,UNIT)),ceil(Q(bound[1]*10**8,UNIT))]
    from sympy import Poly, Symbol
    x=Symbol('x')
    splitting=[]
    for mult in (2,3,4,6):
        model=Poly((x+4)**mult*(x+9)**2,x)
        for j in range(1,mult):
            model=128*model+model.diff()
            assert model.count_roots() == model.sqf_part().degree()
            assert model.degree()-model.sqf_part().degree()==max(0,mult-j-1)
        splitting.append([mult,j,model.degree()])
    print(json.dumps(dict(multiplicity_controls=splitting,rate_e8=rates,theta_denominator=128,theta_cut=4,frequency_max=88,physical_sources=sha256(str(source_profiles()).encode()).hexdigest(),
        euler_clip=256,prime_powers=len(sources),euler_sources=sha256(str(sources).encode()).hexdigest(),families=results),sort_keys=True,separators=(',',':')))


if __name__ == '__main__':
    main()
