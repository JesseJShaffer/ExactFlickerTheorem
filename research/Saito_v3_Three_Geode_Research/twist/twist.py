"""Replay the four cofactor bands. All displayed intervals have integer endpoints."""
import argparse
import json
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path

S = 10**21
DISPLAY = 10**12
FINE = 10**27
DS = (163, 427, 907, 1483, 2683, 5923)
ROOT = Path(__file__).resolve().parent

def ceildiv(a, b):
    return -((-a)//b)

def publish(lo, hi, scale=S):
    return [lo*DISPLAY//scale, ceildiv(hi*DISPLAY, scale)]

def roots8(n):
    return isqrt(isqrt(isqrt(n)))

def jacobi(a, n):
    """All mission conductors are odd; reciprocity gives chi(n)=(n/D)."""
    a %= n
    s = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                s = -s
        if a % 4 == n % 4 == 3:
            s = -s
        a, n = n % a, a
    return s if n == 1 else 0

def primes(x):
    v = bytearray([1])*(x+1)
    v[:2] = bytes(2)
    for p in range(2, isqrt(x)+1):
        if v[p]:
            v[p*p::p] = bytes((x-p*p)//p+1)
    return [j for j in range(2, x+1) if v[j]]

def prime_window(lo, hi):
    """Endpoint-derived proper-square sieve, exact on (lo,hi]."""
    if hi <= lo:
        return []
    v = bytearray([1])*(hi-lo)
    for p in primes(isqrt(hi)):
        first = max(p*p, (lo//p+1)*p)
        if first <= hi:
            v[first-lo-1::p] = bytes((hi-first)//p+1)
    return [lo+i+1 for i, k in enumerate(v) if k and lo+i+1 >= 2]

def liouville(x):
    a = bytearray(x+1)  # exponent parity
    for p in primes(x):
        q = p
        while q <= x:
            for i in range(q, x+1, q):
                a[i] ^= 1
            q *= p
    return a

def sign_at(a, j):
    return 1-2*a[j]

@lru_cache(maxsize=131072)
def log_lo(n):
    # Decimal.ln is correctly rounded (half even). One outward tick at 10^27
    # dominates the last-place error. ln(n) < bit_length(n), whose digit
    # count determines the extra leading-digit budget for arbitrary endpoints.
    if n < 1:
        raise ValueError("log argument must be positive")
    with localcontext() as ctx:
        ctx.prec = len(str(FINE)) + len(str(n.bit_length())) + 8
        return int(Decimal(n).ln()*FINE)-1

def upper_prime_mass(left, right):
    """Rosser--Schoenfeld Theorem 6. Return upper ticks at scale FINE."""
    if right <= left:
        return 0
    if left < 319:
        raise ValueError("Theorem 6 upper side requires x >= 319")
    return (log_lo(right)+2-log_lo(left) + ceildiv(FINE*FINE, 2*log_lo(left))
            + ceildiv(FINE*FINE, 2*log_lo(right)))

def band_data(d):
    if d <= 3 or d % 4 != 3 or any(d % (p*p) == 0 for p in primes(isqrt(d))):
        raise ValueError("-D must be a negative odd fundamental discriminant")
    y, z, v = d*d, d**8, roots8(d**11)
    cut = [1, isqrt(d), y, d**6, roots8(d**53)]
    return y, z, v, list(zip(cut, cut[1:]))

def small_head(y, z, v, start, stop, chis, lam):
    """RS integration by parts on a signed prime staircase or its absolute value."""
    events = defaultdict(lambda: [0, 0])
    for j in range(start+1, stop+1):
        left, right = max(v, y//j), z//j
        if left >= right:
            continue
        cc = chis[j % len(chis)]*S//j
        ll = -sign_at(lam, j)*S//j  # lambda(p)=-1
        for x, sgn in ((left, 1), (right, -1)):
            events[x][0] += sgn*cc
            events[x][1] += sgn*ll
    out = []
    for col in range(2):
        state = low = high = error = 0
        for x in sorted(events):
            if x < 319:
                raise ValueError("RS hypotheses failed")
            prev = abs(state) if col == 0 else state
            state += events[x][col]
            now = abs(state) if col == 0 else state
            # Integral of f d(log x) where f occupies (left,right].
            mult = prev-now
            a, b = mult*log_lo(x), mult*(log_lo(x)+2)
            low += min(a,b)
            high += max(a,b)
            error += abs(mult)*ceildiv(FINE*FINE, 2*log_lo(x))
        assert state == 0
        # Surrogate coefficient floor has <1/S absolute error for each j.
        error += (stop-start)*(log_lo(z)+2)
        low = (low-error)//FINE
        high = ceildiv(high+error,FINE)
        out.append([-high, high] if col == 0 else [low, high])
    return out

def tail_bound(z, v, start, span):
    pm = upper_prime_mass(v, z//(start+1))
    c = ceildiv(S*span*pm, (start+1)*FINE)
    # Ramaré 2014, Thm 1.1, q=1, for both endpoints of a harmonic difference.
    num = 155 if start >= 3310 else 790
    l = ceildiv(2*S*num*pm, 1000*log_lo(start))
    return [c, l]

def physical_slice(d, a, b, y, z, v):
    """A reproducible rectangular subset in each physical band (never extrapolated)."""
    # Each j = square*t, with t <= 256. Its Liouville sign is exact at any scale.
    root = max(1, isqrt(max(1,a//64)))
    while gcd(root, d) > 1:
        root += 1
    square = root*root
    t0 = a//square+1
    t1 = min(t0+63,b//square)
    if t1 < t0:
        raise ArithmeticError("empty chosen cofactor face")
    js = [square*t for t in range(t0,t1+1)]
    ll = liouville(t1)
    left = max(v,y//js[0])
    right = min(left+4096, z//js[-1])
    ps = prime_window(left, right)
    pairs = (sum(jacobi(j,d)*S//j for j in js),
             sum(sign_at(ll, j//square)*S//j for j in js))
    out = []
    for i,coef in enumerate(pairs):
        l = h = 0
        for p in ps:
            sign = jacobi(p,d) if i == 0 else -1
            vals = (sign*log_lo(p)//p, ceildiv(sign*(log_lo(p)+2),p))
            # Directed division with either sign
            l += min(vals[0],sign*(log_lo(p)+2)//p)
            h += max(vals[1],ceildiv(sign*log_lo(p),p))
        vls = [q*w for q in (coef,coef+len(js)) for w in (l,h)]
        out.append(publish(min(vls), max(vls),S*FINE))
    return dict(j_square=square, t_inclusive=[t0,t1],p_left_open_right_closed=[left,right],
                prime_count=len(ps),pairs=len(ps)*len(js),chi_lambda_ticks=out)

def head_prime_correction(d, y, z, chars, upper_j):
    # All j in the first band are present on this common prime window.
    top=min(y+2048*d,z//upper_j)
    cut=[y+(top-y)*i//64 for i in range(65)]
    lowmass=[0,0]
    counts=[0,0]
    for a,b in zip(cut,cut[1:]):
        cs=[0,0]
        for p in prime_window(a,b):
            assert chars[p%d]!=0
            cs[int(chars[p%d]<0)] += 1
        for i,v in enumerate(cs):
            counts[i]+=v
            lowmass[i]+=v*log_lo(b)//b
    c=sum((Fraction(chars[j%d],j) for j in range(2,upper_j+1)),Fraction())
    gain=2*abs(c)*min(lowmass)*S/FINE
    return gain.numerator//gain.denominator,dict(
        inclusive_upper=top,split_inert_counts=counts,
        harmonic_log_lower_ticks=[q*DISPLAY//FINE for q in lowmass])

def large(d):
    y,z,v,bands=band_data(d)
    chars=[jacobi(j,d) for j in range(d)]
    cum=[0]
    for j in range(1,d+1):
        cum.append(cum[-1]+chars[j%d])
    assert cum[-1]==0
    span=max(cum)-min(cum)
    stop=max(2*d,3310)
    lam=liouville(stop)
    gain,common=head_prime_correction(d,y,z,chars,bands[0][1])
    rows=[]
    for a,b in bands:
        last=min(b,max(a,stop))
        val=small_head(y,z,v,a,last,chars,lam) if last>a else [[0,0],[0,0]]
        tail=tail_bound(z,v,last,span) if last<b else [0,0]
        if a==1:
            val[0][0]+=gain
            val[0][1]-=gain
        full=[publish(q[0]-t,q[1]+t) for q,t in zip(val,tail)]
        rows.append(dict(j_left_open_right_closed=[a,b],integrated_through=last,
                         chi_lambda_full_ticks=full,physical_subface=physical_slice(d,a,b,y,z,v)))
    totals=[[sum(row['chi_lambda_full_ticks'][col][side] for row in rows) for side in (0,1)] for col in (0,1)]
    # Uniformly certified per-conductor normalized margin for this finite row.
    upper=totals[0][1]
    eta=6*DISPLAY-ceildiv(upper*FINE,log_lo(d))
    assert eta>0
    return dict(D=d,Y=y,Z=z,floor_V=v,period_prefix_span=span,bands=rows,
                chi_lambda_full_total_ticks=totals,eta_lower_ticks=eta,first_band_common_prime_correction=common,
                first_band_gain_lower_ticks=gain*DISPLAY//S,
                separated=totals[0][1]<totals[1][0],product_pin=product_pin(d,chars))

def small(d):
    y,z,v,bands=band_data(d)
    mx=min(bands[-1][-1],z//(v+1))
    lam=liouville(mx)
    chars=[jacobi(j,d) for j in range(d)]
    prefixes=[[0],[0]]
    for j in range(1,mx+1):
        for i,s in enumerate((chars[j%d],sign_at(lam,j))):
            prefixes[i].append(prefixes[i][-1]+s*S//j)
    sums=[[[0,0] for _ in range(2)] for _ in bands]
    pairs=[0]*4
    for p in primes(z//2):
        if p<=v:
            continue
        # Outward log enclosure from adjacent integers sharing twelve leading bits.
        e=max(0,p.bit_length()-12)
        left=p>>e<<e
        right=min(p if left==p else left+(1<<e),z//2)
        logl,logh=log_lo(left),log_lo(right)+2
        wl,wh=logl//p,ceildiv(logh,p)
        first,last=max(1,y//p), min(mx,z//p)
        for k,(a,b) in enumerate(bands):
            l,h=max(a,first),min(b,last)
            if h<=l:
                continue
            pairs[k]+=h-l
            for i,s in enumerate((chars[p%d],-1)):
                x=prefixes[i][h]-prefixes[i][l]
                edges=[s*t*w for t in (x,x+h-l) for w in (wl,wh)]
                sums[k][i][0]+=min(edges)
                sums[k][i][1]+=max(edges)
    return dict(D=d,Y=y,Z=z,floor_V=v,bands=[dict(j_left_open_right_closed=list(b),
                 physical_pairs=n,chi_lambda_full_ticks=[publish(x,y,S*FINE) for x,y in row])
                 for b,n,row in zip(bands,pairs,sums)])

def class_number(d):
    count=0
    for a in range(1,isqrt(d//3)+1):
        for b in range(-a,a+1):
            c,rem=divmod(b*b+d,4*a)
            if not rem and a<=c and gcd(gcd(a,b),c)==1:
                if b>=0 or abs(b)!=a and a!=c:
                    count+=1
    return count

def pi_interval():
    def atan(n):
        start=sum((Fraction((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(24)),Fraction())
        return start,start+Fraction(1,49*n**49)
    al,au=atan(5)
    bl,bu=atan(239)
    return 16*al-4*bu,16*au-4*bl

def product_pin(d, chars):
    # For p>255 the omitted absolute logarithmic tail per p is
    # <= (256/255)/(4 p^4); bound by the integral from 255 to infinity.
    low=high=0
    for p in primes(d*d):
        chi=chars[p%d]
        if chi==0:
            continue
        if p<=255:
            delta=log_lo(p-chi)-log_lo(p)
            low+=delta-2
            high+=delta+2
        else:
            for e,num in ((1,-chi),(2,-1),(3,-chi)):
                den=e*p**e
                low+=num*FINE//den
                high+=ceildiv(num*FINE,den)
    tail=ceildiv(256*FINE,255*12*255**3)
    low-=tail
    high+=tail
    h=class_number(d)
    pl,pu=pi_interval()
    root=isqrt(d*FINE**2)
    with localcontext() as ctx:
        ctx.prec=64
        # Inputs are integral ticks divided by a power of ten. Exp is correctly rounded.
        ep_lo=int((Decimal(low)/FINE).exp()*FINE)-1
        ep_hi=int((Decimal(high)/FINE).exp()*FINE)+2
    least=Fraction(ep_lo*h,root+1)*pl
    most=Fraction(ep_hi*h,root)*pu
    return dict(class_number=h, L1_times_small_prime_product_ticks=[
        least.numerator*DISPLAY//least.denominator,
        ceildiv(most.numerator*DISPLAY,most.denominator)])

def reproduce():
    return dict(epsilon="1/8",bank="b_1=1 only; a_j=1",tick_scale=DISPLAY,
                numerical_method="D=7 all physical pairs; six named D full theorem enclosures and four finite subfaces each",
                complete_finite=small(7),theorem_enclosures=[large(d) for d in DS])

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    file=ROOT/'twist_receipt.json'
    value=reproduce()
    if args.write:
        file.write_text(json.dumps(value,indent=2)+'\n')
    elif value!=json.loads(file.read_text()):
        raise SystemExit("twist receipt differs")
    print("PASS twist: all four bands at seven fundamental conductors")
