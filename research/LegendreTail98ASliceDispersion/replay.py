"""Exact #171 bank, two physical waves, #163 lifted cells and rational Gram replay.
No receipt or precomputed prime list is an evaluator input.
"""
from array import array
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, prod
import json
from hashlib import sha256
from math import lcm
from collections import defaultdict
# Bank, grid and support recurrences adapted from the v3.50B sealed replay.

MISSION = "P4-LEG-V351B-ASLICE-DISPERSION"
STARTS = {3: 42918, 4: 811944, 5: 18306703, 6: 413851891, 7: 9587896482}
OPS = Counter()


def pair(x):
    # Preserve very large reduced coordinates even on JSON readers with a digit limit.
    return [v if v.bit_length() <= 13000 else hex(v) for v in (x.numerator, x.denominator)]


def pulse(q, x):
    return x // q - (x-1) // q


def cube_root(u):
    a, b = 0, u+1
    while a+1 < b:
        m = (a+b)//2
        if m*m*m <= u:
            a = m
        else:
            b = m
    return a


def seed(limit):
    primes = []
    for x in range(2, limit+1):
        clear = True
        for p in primes:
            if p*p > x:
                break
            OPS["bPulse_seed"] += 1
            if pulse(p,x):
                clear = False
                break
        if clear:
            primes.append(x)
    return primes


def extend_bank(limit):
    """#171 extendBankLead in square-bounded rounds, clipped odd slots in each tile.
    The mark q itself is never removed. A round uses only the previous prime bank.
    """
    M = min(127, limit)
    ps = array("I", seed(M))
    while M < limit:
        T = min(limit, (M+1)*(M+1)-1)
        old = ps[:bisect_right(ps, isqrt(T))]
        low = M+1
        while low <= T:
            high = min(T, low + 2097151)
            origin = low | 1
            size = (high-origin+2)//2
            clear = bytearray([1])*size
            for q in old:
                if q == 2:
                    continue
                if q*q > high:
                    break
                first = q * (max(q, (origin+q-1)//q) | 1)
                j0 = (first-origin)//2
                if j0 >= size:
                    continue
                for j in range(j0, size, q):
                    clear[j] = 0
                OPS["extendBankLead_wave_marks"] += 1+(size-1-j0)//q
            ps.extend(origin+2*i for i,bit in enumerate(clear) if bit)
            low = high+1
        M = T
        OPS["extendBankLead_rounds"] += 1
    OPS["promoted_primes"] += len(ps)
    return ps


def stage(n, base):
    W = prod(base[:n+1])
    end = (9*base[n+1]*base[n+1]*W+3)//4
    U = (end+2)*W-1
    z = cube_root(U)
    y = cube_root(U//(z+1))
    assert U < (z+1)*(y+1)*(y+1)*(y+1) and 2*W < (z+1)*(y+1)
    return W, end, z, y


def fresh(n, t, base):
    W, end, _, _ = stage(n, base)
    inherited = max(stage(n-1, base)[1], 4483 if n == 3 else 0)
    s = isqrt(t*W)
    return (1 <= t <= end and inherited < t*base[n] and
            s*s < t*W and (t+2)*W <= (s+1)*(s+1))


def physical(n, t, primes):
    """Full P-1 count, with every eligible a,p incidence retained on its own address."""
    W, end, z, y = stage(n, primes)
    L, U = t*W, (t+2)*W-1
    assert fresh(n, t, primes) and primes[n+1] <= z
    units = bytearray([1]) * W    # addresses L+2i+1, across both waves
    for q in primes[1:n+1]:
        for i in range(q//2, W, q):
            units[i] = 0
    phi = prod(q-1 for q in primes[:n+1])
    assert units.count(1) == 2*phi
    clear = units.copy()
    amin = bisect_right(primes, y)
    amax = bisect_right(primes, isqrt(U//(z+1)))
    pmin = bisect_right(primes, z)
    pmax = isqrt(U//2)
    A = array("I", [0])*W
    other = {}
    for a in primes[amin:amax]:
        for i in range((a*((L//a+1) | 1)-L)//2, W, a):
            if units[i]:
                if A[i]:
                    other.setdefault(i, []).append(a)
                else:
                    A[i] = a
    triples = []
    freq = Counter()
    strikes = early = extra = late = near = leaks = near_leaks = 0
    assert n+1 < amin < pmin < bisect_right(primes,isqrt(U))
    for k in range(n+1, bisect_right(primes, isqrt(U))):
        if k == amin:
            head = clear.copy()
        p = primes[k]
        first = p * ((L//p+1) | 1)
        if first > U:
            continue
        j0 = (first-L)//2
        strikes += 1+(W-1-j0)//p
        active = k >= pmin and p <= pmax and p*(y+1)*(y+1) <= U
        for i in range(j0, W, p):
            first_source = clear[i]
            clear[i] = 0
            if not units[i]:
                continue
            x = L+2*i+1
            if p*p > x:
                assert not first_source
                continue
            if k < pmin:
                early += 1
                extra += 1-first_source
                continue
            # The second head applies only to the bill. Cap2Set retains every
            # unit b, including those with mid-bank strikes for the signed form.
            if head[i]:
                late += 1
                if x < 2*p*p:
                    near += first_source
                    near_leaks += 1-first_source
                else:
                    leaks += 1-first_source
            if not active or not A[i]:
                continue
            x = L+2*i+1
            u = x//p
            if u < 2*p:
                continue
            for a in (A[i], *other.get(i, ())):
                if a > u//a:
                    continue
                # #010/#013/#163. Cross-check the physical intersection by U's lifted digit.
                wave, slot = divmod(U, a)
                b, rem = divmod(wave, p)
                assert y < a <= z < p and p*a > 2*W and a <= b < (y+1)*(y+1)
                assert p*a*b == x and slot + a*rem == U-x < 2*W
                assert pulse(p, x) and pulse(a, x) and units[(b % W)//2]
                freq[x] += 1
                triples.append((a,p,b,x))
    OPS["blockPure_late_wave_marks"] += strikes
    OPS["lifted_quotient_remainder_identity"] += len(triples)
    assert max(freq.values(), default=0) <= 2
    P = clear.count(1)
    shadow = sum(1 for i in range(W) if units[i] and not clear[i])
    assert P + shadow == 2*phi
    supply = 2*phi + extra
    bill = early + late - near_leaks
    assert supply - bill == 2*phi - shadow - leaks == P - leaks
    assert supply + leaks + near_leaks == P + early + late
    head_stats = dict(earlyGridHits=early,earlyExtra=extra,headSupply=supply,headBill=early+late,
                      headSpill=leaks+near_leaks,splitBill=bill,wideSpill=leaks,nearPairs=near,
                      S_card=2*phi, signedMargin=supply-bill)
    return P, shadow, triples, head_stats


def mid_hits(b, mid, y):
    """Read all distinct mid-bank sources and peel their vertical powers."""
    hits = []
    rem = b
    for q in mid:
        if q*q > rem:
            break
        if rem % q == 0:
            hits.append(q)
            while rem % q == 0:
                rem //= q
    if 1 < rem <= y:
        hits.append(rem)
    return tuple(hits)


def subsets(hits):
    data = [(1,1,())]
    for p in hits:
        data += [(d*p,-sign,s+(p,)) for d,sign,s in data]
    return data


def optimizer(mid, cut):
    supp = {1: (1, 1, ())}
    for p in mid:
        if p > cut:
            break
        for d, (sign, den, factors) in list(supp.items()):
            if d*p <= cut:
                supp[d*p] = (-sign, den*(p-1), factors+(p,))
    # G = g / scale and lambda(d) = w[d] / g, all divisions here are exact.
    scale = lcm(*(den for _,den,_ in supp.values()))
    mass = {d: scale//den for d, (_,den,_) in supp.items()}
    g = sum(mass.values())
    w = {d: sign*d*sum(v for e,v in mass.items() if pulse(d,e))
         for d,(sign,_,_) in supp.items()}
    assert w[1] == g and all(abs(v) <= g for v in w.values())
    return supp, scale, g, w


def digest(rows):
    sha = sha256()
    for row in rows:
        sha.update((" ".join(map(str,row))+"\n").encode())
    return sha.hexdigest()

RES = 1000000000000


def sqrt_up(fr):
    k = isqrt(fr.numerator*RES*RES//fr.denominator)
    return Q(k + int(k*k*fr.denominator < fr.numerator*RES*RES),RES)


def scale_a(cs2, mass, U):
    # Ceiling of CS_a_wt * sqrt(G) / U^(5/12), via integer twelfth powers.
    b = cs2*mass*RES*RES
    bound = b*b*b*b*b*b/(U*U*U*U*U)
    lo,hi = 0,1
    def covers(k):
        u = k*k*k
        return u*u*u*u >= bound
    while not covers(hi):
        hi *= 2
    while lo+1 < hi:
        mid = (lo+hi)//2
        if covers(mid):
            hi = mid
        else:
            lo = mid
    return Q(hi if bound else 0, RES)


def columns(supp,g,w,scale):
    # Store l_m = lambda2Weight(m) g²/m, integral because d divides w[d].
    order = sorted(supp)
    ls = Counter()
    for i,d in enumerate(order):
        assert w[d] % d == 0
        for j in range(i+1):
            e = order[j]
            m = d * prod(p for p in supp[e][2] if not pulse(p,d))
            ls[m] += (1 if i==j else 2)*(w[d]//d)*(w[e]//e)*(d*e//m)
    assert ls[1] == g*g and sum(ls.values()) == g*scale
    OPS["lambda2_fiber_pairs"] += len(order)*len(order)
    return ls


def quotient_sum(by_size):
    return sum((Q(value,k) for k,value in by_size.items()),Q())


def cell_energies(slices,rows_a,errors,ls,center,ls2):
    # Each column starts at -Na*l_m. Process only its nonzero divisibility hits.
    # Cross terms are accumulated by prefix products, independently of total squares.
    diag,off,sq = Counter(),Counter(),Counter()
    for a,hit in slices.items():
        size = rows_a[a]
        d = size*size*ls2
        o = size*size*(center*center-ls2)
        t = 0
        for m,count in hit.items():
            l = ls[m]
            h = m*count*l
            d += h*(h-2*size*l)
            o += 2*h*(t-size*(center-l))
            t += h
        ea = t-size*center
        assert ea == errors[a] and d >= 0 and d+o == ea*ea
        diag[size] += d
        off[size] += o
        sq[size] += ea*ea
    return (sum(diag.values()),sum(off.values()),sum(sq.values()),
            quotient_sum(diag),quotient_sum(off),quotient_sum(sq))


def dispersion(n,t,W,P,rows,mid,cut):
    supp,scale,g,w = optimizer(mid,cut)
    ls = columns(supp,g,w,scale)
    N = len(rows)
    g2,center = g*g,g*scale
    g4 = g2*g2
    total,na,np,ea,ep = (Counter() for _ in range(5))
    slices = defaultdict(Counter)
    U = (t+2)*W-1
    psi2 = form = 0
    for a,p,b,x,factors in rows:
        ds = [1]
        for r in factors:
            if r <= cut:
                ds += [r*d for d in ds]
        sw = 0
        for m in ds:
            if m not in ls:
                continue
            assert pulse(m,b) and U % (m*p*a) == U-x
            total[m] += 1
            slices[a][m] += 1
            sw += w.get(m,0)
        v = sw*sw-center
        psi2 += v*v
        form += sw*sw
        na[a] += 1
        np[p] += 1
        ea[a] += v
        ep[p] += v
    OPS["cap2ASlice_grid"] += sum(total.values())
    assert total[1] == sum(na.values()) == sum(np.values()) == N
    chk = Counter()
    for h in slices.values():
        chk.update(h)
    assert chk == total
    radical = prod(p for p in mid if p <= cut)
    ls2 = w2 = m2 = tri = coh = 0
    for m,l in ls.items():
        e = m*total[m]-N
        coh += l*e
        tri += abs(l*e)
        l2 = l*l
        ls2 += l2
        if m == 1:
            assert e == 0
            continue
        w2 += m*l2
        assert radical % m == 0
        m2 += e*e*(radical//m)
    assert form-N*center == coh == sum(ea.values()) == sum(ep.values())
    d,o,s,wd,wo,ws = cell_energies(slices,na,ea,ls,center,ls2)
    assert s == d+o and ws == wd+wo
    sp = Counter()
    for p,v in ep.items():
        sp[np[p]] += v*v
    G = Q(g,scale)
    main,err = Q(N,G),Q(coh,g2)
    assert main+err == Q(form,g2)
    cs = dict(a=Q(len(na)*s,g4),a_wt=N*ws/g4,p=Q(len(np)*sum(sp.values()),g4),
              p_wt=N*quotient_sum(sp)/g4,m_wt=Q(w2*m2,radical*g4))
    assert all(err*err <= value for value in cs.values())
    upper = {k:sqrt_up(v/(P*P)) for k,v in cs.items()}
    B = upper["a_wt"]*P
    assert B >= 0 and cs["a_wt"] <= B*B and main+B < P
    exact = dict(G=G, main=main, coherent=err, quadratic=Q(form,g2), grouped=Q(tri,g2),
                 a_diag=Q(d,g4),a_offDiag=Q(o,g4),a_sq=Q(s,g4),
                 a_weighted_diag=wd/g4,a_weighted_offDiag=wo/g4,a_weighted_sq=ws/g4,
                 row_diag=Q(psi2,g4),m_weight_norm=Q(w2,g4),m_error_energy=Q(m2,radical),
                 B=B,slack=P-main-B)
    OPS["activeAShell"] += len(na)
    OPS["signed_modulus_cross_terms"] += len(na)*len(ls)*(len(ls)-1)
    return dict(cut=cut,support=len(supp),moduli=len(ls),active_a=len(na),active_p=len(np),
                exact={k:pair(v) for k,v in exact.items()},
                cs_squared={k:pair(v) for k,v in cs.items()},
                cs_over_P_upper={k:pair(v) for k,v in upper.items()},
                main_plus_upper_over_P={k:pair(main/P+v) for k,v in upper.items()},
                a_scaled_upper=pair(scale_a(cs["a_wt"],G,U)),p_scaled_upper=pair(sqrt_up(cs["p_wt"]/U)),
                sum_a_equals_coherent=True, cap2Err_one=0, EFT_ON="a_wt", EFT_OFF=["p_wt","m_wt"])


def scan(n,t,ps):
    W,end,z,y = stage(n,ps)
    P,shadow,triples,head = physical(n,t,ps)
    mid = ps[n+1:bisect_right(ps,y)]
    rows = [(a,p,b,x,mid_hits(b,mid,y)) for a,p,b,x in triples]
    assert head["wideSpill"] == sum(not hit for *_,hit in rows)
    cut = isqrt(isqrt(y*y*y))
    cuts = [cut,y] if n==7 else [cut]
    forms = [dispersion(n,t,W,P,rows,mid,c) for c in cuts]
    a,p,b,x,hit = max(rows,key=lambda row: (len(row[-1]),-row[3]))
    U = (t+2)*W-1
    m = prod(hit)
    assert U%(m*p*a) == U%a + a*((U//a)%p) == U-x
    ex = dict(a=a,p=p,b=b,x=x,m=m,mid=list(hit),wave=x//W,slot=x%W,
              t_wave=U//a,r_slot=U%a,rem=U-x,quotient=U//(p*a))
    return dict(n=n,t=t,W=W,U=U,z=z,y=y,blockPure=P,shadow=shadow,head=head,example=ex,
                cells_sha256=digest(sorted(triples)),cap2Card=len(rows),forms=forms)


def main():
    assert __debug__
    base = seed(59)
    ps = extend_bank(isqrt((STARTS[7]+4)*stage(7,base)[0]-1))
    assert list(ps[:len(base)]) == base
    stages = []
    for n,t in STARTS.items():
        starts = [t,t+1] if n in (6,7) else [t]
        margin = {}
        for i in starts:
            row = scan(n,i,ps)
            margin[i] = row["head"]["signedMargin"]
            stages.append(row)
        for i in (t-1,starts[-1]+1):
            if fresh(n,i,ps):
                margin[i] = physical(n,i,ps)[3]["signedMargin"]
        for row in stages[-len(starts):]:
            i = row["t"]
            row["adjacent_fresh_margins"] = {str(j):margin[j] for j in (i-1,i+1) if j in margin}
            row["dualTrough"] = ((i-1 not in margin or margin[i]<margin[i-1])
                                 and (i+1 not in margin or margin[i]<=margin[i+1]))
    assert {r["n"] for r in stages if r["dualTrough"]} == set(STARTS)
    print(json.dumps(dict(mission=MISSION,all_checks_ok=True,native_operator_receipts=OPS,
        prime_bank_card=len(ps),bank_max=ps[-1],stages=stages,
        units="Reduced rational pairs. Coordinates above 13000 bits use signed hexadecimal strings.",
        resolution=RES,scope="Seven physical dual starts, nine support tests. Finite witnesses only."),
        indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
