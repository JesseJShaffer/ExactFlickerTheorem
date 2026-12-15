"""Exact checks of the signed comb, local energy and simultaneous supply."""
from collections import Counter
from fractions import Fraction as Q
from math import prod, isqrt
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"LabelOccupancy"))
from check_occupancy import control, frozen, physical, tick_read, floor, ppm
from replay import pulse


def combine(terms):
    # Balanced rational sums keep the full denominators without decimal projection.
    v = list(terms)
    for _ in range(len(v).bit_length()):
        if len(v) < 2:
            break
        v = [a+b for a,b in zip(v[::2],v[1::2])] + (v[-1:] if len(v)%2 else [])
    assert len(v) <= 1
    return v[0] if v else Q(0)


def track(S, x):
    return prod(1-p*pulse(p,x) for p in S)


def gram_check(tally):
    checks = []
    for k in range(7):
        D = 1 << k
        rail = frozen(D)
        support = [tuple(p for p in rail if pulse(p,d)) for d in range(1,D+1)]
        mass = Counter()
        for d,S in enumerate(support,1):
            mass[S] += D//d
        J = sum(mass.values())
        assert J == sum(D//j for j in range(1,D+1)) and 2*J >= (k+2)*D
        loads = {S:prod(p-1 for p in S) for S in mass}
        lens = {S:prod(p+1 for p in S) for S in mass}
        assert all(loads[S]*mass[S] <= D for S in mass)
        price = sum(c*lens[S] for S,c in mass.items())
        assert price <= sum((D//j)**2 for j in range(1,D+1)) <= 2*D*D
        diag = sum(c*c*loads[S] for S,c in mass.items())
        assert diag <= D*J
        tally["common_load_bound"] += len(mass)
        for A,L in [(0,0),(0,1),(17,83),(585,20),(6400,160),(100000000,203)]:
            B = A+L
            cols = {S:[track(S,x) for x in range(A+1,B+1)] for S in mass}
            for S,c in mass.items():
                for T in mass:
                    g = sum(a*b for a,b in zip(cols[S],cols[T]))
                    M = loads[S] if S == T else 0
                    assert abs(g-L*M)+M <= lens[S]*lens[T]
                    union = set(S)|set(T)
                    if union:
                        p = max(union)
                        s,t = set(S)-{p},set(T)-{p}
                        def clip(a,b):
                            return sum(track(s,x)*track(t,x) for x in range(a+1,b+1))
                        a = p*(p-2) if p in S and p in T else -p
                        assert g == clip(A,B)+a*clip(A//p,B//p)
                        tally["comb_gram_step"] += 1
                    tally["comb_gram_clip"] += 1
            energy = tot = fsum = 0
            for i,x in enumerate(range(A+1,B+1)):
                read = sum(c*cols[S][i] for S,c in mass.items())
                direct = sum(D//j*prod(1-p if x%p == 0 else 1 for p in S)
                             for j,S in enumerate(support,1))
                assert read == direct
                energy += read*read
                if all(x%p for p in rail):
                    assert read == J
                    f = 1 if x%4 == 1 else -1
                    fsum += f
                    tot += 1
                    tally["joint_unit"] += 1
            assert energy <= L*diag+price*price <= L*D*J+4*D**4
            assert J*J*fsum*fsum <= energy*tot
            assert (k+2)**2*fsum**2 <= (2*(k+2)*L+16*D*D)*tot
            tally.update(joint_comb_energy=1,joint_signed_read=1,octave_read=1)
        checks.append(dict(D=D,production=J,supports=len(mass),price=price,diag=diag))
    return checks


def scaled(v):
    # Display only. All tests above and below use exact comparisons.
    return int(1000000*v)


def phases(n,b,s,z,T,early,upper,tally):
    bank = frozen(n)
    base = frozen(b)
    lower = [q for q in bank if b<q<=s]
    higher = [q for q in bank if q>z]
    lo = n*n
    def clear_hits(q):
        return sum(all(not pulse(p,u) for p in base)
                   for u in range(lo//q+1,(lo+2*n)//q+1))
    seen = {p:clear_hits(p) for p in higher}
    assert sum(seen.values()) == sum(upper)
    low = Counter()
    for i, ps in early.items():
        for p in ps:
            assert p in lower and pulse(p,lo+i)
            low[p] += 1-upper[i]
    mu = combine(Q(1,p) for p in lower)
    nu = combine(Q(1,p) for p in higher)
    A = T["b_rows"]
    hi = combine(Q(A-p*c,p) for p,c in seen.items())
    low_return = combine(Q(A-sum(seen.values())-p*low[p],p) for p in lower)
    baseline = (1-mu)*(1-nu)*A
    mixed = (1-mu)*hi + low_return
    L = baseline+mixed
    assert L == T["lift"] and L+T["refund"] == T["B"]
    assert T["linear"]+T["mixed"] == L
    assert L >= Q(81,256)*A+mixed or max(mu,nu)>Q(7,16)
    tally.update(lifted_phase_split=1,phase_sum=len(higher)+len(lower),lifted_supply_exact=1)
    return dict(mu_ppm=scaled(mu),nu_ppm=scaled(nu),base_ppm_A=scaled(baseline/A),
                high_ppm_A=scaled(hi/A),low_ppm_A=scaled(low_return/A),
                mixed_return_ppm_A=scaled(mixed/A),lift_ppm_A=scaled(L/A),
                conservative_floor=(Q(81,256)*A+mixed).__floor__(),
                both_bands_le_7_16=max(mu,nu)<=Q(7,16))


def reads(n,b,s,z,T,cols,early,upper,twin,K,stage,tally):
    lifted = "early" in stage
    control_case = "twin" in stage
    seqs = {}
    charges = {}
    for p, rows in cols.items():
        seq = []
        for u,i in rows:
            if not lifted and i in early:
                continue
            f = (1-upper[i])*(twin[i] if control_case else 1)
            seq.append(((p+u)//2,f))
        seqs[p] = seq
        charges[p] = sum(f for _,f in seq)
    theta = max(combine(Q(1,p-1) for p,c in charges.items() if a*c>0) for a in (1,-1))
    D = sum(charges.values())
    E = sum((p-1)*c*c for p,c in charges.items())
    assert D*D <= theta*E and theta <= K
    w = K if lifted else theta
    supply = T[("parity_" if control_case else "")+("lift" if lifted else "B")]
    P = 0 if control_case else T["P"]
    assert (supply-P <= D if lifted else supply-P == D)
    assert max(0,supply-P)**2 <= w*E
    cap = floor(supply,w*E)
    assert cap <= P
    result = dict(E=E,supply=supply,D=D,exact_floor=cap,exact_ppm=ppm(supply,w*E))
    # Compare the same rows and same owner widths throughout.
    for scale in [2,4,8,16]:
        raw = unsigned = signed = span = peak = Q(0)
        for p,seq in seqs.items():
            H = max(1,n//(scale*p))
            a = tick_read(n,z,H,[seq],Q(1,p-1),None)
            length = a["occupied"]
            assert length <= (n-1)//p+H
            assert H*H*charges[p]**2 <= length*a["Q"]
            rate = Q((p-1)*length,H*H)
            signed += rate*a["Q"]
            span += Q((n+H*(p-1))*a["Q"],H*H)
            unsigned += rate*a["off"]
            raw += rate*a["raw"]
            peak += rate*length*a["sign_peak"]**2
            tally.update(local_tick_span=1,tent_split=1)
        assert E <= signed <= min(peak,span,unsigned)
        if not control_case:
            assert unsigned <= raw
        assert floor(supply,w*span) <= floor(supply,w*signed) <= cap
        result[str(scale)] = dict(floor=floor(supply,w*signed),unsigned_floor=floor(supply,w*unsigned),
            span_floor=floor(supply,w*span),signed_ppm=ppm(supply,w*signed),span_ppm=ppm(supply,w*span),
            unsigned_ppm=ppm(supply,w*unsigned),observed_peak_ppm=ppm(supply,w*peak),
            raw_ppm=None if control_case else ppm(supply,w*raw))
        tally["adaptive_owner_bound"] += 1
    if control_case:
        assert cap == 0
    if not control_case and n in (80,210,2310,10000,30030,100003,510510):
        for H in (4,15,31):
            if H > s+1:
                continue
            tick = tick_read(n,z,H,seqs.values(),K,8 if H==15 and b>=5 else None)
            for k in range(b.bit_length()):
                D0 = 1 << k
                assert (k+2)**2*tick["Q"] <= (4*(k+2)*H+16*D0*D0)*H*tick["diagonal"]
                tally["tick_comb_energy"] += 1
            result["H"+str(H)] = dict(signed=tick["Q"],unsigned=tick["off"],raw=tick["raw"],
                occupied=tick["occupied"],peak=tick["sign_peak"],peak_price=tick["occupied"]*tick["sign_peak"]**2)
    return result


def shell(n,tally):
    b,s,z,T,cols,early,upper,twin = physical(n,tally)
    T["lower"] = sum(map(len,early.values()))
    T["upper"] = sum(upper)
    T["mixed"] = sum(len(l)*upper[i] for i,l in early.items())
    T["linear"] = T["b_rows"]-T["lower"]-T["upper"]
    K = combine(Q(1,p-1) for p in frozen(z) if s<p)
    result = dict(n=n,b=b,s=s,z=z,totals=T)
    for mode in ["twin","twin_early","fixed","early"]:
        result[mode] = reads(n,b,s,z,T,cols,early,upper,twin,K,mode,tally)
    result["phases"] = phases(n,b,s,z,T,early,upper,tally)
    if n == 80:
        marks = []
        for u,i in cols[11]:
            x = 11*u
            if x in (6457,6479,6523):
                assert x == n*n+i and i not in early
                marks.append(dict(x=x,wave=x//30,slot=x%30,p=11,u=u,rem=x%11,E=11+u,
                                  sign=1-upper[i],D4_track=track((2,3),u)))
        assert [m["sign"] for m in marks] == [1,-1,1]
        result["addressed"] = marks
    return result


def main():
    assert __debug__
    guard = control()
    tally = Counter()
    gram = gram_check(tally)
    selection = [64,80,210,510,1024,2310,10000,30030,100003,510510]
    rows = [shell(n,tally) for n in [*range(64,320),*selection[3:]]]
    counts = {}
    for mode in ["twin","twin_early","fixed","early"]:
        counts[mode] = {label:sum(r[mode]["4"][label]>0 for r in rows)
                        for label in ("floor","unsigned_floor","span_floor")}
    counts["bands_fit"] = sum(r["phases"]["both_bands_le_7_16"] for r in rows)
    counts["positive_mixed_return"] = sum(r["phases"]["mixed_return_ppm_A"]>0 for r in rows)
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=tally,control=guard,combs=gram,
                         dense=[64,319],count=len(rows),summary=counts,
                         samples=[r for r in rows if r["n"] in selection]),sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
