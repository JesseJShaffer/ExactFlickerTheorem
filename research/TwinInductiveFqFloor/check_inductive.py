"""Independent replay from the cyclic pairs. No imports from the producer."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import json

ROOM = Path(__file__).resolve().parent
SOURCE = ROOM.parent / "TwinWakeAndBitmapRuns/receipt_twin_wake_bitmap.json"
GRID = int("1"+"0"*40)
THETA = list(map(Q,["1/100","1/10","1/4","2/5","1/2","3/5","13/20"]))


def reject(x):
    raise ValueError(x)


def load(p):
    return json.loads(p.read_bytes(),parse_float=reject,parse_constant=reject)


def power_list(x,k):
    a = [Q(1)]
    for _ in range(k):
        a.append(a[-1]*x)
    return a


def lag_value(q,r,a):
    # lag_read. Two isolated offsets and the full-period coincidence.
    powers = power_list(r,q)
    interior = [4*h-q*(int(h >= a)+int(h >= q-a)) for h in range(1,q)]
    den = q*q*(1-powers[q])
    f = sum(powers[h]*(q*((h == a)+(h == q-a)+2*(h == q))-4) for h in range(1,q+1))
    assert -f == (1-r)*sum(c*b for c,b in zip(interior,powers[1:]))
    return f/den,(1 if q < 17 else 4)*(powers[1]-powers[q])/den,interior


def check_local(rows, source):
    assert len(rows) == 24
    for row, witness in zip(rows,source["local"],strict=True):
        q = row["p"]
        a = 2*((q+1)//6)
        assert q == witness["p"] and row["spans"] == [a,q-a]
        assert row["prefix_error"] == "0/1" and len(row["rays"]) == 5
        for ref, ray in zip(witness["rays"],row["rays"],strict=True):
            r = Q(ray["r"])
            f, floor, s = lag_value(q,r,a)
            bad = lag_value(q,r,1)[0]
            assert q*(q-2) == row["prefix_mass"] == sum(s) and min(s) == row["minimum"]
            assert f == Q(ray["F"]) == Q(*ref["period"]) <= -floor < 0
            assert Q(*ref["r"]) == r and Q(ray["floor_mass"]) == floor
            assert Q(ray["wrong_span"]) == bad and (r != Q(1,10) or bad > 0)
            assert -f/floor == Q(ray["magnitude_over_floor"]) and ray["closed_error"] == "0/1"


def histogram(gaps):
    return Counter(zip(gaps[-1:]+gaps[:-1],gaps))


def direct_slots(period, primes):
    # All physical slots via the two #115 arm phases. No promoted list as input.
    phases = [(p,(p+1)//6) for p in primes]
    return [k for k in range(1,period+1)
            if all(abs(2*(k % p)-p) != p-2*m for p,m in phases)]


def data(pairs):
    n = sum(pairs.values())
    W = sum(a*c for (a,b),c in pairs.items())
    K = max(max(t) for t in pairs)
    axis = range(1,K+1)
    s = [sum(c for (u,v),c in pairs.items() if u >= i) for i in axis]
    delta = {}
    for i in axis:
        cut = [(v,c) for (u,v),c in pairs.items() if u >= i]
        for j in axis:
            delta[i,j] = n*sum(c for v,c in cut if v >= j)-s[i-1]*s[j-1]
    return n,W,K,pairs,s,delta


def sample(d,q,l):
    n,W,K,pairs,s,delta = d
    y = Q(1)
    for j in range(50,0,-1):
        y = 1+l*y/j
    factor = int(y*GRID)
    grid = [GRID]
    for _ in range(K):
        grid.append(grid[-1]*factor//GRID)
    m = sum(z*count for z,count in zip(s,[y-x for x,y in zip(grid,grid[1:])]))
    raw = n*sum((grid[u]-GRID)*(grid[v]-GRID)*c for (u,v),c in pairs.items())-m*m
    a = 2*((q+1)//6)
    bins, counts = Counter(),Counter()
    for (i,j),c in delta.items():
        if c:
            z = "R" if i+j >= q-a else ("M" if i+j >= a else "S")
            tag = z+("-" if c<0 else "+")
            bins[tag] += (grid[i]-grid[i-1])*(grid[j]-grid[j-1])*c
            counts[tag] += 1
    assert sum(bins.values()) == raw
    pos = sum(max(t,0) for t in bins.values())
    fields = dict(M=1+Q(m,n*GRID),gapCov=Q(raw,n*n*GRID*GRID),beta_eff=Q(raw,m*m),
                  beta_plus=Q(pos,m*m),beta_minus=Q(raw-pos,m*m))
    return fields,{z+e:Q(bins[z+e],m*m) for z in "SMR" for e in "+-"},counts


def coefficients(q,d):
    # Generate the covariance polynomial directly from adjacent gap lengths.
    n,W,K,pairs,s,delta = d
    both, en, far = ([0]*(2*K-1) for _ in range(3))
    for (u,v),c in pairs.items():
        for j in range(u+v-1):
            both[j] += n*c*min(j+1,u,v,u+v-1-j)
    for i,a in enumerate(s):
        for j,b in enumerate(s):
            en[i+j] += a*b
    for (u,v),t in delta.items():
        if u+v >= q-2*((q+1)//6):
            far[u+v-2] += max(0,t)
    cov = [Q(a-b,n*n) for a,b in zip(both,en)]
    return cov,[Q(x,n*n) for x in en],[Q(x,n*n) for x in far]


def homography(poly, end, box):
    # Independently expand (B+Bx)^d P((B+Ax)/(B+Bx)) by Horner.
    # Every x >= 0 maps inside [1,A/B), the leading coefficient covers A/B.
    a,b = end.numerator,end.denominator
    d = len(poly)-1
    u, scale = [poly[-1]],1
    for j,c in enumerate(reversed(poly[:-1]),1):
        scale *= b
        u = [c*scale*comb(j,i) + (a*u[i-1] if i else 0) +
             (b*u[i] if i < j else 0) for i in range(j+1)]
    assert all(t>0 for t in u) and d == box["degree"]
    normalized = [x/(scale*comb(d,i)) for i,x in enumerate(u)]
    assert min(normalized) == Q(box["least"]) and normalized.index(min(normalized)) == box["index"]
    return d+1


def continuum(tables, records):
    checks = 0
    for p, rec in zip([17,19,23,29,31,37],records,strict=True):
        n,w = tables[p][:2]
        f = Q(13*n,20*w)
        endpoint = (2+f)/(2-f)
        assert rec["to"] == p and Q(rec["z_max"]) == endpoint
        cov,en,far = coefficients(p,tables[p])
        if p == 17:
            polynomials = {"negative_base":[-t for t in cov]}
        else:
            val,mass,_ = lag_value(p,Q(w-n,w),2*((p+1)//6))
            fee = Q(4,5*(p-2)*(p-2))
            diff = [(prev[i] if i<len(prev) else 0)-v for i,v in enumerate(cov)]
            polynomials = {"signed_margin":[t+f+(val/8-fee)*m for t,f,m in zip(diff,far,en)],
                           "payment_margin":[(mass/8+fee)*m-f for m,f in zip(en,far)],
                           "contraction":diff}
        assert set(polynomials) == set(rec["bounds"])
        for key,poly in polynomials.items():
            checks += homography(poly,endpoint,rec["bounds"][key])
        prev = cov
    return checks


def main():
    assert __debug__
    source = load(SOURCE)
    report = load(ROOM/"receipt_inductive_fq.json")
    assert report["inputs"][SOURCE.name] == sha256(SOURCE.read_bytes()).hexdigest()
    assert report["witnesses"] == dict(gamma=1,u=1,v=1,a="1/8",b="1/5",beta=0)
    check_local(report["local"],source)
    qlist = [5,7,11,13,17,19,23,29,31,37]
    tables, samples = {}, {}
    cells = iter(report["grid"])
    for i, (q,src) in enumerate(zip(qlist,source["cyclic_stages"],strict=True)):
        assert q == src["p"]
        pairs = {(a,b):n for a,b,n in src["joint_gap_counts"]}
        if q <= 19:
            slots = direct_slots(src["period"], qlist[:i+1])
            gaps = [b-a for a,b in zip(slots,slots[1:]+[slots[0]+src["period"]])]
            assert histogram(gaps) == pairs
            if q == 7:
                cluster = data(histogram([35,35,35]+gaps*3))
        tables[q] = d = data(pairs)
        for theta in THETA:
            row = next(cells)
            l = theta*d[0]/d[1]
            assert (row["p"],Q(row["tilt"]),Q(row["theta"])) == (q,l,theta)
            x,z,c = sample(d,q,l)
            assert {k:Q(v) for k,v in row["grid"].items()} == x and x["beta_eff"] < 0
            assert {k:Q(v) for k,v in row["zones"].items()} == z and row["counts"] == c
            assert row["split_error"] == "0/1"
            samples[q,theta] = x,z
    assert next(cells,None) is None
    for theta,v in zip(THETA,report["clustered_mod35_period210"],strict=True):
        assert sample(cluster,7,theta*48/210)[0]["beta_eff"] == Q(v) > 2
    tests = iter(report["post17"])
    pre = iter(report["pre17_p_q_theta_deltaBeta_deltaCov"])
    for p,q in zip(qlist,qlist[1:]):
        n,w = tables[q][:2]
        r = Q(w-n,w)
        for theta in THETA:
            l = theta*n/w
            now,z = samples[q,theta]
            old = sample(tables[p],p,l)[0]
            dc = now["gapCov"]-old["gapCov"]
            db = now["beta_eff"]-samples[p,theta][0]["beta_eff"]
            if p<17:
                a,b,t,u,v = next(pre)
                assert (a,b,Q(t),Q(u),Q(v)) == (p,q,theta,db,dc)
                continue
            row = next(tests)
            assert (row["old"],row["incoming"],Q(row["theta"])) == (p,q,theta)
            assert Q(row["tilt"]) == l and Q(row["r"]) == r
            assert Q(row["delta_beta_fixed_theta"]) == db < 0
            assert Q(row["delta_gapCov_fixed_tilt"]) == dc < 0
            val,mass,_ = lag_value(q,r,2*((q+1)//6))
            fee = Q(4,5*(q-2)*(q-2))
            energy = (now["M"]-1)*(now["M"]-1)
            rest = sum(z.values())-z["R+"]
            assert old["gapCov"]/energy+val/8-fee-rest == Q(row["signed_slack_per_energy"]) > 0
            assert fee-z["R+"] == Q(row["without_floor_per_energy"])
            assert fee-z["R+"]+mass/8 == Q(row["payment_slack_per_energy"]) > 0
    assert next(tests,None) is None and next(pre,None) is None
    checked = continuum(tables,report["geometric_intervals"])
    assert checked == 1508
    print("Independent PASS. 120 rays, 6 direct cycles, 70 grids, 63 steps incl. 35 post-17, "
          "7 cluster controls, 1508 transformed coefficients.")


if __name__ == "__main__":
    main()
