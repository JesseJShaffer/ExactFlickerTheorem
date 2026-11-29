"""Independent standard-library reconstruction of Batch 22 integer endpoint packets."""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import math
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Codex_GapPlacement_Batch20"))
import verify_cert as baseline

S = baseline.S
X = baseline.X
RUNG = (0, 2, 4, 6)
WINDOWS = ((420000000, 420499999), (100000000000, 100000499999),
           (2000000000000, 2000000499999))


def prime_value(d, p):
    if p == 2:
        return 0 if d % 2 == 0 else 1 if -d % 8 in (1, 7) else -1
    a = pow(-d % p, (p - 1)//2, p)
    return -1 if a == p - 1 else a


def champions(lo, hi):
    # Each pre-sieve modulo p is on a disjoint physical 8-wave; no character oracle.
    primes = baseline.primes(2000)
    states = [(p, {j for j in range(p) if prime_value(j, p) == -1})
              for p in primes if 3 <= p <= 29]
    candidates = []
    for d in range(lo+(3-lo)%8, hi+1, 8):
        if all(d%p in allowed for p, allowed in states) and baseline.fundamental(d):
            first = next(p for p in primes if prime_value(d, p) != -1)
            candidates.append([d, first])
    top = max(p for _, p in candidates)
    tied = [(d, baseline.classnumber(d)) for d, p in candidates if p == top]
    chosen = min(tied, key=lambda pair: (Fraction(pair[1]**2, pair[0]), pair[0]))
    return dict(window=[lo, hi], inert_through=29, candidates=candidates,
                tied=tied, D=chosen[0], h=chosen[1], first=top)


@lru_cache(2)
def scalar_table():
    return baseline.tables(32768, 8)


def packet(d, h):
    H = 32768
    xlo, N, tail, mult = baseline.setup(d)
    xhi = baseline.ceil(2*(baseline.PL+1)*X**2, baseline.PU*(baseline.up(d*X**2)-1))
    i = math.isqrt(H*H*xlo//X)
    j = baseline.up(baseline.ceil(H*H*xhi, X))
    tab = scalar_table()
    scalar = {k: [tab[k][0][j], tab[k][1][i]] for k in (2,4,6,8)}
    comparisons = [[4*scalar[k][0]-scalar[k+2][1], 4*scalar[k][1]-scalar[k+2][0]]
                   for k in (2, 4, 6)]
    if not all(a*b>0 for a,b in comparisons):
        raise ValueError("Unresolved scalar comparison")
    proved = next(k for k, (a, _) in zip((2,4,6), comparisons) if a>0)
    factors = baseline.coeff(d, N)
    grid = baseline.tables(8192, 6)
    debits = [0]*len(RUNG)
    hist = {}
    for n, coef in enumerate(factors[1:], 1):
        if coef:
            v = 8192**2*n*xlo//X
            idx = math.isqrt(v)
            root = math.isqrt(S*S//n)
            weight = coef*baseline.up(baseline.ceil(S*S, n))
            step = 1 << max(0,n.bit_length()-6)
            start = n//step*step
            cell = hist.setdefault(start,[start,min(N,start+step-1),0,0])
            cell[2] += coef*root
            cell[3] += weight
            for z, k in enumerate(RUNG):
                debits[z] += baseline.ceil(weight*grid[k][1][idx], S)
    endpoints = [divmod(2*h*(2**k)*S**2-mult*(total+tail),S) for k,total in zip(RUNG,debits)]
    if min(v for v,_ in endpoints) <= 0:
        raise ValueError("Physical endpoint certificate failed")
    # Signed character labels, with both quotients retained at prefix and tail edges.
    grids = []
    for W in (30, 210):
        A = math.lcm(d, W)
        for wave in (0, 1, 2):
            for r in (1, d-1, A-1):
                m = A*wave+r
                for p in (2, 3, 29):
                    grids.append([A, wave, r, p, *divmod(m,p), *divmod(m,p*p)])
    return dict(x=[xlo,xhi], N=N, endpoints=endpoint_fields(endpoints),
                endpoint_h=8192, debits=debits, mult=mult, tail=tail,
                scalar_h=H, indices=[i,j], physical_weights=list(hist.values()), F=[scalar[k] for k in (2,4,6,8)],
                comparisons=comparisons, selected_order=proved,
                grid_count=len(grids), grid_sha256=hashlib.sha256(repr(grids).encode()).hexdigest(),
                grid_samples=[grids[0],grids[-1]])


def endpoint_fields(endpoints):
    return [list(pair) for pair in endpoints]


def make():
    cases = []
    for lo,hi in WINDOWS:
        row = champions(lo,hi)
        row["tied"] = [list(pair) for pair in row["tied"]]
        row["certificate"] = packet(row["D"],row["h"])
        cases.append(row)
    return {"scale":S, "x_scale":X, "orders":list(RUNG), "cases":cases}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Python assertions required by historical integer receiver")
    file = Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"siegel22.json"
    if json.loads(file.read_bytes())["integer"] != make():
        raise ValueError("Mismatch in integer packets")
    print("Verified three new inert champion packets and all 12 physical endpoint inequalities.")
