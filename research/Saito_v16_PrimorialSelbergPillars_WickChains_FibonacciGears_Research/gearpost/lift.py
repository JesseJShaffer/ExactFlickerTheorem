"""Rebuild and compare the two post-opening W=2 witnesses lifted from W=6."""
from collections import Counter
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "pillar_lp"))
from model import metadata


def rebuild(n):
    src = json.loads((HERE / f"gearcert_{n}_6.json").read_text())
    denominator = int(src["den"], 16)
    weights = Counter({(d, tag): int(x, 16) for d, tag, x in src["atoms"]})
    Q = 2*n
    L = n*n
    rem = list(range(L, L+Q+1))
    clips = [1]*(Q+1)
    for p in metadata(n, 2)[0]:
        for i in range((-L) % p, Q+1, p):
            if (L+i) % 6 != 3:
                continue
            visible = 1
            while rem[i] % p == 0:
                rem[i] //= p
                if visible*p <= Q:
                    visible *= p
            clips[i] *= visible
    for i in range(1,Q+1):
        m = L+i
        if m % 6 != 3:
            continue
        if rem[i] > 1:
            assert rem[i] > n and m//rem[i] == clips[i] <= n
            tag = "m"
        else:
            tag = "s"
        d = clips[i]
        assert d % 3 == 0
        weights[d,tag] += denominator
    result = dict(N=n, W=2, den=hex(denominator),
        atoms=[[d,t,hex(x)] for (d,t),x in sorted(weights.items())],
        post_construction="lift_from_W6_by_physical_odd_multiples_of_3")
    return (json.dumps(result,separators=(",",":"))+"\n").encode()


if __name__ == "__main__":
    for n in (16384,32768):
        assert rebuild(n) == (HERE/f"gearcert_{n}_2.json").read_bytes()
        print(f"N={n} W=2 lifted certificate matches the archived bytes")
