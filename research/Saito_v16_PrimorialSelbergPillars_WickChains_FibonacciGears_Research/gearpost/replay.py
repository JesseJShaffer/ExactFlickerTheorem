"""Post-opening constructive zero-target upper bounds. Uses no LP solver."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "pillar_lp"))
from groups16 import partition
from model import DEN, metadata, price, small_divs

T = 1 << 66
FAMILIES = ("Fib", "Lucas", "Dyad", "Heron3")


def one(path):
    obj = json.loads(path.read_text())
    n, w = obj["N"], obj["W"]
    den = int(obj["den"], 16)
    assert den > 0
    primes, rows, values, budget = metadata(n, w)
    allowed = set(primes)
    counts = Counter()
    mixed = {}
    keys = set()
    for d, tag, raw_count in obj["atoms"]:
        count = int(raw_count, 16)
        assert (tag, d) not in keys and tag in {"m", "s"} and count > 0
        keys.add((tag, d))
        assert 2 <= d <= n * (n + 2)
        assert d % 2 and (w != 6 or d % 3)
        rem = d
        for p in primes:
            if p*p > rem:
                break
            power = 1
            while rem % p == 0:
                rem //= p
                power *= p
            assert power <= 2*n
        assert rem == 1 or rem in allowed
        for u in small_divs(d, 2*n):
            counts[u] += count
        if tag == "m":
            assert d <= n
            mixed[d] = F(count, den)
    assert all(counts[d] == den*b for d, b in zip(rows, values))
    assert set(counts) <= set(rows)
    # Both the true budget and each true-log price are covered independently.
    budget_hi = budget + F(20*n**3, DEN)
    def lower(d):
        return mixed[d] * (price(n*n) - price(d) - F(2,DEN))
    lower_pool = {d:lower(d) for d in mixed}
    excess = sum(lower_pool.values()) - budget_hi
    assert excess > 0 and budget - F(20*n**3, DEN) > 0
    output = {}
    for fam in FAMILIES:
        bands = []
        for group in partition(n,w,fam).values():
            h = sum((F(2*n,d) for d in group), F())
            lo = sum((lower_pool.get(d,0) for d in group), F())
            bands.append((h,lo))
        # When a group is trimmed to budget C*h, its true remaining charge is
        # at least min(lo,C*h). Select C by exact rational water filling.
        rem = budget_hi
        slope = sum(h for h,lo in bands)
        for rate,h,lo in sorted((lo/h,h,lo) for h,lo in bands):
            if rem <= rate*slope:
                break
            rem -= lo
            slope -= h
        assert slope > 0
        cap = rem/slope
        assert sum(min(lo,cap*h) for h,lo in bands) >= budget_hi
        ticks = -((-cap.numerator*T)//cap.denominator)
        output[fam] = ticks
    return dict(N=n,W=w,atoms=len(keys),moment_rows=len(rows),positive_rows=sum(b>0 for b in values),
                charge_excess_lower_floor=excess.numerator//excess.denominator,
                cap_upper_ticks=output)


def main():
    from lift import rebuild
    for n in (16384,32768):
        assert rebuild(n) == (HERE/f"gearcert_{n}_2.json").read_bytes()
    rows = [one(p) for p in sorted(HERE.glob("gearcert_*_*.json"))]
    rows.sort(key=lambda r:(r["N"],r["W"]))
    assert [(r["N"],r["W"]) for r in rows] == [(n,w) for n in (4096,8192,16384,32768) for w in (2,6)]
    for r in rows:
        print(r['N'],r['W'],r['charge_excess_lower_floor'],
              *(str(r['cap_upper_ticks'][f]) for f in FAMILIES))
    (HERE/'bounds.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',phase='post_open',
         grid_denominator=T,rows=rows),sort_keys=True,separators=(',',':'))+'\n')


if __name__ == "__main__":
    main()
