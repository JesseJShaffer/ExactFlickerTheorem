"""Independently reprice the additional opened band-balanced witnesses."""
import json
from fractions import Fraction as F

from replay import HERE, T, DEN, metadata, one, partition, price


def main():
    out = []
    for p in sorted(HERE.glob("refined_*.dat")):
        _, ns, ws, family = p.stem.split("_")
        r = one(p)
        assert (r["N"],r["W"]) == (int(ns),int(ws))
        upper = r["cap_upper_ticks"][family]
        n,w = r["N"],r["W"]
        row = dict(N=n,W=w,cap_upper_ticks={family:upper},
                   charge_excess_lower_floor=r["charge_excess_lower_floor"])
        if family == "Fib":
            obj = json.loads(p.read_text())
            den = int(obj["den"],16)
            mixed = {d:F(int(x,16),den) for d,t,x in obj["atoms"] if t == "m"}
            budget_hi = metadata(n,w)[-1] + F(20*n**3,DEN)
            gs = list(partition(n,w,family).values())
            hs = [sum(F(2*n,d) for d in g) for g in gs]
            total = sum(hs)
            margins = []
            for group,h in zip(gs,hs):
                guaranteed = sum(mixed[d]*(price(n*n)-price(d)-F(2,DEN)) for d in group if d in mixed)
                margins.append(guaranteed-budget_hi*h/total)
            assert min(margins) > 0
            # Every band can be trimmed to precisely its true B*h/H.
            row["exact_optimum"] = "B/H"
            scaled = min(margins)*(1<<40)
            row["min_band_charge_surplus_lower_ticks_2neg40"] = scaled.numerator//scaled.denominator
            assert row["min_band_charge_surplus_lower_ticks_2neg40"] > 0
        out.append(row)
        print(r["N"],r["W"],family,upper)
    assert out
    target = HERE/"refined.json"
    target.write_text(json.dumps(dict(evidence_class="CERTIFIED_FINITE",phase="post_open",
        grid_denominator=T,rows=out),sort_keys=True,separators=(",",":"))+"\n")


if __name__ == "__main__":
    main()
