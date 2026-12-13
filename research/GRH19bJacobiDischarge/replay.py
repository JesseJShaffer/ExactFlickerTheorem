"""P5-GRH-JACOBI-DISCHARGE. No numerical inputs to the Lean proof."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json

from jacobi_grid import BITS, hermite, laguerre, compare

HERE = Path(__file__).resolve().parent
RH = HERE.parents[1]/"RiemannHypothesis/Research"
DEGREES = [2,3,5,8,12,20,32]


def main():
    assert __debug__
    source = [RH/"V331Promos/GRH19bAllDegreeRolleSturm.lean",
              RH/"AllDegreeHermiteAndFactRatioEngine.lean",
              RH/"GRH19bUniversalAllDegreeLaguerreHermiteODEBridge.lean",
              HERE.parents[1]/"Topologies/EuclideanFractionSignatures.lean"]
    rows, lag = [], {}
    summary = defaultdict(lambda: dict(cells=0,weyl_break=0,gap_break=0,
                                       sign_failure=0,both=0,failed_extrema=0,extrema=0))
    for d in DEGREES:
        for mode in (False,True):
            start = (1 if mode else 4)*d*d*d
            for band,n in (("start",start),("double",2*start),("linear",d),
                           ("square",d*d),("zero",0)):
                early = n<start
                key = f"{d},{int(mode)},{n}"
                lag[key] = laguerre(d,n,(d-1 if mode else 0))
                for wrong in (False,True):
                    rec = compare(d,n,mode,wrong,lag[key])
                    group = ("EFT-OFF-early-wrong" if wrong else "EFT-OFF-early") if early else (
                        "EFT-OFF-wrong" if wrong else "EFT-ON")
                    rows.append(dict(group=group,band=band,mode=mode,d=d,n=n,wrong=wrong,
                                     model=key,measurements=rec))
                    count = summary[group]
                    count["cells"] += 1
                    count["extrema"] += d-1
                    for k in ("weyl_break","gap_break"):
                        count[k] += rec[k]
                    failed = len(rec["failed_extrema"])
                    count["sign_failure"] += bool(failed)
                    count["both"] += bool(failed) and rec["weyl_break"]
                    count["failed_extrema"] += failed
                    if group == "EFT-ON":
                        assert rec["jacobi_radius"][1]<rec["limit"][0]
                        assert not (failed or rec["weyl_break"] or rec["gap_break"])
    assert summary["EFT-ON"]["cells"] == 28 and summary["EFT-OFF-early-wrong"]["both"] > 0
    h = {str(i):hermite(i) for d in DEGREES for i in (d-1,d)}
    data = dict(mission="P5-GRH-JACOBI-DISCHARGE",all_checks_ok=True,
                native_operator_receipts=dict(hermiteProbPoly=len(h),lagRead=len(lag),
                    factorialAnchor_prod=len(lag),jacobiRadius=len(lag),scaleJ=len(lag),
                    sorted_pairs=sum(r["d"] for r in rows),sign_products=sum(r["d"]-1 for r in rows)),
                sources={p.name:sha256(p.read_bytes()).hexdigest() for p in source},
                dyadic_bits=BITS,units="two integer endpoints, each divided by 2^dyadic_bits",
                hermite=h,laguerre_scaled_y=lag,rows=rows,summary=summary)
    print(json.dumps(data,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
