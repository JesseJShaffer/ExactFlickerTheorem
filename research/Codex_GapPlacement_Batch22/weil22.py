"""Rebuild Batch 22 Weil spectra and verify the independent physical column enclosures."""
from weil22_build import HERE, OLD
import argparse
import hashlib
import json
from weil22_columns import FRAMES, run as columns
from weil22_pivots import GRID, PREC, UNIT, eigencert, inverse_sobolev
from weil22_check import DS, COLS, independent
from weil22_grid import run as grid

ORDERS = {"Fejer": 2, "Hann": 3, "B3": 4, "Sonine": 2}
RECEIPT = HERE / "weil22.json"


def overlaps(x, y):
    return max(x[0], y[0]) <= min(x[1], y[1])


def frame(h, m, shape, historical):
    table = HERE / "weil_columns" / f"{h}_{m}_{shape}.tab"
    raw = table.read_bytes()
    data = [list(map(int, line.split())) for line in raw.splitlines()]
    assert len(data) == m and all(len(row) == 10 for row in data)
    gram = [row[:2] for row in data]
    identity = [[GRID, GRID]] + [[0, 0]] * (m-1)
    sobolev = inverse_sobolev(m, ORDERS[shape], gram[0])
    source, checked = independent(h, m, shape, data)
    g = eigencert(gram, identity)
    d = eigencert(sobolev, identity)
    assert min(g["band"][0], d["band"][0]) > 0
    base = historical.get((h,m,shape))
    if base:
        assert base["columns128"] == data and overlaps(base["gram"],g["band"])
    spectra = {}
    for disc, index in zip(DS, COLS):
        w = [row[2*index:2*index+2] for row in data]
        mu = eigencert(w, gram)
        nu = eigencert(w, sobolev)
        plain = eigencert(w, identity)
        if base:
            previous = base["rows"][str(disc)]
            assert overlaps(previous["mu"], mu["band"]) and overlaps(previous["raw"], plain["band"])
        spectra[str(disc)] = {"gram_quotient": mu, "sobolev_quotient": nu, "weil_eigenvalue": plain}
    return source, {"H": h, "M": m, "shape": shape, "sobolev_order": ORDERS[shape],
                    "verified_column_intersections": checked, "sha256": hashlib.sha256(raw).hexdigest(),
                    "gram_diagonal":gram[0], "gram_min": g, "sobolev_min": d,
                    "historical_identical_columns": bool(base), "spectra": spectra}


def run(replay=False, from_columns=False):
    if not from_columns:
        columns(replay)
    grid(replay)
    history = json.loads((OLD / "weil_high_precision.json").read_text())
    historical = {(r["H"],r["M"],r["shape"]): r for r in history}
    sources = {}
    result = []
    for h,m,shape in FRAMES:
        source,row = frame(h,m,shape,historical)
        sources[str(h)] = source
        result.append(row)
        print(h,m,shape,row["spectra"]["-163"]["gram_quotient"]["band"], flush=True)
    record = dict(column_scale=GRID,eigenvalue_scale=UNIT,exact_lower_pivot_denominator=PREC**2*GRID*UNIT,
                  signed_depths=["e=1","even e","odd e>1"], source_chiral=[1,2,3], sobolev_rho="1/4",
                  signed_entries=["signed character sum","physical atom count"], source_owners=sources,
                  support_ladder=[27720,360360,12252240], frames=result)
    data = (json.dumps(record,sort_keys=True,indent=2)+"\n").encode()
    if replay:
        assert RECEIPT.read_bytes()==data, "nonidentical Weil receipt replay"
    else:
        RECEIPT.write_bytes(data)
    print(RECEIPT.name, hashlib.sha256(data).hexdigest(), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",action="store_true")
    parser.add_argument("--from-columns",action="store_true")
    args=parser.parse_args()
    run(args.replay,args.from_columns)
