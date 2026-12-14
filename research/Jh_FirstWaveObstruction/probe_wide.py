#!/usr/bin/env python3
"""Milestone 3. Compare prospective width caps with independently counted prime slots."""
from collections import Counter
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import sys

import probe_native_wave_turnover as native
from cofactor_steps import step_test
from wide_clocks import certificate, prepare, root3


def trial_reference(W, last):
    """Blind to W's factors, slot choices, early cutoff and the generated bank."""
    lim = isqrt((last+1)*W-1)
    divisors = [a for a in range(2,lim+1) if all(a % b for b in range(2,isqrt(a)+1))]
    ref = [0]*(last+1)
    for x in range(W, (last+1)*W):
        for p in divisors:
            if p*p > x:
                ref[x//W] += 1
                break
            if x % p == 0:
                break
        else:
            ref[x//W] += 1
    return ref


def sample(W, item, data, bank, counts):
    slots, q, z = data[:3]
    t, h = item["t"], item["h"]
    rows = [native.read(W,W,j,r,q,bank,counts) for j in range(t,t+h) for r in slots]
    ledger = native.ledger(rows,W,q,h,t,bank,counts)
    assert len(ledger["primes"]) == item["exact"]
    early, late = [], []
    for row in rows:
        x = row["x"]
        if isqrt(x)*isqrt(x) == x:
            continue
        early.append(sum(p <= z for p in row["proper"]))
        if row["owner"] and row["owner"] > z:
            assert row["species"] == "P-2" and row["pincer"] and not row["cube_exception"]
            late.append(x)
    assert (sum(early),sum(max(0,n-1) for n in early),len(late)) == (
        item["early_hits"],item["extraHits"],item["late_P2"])
    return dict(bounds=item,species=Counter(row["species"] for row in rows),
                terminal=late, example=next((row for row in rows if row["x"] in late),
                                            next((row for row in rows if row["owner"]),rows[0])))


def lean_projection(W, r):
    a = r["early_hits"]
    return [W,r["t"],r["h"],int(r["between_squares"]),r["selected"],r["extraHits"],
            a,a+r["late_unit_cap"],a+r["late_P2"],a+r["late_P2"]]


def replay(W, bound, counts):
    last = bound+1
    U = (last+1)*W-1
    z = root3(U)
    bank = native.generated_primes(max(U//(z+1),isqrt(U))+100)
    data = prepare(W,last,bank,counts)
    raw = []
    proof = sha256()
    for h in (1,2):
        rows = [certificate(W,t,h,data,bank,counts) for t in range(1,bound+1)]
        for row in rows:
            proof.update((json.dumps(row,sort_keys=True) + "\n").encode())
        raw.append(rows)
    steps = {str(h):step_test(W,data,rows,bank,counts) for h,rows in enumerate(raw,1)}
    ref = trial_reference(W,last)
    out = dict(W=W,starts_per_height=bound,head=z,next_prime=data[1],korial=data[-1],
               all_rows_sha256=proof.hexdigest(),modes={},samples=[],steps=steps)
    seen = set()
    for h, rows in enumerate(raw,1):
        for row in rows:
            t = row["t"]
            assert row["exact"] == sum(ref[t:t+h])
            assert row["OFF"] <= row["ON"] <= row["exact"]
            assert row["late_unit_cap"] <= row["late_independent_cap"]
        for gap in (False, True):
            eligible = [r for r in rows if r["between_squares"] or not gap]
            first = next((r for r in eligible if not r["exact"]),None)
            mode = str(h) + ("_squareless" if gap else "")
            scores = {k:sum(r[k]>0 for r in eligible)
                      for k in ("OFF","collision_only","korial_floor","wheel_floor","ON","exact")}
            out["modes"][mode] = dict(eligible=len(eligible),positive=scores,
                joint_birth_only=sum(r["two_row_only_columns"] for r in eligible),
                korial_adds=sum(r["korial_floor"]>0 and max(r["wheel_floor"],r["collision_only"])<=0
                                for r in eligible),
                collision_adds=sum(r["wheel_floor"]>0 and r["wheel_floor"]<=r["extraHits"]
                                   for r in eligible),
                first_unresolved=next((r["t"] for r in eligible if r["ON"]==0),None),
                first_dead=first,lower_bound=first["t"] if first else bound+1)
            examples = [first, next((r for r in eligible if r["ON"]>0>=r["OFF"]
                                      and r["extraHits"] and r["late_P2"]),None),
                        next((r for r in eligible if r["two_row_only_columns"]),None),
                        next((r for r in eligible if r["exact"]>0 and not r["ON"]),None)]
            if W == 210 and not gap:
                examples.append(eligible[-1])
            for r in examples:
                if r and (h,r["t"]) not in seen:
                    out["samples"].append(sample(W,r,data,bank,counts))
                    seen.add((h,r["t"]))
    if W in (6,30):
        fields = [lean_projection(W,r) for rows in raw for r in rows]
        out["lean_fields_sha256"] = sha256(json.dumps(fields).encode()).hexdigest()
    return out


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    counts = Counter()
    results = []
    for W, n in ((6,50),(30,4484),(210,57173)):
        got = replay(W,n,counts)
        results.append(got)
        print(W,got["head"],flush=True)
        for k,v in got["modes"].items():
            print(k,v["lower_bound"],v["positive"],v["joint_birth_only"],v["collision_adds"],
                  v["korial_adds"],flush=True)
    for r, expected in zip(results, ((15,15,19,49),(360,523,4484,4484))):
        assert tuple(v["first_dead"]["t"] for v in r["modes"].values()) == expected
    out = dict(all_checks_ok=True,native_operator_receipts=counts,results=results)
    dst = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("receipt_wide.json")
    dst.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")


if __name__ == "__main__":
    main()
