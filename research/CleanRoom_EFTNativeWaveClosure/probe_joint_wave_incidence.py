#!/usr/bin/env python3
"""Set-theoretic all-lane source-capacity test on exact physical q-subwaves."""

import json
from pathlib import Path

from probe_native_wave_turnover import first_incidence_bank, pulse, independently_prime

HERE = Path(__file__).resolve().parent


def stage(W, q):
    bank = first_incidence_bank(W)
    W_sources = [p for p in bank if pulse(p, W)]
    lanes = [r for r in range(W) if all(not pulse(p, r) for p in W_sources)]
    strict = []
    failures = []
    for t in range(1, W - q + 1):
        C = [(i, r, W * (t + i) + r) for i in range(q) for r in lanes]
        last = W * (t + q - 1) + max(lanes)
        B = [p for p in bank if q <= p < W and p * p <= last]
        H = {x: {p for p in B if p * p <= x and pulse(p, x)} for _, _, x in C}
        M = {x: len(s) for x, s in H.items()}
        P = sum(m == 0 for m in M.values())
        X = sum(max(m - 1, 0) for m in M.values())
        fibres = {p: {(i, r) for i, r, x in C if p in H[x]} for p in B}
        for p, D in fibres.items():
            assert len(D) <= len(lanes)
            assert len(D) <= (q * W + p - 1) // p
        raw = sum(M.values())
        assert raw == sum(map(len, fibres.values()))
        assert len(C) - P + X == raw
        assert all((M[x] == 0) == independently_prime(x) for _, _, x in C)
        cap = sum(min(len(lanes), (q * W + p - 1) // p) for p in B)
        assert raw <= cap
        record = {"t_wave": t, "slots": len(C), "prime_slots": P,
                  "collision_excess": X, "bank_size": len(B),
                  "raw_shadow_multiplicity": raw, "source_cap": cap,
                  "certified_margin": len(C) + X - cap}
        if record["certified_margin"] > 0:
            assert P > 0
            strict.append(record)
        elif len(failures) < 3:
            failures.append(record)
    return {"W": W, "q": q, "lane_count": len(lanes),
            "early_wave_starts": W - q,
            "strict_wave_starts": len(strict),
            "first_strict": strict[:3], "first_not_strict": failures}


def main():
    out = {"carrier": "C={(i,r): i<q, r in unit lanes of W}",
           "source_fiber": "D_p={(i,r) in C: p*p<=x and floor-difference pulse_p(x)=1}",
           "exact_identity": "|C|-P+X=sum_p |D_p|",
           "candidate_cap": "|D_p|<=min(phi(W),ceil(q*W/p))",
           "universal_logic": "if sum_p cap_p<|C|+X then P>0; only the identity is proved in this probe",
           "finite_checks": [stage(6, 5), stage(30, 7), stage(210, 11)],
           "all_checks_ok": True}
    (HERE / "joint_wave_incidence_receipt.json").write_text(
        json.dumps(out, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"all_checks_ok": True,
                      "strict": [s["strict_wave_starts"] for s in out["finite_checks"]]},
                     sort_keys=True))


if __name__ == "__main__":
    main()
