"""Deterministic sweep on the integer carrier. The large-onset bound is proved separately."""
from collections import Counter
from hashlib import sha256
import json
from lag_replay import shell


def check():
    operators = Counter()
    rows = [shell(n, operators) for n in range(2, 2049)]
    samples = [rows[28], rows[208]] + [
        shell(n, operators) for n in (2310, 10000, 30030, 100003, 510510)]
    assert [x["prime_count"] for x in samples[1:]] == [38,298,1081,2917,8678,38971]
    report = {}
    for i, m in enumerate((1, 2, 4, 8, 32)):
        summary = {}
        for mode in ("EFT_ON", "EFT_OFF"):
            values = [(r["tests"][i][mode], r["n"]) for r in rows]
            summary[mode] = dict(positive=sum(x>0 for x,_ in values),
                                 minimum_and_shell=min(values),
                                 first_miss=next((n for x,n in values if x<=0),None))
        report[m] = summary
    return dict(all_checks_ok=True, native_operator_receipts=operators, finite_domain=[2,2048],
                paired_ablation=report, samples=samples,
                dense_sha256=sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest(),
                low_bank="b = floor cube root of N",
                contact_bank="z = floor cube root of N*N+2*N",
                proof_scope="Finite equality, clocks and relaxed prices. All computations below the analytic onset.")


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(check(), indent=2, sort_keys=True))
