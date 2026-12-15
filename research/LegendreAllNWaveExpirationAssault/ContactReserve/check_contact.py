"""Paired test on the same physical set, with raw and shared contact prices."""
from collections import Counter
from hashlib import sha256
import json
from contact_replay import profile


def check():
    tally = Counter()
    rows = [profile(n,tally) for n in range(2,2049)]
    samples = [rows[28], rows[208]] + [
        profile(n,tally) for n in (2310,10000,30030,100003,510510)]
    assert [r["primes"] for r in samples[1:]] == [38,298,1081,2917,8678,38971]
    summary = []
    for i in range(3):
        tab = {}
        for field in ("EFT_ON","shared_high_only","EFT_OFF","prior_split","prior_shared","prior_top","prior_common","prior_lpf","prior_repeated"):
            pairs=[(r["tests"][i][field],r["n"]) for r in rows]
            tab[field] = dict(positive=sum(v>0 for v,n in pairs),
                              minimum=min(pairs),first_miss=next((n for v,n in pairs if v<=0),None))
        summary.append(tab)
    return dict(all_checks_ok=True,native_operator_receipts=tally,finite_domain=[2,2048],
                dense_sha256=sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest(),
                paired_ablation=summary,samples=samples,
                calibration="b=min(7,N), Y=max(b,floor N^(4/9)), K=max(b,Y//2), H=min(6,b)",
                depth=["1","max(2,N//(16Y))","max(3,N//(4Y))"],
                operator="lifted quotient remainder, two-ended column trim, physical union",
                proof_scope="Discrete identities only. The analytic scales are not instantiated.")


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(check(),indent=2,sort_keys=True))
