"""Rebuild or check the finite signed-offset quadratic norm witness tables."""
import argparse
import gzip
import hashlib
import io
import json
import subprocess
import tempfile
from math import gcd, isqrt
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
LIMIT = 250_000
DEPTHS = [0, 1, 2, 4, 8]
MASK = (1 << 32) - 1


def dense_primes(n):
    odd = bytearray(b'\x01') * ((n + 1) // 2)
    odd[0] = 0
    for p in range(3, isqrt(n) + 1, 2):
        if odd[p // 2]:
            i = p * p // 2
            odd[i::p] = bytes(1 + (len(odd) - 1 - i) // p)
    return lambda p: p == 2 or (p >= 3 and p % 2 and odd[p // 2])


def prefix_or_segment_rows(n, isprime):
    lower, upper = n * n, (n + 1) ** 2
    rows = []
    for d in [1, 2, 3]:
        any_code = odd_code = 0
        for j in range(9):
            a = n - j
            cut = upper - 1 - a * a
            if cut < 0:
                continue
            # Enumerate directly, with independent exclusive upper/lower tests.
            for k in range(1, isqrt(cut // d) + 1):
                p = a * a + d * k * k
                if p <= lower or not isprime(p):
                    continue
                code = (j + 1) * (1 << 32) + k
                if any_code == 0:
                    any_code = code
                if p % 2 and gcd(a, k) == 1:
                    odd_code = code
                    break
            if any_code and odd_code:
                break
        rows.extend((any_code, odd_code))
    return rows


def independent_checks(a):
    smoke = 10_000
    isprime = dense_primes((smoke + 1) ** 2)
    for n in range(1, smoke + 1):
        assert prefix_or_segment_rows(n, isprime) == a[n-1].flatten().tolist(), n
    is_head_prime = dense_primes(LIMIT + 1)
    primes = [p for p in range(2, LIMIT + 2) if is_head_prime(p)]
    extra = [16_383,16_384,16_385,32_767,65_535,65_536,65_537,99_991,
             100_000,131_071,131_072,131_073,249_989,249_999,250_000]
    for n in extra:
        left = n * n + 1
        right = (n + 1) ** 2 - 1
        slots = bytearray(b'\x01') * (right + 1 - left)
        for p in primes:
            if p * p > right:
                break
            first = max(p * p, ((left + p - 1) // p) * p)
            if first <= right:
                slots[first-left::p] = bytes(1 + (right-first)//p)
        assert prefix_or_segment_rows(n, lambda p: slots[p-left]) == a[n-1].flatten().tolist(), n
    return {"entire_prefix_shells":smoke, "prefix_witness_or_sentinel_comparisons":6*smoke,
            "physical_sieve_inclusive_limit":(smoke+1)**2, "additional_segmented_shell_indices":extra,
            "segmented_comparisons":6*len(extra), "equal":True}


def integer_set(x):
    y = np.asarray(x, dtype='<u8')
    out = {"count":len(y),"first":int(y[0]) if y.size else None,
           "last":int(y[-1]) if y.size else None,
           "sha256_little_endian_u64":hashlib.sha256(y.tobytes()).hexdigest()}
    if len(y) <= 500:
        out["indices"] = y.tolist()
    return out


def summarize(raw, counters):
    a = np.frombuffer(raw, dtype='<u8').reshape((LIMIT,3,2))
    checked = independent_checks(a)
    isprime = dense_primes(LIMIT)
    prime_indices = np.fromiter((bool(isprime(q)) for q in range(1,LIMIT+1)), dtype=np.bool_)
    rows = []
    for t, branch in enumerate(["unrestricted","primitive_odd"]):
        codes = a[:,:,t]
        for J in DEPTHS:
            yes = (codes != 0) & ((codes >> 32) <= J+1)
            for name, covered in [(str(d), yes[:,d-1]) for d in [1,2,3]] + [("union", yes.any(axis=1))]:
                misses = np.flatnonzero(~covered)+1
                pm = misses[prime_indices[misses-1]]
                summaries = []
                for high in [10_000,100_000,LIMIT]:
                    ix=int(np.searchsorted(misses,high,side='right'))
                    iy=int(np.searchsorted(pm,high,side='right'))
                    summaries.append({"N_max":high,"all_hits":high-ix,"all_misses":ix,
                                      "prime_N_total":int(prime_indices[:high].sum()),
                                      "prime_N_misses":iy})
                dyadic = []
                low = 1
                while low <= LIMIT:
                    high = min(2*low-1,LIMIT)
                    dyadic.append([low, high, int((~covered[low-1:high]).sum()),
                                   int((~covered[low-1:high]&prime_indices[low-1:high]).sum())])
                    low *= 2
                rows.append({"form_d":name,"track":branch,"J":J,"prefixes":summaries,
                             "all_missing_N":integer_set(misses),"missing_prime_N":integer_set(pm),
                             "dyadic_all_prime_misses":dyadic})
    index = {(r["form_d"],r["track"],r["J"]):r for r in rows}
    G = lambda j: index["1","primitive_odd",j]
    assert (G(0)["prefixes"][0]["all_misses"],G(0)["all_missing_N"]["last"])==(34,3954)
    assert G(0)["missing_prime_N"]["indices"]==[23,83,113,811]
    assert G(4)["all_missing_N"]["indices"]==[1,186] and G(8)["all_missing_N"]["indices"]==[1]
    u=index["union","unrestricted",0]["prefixes"][0]
    assert (u["prime_N_total"],u["prime_N_misses"])==(1229,0)
    # Any prime implies gcd(a,k)=1; the odd and primitive-odd column coincide.
    return {"limit":LIMIT,"evidence_class":"exact_finite_shell_census","target":"prime values in the open physical shell",
            "native_counters":dict(zip(["N","tested","trial_certified_positive","base2_failures","small_factor_rejections"],counters)),
            "crosschecks":checked,
            "matrix":{"shape":[LIMIT,3,2],"encoding":"unsigned little-endian 64; 0 is missing at J=8; (j+1)*2^32+k is first lexicographic (j,k). Earlier J succeeds iff 0<word and word>>32<=J+1.",
                      "form_d":[1,2,3],"tracks":["unrestricted","primitive_odd"],"odd_norm_alias":"primitive_odd"},
            "raw_sha256":hashlib.sha256(raw).hexdigest(),"dyadic_column_order":["N_low","N_high","all_misses","prime_N_misses"],"rows":rows}


def encoded(raw):
    stream=io.BytesIO()
    with gzip.GzipFile(filename="",mode="wb",fileobj=stream,mtime=0,compresslevel=9) as f:
        f.write(raw)
    return stream.getvalue()


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true",help="write reproducible receipt and witness table")
    p.add_argument("--quick",action="store_true",help="verify archived table, independent smoke and high checks; skip full production rerun")
    args=p.parse_args()
    assert not(args.write and args.quick)
    receipt=ROOT/"receipt.json"
    witness=ROOT/"witnesses.u64.gz"
    with tempfile.TemporaryDirectory() as stage:
        exe=Path(stage)/"norms"
        path=Path(stage)/"norms.u64"
        if args.quick:
            raw=gzip.decompress(witness.read_bytes())
            data=json.loads(receipt.read_bytes())["native_counters"]
            counters=[data[s] for s in ["N","tested","trial_certified_positive","base2_failures","small_factor_rejections"]]
        else:
            subprocess.run(["g++","-O3","-std=c++17",str(ROOT/"norms.cpp"),"-o",str(exe)],check=True)
            proc=subprocess.run([str(exe),str(LIMIT),str(path)],check=True,capture_output=True,text=True)
            counters=list(map(int,proc.stdout.split()))
            raw=path.read_bytes()
        result=summarize(raw,counters)
        text=(json.dumps(result,sort_keys=True,indent=1)+"\n").encode()
        if args.write:
            witness.write_bytes(encoded(raw))
            receipt.write_bytes(text)
        else:
            assert text==receipt.read_bytes()
            assert raw==gzip.decompress(witness.read_bytes())
            if not args.quick:
                assert encoded(raw)==witness.read_bytes()
        print("W5(a) 250000 signed-coordinate shells, 1500000 words, 60000 prefix + 90 high witness parity checks passed")
if __name__=="__main__":
    main()
