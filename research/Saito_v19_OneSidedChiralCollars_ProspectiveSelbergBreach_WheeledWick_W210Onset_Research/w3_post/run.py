"""Check physical Wick signs, the short-chain quotient envelope and an injected sign."""
from pathlib import Path
from math import isqrt
import json
import subprocess
import sys
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'post'))
from guard import check
sys.path.insert(0, str(ROOT / 'w3'))
from common import binary


def primes(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return [i for i, x in enumerate(flags) if x]


def physical(n, chain=0):
    L = n*n
    H = (n+chain)**2 - L - 1 if chain else 2*n
    x = np.arange(L+1, L+H+1, dtype=np.int64)
    u = x - L
    weights = (np.ones(H, dtype=np.int64), n*np.minimum(u, H-u), u*(H-u))
    live = np.ones(H, dtype=bool)
    for h in range(1, chain):
        live[(n+h)**2-L-1] = False
    least = np.zeros(H, dtype=np.int32)
    degree = np.zeros(H, dtype=np.int16)
    remaining = x.copy()
    for p in primes(isqrt(L+H)):
        offset = (-L-1) % p
        owners = least[offset::p]
        owners[owners == 0] = p
        power = p
        while power <= L+H:
            first = (-L-1) % power
            if first < H:
                degree[first::power] += 1
                remaining[first::power] //= p
            power *= p
    degree += remaining > 1
    assert np.all(degree >= 1) and np.array_equal(least == 0, degree == 1)
    return x, weights, live, least, degree


def replay_terms(n, wheel, chain, truth, required=None):
    xs, weights, live, least, degree = truth
    H = len(xs)
    score = [np.zeros(H, dtype=np.int32) for _ in range(3)]
    rough = live & (np.gcd(xs, wheel) == 1)
    args = [binary('reordered_wick'), str(n), str(wheel), '9', '1']
    if chain:
        args.append(str(chain))
    count = addresses = largest = 0
    controls, failed_sign = [], None
    raw = subprocess.check_output(args, text=True)
    for line in raw.splitlines():
        if line.startswith('states'):
            continue
        ps, ks, value, mode, *terms = line.split()
        p, k = int(ps), int(ks)
        if k == 0:
            rough[least == p] = False
        v = score[k]
        if mode == 'S':
            v.fill(0)
        elif mode != 'D':
            raise ValueError('unrecognized Wick trace transition')
        for term in map(int, terms):
            d = abs(term)
            assert 0 < d <= H
            largest = max(largest, d)
            v[(-n*n-1) % d::d] += 1 if term > 0 else -1
        if failed_sign is None and wheel == 1 and p == 2 and k == 0 and chain == 8:
            assert terms == ['1','-2']
            mutant = v.copy()
            mutant[(-n*n-1) % 2::2] += 2
            viol = np.flatnonzero(live & (mutant > rough))
            assert len(viol) > 0
            i = int(viol[0])
            failed_sign = dict(original_term=-2, injected_term=2, physical_m=int(xs[i]),
                               candidate_value=int(mutant[i]), allowed_indicator=int(rough[i]),
                               rejected=True, bounds_emitted=0)
        if required is not None and (p,k) not in required:
            continue
        assert not np.any(live & (v > rough))
        # The absolute sum bound makes the reduction an exact int64 dot product.
        assert int(weights[k].sum())*int(abs(v).max()) < 1 << 63
        weighted = int(np.sum(weights[k]*v*live, dtype=np.int64))
        assert weighted == int(value)
        if required is not None:
            expected, z = required[p,k]
            assert weighted == expected
            cutoff_rough = live & (np.gcd(xs,wheel)==1) & ((least == 0) | (least > z))
            assert np.array_equal(rough, cutoff_rough)
            assert np.max(degree[rough]) <= 2
            controls.append(dict(shape=k, cutoff=z, prefix_prime=p, priced_weight=weighted,
                                 survivors=int(rough.sum()), prime_survivors=int(np.sum(rough & (degree==1))),
                                 semiprime_survivors=int(np.sum(rough & (degree==2)))))
        count += 1
        addresses += int(live.sum())
    return dict(signed_prefix_checks=count, physical_positions_checked=addresses,
                max_divisor=largest, horizon=H, cutoff_controls=controls), failed_sign


def chain_audit(f6):
    rows = []
    all_chains = next(a for a in f6['chen_grid'] if a['N']==1024 and a['W']==1)['all_M']
    mutant = None
    for entry in f6['independent_first_compression']:
        m, n = entry['M'], entry['N']
        truth = physical(n,m)
        xs, weights, live, least, degree = truth
        signs, one_mutant = replay_terms(n,1,m,truth)
        if one_mutant:
            mutant = one_mutant
        tips = entry['tip_rows']
        for r in range(1,len(tips)):
            p = tips[r-1][0]+1
            row = tips[r]
            owner = live & (least == p)
            assert not np.any(owner & (degree != 2))
            for k in range(3):
                buch, cap = row[2+4*k], row[3+4*k]
                assert 0 <= int(weights[k][owner].sum()) <= cap <= buch
        cube = tips[0][0]
        rough_p2 = live & (degree==2) & (least>cube)
        actual_primes = live & (degree==1)
        reports = []
        for k, shape in enumerate(all_chains[m-1]['shapes']):
            true_p2 = int(weights[k][rough_p2].sum())
            prime_weight = int(weights[k][actual_primes].sum())
            assert true_p2 <= shape['U_at_cube_tip']
            assert prime_weight >= shape['prime_lower']
            reports.append(dict(shape=k, prime_weight=prime_weight, semiprime_weight=true_p2,
                                feasible_upper=shape['U_at_cube_tip'], prime_lower=shape['prime_lower']))
        rows.append(dict(N=n,M=m, W=1, cap_owner_checks=3*(len(tips)-1), physical_prime_positions=int(actual_primes.sum()),
                         prime_and_owner_weights=reports, **signs))
    assert mutant is not None
    return rows, mutant


def main():
    seal = check()
    f5 = json.loads((ROOT/'forecasts/F5.json').read_bytes())
    f6 = json.loads((ROOT/'forecasts/F6.json').read_bytes())
    chains, mutation = chain_audit(f6)
    n = 262144
    truth = physical(n)
    cutoffs = []
    for r in f5['rows']:
        if r['N']!=n or r['K']!=9:
            continue
        pp=[a[0]for a in r['all_prefix_scores']]
        required={}
        for k,shape in enumerate(r['shapes']):
            z=shape['z']
            required[pp[pp.index(z+1)-1],k]=shape['last_positive'],z
        signs, _ = replay_terms(n,r['W'],0,truth,required)
        assert len(signs['cutoff_controls']) == 3
        cutoffs.append(dict(N=n,W=r['W'],**signs))
    receipt=dict(evidence_class='RETROSPECTIVE_CONTROL', seal_sha256=seal, wick_flip=mutation,
                 max_scale_cutoff_checks=cutoffs, short_chain_checks=chains, bounds_emitted_by_mutant=0)
    target=ROOT/'receipts'/'w3_mutation.json'
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(receipt,sort_keys=True,separators=(',',':'))+'\n')
    print('Wick pointwise checks passed and injected sign rejected before any bound')

if __name__=='__main__':
    main()
