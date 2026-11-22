#!/usr/bin/env python3
"""5UP / OMC / MUR modular record-gap locator, research prototype v2.

The hot path uses an 8-residue mod-30 OMC occupancy byte, half-wheel MUR
reflection, square-onset owner activation, and a W_30030 phase template.
This *does* mark divisibility classes, so it is a modular strike/filter engine;
its structural owner and phase coordinates are retained rather than replacing
5UP arithmetic with a conventional whole-integer prime-sieve array.

Two distinct search guarantees:
  records: exact strict first-occurrence records within an exhaustively scanned
           interval [2, END], with all owner primes <= sqrt(END).
  rank:    phase-prioritized candidate starting coordinates at arbitrary scale.
           An open bit may still be composite when q_cutoff < sqrt(n), so the
           rankings are NOT certified prime gaps or proof of first occurrence.

Squarorial rebase: W = product(p), S = product(p**2) = W*W; every n uniquely has
  n = Y*S + J*W + a, 0 <= J < W, 0 <= a < W.
Neither an S-length mask nor polynomial expansion is needed to rebase phases.

Square-onset transitions: B^2 - A^2 = 2*sum(k for A<=k<=B) - (A+B)
                         = (B-A)*(A+B), with unit recurrence delta=2*A+1.
These are algebraic coordinates, not a claim that summation beats multiplication.
"""
from __future__ import annotations
import argparse
import csv
import heapq
import json
import math
from pathlib import Path

RES = (1, 7, 11, 13, 17, 19, 23, 29)
HALF = (1, 7, 11, 13)
RES_BIT = {r: i for i, r in enumerate(RES)}
LE = [sum(1 << i for i, a in enumerate(RES) if a <= r) for r in range(30)]
W30030_PERIOD = 7 * 11 * 13


def squarorial_coords(n: int, W: int) -> dict:
    """Exact multi-radix transition from primorial W to squared primorial W²."""
    if W <= 0:
        raise ValueError('anchor W must be positive')
    S = W * W
    Y, remainder = divmod(n, S)
    J, a = divmod(remainder, W)
    k, b = divmod(n, W)
    assert 0 <= J < W and 0 <= a < W and k == Y * W + J and b == a
    return {'W': W, 'S': S, 'square_block_Y': Y, 'primorial_copy_J': J,
            'residue_a': a, 'prime_wave_index': k}


def square_step_delta(a: int, b: int) -> int:
    """B²-A², computed as a first-moment closed form, without expansion."""
    if b < a:
        raise ValueError('require B >= A')
    return (b - a) * (a + b)


def make_w30030_template() -> bytes:
    """Periodic owner-phase mask (q=7,11,13). Activate only at n >= 180."""
    tpl = bytearray(W30030_PERIOD)
    for q in (7, 11, 13):
        for s in HALF:
            prod = q * s
            c, r = divmod(prod, 30)
            b = RES_BIT[r]
            for k in range(c % q, W30030_PERIOD, q):
                tpl[k] |= 1 << b
            cm, bm = q - 1 - c, 7 - b
            for k in range(cm % q, W30030_PERIOD, q):
                tpl[k] |= 1 << bm
    return bytes(tpl)


TPL = make_w30030_template()


def _strike_half_pair(buf: bytearray, K0: int, q: int, s: int) -> None:
    """MUR mirrored quotient ray, with exact q² start/prime-self protection."""
    prod = q * s
    c, r = divmod(prod, 30)
    b = RES_BIT[r]
    # m=q*(s+30*t) is composite for t>=0 and s+30*t >= q.
    t0 = max(0, (q - s + 29) // 30)
    first = c + t0 * q
    origin = max(K0, first)
    k = origin + (c - origin) % q
    for wheel in range(k, K0 + len(buf), q):
        buf[wheel - K0] |= 1 << b

    sm = 30 - s
    cm = q - 1 - c
    bm = 7 - b
    t0m = max(0, (q - sm + 29) // 30)
    firstm = cm + t0m * q
    origin = max(K0, firstm)
    k = origin + (cm - origin) % q
    for wheel in range(k, K0 + len(buf), q):
        buf[wheel - K0] |= 1 << bm


def omc_window(K0: int, wheels: int, primes: list[int]) -> bytearray:
    """Exact proper composite strikes for supplied owners q; never marks q itself."""
    if K0 < 0 or wheels < 0:
        raise ValueError('invalid wheel interval')
    if wheels == 0:
        return bytearray()
    prime_set = set(primes)
    use_tpl = K0 >= 6 and {7, 11, 13}.issubset(prime_set)
    if use_tpl:
        phase = K0 % W30030_PERIOD
        repeats = (wheels + phase + W30030_PERIOD - 1) // W30030_PERIOD
        buf = bytearray((TPL * repeats)[phase:phase + wheels])
    else:
        buf = bytearray(wheels)
    if K0 == 0:
        buf[0] |= 1  # n=1 is a unit rather than a prime
    high = 30 * (K0 + wheels) - 1
    for q in primes:
        if q <= 5 or (use_tpl and q in (7, 11, 13)):
            continue
        if q * q > high:
            break
        if q % 2 == 0 or q % 3 == 0 or q % 5 == 0:
            raise ValueError(f'owner {q} incompatible with mod-30 wheel')
        for s in HALF:
            _strike_half_pair(buf, K0, q, s)
    return buf


def iter_survivors(K0: int, buf: bytearray):
    for i, x in enumerate(buf):
        bits = (~x) & 255
        k = 30 * (K0 + i)
        while bits:
            low = bits & -bits
            index = low.bit_length() - 1
            yield k + RES[index]
            bits ^= low


def native_owners_to(limit: int) -> list[int]:
    """Recursive first-survivor (square-frontier) bootstrap via the OMC grid."""
    if limit < 2:
        return []
    if limit <= 5:
        return [p for p in (2, 3, 5) if p <= limit]
    smaller = native_owners_to(math.isqrt(limit))
    buf = omc_window(0, limit // 30 + 1, smaller)
    return [2, 3, 5] + [n for n in iter_survivors(0, buf) if 7 <= n <= limit]


def primorial_anchor(max_prime: int, owners: list[int]) -> int:
    W = 1
    for q in owners:
        if q <= max_prime:
            W *= q
    return W


def scan_exact_records(end: int, tile_wheels: int, outdir: Path) -> list[dict]:
    """Complete scan [2,end], hence a new strict gap is its first occurrence."""
    if end < 5:
        return []
    root = math.isqrt(end)
    if root > 3_000_000:
        raise ValueError('exact full-range mode is limited to sqrt(end)<=3e6; '
                         'use rank mode for targeted high coordinates')
    owners = native_owners_to(root)
    last, record = 2, 0
    events = []
    first_by_width = {}
    for p in (3, 5):
        if p > end:
            break
        g = p - last
        if g not in first_by_width:
            first_by_width[g] = {'gap': g, 'p1': last, 'p2': p}
        if g > record:
            record = g
            events.append({'rank': len(events) + 1, 'p1': last, 'p2': p, 'gap': g})
        last = p
    stopK = end // 30 + 1
    for K0 in range(0, stopK, tile_wheels):
        buf = omc_window(K0, min(tile_wheels, stopK - K0), owners)
        for p in iter_survivors(K0, buf):
            if p <= 5 or p > end:
                continue
            gap = p - last
            if gap not in first_by_width:
                first_by_width[gap] = {'gap': gap, 'p1': last, 'p2': p}
            if gap > record:
                record = gap
                events.append({'rank': len(events) + 1, 'p1': last,
                               'p2': p, 'gap': gap})
            last = p
    save_csv(outdir / 'exact_local_first_occurrence_records.csv', events)
    save_csv(outdir / 'exact_first_occurrences_by_width.csv',
             [first_by_width[g] for g in sorted(first_by_width)])
    return events


def open_prefix(buf: bytearray) -> list[int]:
    prefix = [0]
    for x in buf:
        prefix.append(prefix[-1] + ((~x) & 255).bit_count())
    return prefix


def open_leq(n: int, K0: int, buf: bytearray, prefix: list[int]) -> int:
    k, r = divmod(n, 30)
    i = k - K0
    if i < 0:
        return 0
    if i >= len(buf):
        return prefix[-1]
    return prefix[i] + (((~buf[i]) & 255 & LE[r]).bit_count())


def rank_phases(start: int, end: int, target_gap: int, qcutoff: int,
                tile_wheels: int, top: int, anchor_max_prime: int,
                outdir: Path, audit_top: int = 0) -> list[dict]:
    """Prior-to-next-prime D_q score: open slots in (p,p+target_gap]."""
    if start < 7 or end < start or target_gap < 2 or target_gap % 2:
        raise ValueError('rank requires start>=7, end>=start and even gap>=2')
    owners = native_owners_to(qcutoff)
    anchor = primorial_anchor(anchor_max_prime, owners)
    kstart, kend = start // 30, end // 30 + 1
    halo = (target_gap + 29) // 30 + 2
    heap = []
    nkept = max(top * 10, top)
    seen = 0
    for K0 in range(kstart, kend, tile_wheels):
        core = min(tile_wheels, kend - K0)
        buf = omc_window(K0, core + halo, owners)
        pre = open_prefix(buf)
        for p in iter_survivors(K0, buf[:core]):
            if p < start or p > end:
                continue
            seen += 1
            Dq = open_leq(p + target_gap, K0, buf, pre) - open_leq(p, K0, buf, pre)
            item = (-Dq, -p, p, Dq)
            if len(heap) < nkept:
                heapq.heappush(heap, item)
            elif item[:2] > heap[0][:2]:
                heapq.heapreplace(heap, item)
    ranked = sorted(heap, key=lambda x: (x[3], x[2]))
    out = []
    # Keep diverse corridors, not 20 nearly-identical primes from one window.
    separation = max(30, target_gap // 3)
    for _, _, p, Dq in ranked:
        if any(abs(p - row['candidate_p']) < separation for row in out):
            continue
        c = squarorial_coords(p, anchor)
        out.append({'candidate_p': p, 'prior_window_gap': target_gap,
                    'open_odd_slots_Dq': Dq, 'closed_slots_at_cutoff': target_gap // 2 - Dq,
                    'owner_cutoff': qcutoff, 'primorial_W': anchor,
                    'squarorial_S': c['S'], 'S_block_Y': c['square_block_Y'],
                    'W_copy_J': c['primorial_copy_J'], 'phase_residue_a': c['residue_a'],
                    'prime_endpoints_certified': False,
                    'first_occurrence_certified': False})
        if len(out) >= top:
            break
    save_csv(outdir / 'phase_ranked_candidates.csv', out)
    audit = audit_ranked_lpf_gpf(out, owners, qcutoff, target_gap, audit_top, outdir)
    meta = {'mode': 'rank', 'start': str(start), 'end': str(end),
            'owner_cutoff': qcutoff, 'owners_used': len(owners),
            'candidate_starts_scored': seen, 'target_gap': target_gap,
            'anchor_W': str(anchor), 'anchor_S': str(anchor*anchor),
            'bounded_lpf_gpf_audit': audit,
            'interpretation': 'Dq=0 gives a certified all-composite window if p is prime; '
               'Dq>0 is an unresolved ranking score. Neither proves first occurrence.'}
    (outdir / 'run_summary.json').write_text(json.dumps(meta, indent=2) + '\n')
    return out



def bounded_lpf_gpf(n: int, owners: list[int], cutoff: int) -> dict:
    """Exact LPF/GPF whenever a bounded owner peel finishes.

    If the residual cofactor is < (cutoff+1)^2 after processing EVERY
    prime <=cutoff, it is prime: a composite residual would have a prime
    divisor <= its square root <=cutoff. Otherwise retain unresolved mass.

    GPF is reported only when the entire factorization is certified by
    this elementary bounded argument. No probabilistic primality tests.
    """
    if n < 2:
        raise ValueError('factorization requires n>=2')
    rem = n
    factors = []
    for q in owners:
        if q > cutoff or q*q > rem:
            break
        if rem % q == 0:
            exponent = 0
            while rem % q == 0:
                exponent += 1
                rem //= q
            factors.append((q, exponent))
        if rem == 1:
            break
    resolved = rem == 1 or rem < (cutoff + 1)**2
    if rem > 1 and resolved:
        factors.append((rem, 1))
    known_lpf = factors[0][0] if factors else None
    if not resolved:
        return {'n': n, 'lpf_known': known_lpf, 'gpf_exact': None,
                'gpf_band_m': None, 'remaining_cofactor': rem,
                'prime_status': 'unresolved', 'R': None, 'S': None, 'C': None,
                'P_k': None, 'SQ_j': None, 'C_l': None,
                'factorization': '*'.join(f'{q}^{e}' for q,e in factors),
                'fully_factored': False}
    gp = factors[-1][0]
    R = S = C = 1
    pk = sj = cl = 0
    for prime, e in factors:
        if e == 1:
            R *= prime
            pk += 1
        elif e % 2 == 0:
            S *= prime**(e//2)
            sj += 1
        else:
            C *= prime
            cl += 1
            if e > 3:
                S *= prime**((e-3)//2)
                sj += 1
    assert R*S*S*C*C*C == n
    return {'n': n, 'lpf_known': factors[0][0], 'gpf_exact': gp,
            'gpf_band_m': n//gp, 'remaining_cofactor': 1,
            'prime_status': 'prime' if len(factors)==1 and factors[0][1]==1 else 'composite',
            'R': R, 'S': S, 'C': C, 'P_k': pk, 'SQ_j': sj,
            'C_l': cl, 'factorization': '*'.join(f'{q}^{e}' for q,e in factors),
            'fully_factored': True}


def audit_ranked_lpf_gpf(rows: list[dict], owners: list[int], cutoff: int,
                          target_gap: int, max_candidates: int, outdir: Path) -> dict:
    """Audit odd slots in best candidate corridors using exact bounded factors.

    This runs only AFTER OMC shortlist selection; it does not impact the
    bitwise hot path. Strongly recommended only for small audit-top values.
    """
    if max_candidates <= 0:
        return {'audited_corridors': 0}
    export = []
    stats = []
    for row in rows[:max_candidates]:
        p = row['candidate_p']
        c = {'candidate_p': p, 'closed_odd_slots': 0,
             'open_unresolved_slots': 0, 'exact_gpf_slots': 0,
             'partial_lpf_slots': 0}
        for n in range(p+2, p+target_gap+1, 2):
            rec = bounded_lpf_gpf(n, owners, cutoff)
            if rec['prime_status'] == 'composite':
                c['closed_odd_slots'] += 1
            elif rec['lpf_known'] is not None:
                c['closed_odd_slots'] += 1
                c['partial_lpf_slots'] += 1
            else:
                c['open_unresolved_slots'] += 1
            if rec['gpf_exact'] is not None and rec['prime_status']=='composite':
                c['exact_gpf_slots'] += 1
            rec['candidate_p'] = p
            export.append(rec)
        # Some open slots may be primes; the source p itself is not certified.
        assert c['closed_odd_slots'] + c['open_unresolved_slots'] == target_gap//2
        # Dq counts proper-owner-unstruck, which are exactly the slots with no
        # known small prime divisor. This equality is a vital bridge audit.
        assert c['open_unresolved_slots'] == row['open_odd_slots_Dq'], (c, row)
        stats.append(c)
    save_csv(outdir/'lpf_gpf_bounded_ledger.csv', export)
    save_csv(outdir/'lpf_gpf_bounded_summary.csv', stats)
    return {'audited_corridors': len(stats), 'bounded_owner_cutoff': cutoff,
            'exact_gpf_slots': sum(x['exact_gpf_slots'] for x in stats),
            'partial_lpf_slots': sum(x['partial_lpf_slots'] for x in stats),
            'unresolved_slots': sum(x['open_unresolved_slots'] for x in stats)}

def save_csv(path: Path, rows: list[dict]) -> None:
    if not rows:
        path.write_text('')
        return
    with path.open('w', newline='', encoding='utf-8') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def main():
    ap = argparse.ArgumentParser(description='5UP OMC/MUR squarorial-aware gap locator')
    ap.add_argument('--mode', choices=['records', 'rank'], default='records')
    ap.add_argument('--end', type=int, default=200000)
    ap.add_argument('--start', type=int, default=1000000)
    ap.add_argument('--target-gap', type=int, default=1854)
    ap.add_argument('--owner-cutoff', type=int, default=97)
    ap.add_argument('--anchor-max-prime', type=int, default=7)
    ap.add_argument('--tile-wheels', type=int, default=20000)
    ap.add_argument('--top', type=int, default=20)
    ap.add_argument('--audit-top', type=int, default=0, help='optionally audit top N corridors with bounded LPF/GPF ledger (slower)')
    ap.add_argument('--output-dir', type=Path, default=Path('5up_omc_gap_results'))
    args = ap.parse_args()
    if args.tile_wheels < 1 or args.top < 1:
        ap.error('tile-wheels and top must be positive')
    args.output_dir.mkdir(parents=True, exist_ok=True)
    if args.mode == 'records':
        rows = scan_exact_records(args.end, args.tile_wheels, args.output_dir)
        print(f'Exact maximal-gap first occurrences in [2,{args.end:,}]: {len(rows)} records')
        for x in rows:
            print(f"#{x['rank']:02d}  {x['p1']} -> {x['p2']}  gap={x['gap']}")
    else:
        rows = rank_phases(args.start, args.end, args.target_gap,
                           args.owner_cutoff, args.tile_wheels, args.top,
                           args.anchor_max_prime, args.output_dir, args.audit_top)
        print(f'Ranked {len(rows)} phase candidates; provisional (not certified records).')
        for r in rows:
            print(f"p={r['candidate_p']}, D_q={r['open_odd_slots_Dq']}, "
                  f"phase={r['W_copy_J']}*W+{r['phase_residue_a']} (inside S=W²)")

if __name__ == '__main__':
    main()
