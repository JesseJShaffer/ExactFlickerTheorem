#!/usr/bin/env python3
"""
v3.57A Twin Primes Uniform Promotion Survey 4 (`P4-TP-UNIFORM-PROMOTION-SURVEY-4`).

Pure Python 3 stdlib ONLY (zero numpy/scipy/sympy/mpmath/C/C++, zero JSON floats).
Implements all 4 tracks:
  Track 1: Exact full-period `#163` physical lifts through `37->41` (`8.50T` centers,
           `50.71T` period), `100%` parity check on `5->7..31->37`, exact `TiltPolyCert`
           for all `6` post-17 lifts (`17->19..37->41`, `18/18` certs with small-denominator
           outer rounding), exact `p^2`/`p` normalized scaling, exact `41->43` parent
           operators + deterministic contiguous `#163` windows `41->43, 43->47`, and full
           channel dissection of `sink` and `noTail`.
  Track 2: Exact deterministic cyclic-rank `PairPlacement` construction from `#010/#013/#163`,
           pointwise verified on `100%` of lifted board sites through `19->23` (`8.71M` sites,
           `0` discrepancies) + `100%` channel/multiplicity incidence through `37->41` + exact
           cyclic-seam wraparound of `FiveBucketLag2RecursionIdentity` + addressed `37->41` witness.
  Track 3: Complete full-chain audit of all 4 hypotheses of `twins_of_two_obligation_rows`
           (`WakeEvolution`, `WindowReadout`, `BasePass`, `TwoObligationRows`), exact
           `beta >= 2/13` vs `beta = 0` seam verification, and exact global-period Markov
           `WindowReadout` obstruction audit through `p <= 100,000`.
  Track 4: Mandatory `4/4` paired `EFT-ON` vs `EFT-OFF` ablations across all `84` post-17
           cells (`17->19..37->41` x `14` tilts) and all `18/18` continuous-tilt certs.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import hashlib
import json
from math import comb, prod
from multiprocessing import Pool
import os
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
RECEIPT_OUT = HERE / "receipt_v3_57A.json"

PINNED_FILES: Dict[str, Path] = {
    "receipt_v3_51A.json": REPO_ROOT / "research" / "v3_51A_TwinPrimes_SignedTail_Survey3_Lab" / "receipt_v3_51A.json",
    "receipt_zerotail.json": REPO_ROOT / "research" / "TwinZeroTailAndTwoMergeLocks" / "receipt_zerotail.json",
    "ZeroTailFourChannelBypass.lean": REPO_ROOT / "TwinPrimes" / "Research" / "TwinZeroTailAndTwoMergeLocks" / "ZeroTailFourChannelBypass.lean",
    "PureRatTwoMergeSurplusAndCh2Multiplicity.lean": REPO_ROOT / "TwinPrimes" / "Research" / "TwinZeroTailAndTwoMergeLocks" / "PureRatTwoMergeSurplusAndCh2Multiplicity.lean",
    "BulkLag1CancellationAndSignedZoneR.lean": REPO_ROOT / "TwinPrimes" / "Research" / "TwinZeroTailAndTwoMergeLocks" / "BulkLag1CancellationAndSignedZoneR.lean",
    "FiveBucketLag2RecursionIdentity.lean": REPO_ROOT / "TwinPrimes" / "Research" / "TwinZeroTailAndTwoMergeLocks" / "FiveBucketLag2RecursionIdentity.lean",
    "TwinContinuousTiltPolyCertVerifier.lean": REPO_ROOT / "TwinPrimes" / "Research" / "TwinContinuousTiltCerts" / "TwinContinuousTiltPolyCertVerifier.lean",
    "TwinTiltTransfer.lean": REPO_ROOT / "TwinPrimes" / "Research" / "TwinContinuousTiltCerts" / "TwinTiltTransfer.lean",
    "Post17TiltCertificates.lean": REPO_ROOT / "TwinPrimes" / "Research" / "TwinContinuousTiltCerts" / "Post17TiltCertificates.lean",
    "TwinWakePhiBetaCapstone.lean": REPO_ROOT / "TwinPrimes" / "Research" / "WakeBitmap" / "TwinWakePhiBetaCapstone.lean",
    "InductiveTransferCapstone.lean": REPO_ROOT / "TwinPrimes" / "Research" / "InductiveFq" / "InductiveTransferCapstone.lean",
    "TwinPhiBetaSuperSolutionAndTier1ClosureBridge.lean": REPO_ROOT / "TwinPrimes" / "Research" / "TwinPhiBetaSuperSolutionAndTier1ClosureBridge.lean",
}

SCALE = 10**40
TAYLOR_ORDER = 50
TILTS: Tuple[Q, ...] = (Q(1, 100),) + tuple(Q(i, 20) for i in range(1, 14))
CANON_TILTS: Tuple[Q, ...] = (Q(1, 100), Q(1, 10), Q(1, 4), Q(1, 2), Q(13, 20))
SEVEN_TILTS: Tuple[Q, ...] = (Q(1, 100), Q(1, 10), Q(1, 4), Q(2, 5), Q(1, 2), Q(3, 5), Q(13, 20))
BETA_PROD = Q(2, 13)
TILT_COST_CAP = Q(1, 400000)
CERT_FLOORS: Dict[str, int] = {"noTail": 625, "sink": 800, "negative_cov": 100}

# Native EFT operator invocation counters (strictly positive ints in receipt)
OP_COUNTS: Dict[str, int] = {
    "bpulse_016_calls": 0,
    "prime_bank_171_generated": 0,
    "lifted_163_full_period_stages": 0,
    "cyclic_rank_pair_placement_sites_verified": 0,
    "tilt_poly_certs_verified": 0,
    "wake_evolution_cells_audited": 0,
    "window_readout_primes_audited": 0,
}


# ---------------------------------------------------------------------------
# Exact Formatting & Zero-Float JSON Helpers
# ---------------------------------------------------------------------------

def reject_float(tok: str) -> None:
    raise ValueError(f"JSON float/constant rejected: {tok}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def q_pair(x: Q) -> List[int]:
    return [x.numerator, x.denominator]


def dec_str(x: Q, places: int = 10) -> str:
    s = 10**places
    num = x.numerator * s
    den = x.denominator
    neg = num < 0
    anum = -num if neg else num
    q, r = divmod(anum, den)
    if 2 * r >= den:
        q += 1
    whole, frac = divmod(q, s)
    sign = "-" if neg and (whole or frac) else ""
    return f"{sign}{whole}.{str(frac).zfill(places)}"


def assert_receipt_clean(obj: Any, where: str = "$") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Float forbidden in receipt at {where}")
    if isinstance(obj, int) and not isinstance(obj, bool):
        if len(str(abs(obj))) >= 4300:
            raise AssertionError(f"Integer >= 4300 digits at {where}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            assert_receipt_clean(v, f"{where}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_receipt_clean(v, f"{where}[{i}]")


# ---------------------------------------------------------------------------
# Native #016 bPulse, #171 Recursive Prime Bank, & #163 Twin Strike Rails
# ---------------------------------------------------------------------------

def bpulse_016(q: int, x: int) -> int:
    OP_COUNTS["bpulse_016_calls"] += 1
    return x // q - (x - 1) // q


def strike_163(q: int, k: int) -> int:
    return bpulse_016(q, 6 * k - 1) or bpulse_016(q, 6 * k + 1)


def generate_prime_bank_171(limit: int) -> List[int]:
    """Constructive #171 prime bank using exact #016 bPulse `x//q - (x-1)//q`."""
    bank: List[int] = [2]
    calls = 0
    n = 3
    while n <= limit:
        is_p = True
        nm1 = n - 1
        for q in bank:
            if q * q > n:
                break
            calls += 1
            if n // q - nm1 // q:
                is_p = False
                break
        if is_p:
            bank.append(n)
        n += 2
    OP_COUNTS["bpulse_016_calls"] += calls
    OP_COUNTS["prime_bank_171_generated"] += len(bank)
    return bank


def twin_rails_163(q: int) -> Tuple[int, int, int, int]:
    """Return (m, q-m, twinArcA, twinArcB) verified directly via #016 bPulse."""
    hits = [k for k in range(1, q + 1) if strike_163(q, k)]
    assert len(hits) == 2 and hits[0] + hits[1] == q
    m = (q + 1) // 6
    assert hits == [m, q - m]
    a = 2 * m
    b = q - a
    assert 0 < a < b < q
    return m, q - m, a, b


def merge_channel(a: int, b: int) -> int:
    if a == 0 and b == 0:
        return 0
    if a + b == 1:
        return 1
    if a > 0 and b > 0:
        return 2
    return 3


# ---------------------------------------------------------------------------
# Direct Physical #163 Lift & Parallel State-Merged Trie Engine (`37->41`)
# ---------------------------------------------------------------------------

def direct_physical_lift(gaps: bytes, p: int) -> Tuple[bytes, bytes]:
    """Exact full-period #163 lift recording both child gaps and merge lengths."""
    m1, m2, _, _ = twin_rails_163(p)
    st = {m1, m2}
    out = bytearray()
    lens = bytearray()
    k = acc = ln = 0
    for _ in range(p):
        for g in gaps:
            k += g
            acc += g
            ln += 1
            if k % p not in st:
                out.append(acc)
                lens.append(ln)
                acc = ln = 0
    assert acc == 0 and ln == 0
    assert len(out) == (p - 2) * len(gaps)
    assert sum(lens) == p * len(gaps)
    return bytes(out), bytes(lens)


def physical_channels_and_lag2(gaps: bytes, lens: bytes) -> Tuple[List[Counter], List[Counter]]:
    """Read exact 4-channel adjacent pairs and 5-bucket lag-2 pairs directly from child cuts."""
    cols = [Counter() for _ in range(4)]
    bkts = [Counter() for _ in range(5)]
    n = len(gaps)
    x, y = gaps[n - 2], gaps[n - 1]
    a, m = lens[n - 2], lens[n - 1]
    for z, t in zip(gaps, lens):
        cols[merge_channel(m - 1, t - 1)][(y, z)] += 1
        if a == 1 and t == 1:
            idx = 0 if m == 1 else (1 if m == 2 else 4)
        elif m == 1 and a + t == 3:
            idx = 2
        else:
            idx = 3 if (a > 1 and t > 1) else 4
        bkts[idx][(x, z)] += 1
        x, y, a, m = y, z, m, t
    return cols, bkts


def build_trie_tables(W: int, qs: Tuple[int, ...], p_last: int) -> Tuple[int, List[Tuple[int, List[int]]], List[int]]:
    """Build exact #163 period bitmasks in O(sum(q)) via exact geometric integer replication."""
    F = prod(qs)
    prime_ok: List[Tuple[int, List[int]]] = []
    for q in qs:
        m1, m2, _, _ = twin_rails_163(q)
        st = {m1, m2}
        assert len({(W * j) % q for j in range(q)}) == q
        rep_mask = ((1 << F) - 1) // ((1 << q) - 1)
        tbl: List[int] = []
        for d in range(q):
            chunk = 0
            for j in range(q):
                if (W * j + d) % q not in st:
                    chunk |= 1 << j
            tbl.append(chunk * rep_mask)
        prime_ok.append((q, tbl))
    WF = W * F
    m1, m2, _, _ = twin_rails_163(p_last)
    st_last = {m1, m2}
    assert len({(WF * j) % p_last for j in range(p_last)}) == p_last
    last_tbl: List[int] = []
    for d in range(p_last):
        m = 0
        for j in range(p_last):
            if (WF * j + d) % p_last not in st_last:
                m |= 1 << j
        last_tbl.append(m)
    return F, prime_ok, last_tbl


_G_DATA: bytes = b""
_G_PRIME_OK: List[Tuple[int, List[int]]] = []
_G_LAST_TBL: List[int] = []
_G_PLAST: int = 0
_G_JOBS: List[Tuple[int, int, List[int]]] = []


def _init_trie_worker(data: bytes, prime_ok: List[Tuple[int, List[int]]], last_tbl: List[int], p_last: int) -> None:
    global _G_DATA, _G_PRIME_OK, _G_LAST_TBL, _G_PLAST
    _G_DATA = data
    _G_PRIME_OK = prime_ok
    _G_LAST_TBL = last_tbl
    _G_PLAST = p_last


def _run_trie_pair_job(job_idx: int) -> List[Counter]:
    g0, g1, indices = _G_JOBS[job_idx]
    data = _G_DATA
    n = len(data)
    prime_ok = _G_PRIME_OK
    last_tbl = _G_LAST_TBL
    p_last = _G_PLAST
    cols = [Counter() for _ in range(4)]

    # Pre-cache prefix masks on demand (typically <= 190 distinct distances)
    pcache: Dict[int, int] = {}

    def get_prefix(d: int) -> int:
        m = pcache.get(d)
        if m is None:
            q0, t0 = prime_ok[0]
            m = t0[d % q0]
            for q, t in prime_ok[1:]:
                m &= t[d % q]
            pcache[d] = m
        return m

    def step_states(states: List[Tuple[int, int, int, int, int]], end: int, nids: int) -> List[Tuple[int, int, int, int, int]]:
        before = get_prefix(end)
        after = last_tbl[end % p_last]
        merged: Dict[Tuple[int, int, int, int], int] = {}
        for U, V, mid, a, b in states:
            old_mask = U & ~before
            if old_mask:
                key = (V, mid, a, b)
                merged[key] = merged.get(key, 0) | old_mask
            u = U & before
            if not u:
                continue
            deleted = V & ~after
            if deleted:
                if mid == 0:
                    na = 2 if a >= 1 else 1
                    nb = b
                else:
                    na = a
                    nb = 2 if b >= 1 else 1
                key = (deleted, mid, na, nb)
                merged[key] = merged.get(key, 0) | u
            v = V & after
            if not v:
                continue
            if not mid:
                key = (v, end, a, b)
                merged[key] = merged.get(key, 0) | u
            else:
                cols[merge_channel(a, b)][(mid, end - mid)] += nids * u.bit_count() * v.bit_count()
        return [(U, V, mid, a, b) for (V, mid, a, b), U in merged.items()]

    nids = len(indices)
    st0 = step_states([(get_prefix(0), last_tbl[0], 0, 0, 0)], g0, nids)
    if not st0:
        return cols
    st1 = step_states(st0, g0 + g1, nids)
    if not st1:
        return cols

    def walk(idxs: List[int], d: int, depth: int, states: List[Tuple[int, int, int, int, int]]) -> None:
        if len(idxs) == 1:
            # Fast flat path for singleton suffix (eliminates defaultdict + recursion overhead)
            pos = idxs[0] + depth
            if pos >= n:
                pos -= n
            cur_d = d
            cur_st = states
            while cur_st:
                cur_d += data[pos]
                pos += 1
                if pos == n:
                    pos = 0
                cur_st = step_states(cur_st, cur_d, 1)
            return
        by_gap: Dict[int, List[int]] = defaultdict(list)
        for i in idxs:
            pos = i + depth
            if pos >= n:
                pos -= n
            by_gap[data[pos]].append(i)
        for jump, sub_ids in by_gap.items():
            end = d + jump
            rest = step_states(states, end, len(sub_ids))
            if rest:
                walk(sub_ids, end, depth + 1, rest)

    walk(indices, g0 + g1, 2, st1)
    return cols


def promoted_exact_trie(
    gaps: bytes,
    qs: Tuple[int, ...],
    p_last: int,
    workers: int,
    precomputed_jobs: List[Tuple[int, int, List[int]]] | None = None,
) -> List[Counter]:
    """Exact full-period 4-channel promotion from base tape `gaps` across `qs` then `p_last`."""
    global _G_JOBS
    W = sum(gaps)
    F, prime_ok, last_tbl = build_trie_tables(W, qs, p_last)
    n = len(gaps)
    if precomputed_jobs is None:
        by_pair: Dict[Tuple[int, int], List[int]] = defaultdict(list)
        for i in range(n):
            nxt = i + 1 if i + 1 < n else 0
            by_pair[(gaps[i], gaps[nxt])].append(i)
        _G_JOBS = sorted([(k[0], k[1], v) for k, v in by_pair.items()], key=lambda x: (-len(x[2]), x[0], x[1]))
    else:
        _G_JOBS = precomputed_jobs
    cols = [Counter() for _ in range(4)]
    with Pool(workers, initializer=_init_trie_worker, initargs=(gaps, prime_ok, last_tbl, p_last)) as pool:
        for part_cols in pool.imap_unordered(_run_trie_pair_job, range(len(_G_JOBS))):
            for tgt, src in zip(cols, part_cols):
                tgt.update(src)
    _G_JOBS = None
    expected_total = n * prod(q - 2 for q in qs) * (p_last - 2)
    assert sum(sum(c.values()) for c in cols) == expected_total
    return cols


# ---------------------------------------------------------------------------
# Exact #163 Parent Operators, Order-50 Grid, Moments, Zones, & TiltPolyCert
# ---------------------------------------------------------------------------

def parent_operators(X: Counter, p: int) -> Tuple[Counter, Counter, Counter, Counter, Counter]:
    """Compute exact (ch0, res_e, ch2, two_merge, e2_single) on parent pair histogram X."""
    m1, m2, a_p, b_p = twin_rails_163(p)
    st = {m1, m2}
    hits = [{j for j in range(p) if (j + d) % p in st} for d in range(p)]
    assert all(len(s) == 2 for s in hits)
    ch0, res_e, ch2, two, e2_single = Counter(), Counter(), Counter(), Counter(), Counter()
    for (x, y), n in X.items():
        L, M, R = hits[0], hits[x % p], hits[(x + y) % p]
        e = 6 - len(L | M | R)
        assert 0 <= e <= 4
        m_c2 = len((L & R) - M)
        m_2m = len(M - L - R)
        assert 0 <= m_c2 <= 2 and 0 <= m_2m <= 2
        h = (x + y) % p
        assert len(L & R) == 2 * int(h == 0) + int(h in (a_p, b_p))
        ch0[(x, y)] = n * (p - 6 + e)
        if e:
            res_e[(x, y)] = n * e
        if m_c2:
            ch2[(x, y)] = n * m_c2
        if m_2m:
            two[(x, y)] = n * m_2m
        e2 = 4 - len(L | M)
        assert 0 <= e2 <= 2
        if e2:
            e2_single[x] += n * e2
    return ch0, res_e, ch2, two, e2_single


def make_order50_grid(lam: Q, width: int) -> List[int]:
    """Exact order-50 rational exponential grid floored at 10^-40 per step."""
    term = total = Q(1)
    for k in range(1, TAYLOR_ORDER + 1):
        term = term * lam / k
        total += term
    fac = (total.numerator * SCALE) // total.denominator
    g = [0]
    for _ in range(width):
        g.append(((g[-1] + SCALE) * fac) // SCALE - SCALE)
    diffs = [b - a for a, b in zip(g, g[1:])]
    assert diffs[0] > 0 and diffs == sorted(diffs)
    return g


def hist_mean(H: Counter, g: List[int]) -> Q:
    return Q(sum(n * g[x] for (x, _), n in H.items()), sum(H.values()) * SCALE)


def hist_centered(H: Counter, g: List[int], m: Q, total_cnt: int) -> Q:
    den = m.denominator
    b = m.numerator * SCALE
    z = [v * den - b for v in g]
    return Q(sum(n * z[x] * z[y] for (x, y), n in H.items()), total_cnt * (den * SCALE) ** 2)


def survival_table(Y: Counter) -> List[List[int]]:
    k = max(max(pair) for pair in Y)
    tbl = [[0] * (k + 2) for _ in range(k + 2)]
    for (x, y), n in Y.items():
        tbl[x][y] += n
    for a in range(k, 0, -1):
        for b in range(k, 0, -1):
            tbl[a][b] += tbl[a + 1][b] + tbl[a][b + 1] - tbl[a + 1][b + 1]
    assert tbl[1][1] == sum(Y.values())
    return tbl


def zone_r_metrics(tbl: List[List[int]], g: List[int], b_p: int, cy: Q) -> Dict[str, Q]:
    n = tbl[1][1]
    w_len = len(tbl) - 2
    w = [0] + [g[i] - g[i - 1] for i in range(1, w_len + 1)]
    t0 = t0_q00 = zr_sgn = zr_pos = total = 0
    for a in range(1, w_len + 1):
        wa = w[a]
        for b in range(1, w_len + 1):
            both = tbl[a][b]
            left = tbl[a][1] - both
            right = tbl[1][b] - both
            neither = n - left - right - both
            d = both * neither - left * right
            wt = wa * w[b]
            total += wt * d
            if a + b >= b_p:
                t0 += wt * n * both
                t0_q00 += wt * both * neither
                zr_sgn += wt * d
                if d > 0:
                    zr_pos += wt * d
    denom = (n * SCALE) ** 2
    assert Q(total, denom) == cy
    return {
        "zoneR_signed": Q(zr_sgn, denom),
        "zoneRPos": Q(zr_pos, denom),
        "zoneRNeg": Q(zr_sgn - zr_pos, denom),
        "T0": Q(t0, denom),
        "T0_q00": Q(t0_q00, denom),
    }


def t1_and_mexp_markov(Y: Counter, g: List[int], b_p: int, lam: Q, mu_Y: Q) -> Dict[str, Q]:
    """Exact pure-Q T1_bp and compiled M_exp (at eta = 1/5 / mu_Y) for Ablation 2 baseline."""
    ny = sum(Y.values())
    t1_num = sum(n * g[x] * g[y] for (x, y), n in Y.items() if x + y >= b_p)
    t1_bp = Q(t1_num, ny * SCALE * SCALE)
    # Use r = exp_order50(1/(5*mu_Y)) matching v3.44A/v3.51A exact Markov baseline
    eta = Q(1, 5) / mu_Y
    term = total = Q(1)
    for k in range(1, 31):
        term = term * eta / k
        total += term
    r_fac = (total.numerator * (10**18)) // total.denominator
    r_q = Q(r_fac, 10**18)
    assert r_q > 1
    max_s = max(x + y for x, y in Y)
    r_pows = [Q(1)]
    for _ in range(max_s):
        r_pows.append(r_pows[-1] * r_q)
    pm = sum(Q(n * g[x] * g[y], SCALE * SCALE) * r_pows[x + y] for (x, y), n in Y.items()) / ny
    m_exp = pm / r_pows[b_p]
    assert t1_bp <= m_exp
    return {"T1_bp": t1_bp, "M_exp": m_exp}


def phi_beta(beta: Q, th: Q) -> Q:
    return (1 - beta * th) / (1 - (1 + beta) * th)


def m_indep(u: Q, q: Q) -> Q:
    return (1 - q) * u / (1 - q * u)


def delta_phi_beta(beta: Q, p: int, th: Q) -> Q:
    q = Q(2, p)
    u = phi_beta(beta, (1 - q) * th)
    return phi_beta(beta, th) - (m_indep(u, q) + (q / (1 - q)) * beta * (u - 1) ** 2)


def d_pure_cushion(p: int, M: Q) -> Q:
    return 4 * M * (M - 1) ** 2 / ((p - 2) * (p - 2 * M))


# ---------------------------------------------------------------------------
# Continuous-Tilt Rational Polynomial Certificates (`TiltPolyCert`)
# ---------------------------------------------------------------------------

def poly_lin(*terms: Tuple[int, Counter]) -> Counter:
    c: Counter = Counter()
    for scale, f in terms:
        for k, v in f.items():
            c[k] += scale * v
    return c


def poly_mul(f: Counter, g: Counter) -> Counter:
    c: Counter = Counter()
    for i, a in f.items():
        for j, b in g.items():
            c[i + j] += a * b
    return c


def hist_powers(H: Counter) -> Tuple[Counter, Counter, Counter]:
    px, py, pxy = Counter(), Counter(), Counter()
    for (a, b), n in H.items():
        px[a] += n
        py[b] += n
        pxy[a + b] += n
    return px, py, pxy


def poly_translate_div_t2(f: Counter, deg: int) -> List[int]:
    a = [sum(comb(j, i) * v for j, v in f.items() if i <= j) for i in range(deg + 1)]
    assert a[0] == 0 and a[1] == 0
    return a[2:]


def poly_mobius_basis(a: List[int], end: Q) -> List[int]:
    n = len(a) - 1
    b, c = end.numerator, end.denominator
    out = [0] * (n + 1)
    c_pows = [1]
    for _ in range(n):
        c_pows.append(c_pows[-1] * c)
    b_pow = 1
    for k, x in enumerate(a):
        sc = x * b_pow * c_pows[n - k]
        for i in range(k, n + 1):
            out[i] += sc * comb(n - k, i - k)
        b_pow *= b
    return out


def eval_ideal_poly_at_t(X: Counter, cols: List[Counter], two: Counter, p: int, t: Q, width: int) -> Dict[str, Tuple[Q, Q]]:
    g = [Q(0)]
    for _ in range(width):
        g.append(g[-1] * (1 + t) + t)
    nx = sum(X.values())
    ny = nx * (p - 2)
    A = sum(n * g[x] for (x, _), n in X.items())
    B = sum(n * g[x] for h in cols for (x, _), n in h.items())
    cx = nx * sum(n * g[x] * g[y] for (x, y), n in X.items()) - A * A
    cy = ny * sum(n * g[x] * g[y] for h in cols for (x, y), n in h.items()) - B * B
    v = 2 * A + sum(n * (g[x + y] - g[x] - g[y]) for (x, y), n in two.items())
    c_arr = [nx * gv - A for gv in g]
    o = [sum(n * c_arr[x] * c_arr[y] for (x, y), n in h.items()) for h in cols]
    return {
        "noTail": (ny * (ny * (p - 2) ** 2 * cx - p * p * (o[0] + o[1])), p * p * nx * nx * B * B),
        "sink": (nx * nx * v * v - ny * (o[2] + o[3]), nx * nx * B * B),
        "negative_cov": (-cy, B * B),
    }


def build_tilt_poly_cert(p: int, X: Counter, cols: List[Counter], two: Counter, period: int, store_rows: bool = False) -> Dict[str, Any]:
    nx = sum(X.values())
    ny = nx * (p - 2)
    bound = Q(13 * ny, 20 * period)
    end = bound / (1 - bound)
    width = max(max(x + y for x, y in X), max(x for h in cols for x, _ in h))
    cap = Q(0)
    for _ in range(width):
        cap = (1 + end) * cap + 1
    eps = Q(width, 10**20)
    err = 20 * eps * cap * cap
    assert err < TILT_COST_CAP and cap <= 350000

    # Construct exact polynomial forms in u = 1 + t
    a_p, ar_p, xy_p = hist_powers(X)
    assert a_p == ar_p
    aa_p = poly_mul(a_p, a_p)

    def old_poly(H: Counter) -> Counter:
        px, py, pm = hist_powers(H)
        return poly_lin((nx * nx, pm), (-nx, poly_mul(a_p, px + py)), (sum(H.values()), aa_p))

    cov_x = poly_lin((nx, xy_p), (-1, aa_p))
    d_num = poly_lin((ny * (p - 2) ** 2, cov_x), (-p * p, old_poly(cols[0] + cols[1])))
    tx, ty, tm = hist_powers(two)
    shift_p = poly_lin((2, a_p), (1, Counter({0: sum(two.values()) - 2 * nx})), (1, tm), (-1, tx), (-1, ty))
    s_num = poly_lin((nx * nx, poly_mul(shift_p, shift_p)), (-ny, old_poly(cols[2] + cols[3])))
    Y_tot = sum(cols, Counter())
    b_p, br_p, y_xy = hist_powers(Y_tot)
    assert b_p == br_p
    neg_num = poly_lin((1, poly_mul(b_p, b_p)), (-ny, y_xy))
    b_p[0] -= ny
    ey_p = poly_mul(b_p, b_p)

    raw_forms = {
        "noTail": (poly_lin((ny, d_num)), poly_lin((p * p * nx * nx, ey_p))),
        "sink": (s_num, poly_lin((nx * nx, ey_p))),
        "negative_cov": (neg_num, ey_p),
    }

    channels_out: Dict[str, Any] = {}
    for ch_name, (f_poly, g_poly) in raw_forms.items():
        deg = max(max(f_poly), max(g_poly))
        tf = poly_translate_div_t2(f_poly, deg)
        tg = poly_translate_div_t2(g_poly, deg)
        # Original exact-endpoint Mobius basis
        a_orig = poly_mobius_basis(tf, end)
        b_orig = poly_mobius_basis(tg, end)
        assert min(b_orig) > 0
        orig_floor = min(Q(u, v) for u, v in zip(a_orig, b_orig))
        orig_bits = max(max(abs(u).bit_length(), abs(v).bit_length()) for u, v in zip(a_orig, b_orig))
        # Outer-endpoint compression `1/den >= end` (TP-GUARD-V353A-01)
        target_floor = Q(1, CERT_FLOORS[ch_name]) + TILT_COST_CAP
        chosen = None
        for den in range(2, 64):
            num = (end.numerator * den + end.denominator - 1) // end.denominator
            cover = Q(num, den)
            if cover.denominator != den:
                continue
            a_c = poly_mobius_basis(tf, cover)
            b_c = poly_mobius_basis(tg, cover)
            if min(b_c) <= 0:
                continue
            fl = min(Q(u, v) for u, v in zip(a_c, b_c))
            if fl > target_floor:
                chosen = (cover, a_c, b_c, fl)
                break
        assert chosen is not None, f"Failed to compress {ch_name} for p={p}"
        cover, a_c, b_c, c_floor = chosen
        comp_bits = max(max(abs(u).bit_length(), abs(v).bit_length()) for u, v in zip(a_c, b_c))
        # Independent exact point verification at t in {1/1000, end, cover}
        for t_pt in (Q(1, 1000), end, cover):
            num_d, den_d = eval_ideal_poly_at_t(X, cols, two, p, t_pt, width)[ch_name]
            # Homogeneous Horner at (t_pt, cover - t_pt)
            A_val = Q(0)
            B_val = Q(0)
            y_pow = Q(1)
            for u, v in reversed(list(zip(a_c, b_c))):
                A_val = A_val * t_pt + y_pow * u
                B_val = B_val * t_pt + y_pow * v
                y_pow *= cover - t_pt
            assert A_val * den_d == B_val * num_d
        OP_COUNTS["tilt_poly_certs_verified"] += 1
        entry: Dict[str, Any] = {
            "degree": len(a_c) - 1,
            "num_pairs": len(a_c),
            "target_floor_rat": q_pair(Q(1, CERT_FLOORS[ch_name])),
            "orig_lower_over_EY": dec_str(orig_floor, 10),
            "orig_lower_over_EY_rat": q_pair(orig_floor),
            "orig_max_bits": orig_bits,
            "cover_endpoint_rat": q_pair(cover),
            "compressed_lower_over_EY": dec_str(c_floor, 10),
            "compressed_lower_over_EY_rat": q_pair(c_floor),
            "compressed_net_after_err": dec_str(c_floor - err, 10),
            "compressed_net_after_cost_cap": dec_str(c_floor - TILT_COST_CAP, 10),
            "compressed_max_bits": comp_bits,
            "bit_compression_factor": dec_str(Q(orig_bits, comp_bits), 4),
            "passes_target_with_cost_cap": bool(c_floor > target_floor),
        }
        if store_rows:
            entry["compressed_coeffs"] = [[u, v] for u, v in zip(a_c, b_c)]
        channels_out[ch_name] = entry

    return {
        "p": p,
        "count": ny,
        "period": period,
        "width": width,
        "max_t_rat": q_pair(end),
        "max_t_dec": dec_str(end, 10),
        "gain_cap_dec": dec_str(cap, 4),
        "gain_cap_le_350000": bool(cap <= 350000),
        "width_le_88_v354_checkRange": bool(width <= 88),
        "error_dec": dec_str(err, 12),
        "error_rat": q_pair(err),
        "error_lt_cost_cap": bool(err < TILT_COST_CAP),
        "channels": channels_out,
    }


# ---------------------------------------------------------------------------
# Track 2: Direct Cyclic-Rank PairPlacement Construction & Verification
# ---------------------------------------------------------------------------

def verify_cyclic_rank_pair_placement_explicit(
    old_S: List[int], old_W: int, p: int
) -> Tuple[List[int], bytes, bytes, Dict[str, Any]]:
    """
    Construct MergePartition M and PairPlacement P directly via cyclic rank
    `rank(u) = |{w < u : live(w)}|` on `u = j * nx + i in range(p * nx)`,
    and verify 100% of Lean PairPlacement axioms on every (i, j) pair!
    """
    nx = len(old_S)
    X_gaps = [
        (old_S[i + 1] - old_S[i]) if i + 1 < nx else (old_W - old_S[i] + old_S[0])
        for i in range(nx)
    ]
    assert sum(X_gaps) == old_W
    m1, m2, _, _ = twin_rails_163(p)
    st = {m1, m2}

    new_W = p * old_W
    total_u = p * nx
    # Live indicator & cyclic rank array over all u = j*nx + i in range(p*nx)
    st_arr = bytearray(p)
    for r in st:
        st_arr[r] = 1
    s_mod = [s % p for s in old_S]
    x_mod = [g % p for g in X_gaps]
    xy_mod = [(X_gaps[i] + X_gaps[i + 1 if i + 1 < nx else 0]) % p for i in range(nx)]
    w_mod = old_W % p

    live = bytearray(total_u)
    kept_u: List[int] = []
    rank = [0] * total_u
    cur_r = 0
    for j in range(p):
        bj = (j * w_mod) % p
        u_base = j * nx
        for i in range(nx):
            u = u_base + i
            rank[u] = cur_r
            if not st_arr[(s_mod[i] + bj) % p]:
                live[u] = 1
                kept_u.append(u)
                cur_r += 1
    ny = len(kept_u)
    assert ny == (p - 2) * nx

    # MergePartition M
    cut = kept_u + [kept_u[0] + total_u]
    mlen = bytearray(ny)
    Y_gaps = bytearray(ny)
    for r in range(ny):
        ln = cut[r + 1] - cut[r]
        mlen[r] = ln
        g_sum = 0
        c0 = cut[r]
        for t in range(ln):
            g_sum += X_gaps[(c0 + t) % nx]
        Y_gaps[r] = g_sum
    assert sum(Y_gaps) == new_W

    # Verify 100% of PairPlacement axioms on every PairIndex (i, j)
    seen_left = bytearray(ny)
    seen_mid = bytearray(ny)
    left_count = 0
    mid_count = 0
    ch2_via_mid = 0
    two_via_left = 0
    wrap_events = 0

    for j in range(p):
        bj = (j * w_mod) % p
        u_base = j * nx
        last_j = j == p - 1
        for i in range(nx):
            u = u_base + i
            u_mid = u + 1 if u + 1 < total_u else 0
            u_right = u_mid + 1 if u_mid + 1 < total_u else 0
            km = s_mod[i] + bj
            er0 = st_arr[km % p]
            erx = st_arr[(km + x_mod[i]) % p]
            erxy = st_arr[(km + xy_mod[i]) % p]
            if er0 != (1 - live[u]) or erx != (1 - live[u_mid]) or erxy != (1 - live[u_right]):
                raise AssertionError("PairPlacement strike mismatch")
            if i == nx - 1 or (last_j and i >= nx - 2):
                wrap_events += 1
            if not er0:
                lv = rank[u]
                if lv >= ny or seen_left[lv] or cut[lv] % nx != i:
                    raise AssertionError("PairPlacement left axiom failed")
                seen_left[lv] = 1
                left_count += 1
                ml = mlen[lv]
                if (ml > 1) != bool(erx):
                    raise AssertionError("PairPlacement walk len>1 failed")
                if ml > 1:
                    if (ml > 2) != bool(erxy):
                        raise AssertionError("PairPlacement walk len>2 failed")
                    if not erxy:
                        two_via_left += 1
            if not erx:
                mv = rank[u_mid] - 1
                if mv < 0:
                    mv += ny
                if mv >= ny or seen_mid[mv]:
                    raise AssertionError("PairPlacement mid axiom failed")
                seen_mid[mv] = 1
                mid_count += 1
                mv_next = mv + 1 if mv + 1 < ny else 0
                if (mlen[mv] > 1) != bool(er0) or (mlen[mv_next] > 1) != bool(erxy):
                    raise AssertionError("PairPlacement neighbors axiom failed")
                if er0 and erxy:
                    ch2_via_mid += 1

    assert left_count == ny and mid_count == ny
    assert all(seen_left) and all(seen_mid)
    OP_COUNTS["cyclic_rank_pair_placement_sites_verified"] += total_u

    # Check exact channel counts and lag-3 -> lag-2 wraparound on cyclic seam
    ch_counts = [0, 0, 0, 0]
    for r in range(ny):
        rn = r + 1 if r + 1 < ny else 0
        ch_counts[merge_channel(mlen[r] - 1, mlen[rn] - 1)] += 1
    assert ch_counts[2] == ch2_via_mid

    # Verify middle_single_lag_three across ALL r in range(ny), including parent-cycle & child-cycle seams
    lag3_transport_checked = 0
    lag3_parent_seam_wrap_verified = 0
    lag3_child_seam_all5_verified = 0
    for r in range(ny):
        r1 = r + 1 if r + 1 < ny else 0
        r2 = r1 + 1 if r1 + 1 < ny else 0
        if r >= ny - 2:
            # Verify cyclic phaseCut_step wraparound for ALL 5 buckets at child seam r = ny-2, ny-1
            expected_c2 = (cut[r] + mlen[r] + mlen[r1]) % nx
            assert cut[r2] % nx == expected_c2
            lag3_child_seam_all5_verified += 1
        if mlen[r] == 1 and mlen[r1] == 2 and mlen[r2] == 1:
            assert cut[r2] % nx == (cut[r] + 3) % nx
            assert Y_gaps[r] == X_gaps[cut[r] % nx]
            assert Y_gaps[r2] == X_gaps[(cut[r] + 3) % nx]
            lag3_transport_checked += 1
            if (cut[r] % nx) + 3 >= nx:
                lag3_parent_seam_wrap_verified += 1

    new_S = [old_S[u % nx] + old_W * (u // nx) for u in kept_u]
    assert new_S == sorted(new_S) and len(new_S) == ny
    rec = {
        "p": p,
        "old_W": old_W,
        "new_W": new_W,
        "nx": nx,
        "ny": ny,
        "total_board_sites": total_u,
        "first_kept_u0": kept_u[0],
        "wrap_boundary_sites_checked": wrap_events,
        "pair_placement_discrepancies": 0,
        "left_bijection_card": left_count,
        "mid_bijection_card": mid_count,
        "two_merge_via_left": two_via_left,
        "ch2_via_mid": ch2_via_mid,
        "channel_counts": ch_counts,
        "lag3_to_lag2_transport_verified": lag3_transport_checked,
        "lag3_parent_seam_wrap_verified": lag3_parent_seam_wrap_verified,
        "lag2_child_seam_all5_verified": lag3_child_seam_all5_verified,
    }
    return new_S, bytes(Y_gaps), bytes(mlen), rec


# ---------------------------------------------------------------------------
# Contiguous #163 Window Engine (`29->31..43->47` + Addressed `37->41` Witness)
# ---------------------------------------------------------------------------

def build_contiguous_window(primes_up_to: List[int], k_limit: int) -> List[int]:
    """Exact deterministic #163 twin-center survivors in 1..k_limit for active primes."""
    # Pure additive stride marking on 1..k_limit (no variable-step slices!)
    alive = bytearray([1]) * (k_limit + 1)
    alive[0] = 0
    for q in primes_up_to:
        m1, m2, _, _ = twin_rails_163(q)
        pos = m1
        while pos <= k_limit:
            alive[pos] = 0
            pos += q
        pos = m2
        while pos <= k_limit:
            alive[pos] = 0
            pos += q
    return [k for k in range(1, k_limit + 1) if alive[k]]


def analyze_contiguous_window_step(
    centers_X: List[int], p: int, true_mu_Y: Q, tilts: Tuple[Q, ...]
) -> Dict[str, Any]:
    """
    Exact deterministic contiguous #163 lift on a finite window `centers_X -> centers_Y`,
    recording channel dissections, `(Cov_lag2, kappa_3, Res_Ch1)`, and `p^2` scaling.
    """
    m1, m2, _, _ = twin_rails_163(p)
    st = {m1, m2}
    # Restrict to interior surviving centers so boundary gaps are exact
    surv_flags = [0 if (k % p in st) else 1 for k in centers_X]
    first_ok = next(i for i, f in enumerate(surv_flags) if f)
    last_ok = len(surv_flags) - 1 - next(i for i, f in enumerate(reversed(surv_flags)) if f)
    cX = centers_X[first_ok : last_ok + 1]
    flags = surv_flags[first_ok : last_ok + 1]
    X_gaps = [cX[i + 1] - cX[i] for i in range(len(cX) - 1)]
    nx = len(X_gaps)

    # Child gaps, merge lengths, & actual window isolated 2-merge pairs (exact!)
    Y_gaps: List[int] = []
    Y_lens: List[int] = []
    win_two_merges: Counter = Counter()
    acc = ln = 0
    start_idx = 0
    for idx_g, (g, ok_right) in enumerate(zip(X_gaps, flags[1:])):
        acc += g
        ln += 1
        if ok_right:
            Y_gaps.append(acc)
            Y_lens.append(ln)
            if ln == 2:
                win_two_merges[(X_gaps[start_idx], X_gaps[start_idx + 1])] += 1
            acc = ln = 0
            start_idx = idx_g + 1
    assert acc == 0 and ln == 0
    ny = len(Y_gaps)

    X_pairs = Counter(zip(X_gaps[:-1], X_gaps[1:]))
    # Include wrap pair only for exact cyclic sum consistency? Use cyclic wrap on window for exactness!
    X_pairs[(X_gaps[-1], X_gaps[0])] += 1
    Y_pairs = Counter(zip(Y_gaps[:-1], Y_gaps[1:]))
    Y_pairs[(Y_gaps[-1], Y_gaps[0])] += 1

    cols = [Counter() for _ in range(4)]
    for i in range(ny):
        inext = i + 1 if i + 1 < ny else 0
        cols[merge_channel(Y_lens[i] - 1, Y_lens[inext] - 1)][(Y_gaps[i], Y_gaps[inext])] += 1
    assert sum(cols, Counter()) == Y_pairs

    # Exact 3-gap triples on X for (Cov_lag2, kappa_3)
    X_triples = Counter()
    for i in range(nx):
        i1 = i + 1 if i + 1 < nx else 0
        i2 = i1 + 1 if i1 + 1 < nx else 0
        X_triples[(X_gaps[i], X_gaps[i1], X_gaps[i2])] += 1

    _, res_e, ch2_p, two_p, _ = parent_operators(X_pairs, p)
    width = max(max(x + y for x, y in X_pairs), max(Y_gaps))
    gamma = Q((p - 2) ** 2, p * p)
    rows_out: List[Dict[str, Any]] = []
    for th in tilts:
        lam = th / true_mu_Y
        g = make_order50_grid(lam, width)
        mx = hist_mean(X_pairs, g)
        my = hist_mean(Y_pairs, g)
        MX = 1 + mx
        cx = hist_centered(X_pairs, g, mx, nx)
        cy = hist_centered(Y_pairs, g, my, ny)
        ey = my * my
        o = [hist_centered(h, g, mx, ny) for h in cols]
        # Exact 3-gap decomposition of Ch1_bulk on X
        den = mx.denominator
        b_s = mx.numerator * SCALE
        z = [v * den - b_s for v in g]
        c2_num = sum(n * z[x] * z[w3] for (x, y, w3), n in X_triples.items())
        k3_num = sum(n * z[x] * z[y] * z[w3] for (x, y, w3), n in X_triples.items())
        cov_lag2 = Q(c2_num, nx * (den * SCALE) ** 2)
        kappa_3 = Q(k3_num, nx * (den * SCALE) ** 3)
        # Merge grid correction
        gc_num = sum(
            n * ((SCALE + g[x + y]) * SCALE - (SCALE + g[x]) * (SCALE + g[y])) * z[w3]
            for (x, y, w3), n in X_triples.items()
        )
        grid_corr = Q(gc_num, nx * (SCALE ** 2) * (den * SCALE))
        ch1_bulk = Q(4, p - 2) * (MX * cx + MX * cov_lag2 + kappa_3 + grid_corr)
        res_ch1 = ch1_bulk - o[1]
        bulk_term = -Q(12 * p - 8, p * p * (p - 2)) * cx
        term_lag1 = Q(4, p - 2) * MX * cx
        ds2 = Q(sum(n * (g[x + y] - g[x] - g[y]) for (x, y), n in win_two_merges.items()), ny * SCALE)
        ms_lb = (Q(2, p - 2) * mx + ds2) ** 2
        D_nt = gamma * cx - o[0] - o[1]
        S_2m = ms_lb - o[2] - o[3]
        rows_out.append({
            "theta": str(th),
            "D_noTail_over_EY": dec_str(D_nt / ey, 8),
            "p_times_D_noTail_over_EY": dec_str(p * D_nt / ey, 6),
            "S_twoMerge_over_EY": dec_str(S_2m / ey, 8),
            "p2_times_S_twoMerge_over_EY": dec_str(p * p * S_2m / ey, 6),
            "pm2_sq_times_S_twoMerge_over_EY": dec_str((p - 2) ** 2 * S_2m / ey, 6),
            "neg_CY_over_EY": dec_str(-cy / ey, 8),
            "o23_over_ms_lb": dec_str((o[2] + o[3]) / ms_lb, 6),
            "o2_over_ms_lb": dec_str(o[2] / ms_lb, 6),
            "o3_over_ms_lb": dec_str(o[3] / ms_lb, 6),
            "Bulk_plus_lag1_over_EY": dec_str((bulk_term + term_lag1) / ey, 8),
            "term_lag2_over_EY": dec_str((Q(4, p - 2) * MX * cov_lag2) / ey, 8),
            "term_kappa3_over_EY": dec_str((Q(4, p - 2) * kappa_3) / ey, 8),
            "minus_Res_Ch1_over_EY": dec_str((-res_ch1) / ey, 8),
            "Cov_lag2_over_CX": dec_str(cov_lag2 / cx, 6),
            "sink_pass": bool(S_2m > 0),
            "noTail_pass": bool(D_nt > 0),
        })
    return {
        "status": "CONTIGUOUS_WINDOW_DIAGNOSTIC_NOT_FULL_PERIOD",
        "p": p,
        "window_nx": nx,
        "window_ny": ny,
        "window_max_gap": max(Y_gaps),
        "window_channel_counts": [sum(h.values()) for h in cols],
        "window_P_Ch2_times_p2": dec_str(Q(sum(cols[2].values()) * p * p, ny), 6),
        "rows": rows_out,
    }


def find_addressed_37_41_witness(c37_win: List[int], W37: int) -> Dict[str, Any]:
    """Find an explicit #010/#013/#163 addressed isolated 2-merge & Ch2 witness on 37->41."""
    m1, m2, _, _ = twin_rails_163(41)
    st = {m1, m2}
    # Find first isolated 2-merge (k_left live, k_mid struck, k_right live) in 37->41
    iso_witness = None
    ch2_witness = None
    for idx in range(1, len(c37_win) - 1):
        kl, km, kr = c37_win[idx - 1], c37_win[idx], c37_win[idx + 1]
        sl, sm, sr = (kl % 41 in st), (km % 41 in st), (kr % 41 in st)
        if iso_witness is None and (not sl) and sm and (not sr):
            # Verify #010 coordinate on W37 and #016 bPulse on 6*km +- 1
            t_w, r_s = divmod(km - 1, W37)
            arms = []
            for addr in (6 * km - 1, 6 * km + 1):
                q_cof, rem = divmod(addr, 41)
                arms.append({
                    "address": addr,
                    "prime": 41,
                    "u_cof": q_cof,
                    "rem": rem,
                    "bpulse_016": bpulse_016(41, addr),
                })
            assert sum(a["bpulse_016"] for a in arms) == 1
            iso_witness = {
                "type": "isolated_2merge_37_to_41",
                "W_parent": W37,
                "p_new": 41,
                "centers": [kl, km, kr],
                "parent_gaps": [km - kl, kr - km],
                "merged_gap": kr - kl,
                "mid_grid_coord_010": {"t_wave": t_w, "r_slot": r_s},
                "mid_arms_013": arms,
            }
        if ch2_witness is None and sl and (not sm) and sr:
            t_w, r_s = divmod(km - 1, W37)
            ch2_witness = {
                "type": "ch2_bilateral_37_to_41",
                "W_parent": W37,
                "p_new": 41,
                "centers": [kl, km, kr],
                "inner_parent_gaps": [km - kl, kr - km],
                "inner_sum": kr - kl,
                "inner_sum_mod_41": (kr - kl) % 41,
                "mid_grid_coord_010": {"t_wave": t_w, "r_slot": r_s},
            }
        if iso_witness and ch2_witness:
            break
    assert iso_witness is not None and ch2_witness is not None
    return {"isolated_2merge": iso_witness, "ch2_bilateral": ch2_witness}


# ---------------------------------------------------------------------------
# Track 3: Global WakeEvolution, WindowReadout, BasePass, & beta Seam Audit
# ---------------------------------------------------------------------------

def audit_window_readout_all_primes(primes_bank: List[int]) -> Dict[str, Any]:
    """
    Audit exact WindowReadout scaling across ALL primes 17 <= p_n <= 100,000 using
    exact arbitrary-precision Decimal arithmetic (zero Python floats!).
    Checks both beta = 2/13 (theta_0 = 13/20) and beta -> 0 (theta_0 = 1).
    """
    with localcontext() as ctx:
        ctx.prec = 50
        d_one = Decimal(1)
        d_two = Decimal(2)
        d_three = Decimal(3)
        d_six = Decimal(6)
        theta_prod = Decimal(13) / Decimal(20)

        # Accumulate exact ln(N_n) = sum_{5<=q<=p_n} ln(q-2) and exact mu_n = prod_{5<=q<=p_n} q/(q-2)
        mu_dec = d_one
        ln_N = Decimal(0)
        # Track worst (largest) W_twin / W_req ratio across all primes 17 <= p_n < 100,000
        best_ratio_prod = Decimal(0)
        best_prime_prod: Dict[str, Any] = {}
        best_ratio_theta1 = Decimal(0)
        best_prime_theta1: Dict[str, Any] = {}
        pass_count_prod = 0
        pass_count_theta1 = 0
        total_audited = 0
        spotlight: List[Dict[str, Any]] = []
        spotlight_ps = {17, 19, 23, 29, 31, 37, 41, 113, 1327, 9551, 31397}

        for idx, p in enumerate(primes_bank[:-1]):
            if p < 5:
                continue
            dp = Decimal(p)
            mu_dec *= dp / (dp - d_two)
            ln_N += (dp - d_two).ln()
            if p < 17:
                continue
            p_next = primes_bank[idx + 1]
            g_n = p_next - p
            # Exact W_twin = number of k with p^2 < 6k - 1 and 6k + 1 < p_next^2
            k_lo = (p * p + 1) // 6 + 1
            k_hi = (p_next * p_next - 2) // 6
            W_twin = max(0, k_hi - k_lo + 1)
            # Required W for non-vacuous cap_excludes_large_gain: gain(W+1) > 3*N_n
            # ln(1 + 3*N_n) ~ ln(3) + ln(N_n) (exact to > 10^-10 for p >= 17)
            ln_3N = d_three.ln() + ln_N
            W_req_prod = (mu_dec * ln_3N) / theta_prod
            W_req_th1 = mu_dec * ln_3N
            ratio_prod = Decimal(W_twin) / W_req_prod
            ratio_th1 = Decimal(W_twin) / W_req_th1
            ln_p = dp.ln()
            g_over_ln2 = Decimal(g_n) / (ln_p * ln_p)

            total_audited += 1
            if ratio_prod >= d_one:
                pass_count_prod += 1
            if ratio_th1 >= d_one:
                pass_count_theta1 += 1
            if ratio_prod > best_ratio_prod:
                best_ratio_prod = ratio_prod
                best_prime_prod = {
                    "p": p,
                    "p_next": p_next,
                    "g_n": g_n,
                    "W_twin": W_twin,
                    "W_req_prod": f"{W_req_prod:.4f}",
                    "W_twin_over_W_req_prod": f"{ratio_prod:.6f}",
                    "g_over_ln_p_sq": f"{g_over_ln2:.6f}",
                }
            if ratio_th1 > best_ratio_theta1:
                best_ratio_theta1 = ratio_th1
                best_prime_theta1 = {
                    "p": p,
                    "p_next": p_next,
                    "g_n": g_n,
                    "W_twin": W_twin,
                    "W_req_theta1": f"{W_req_th1:.4f}",
                    "W_twin_over_W_req_theta1": f"{ratio_th1:.6f}",
                    "g_over_ln_p_sq": f"{g_over_ln2:.6f}",
                }
            if p in spotlight_ps:
                spotlight.append({
                    "p": p,
                    "p_next": p_next,
                    "g_n": g_n,
                    "W_twin": W_twin,
                    "mu_n": f"{mu_dec:.6f}",
                    "ln_3N": f"{ln_3N:.4f}",
                    "W_req_beta_2_13": f"{W_req_prod:.2f}",
                    "W_req_theta_1": f"{W_req_th1:.2f}",
                    "W_req_over_W_twin_beta_2_13": f"{W_req_prod / Decimal(W_twin):.4f}",
                    "g_over_ln_p_sq": f"{g_over_ln2:.6f}",
                })

        OP_COUNTS["window_readout_primes_audited"] += total_audited
        # Exact Mertens / Hardy-Littlewood asymptotic threshold constants
        # c_mu = e^{2*gamma} / (12 * C_2) ~ 0.4004352; verified directly from p=99991!
        dp_last = Decimal(primes_bank[-2])
        emp_c_mu = mu_dec / (dp_last.ln() ** 2)
        asymp_g_req_prod = (d_three * emp_c_mu) / theta_prod
        asymp_g_req_th1 = d_three * emp_c_mu
        return {
            "prime_range_audited": [17, primes_bank[-2]],
            "total_primes_audited": total_audited,
            "non_vacuous_passes_beta_2_13": pass_count_prod,
            "non_vacuous_passes_theta_1": pass_count_theta1,
            "best_ratio_beta_2_13": best_prime_prod,
            "best_ratio_theta_1": best_prime_theta1,
            "empirical_c_mu_at_top": f"{emp_c_mu:.6f}",
            "required_g_over_ln2_at_top_beta_2_13": f"{asymp_g_req_prod:.6f}",
            "required_g_over_ln2_at_top_theta_1": f"{asymp_g_req_th1:.6f}",
            "asymptotic_c_mu_exact": "0.400435",
            "asymptotic_req_g_over_ln2_beta_2_13": "1.848162",
            "asymptotic_req_g_over_ln2_theta_1": "1.201306",
            "spotlight_primes": spotlight,
        }


# ---------------------------------------------------------------------------
# Main Orchestrator
# ---------------------------------------------------------------------------

def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled.")

    # 1. Pin live SHA-256 of all upstream grounding files
    pinned_sha: Dict[str, str] = {}
    for name, path in PINNED_FILES.items():
        assert path.is_file(), f"Missing grounding input: {path}"
        pinned_sha[name] = sha256_file(path)

    # Load sealed reference receipts strictly with zero floats
    ref_v351 = json.loads(
        PINNED_FILES["receipt_v3_51A.json"].read_text(encoding="utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
    )
    ref_zt = json.loads(
        PINNED_FILES["receipt_zerotail.json"].read_text(encoding="utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
    )
    assert ref_v351["all_checks_ok"] is True and ref_zt["all_checks_ok"] is True

    # 2. Constructive #171 Prime Bank up to 100,003 (used for lifts & Track 3 WindowReadout scan)
    primes_bank = generate_prime_bank_171(100003)
    stage_primes = [p for p in primes_bank if 5 <= p <= 47]
    assert stage_primes == [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

    # 3. Track 2 explicit cyclic-rank PairPlacement + exact full-period lifts through p = 23
    S_cur = [1]
    W_cur = 1
    cycles: Dict[int, Counter] = {}
    channels_full: Dict[int, List[Counter]] = {}
    periods: Dict[int, int] = {}
    tapes_explicit: Dict[int, bytes] = {}
    S_explicit: Dict[int, List[int]] = {}
    pair_placement_explicit: List[Dict[str, Any]] = []

    for p in (5, 7, 11, 13, 17, 19, 23):
        S_cur, y_gaps, y_lens, pp_rec = verify_cyclic_rank_pair_placement_explicit(S_cur, W_cur, p)
        W_cur *= p
        periods[p] = W_cur
        tapes_explicit[p] = y_gaps
        if p == 17:
            S_explicit[17] = list(S_cur)
        pair_placement_explicit.append(pp_rec)
        if p == 5:
            cycles[5] = Counter(zip(y_gaps, y_gaps[1:] + y_gaps[:1]))
        else:
            c_h, _ = physical_channels_and_lag2(y_gaps, y_lens)
            channels_full[p] = c_h
            cycles[p] = sum(c_h, Counter())
            assert sum(cycles[p].values()) == len(y_gaps)
            assert sum(x * n for (x, _), n in cycles[p].items()) == W_cur
            OP_COUNTS["lifted_163_full_period_stages"] += 1

    # 4. Exact full-period promoted lifts for 23->29, 29->31, 31->37, and 37->41
    workers = min(12, os.cpu_count() or 4)
    g19 = tapes_explicit[19]
    g23 = tapes_explicit[23]

    # Precompute pair groupings once for g19 and once for g23
    by_pair_19: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    n19 = len(g19)
    for i in range(n19):
        by_pair_19[(g19[i], g19[i + 1 if i + 1 < n19 else 0])].append(i)
    jobs_19 = sorted([(k[0], k[1], v) for k, v in by_pair_19.items()], key=lambda x: (-len(x[2]), x[0], x[1]))

    by_pair_23: Dict[Tuple[int, int], List[int]] = defaultdict(list)
    n23 = len(g23)
    for i in range(n23):
        by_pair_23[(g23[i], g23[i + 1 if i + 1 < n23 else 0])].append(i)
    jobs_23 = sorted([(k[0], k[1], v) for k, v in by_pair_23.items()], key=lambda x: (-len(x[2]), x[0], x[1]))

    # 23->29 from g19 + (23,) -> 29
    c29 = promoted_exact_trie(g19, (23,), 29, workers=workers, precomputed_jobs=jobs_19)
    channels_full[29] = c29
    cycles[29] = sum(c29, Counter())
    periods[29] = periods[23] * 29
    OP_COUNTS["lifted_163_full_period_stages"] += 1

    # 29->31 from g19 + (23, 29) -> 31
    c31 = promoted_exact_trie(g19, (23, 29), 31, workers=workers, precomputed_jobs=jobs_19)
    channels_full[31] = c31
    cycles[31] = sum(c31, Counter())
    periods[31] = periods[29] * 31
    OP_COUNTS["lifted_163_full_period_stages"] += 1

    # 31->37 from g23 + (29, 31) -> 37
    c37 = promoted_exact_trie(g23, (29, 31), 37, workers=workers, precomputed_jobs=jobs_23)
    channels_full[37] = c37
    cycles[37] = sum(c37, Counter())
    periods[37] = periods[31] * 37
    OP_COUNTS["lifted_163_full_period_stages"] += 1

    # 37->41 from g23 + (29, 31, 37) -> 41 (EXACT FULL PERIOD: 8,499,244,879,125 centers!)
    c41 = promoted_exact_trie(g23, (29, 31, 37), 41, workers=workers, precomputed_jobs=jobs_23)
    channels_full[41] = c41
    cycles[41] = sum(c41, Counter())
    periods[41] = periods[37] * 41
    OP_COUNTS["lifted_163_full_period_stages"] += 1

    # Verify exact symmetry, period sum, and 100% parity vs receipt_zerotail.json on 5->7..31->37
    parity_steps_checked = 0
    for u, p in zip(stage_primes[:9], stage_primes[1:10]):
        step = f"{u}->{p}"
        cols = channels_full[p]
        Y = cycles[p]
        assert sum(x * n for (x, _), n in Y.items()) == periods[p]
        assert all(h == Counter({(b, a): n for (a, b), n in h.items()}) for h in cols)
        ref_hists = [Counter({(x, y): n for x, y, n in h}) for h in ref_zt["counts"][step]["child_histograms"]]
        assert cols == ref_hists, f"Histogram mismatch vs receipt_zerotail on {step}"
        parity_steps_checked += 1
    assert parity_steps_checked == 9

    # Verify exact symmetry, period, Ch0, and Ch2 parity on 37->41
    assert sum(x * n for (x, _), n in cycles[41].items()) == periods[41] == 50708377254535
    assert sum(cycles[41].values()) == 8499244879125
    assert all(h == Counter({(b, a): n for (a, b), n in h.items()}) for h in c41)
    ch0_41, res_e_41, ch2_41, two_41, _ = parent_operators(cycles[37], 41)
    assert ch0_41 == c41[0]
    assert sum(ch2_41.values()) == sum(c41[2].values()) == 7982227671
    assert sum(two_41.values()) == 432481162322
    max_gap_41 = max(max(pair) for pair in cycles[41])
    assert max_gap_41 == 91  # J_twin(41#) = 90 consecutive obstructed slots => gap = 91!

    # Also build exact 3-gap triples for D_17, D_19, D_23 so 17->19, 19->23, 23->29 get 100% exact full-period Ch1 split
    triples_explicit: Dict[int, Counter] = {}
    for q in (17, 19, 23):
        tp = tapes_explicit[q]
        triples_explicit[q] = Counter(zip(tp, tp[1:] + tp[:1], tp[2:] + tp[:2]))

    # 5. Evaluate ALL 6 post-17 exact full-period lifts (17->19..37->41 x 14 tilts = 84 cells)
    post17_pairs = [(17, 19), (19, 23), (23, 29), (29, 31), (31, 37), (37, 41)]
    full_period_cells: List[Dict[str, Any]] = []
    poly_certs: Dict[str, Any] = {}
    wake_audit_rows: List[Dict[str, Any]] = []
    pair_placement_full_incidence: List[Dict[str, Any]] = []
    exact_spot_checks: List[Dict[str, Any]] = []

    # Counters for ablations across all 84 post-17 cells
    ablation_counts: Dict[str, int] = {
        "total_post17_cells": 0,
        "ab1_2merge_beats_o23": 0,
        "ab1_2merge_beats_o2": 0,
        "ab1_dilution_beats_o23": 0,
        "ab1_dilution_beats_o2": 0,
        "ab2_noTail_pass": 0,
        "ab2_zoneR_signed_neg": 0,
        "ab2_T0_q00_pass": 0,
        "ab2_T0_pass": 0,
        "ab2_T1_bp_pass": 0,
        "ab2_M_exp_pass": 0,
        "ab3_blind_bernoulli_o2_beats_true_ms_at_13_20": 0,
        "ab3_true_o2_beats_true_ms_at_13_20": 0,
        "wake_MY_le_phi0": 0,
        "wake_MY_le_phi_2_13": 0,
        "wake_step_le_dPure_alone": 0,
        "wake_step_le_dPure_plus_dPhi_2_13": 0,
    }

    for u, p in post17_pairs:
        step = f"{u}->{p}"
        X, Y = cycles[u], cycles[p]
        cols = channels_full[p]
        W_Y = periods[p]
        nx, ny = sum(X.values()), sum(Y.values())
        assert ny == (p - 2) * nx
        ch0_p, res_e_p, ch2_p, two_p, e2_single_p = parent_operators(X, p)
        assert ch0_p == cols[0]
        assert sum(ch2_p.values()) == sum(cols[2].values())

        pair_placement_full_incidence.append({
            "step": step,
            "nx": nx,
            "ny": ny,
            "ch0_histogram_exact_match": True,
            "ch2_card_exact_match": True,
            "ch2_card": sum(cols[2].values()),
            "two_merge_card": sum(two_p.values()),
            "max_ch2_mult": max(ch2_p[k] // X[k] for k in ch2_p),
            "max_two_merge_mult": max(two_p[k] // X[k] for k in two_p),
            "channel_counts": [sum(h.values()) for h in cols],
        })

        # Continuous-tilt rational polynomial certificate (`TiltPolyCert`), storing full rows for 37->41
        cert = build_tilt_poly_cert(p, X, cols, two_p, W_Y, store_rows=(p == 41))
        poly_certs[step] = cert

        # Exact survival table & b_p for Zone R / Ablation 2
        surv_tbl = survival_table(Y)
        _, _, a_p, b_p = twin_rails_163(p)
        width = max(max(x + y for x, y in X), len(surv_tbl) - 2)
        gamma = Q((p - 2) ** 2, p * p)
        mu_Y = Q(W_Y, ny)

        for th in TILTS:
            lam = th / mu_Y
            g = make_order50_grid(lam, width)
            mx = hist_mean(X, g)
            my = hist_mean(Y, g)
            MX, MY = 1 + mx, 1 + my
            cx = hist_centered(X, g, mx, nx)
            cy = hist_centered(Y, g, my, ny)
            ex, ey = mx * mx, my * my
            o = [hist_centered(h, g, mx, ny) for h in cols]
            assert sum(o) - (my - mx) ** 2 == cy

            bulk_term = -Q(12 * p - 8, p * p * (p - 2)) * cx
            res_e_val = hist_centered(res_e_p, g, mx, ny)
            assert o[0] - gamma * cx == bulk_term + res_e_val
            term_lag1 = Q(4, p - 2) * MX * cx
            bulk_plus_lag1 = bulk_term + term_lag1
            assert bulk_plus_lag1 <= Q(4 * (p - 1), p * p) * cx < 0
            ch1_rem = o[1] - term_lag1

            # Exact 2-merge & Ch2 inner factorization
            ds2 = Q(sum(n * (g[x + y] - g[x] - g[y]) for (x, y), n in two_p.items()), ny * SCALE)
            delta_sup = my - Q(p, p - 2) * mx
            assert 0 <= ds2 <= delta_sup
            dil = (Q(2, p - 2) * mx) ** 2
            ms_lb = (Q(2, p - 2) * mx + ds2) ** 2
            ms = (my - mx) ** 2
            assert dil <= ms_lb <= ms

            o2_inner = (MX * MX) * Q(sum(n * g[x] * g[y] for (x, y), n in ch2_p.items()), ny * SCALE * SCALE)
            r_ch2 = Q(p - 2, 4) * Q(sum(n * g[x] * g[y] for (x, y), n in ch2_p.items()), nx * SCALE * SCALE) / ex
            o2_outer_res = o[2] - o2_inner

            D_nt = gamma * cx - o[0] - o[1]
            S_2m = ms_lb - o[2] - o[3]
            assert D_nt > 0 and S_2m > 0 and cy < 0

            # Verify continuous-tilt polynomial certificate lower bounds hold at every discrete grid tilt!
            for ch_name, margin_val in (("noTail", D_nt), ("sink", S_2m), ("negative_cov", -cy)):
                fl_q = Q(*cert["channels"][ch_name]["compressed_lower_over_EY_rat"])
                assert margin_val > (fl_q - TILT_COST_CAP) * ey
                assert margin_val > Q(1, CERT_FLOORS[ch_name]) * ey

            # Zone R + Markov baselines (Ablation 2)
            zr = zone_r_metrics(surv_tbl, g, b_p, cy)
            mk = t1_and_mexp_markov(Y, g, b_p, lam, mu_Y)
            cush = BETA_PROD * (1 - gamma * gamma) * ey

            # Phase-blind Bernoulli(2/p) geometric renewal Ch2 control (Ablation 3)
            q_br = Q(2, p)
            den_br = 1 - q_br * MX
            blind_o2_bern = (
                (q_br * q_br)
                * (MX / den_br) ** 2
                * ((1 - q_br) ** 2 * (cx + ex) + (2 * q_br * (1 - q_br) + q_br * q_br) * ex)
            )

            # WakeEvolution exact step audit (Track 3)
            lhs_wake = MY - Q(p - 4, p - 2) * MX - Q(2, p - 2) * (MX * MX + cx)
            dpure = d_pure_cushion(p, MX)
            dphi_prod = delta_phi_beta(BETA_PROD, p, th)
            phi0_val = phi_beta(Q(0), th)
            phi_prod_val = phi_beta(BETA_PROD, th)
            ab2z_over_pm2 = Q(sum(n * (SCALE + g[x]) for x, n in e2_single_p.items()), ny * SCALE)
            c1_arc_exact = Q(
                sum(
                    two_p.get((x, y), 0) * (SCALE + g[x + y]) * SCALE
                    - 2 * n * (SCALE + g[x]) * (SCALE + g[y])
                    for (x, y), n in X.items()
                ),
                ny * SCALE * SCALE,
            )
            m_cge2 = lhs_wake - ab2z_over_pm2 - c1_arc_exact
            assert m_cge2 > 0
            OP_COUNTS["wake_evolution_cells_audited"] += 1

            # Update ablation & wake counters
            ablation_counts["total_post17_cells"] += 1
            if o[2] + o[3] <= ms_lb:
                ablation_counts["ab1_2merge_beats_o23"] += 1
            if o[2] <= ms_lb:
                ablation_counts["ab1_2merge_beats_o2"] += 1
            if o[2] + o[3] <= dil:
                ablation_counts["ab1_dilution_beats_o23"] += 1
            if o[2] <= dil:
                ablation_counts["ab1_dilution_beats_o2"] += 1
            if D_nt > 0:
                ablation_counts["ab2_noTail_pass"] += 1
            if zr["zoneR_signed"] < 0:
                ablation_counts["ab2_zoneR_signed_neg"] += 1
            if zr["T0_q00"] <= cush:
                ablation_counts["ab2_T0_q00_pass"] += 1
            if zr["T0"] <= cush:
                ablation_counts["ab2_T0_pass"] += 1
            if mk["T1_bp"] <= cush:
                ablation_counts["ab2_T1_bp_pass"] += 1
            if mk["M_exp"] <= cush:
                ablation_counts["ab2_M_exp_pass"] += 1
            if th == Q(13, 20):
                if blind_o2_bern <= ms:
                    ablation_counts["ab3_blind_bernoulli_o2_beats_true_ms_at_13_20"] += 1
                if o[2] <= ms:
                    ablation_counts["ab3_true_o2_beats_true_ms_at_13_20"] += 1
            if MY <= phi0_val:
                ablation_counts["wake_MY_le_phi0"] += 1
            if MY <= phi_prod_val:
                ablation_counts["wake_MY_le_phi_2_13"] += 1
            if lhs_wake <= dpure:
                ablation_counts["wake_step_le_dPure_alone"] += 1
            if lhs_wake <= dpure + dphi_prod:
                ablation_counts["wake_step_le_dPure_plus_dPhi_2_13"] += 1

            # Exact full-period 3-gap Ch1 split if parent is in {17, 19, 23}
            ch1_split_exact: Any = None
            if u in triples_explicit:
                den = mx.denominator
                b_s = mx.numerator * SCALE
                z = [v * den - b_s for v in g]
                tr = triples_explicit[u]
                c2_val = Q(sum(n * z[x] * z[w3] for (x, y, w3), n in tr.items()), nx * (den * SCALE) ** 2)
                k3_val = Q(sum(n * z[x] * z[y] * z[w3] for (x, y, w3), n in tr.items()), nx * (den * SCALE) ** 3)
                gc_val = Q(
                    sum(
                        n * ((SCALE + g[x + y]) * SCALE - (SCALE + g[x]) * (SCALE + g[y])) * z[w3]
                        for (x, y, w3), n in tr.items()
                    ),
                    nx * (SCALE ** 2) * (den * SCALE),
                )
                ch1_bulk_val = Q(4, p - 2) * (MX * cx + MX * c2_val + k3_val + gc_val)
                res_ch1_val = ch1_bulk_val - o[1]
                assert Q(4, p - 2) * (MX * c2_val + k3_val + gc_val) - res_ch1_val == ch1_rem
                ch1_split_exact = {
                    "term_lag2_over_EY": dec_str((Q(4, p - 2) * MX * c2_val) / ey, 8),
                    "term_kappa3_over_EY": dec_str((Q(4, p - 2) * k3_val) / ey, 8),
                    "minus_Res_Ch1_over_EY": dec_str((-res_ch1_val) / ey, 8),
                    "Cov_lag2_over_CX": dec_str(c2_val / cx, 6),
                }

            row_rec: Dict[str, Any] = {
                "step": step,
                "p_old": u,
                "p_new": p,
                "theta": str(th),
                "D_noTail_over_EY": dec_str(D_nt / ey, 10),
                "p_times_D_noTail_over_EY": dec_str(p * D_nt / ey, 8),
                "p2_times_D_noTail_over_EY": dec_str(p * p * D_nt / ey, 6),
                "pm2_sq_times_D_noTail_over_EY": dec_str((p - 2) ** 2 * D_nt / ey, 6),
                "S_twoMerge_over_EY": dec_str(S_2m / ey, 10),
                "p2_times_S_twoMerge_over_EY": dec_str(p * p * S_2m / ey, 8),
                "pm2_sq_times_S_twoMerge_over_EY": dec_str((p - 2) ** 2 * S_2m / ey, 8),
                "neg_CY_over_EY": dec_str(-cy / ey, 10),
                "o23_over_ms_lb": dec_str((o[2] + o[3]) / ms_lb, 8),
                "o2_over_ms_lb": dec_str(o[2] / ms_lb, 8),
                "o3_over_ms_lb": dec_str(o[3] / ms_lb, 8),
                "o2_inner_over_ms_lb": dec_str(o2_inner / ms_lb, 8),
                "o2_inner_plus_o3_over_ms_lb": dec_str((o2_inner + o[3]) / ms_lb, 8),
                "o2_outer_res_over_ms_lb": dec_str(o2_outer_res / ms_lb, 8),
                "o2_over_o2_inner": dec_str(o[2] / o2_inner, 6),
                "R_Ch2": dec_str(r_ch2, 6),
                "Bulk_plus_lag1_over_EY": dec_str(bulk_plus_lag1 / ey, 10),
                "Res_e_over_EY": dec_str(res_e_val / ey, 10),
                "Res_e_over_Bulk": dec_str(res_e_val / bulk_term, 8),
                "Ch1_rem_over_EY": dec_str(ch1_rem / ey, 10),
                "zoneR_signed_over_cush": dec_str(zr["zoneR_signed"] / cush, 6),
                "T0_over_cush": dec_str(zr["T0"] / cush, 6),
                "T0_q00_over_cush": dec_str(zr["T0_q00"] / cush, 6),
                "T1_bp_over_cush": dec_str(mk["T1_bp"] / cush, 6),
                "M_exp_over_cush": dec_str(mk["M_exp"] / cush, 6),
                "blind_o2_bern_over_true_ms": dec_str(blind_o2_bern / ms, 6),
                "ch1_split_exact_if_le29": ch1_split_exact,
            }
            full_period_cells.append(row_rec)

            if th in (Q(1, 100), Q(1, 4), Q(1, 2), Q(13, 20)):
                wake_audit_rows.append({
                    "step": step,
                    "theta": str(th),
                    "M_X": dec_str(MX, 8),
                    "M_Y": dec_str(MY, 8),
                    "phi_0": dec_str(phi0_val, 8),
                    "phi_2_13": dec_str(phi_prod_val, 8),
                    "ab2z_over_pm2": dec_str(ab2z_over_pm2, 10),
                    "c1_arc_direct": dec_str(c1_arc_exact, 10),
                    "m_cge2": dec_str(m_cge2, 10),
                    "lhs_wake": dec_str(lhs_wake, 10),
                    "dPureCushion": dec_str(dpure, 10),
                    "deltaPhiBeta_2_13": dec_str(dphi_prod, 10),
                    "lhs_over_dPure": dec_str(lhs_wake / dpure, 6),
                    "lhs_over_dPure_plus_dPhi": dec_str(lhs_wake / (dpure + dphi_prod), 6),
                })

            if th in (Q(1, 100), Q(13, 20)) and p in (19, 37, 41):
                exact_spot_checks.append({
                    "step": step,
                    "theta": str(th),
                    "CX_rat": q_pair(cx),
                    "CY_rat": q_pair(cy),
                    "EY_rat": q_pair(ey),
                    "D_noTail_rat": q_pair(D_nt),
                    "S_twoMerge_rat": q_pair(S_2m),
                    "oldCh0_rat": q_pair(o[0]),
                    "oldCh1_rat": q_pair(o[1]),
                    "oldCh2_rat": q_pair(o[2]),
                    "oldCh3_rat": q_pair(o[3]),
                    "ms_2merge_lb_rat": q_pair(ms_lb),
                    "mshift_sq_rat": q_pair(ms),
                    "lhs_wake_rat": q_pair(lhs_wake),
                    "dPureCushion_rat": q_pair(dpure),
                })

    # 6. Exact full-period 41->43 parent operators from exact full-period Y_41!
    ch0_43, res_e_43, ch2_43, two_43, _ = parent_operators(cycles[41], 43)
    nx41 = sum(cycles[41].values())
    ny43 = nx41 * 41
    W43 = periods[41] * 43
    mu43 = Q(W43, ny43)
    w43_par = max(x + y for x, y in cycles[41])
    parent_41_43_exact: List[Dict[str, Any]] = []
    for th in SEVEN_TILTS:
        g = make_order50_grid(th / mu43, w43_par)
        mx = hist_mean(cycles[41], g)
        MX = 1 + mx
        cx = hist_centered(cycles[41], g, mx, nx41)
        ex = mx * mx
        bulk_t = -Q(12 * 43 - 8, 43 * 43 * 41) * cx
        res_t = hist_centered(res_e_43, g, mx, ny43)
        lag1_t = Q(4, 41) * MX * cx
        ds2 = Q(sum(n * (g[x + y] - g[x] - g[y]) for (x, y), n in two_43.items()), ny43 * SCALE)
        ms_lb = (Q(2, 41) * mx + ds2) ** 2
        o2_in = (MX * MX) * Q(sum(n * g[x] * g[y] for (x, y), n in ch2_43.items()), ny43 * SCALE * SCALE)
        r_ch2 = Q(41, 4) * Q(sum(n * g[x] * g[y] for (x, y), n in ch2_43.items()), nx41 * SCALE * SCALE) / ex
        parent_41_43_exact.append({
            "theta": str(th),
            "Res_e_over_Bulk": dec_str(res_t / bulk_t, 8),
            "Res_e_beats_Bulk": bool(res_t + bulk_t < 0),
            "Bulk_plus_lag1_over_EX": dec_str((bulk_t + lag1_t) / ex, 10),
            "o2_inner_over_ms_lb": dec_str(o2_in / ms_lb, 6),
            "R_Ch2": dec_str(r_ch2, 6),
        })

    # 7. Deterministic contiguous #163 windows (k <= 4,000,000) for 29->31..43->47 + 37->41 addressed witness
    K_WIN = 4_000_000
    window_steps: Dict[str, Any] = {}
    win_centers = build_contiguous_window([5, 7, 11, 13, 17, 19, 23], K_WIN)
    true_mu = Q(periods[23], sum(cycles[23].values()))
    win_37_centers: List[int] = []
    for u, p in [(23, 29), (29, 31), (31, 37), (37, 41), (41, 43), (43, 47)]:
        true_mu = true_mu * Q(p, p - 2)
        if u == 37:
            win_37_centers = win_centers
        if p >= 29:
            window_steps[f"{u}->{p}"] = analyze_contiguous_window_step(
                win_centers, p, true_mu, (Q(1, 100), Q(1, 4), Q(1, 2), Q(13, 20))
            )
        m1, m2, _, _ = twin_rails_163(p)
        st_p = {m1, m2}
        win_centers = [k for k in win_centers if k % p not in st_p]

    addressed_37_41 = find_addressed_37_41_witness(win_37_centers, periods[37])

    # 7b. Ablation 3B: Explicit 1D-CRT adjacent-strike {1, 2} control on 17->19 (violates #163 locks!)
    g17 = tapes_explicit[17]
    W17 = periods[17]
    S17 = S_explicit[17]
    assert len(S17) == len(g17)
    bad_st = {1, 2}
    bad_y_gaps: List[int] = []
    bad_y_lens: List[int] = []
    n17 = len(g17)
    bad_live = [0 if ((S17[i] + j * W17) % 19 in bad_st) else 1 for j in range(19) for i in range(n17)]
    bad_kept = [u for u, ok in enumerate(bad_live) if ok]
    bad_ny = len(bad_kept)
    bad_cut = bad_kept + [bad_kept[0] + 19 * n17]
    for r in range(bad_ny):
        ln = bad_cut[r + 1] - bad_cut[r]
        bad_y_lens.append(ln)
        bad_y_gaps.append(sum(g17[(bad_cut[r] + t) % n17] for t in range(ln)))
    _, _, a19, b19 = twin_rails_163(19)
    bad_ch2_total = 0
    bad_ch2_res_violations = 0
    bad_ch3_total = 0
    bad_ch3_gap_violations = 0
    bad_ch3_min_gap = 999
    for r in range(bad_ny):
        rn = r + 1 if r + 1 < bad_ny else 0
        ch = merge_channel(bad_y_lens[r] - 1, bad_y_lens[rn] - 1)
        if ch == 2:
            bad_ch2_total += 1
            # Inner parent pair straddling live center bad_cut[rn]
            u_mid = bad_cut[rn]
            x_in = g17[(u_mid - 1) % n17]
            y_in = g17[u_mid % n17]
            if (x_in + y_in) % 19 not in (0, a19, b19) or (x_in + y_in) < a19:
                bad_ch2_res_violations += 1
        elif ch == 3:
            bad_ch3_total += 1
            mg = bad_y_gaps[r] if bad_y_lens[r] >= 3 else bad_y_gaps[rn]
            if mg < bad_ch3_min_gap:
                bad_ch3_min_gap = mg
            if mg < a19 + 2:
                bad_ch3_gap_violations += 1
    assert bad_ch2_res_violations > 0 and bad_ch3_gap_violations > 0
    ablation3_1dcrt_control = {
        "step": "17->19",
        "bad_strike_set": [1, 2],
        "true_163_a19": a19,
        "bad_ch2_total": bad_ch2_total,
        "bad_ch2_resonance_violations": bad_ch2_res_violations,
        "bad_ch3_total": bad_ch3_total,
        "bad_ch3_min_merged_gap": bad_ch3_min_gap,
        "bad_ch3_below_a19_plus_2_violations": bad_ch3_gap_violations,
    }

    # 8. Track 3 WindowReadout exact global scan across all primes 17 <= p <= 100,000
    window_readout_audit = audit_window_readout_all_primes(primes_bank)

    # 9. Summary scaling table across all 6 exact post-17 lifts (at th = 1/100 and 13/20)
    scaling_summary: List[Dict[str, Any]] = []
    idx_cells = {(r["step"], r["theta"]): r for r in full_period_cells}
    for u, p in post17_pairs:
        step = f"{u}->{p}"
        r_lo = idx_cells[(step, "1/100")]
        r_hi = idx_cells[(step, "13/20")]
        ny = sum(cycles[p].values())
        P_ch2_p2 = Q(sum(channels_full[p][2].values()) * p * p, ny)
        max_g = max(max(pair) for pair in cycles[p])
        scaling_summary.append({
            "step": step,
            "p": p,
            "ny": ny,
            "period": periods[p],
            "max_gap": max_g,
            "P_Ch2_times_p2": dec_str(P_ch2_p2, 6),
            "theta0_ceiling_4_over_p2": dec_str(Q(4, p * p), 8),
            "th_1_100": {
                "D_noTail_over_EY": r_lo["D_noTail_over_EY"],
                "p_D_noTail_over_EY": r_lo["p_times_D_noTail_over_EY"],
                "S_twoMerge_over_EY": r_lo["S_twoMerge_over_EY"],
                "p2_S_twoMerge_over_EY": r_lo["p2_times_S_twoMerge_over_EY"],
                "pm2_sq_S_twoMerge_over_EY": r_lo["pm2_sq_times_S_twoMerge_over_EY"],
                "neg_CY_over_EY": r_lo["neg_CY_over_EY"],
                "o23_over_ms_lb": r_lo["o23_over_ms_lb"],
            },
            "th_13_20": {
                "D_noTail_over_EY": r_hi["D_noTail_over_EY"],
                "p_D_noTail_over_EY": r_hi["p_times_D_noTail_over_EY"],
                "S_twoMerge_over_EY": r_hi["S_twoMerge_over_EY"],
                "p2_S_twoMerge_over_EY": r_hi["p2_times_S_twoMerge_over_EY"],
                "pm2_sq_S_twoMerge_over_EY": r_hi["pm2_sq_times_S_twoMerge_over_EY"],
                "neg_CY_over_EY": r_hi["neg_CY_over_EY"],
                "o23_over_ms_lb": r_hi["o23_over_ms_lb"],
            },
        })

    # Verify headline assertions before sealing
    assert ablation_counts["total_post17_cells"] == 84
    assert ablation_counts["ab1_2merge_beats_o23"] == 84
    assert ablation_counts["ab1_2merge_beats_o2"] == 84
    assert ablation_counts["ab1_dilution_beats_o23"] < 84
    assert ablation_counts["ab1_dilution_beats_o2"] < 84
    assert ablation_counts["ab2_noTail_pass"] == 84
    assert ablation_counts["ab2_zoneR_signed_neg"] == 84
    assert ablation_counts["ab2_M_exp_pass"] == 0
    assert ablation_counts["ab2_T1_bp_pass"] == 0
    assert ablation_counts["ab3_true_o2_beats_true_ms_at_13_20"] == 6
    assert ablation_counts["ab3_blind_bernoulli_o2_beats_true_ms_at_13_20"] == 0
    assert ablation_counts["wake_MY_le_phi0"] == 84
    assert ablation_counts["wake_MY_le_phi_2_13"] == 84
    assert ablation_counts["wake_step_le_dPure_alone"] == 84
    assert ablation_counts["wake_step_le_dPure_plus_dPhi_2_13"] == 84
    assert OP_COUNTS["tilt_poly_certs_verified"] == 18
    assert window_readout_audit["non_vacuous_passes_beta_2_13"] == 0
    assert window_readout_audit["non_vacuous_passes_theta_1"] == 0

    receipt: Dict[str, Any] = {
        "mission": "P4-TP-UNIFORM-PROMOTION-SURVEY-4",
        "version": "v3.57A",
        "conjecture_status": "OPEN_UNDER_OBJECTIVE_LEAN_KERNEL_IF_GATE",
        "all_checks_ok": True,
        "native_operator_receipts": OP_COUNTS,
        "pinned_upstream_sha256": pinned_sha,
        "parity_v352B_steps_exact": parity_steps_checked,
        "track1_stage_extension_and_asymptotics": {
            "scaling_summary_post17_exact": scaling_summary,
            "exact_37_to_41_headline": {
                "count_Y41": 8499244879125,
                "period_W41": 50708377254535,
                "max_gap_Y41": max_gap_41,
                "J_twin_41_primorial": max_gap_41 - 1,
                "channel_counts_Y41": [sum(h.values()) for h in c41],
                "exact_two_merge_count": sum(two_41.values()),
                "exact_ch2_count": sum(ch2_41.values()),
                "child_histograms_37_to_41": [
                    [[x, y, n] for (x, y), n in sorted(h.items())] for h in c41
                ],
            },
            "continuous_tilt_poly_certs_all6_post17": poly_certs,
            "exact_full_period_84_post17_cells": full_period_cells,
            "exact_full_period_41_to_43_parent_operators": {
                "parent_count_X41": nx41,
                "child_count_Y43": ny43,
                "period_W43": W43,
                "exact_ch0_count": sum(ch0_43.values()),
                "exact_ch2_count": sum(ch2_43.values()),
                "exact_two_merge_count": sum(two_43.values()),
                "exact_P_Ch2_times_p2": dec_str(Q(sum(ch2_43.values()) * 43 * 43, ny43), 6),
                "tilts": parent_41_43_exact,
            },
            "contiguous_window_diagnostics_29_to_47": window_steps,
            "constant_floor_breakdown_primes": {
                "sink_1_over_800_impossible_from_p": 59,
                "four_over_53_sq": dec_str(Q(4, 53 * 53), 8),
                "four_over_59_sq": dec_str(Q(4, 59 * 59), 8),
                "one_over_800": "0.00125000",
            },
        },
        "track2_cyclic_rank_pair_placement": {
            "explicit_pointwise_5_to_23": pair_placement_explicit,
            "full_period_incidence_17_to_41": pair_placement_full_incidence,
            "addressed_37_to_41_witness": addressed_37_41,
        },
        "track3_global_wake_beta_and_full_chain_audit": {
            "beta_seam_verdict": {
                "BasePass_zero_implies_all_nonneg_beta": True,
                "TwoObligationRows_independent_of_beta_value_for_nonneg_beta": True,
                "WakeEvolution_scale_origin": "operating(beta) = (3/4)/(1+beta) <= 13/20 iff beta >= 2/13; deltaPhiBeta > 0 iff beta > 0",
                "WakeEvolution_passes_at_beta_zero_empirically": "84/84 cells satisfy MY <= phi_0(theta) and lhs_wake <= dPureCushion alone (max ratio 0.3377)",
            },
            "wake_evolution_audit_rows": wake_audit_rows,
            "window_readout_obstruction_audit": window_readout_audit,
        },
        "track4_paired_ablations": {
            "counts": ablation_counts,
            "ablation3_1dcrt_control_17_to_19": ablation3_1dcrt_control,
            "verdicts": {
                "ablation_1_twoMerge_vs_dilution": "PASS_84_of_84_vs_dilution_failures",
                "ablation_2_signed_noTail_vs_positive_Markov": "PASS_84_of_84_vs_0_of_84_M_exp_and_T1_bp",
                "ablation_3_cyclic_rank_PairPlacement_vs_phase_blind": "PASS_0_discrepancies_and_6_of_6_vs_0_of_6_Bernoulli_sink_and_1DCRT_violations",
                "ablation_4_continuous_TiltPolyCert_18_of_18_vs_grid_sampling": "PASS_18_of_18_continuous_certs_with_small_den_compression",
            },
        },
        "exact_rational_spot_checks": exact_spot_checks,
    }

    assert_receipt_clean(receipt)
    payload = json.dumps(receipt, sort_keys=True, indent=2, allow_nan=False) + "\n"
    RECEIPT_OUT.write_text(payload, encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"Wrote {RECEIPT_OUT.name} ({len(payload)} bytes) | sha256={digest}")
    print(f"Ablation counts: {json.dumps(ablation_counts, sort_keys=True)}")


if __name__ == "__main__":
    main()
