#!/usr/bin/env python3
"""
Independent zero-shared-import verifier for Mission `P4-TP-UNIFORM-PROMOTION-SURVEY-4` (`v3.57A`).

Pure Python 3 stdlib ONLY (zero imports from `probe_v3_57A_twin_uniform_promotion_survey4.py`,
zero numpy/scipy/sympy/mpmath/C/C++, zero floats allowed in `receipt_v3_57A.json`).
"""
from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
RECEIPT_PATH = HERE / "receipt_v3_57A.json"
ZEROTAIL_PATH = REPO_ROOT / "research" / "TwinZeroTailAndTwoMergeLocks" / "receipt_zerotail.json"

SCALE = 10**40
TAYLOR_ORDER = 50
COST_CAP = Q(1, 400000)
FLOORS = {"noTail": 625, "sink": 800, "negative_cov": 100}

EXPECTED_PINNED_PATHS: Dict[str, Path] = {
    "receipt_v3_51A.json": REPO_ROOT / "research" / "v3_51A_TwinPrimes_SignedTail_Survey3_Lab" / "receipt_v3_51A.json",
    "receipt_zerotail.json": ZEROTAIL_PATH,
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


def reject_float(tok: str) -> None:
    raise AssertionError(f"Forbidden JSON float/constant encountered: {tok}")


def check_tree_no_floats(node: Any, path: str = "$") -> None:
    if isinstance(node, float):
        raise AssertionError(f"Float found at {path}")
    if isinstance(node, int) and not isinstance(node, bool):
        if len(str(abs(node))) >= 4300:
            raise AssertionError(f"Integer >= 4300 digits at {path}")
    elif isinstance(node, dict):
        for k, v in node.items():
            check_tree_no_floats(v, f"{path}.{k}")
    elif isinstance(node, list):
        for i, v in enumerate(node):
            check_tree_no_floats(v, f"{path}[{i}]")


def dec_str_q(x: Q, places: int) -> str:
    s = 10**places
    num = x.numerator * s
    den = x.denominator
    neg = num < 0
    anum = -num if neg else num
    q_val, r_val = divmod(anum, den)
    if 2 * r_val >= den:
        q_val += 1
    whole, frac = divmod(q_val, s)
    sign = "-" if neg and (whole or frac) else ""
    return f"{sign}{whole}.{str(frac).zfill(places)}"


def bpulse(q: int, x: int) -> int:
    return x // q - (x - 1) // q


def strike(q: int, k: int) -> int:
    return bpulse(q, 6 * k - 1) or bpulse(q, 6 * k + 1)


def twin_rails(q: int) -> Tuple[int, int, int, int]:
    hits = [k for k in range(1, q + 1) if strike(q, k)]
    assert len(hits) == 2 and hits[0] + hits[1] == q
    m = hits[0]
    return m, q - m, 2 * m, q - 2 * m


def ch_index(a: int, b: int) -> int:
    if a == 0 and b == 0:
        return 0
    if a + b == 1:
        return 1
    if a > 0 and b > 0:
        return 2
    return 3


def order50_grid(lam: Q, width: int) -> List[int]:
    term = total = Q(1)
    for k in range(1, TAYLOR_ORDER + 1):
        term = term * lam / k
        total += term
    fac = (total.numerator * SCALE) // total.denominator
    g = [0]
    for _ in range(width):
        g.append(((g[-1] + SCALE) * fac) // SCALE - SCALE)
    return g


def h_mean(H: Counter, g: List[int]) -> Q:
    return Q(sum(n * g[x] for (x, _), n in H.items()), sum(H.values()) * SCALE)


def h_centered(H: Counter, g: List[int], m: Q, total_cnt: int) -> Q:
    d = m.denominator
    b = m.numerator * SCALE
    z = [v * d - b for v in g]
    return Q(sum(n * z[x] * z[y] for (x, y), n in H.items()), total_cnt * (d * SCALE) ** 2)


def parent_ops(X: Counter, p: int) -> Tuple[Counter, Counter, Counter, Counter]:
    m1, m2, _, _ = twin_rails(p)
    st = {m1, m2}
    hits = [{j for j in range(p) if (j + d) % p in st} for d in range(p)]
    ch0, res_e, ch2, two = Counter(), Counter(), Counter(), Counter()
    for (x, y), n in X.items():
        L, M, R = hits[0], hits[x % p], hits[(x + y) % p]
        e = 6 - len(L | M | R)
        mc2 = len((L & R) - M)
        m2m = len(M - L - R)
        assert 0 <= e <= 4 and 0 <= mc2 <= 2 and 0 <= m2m <= 2
        ch0[(x, y)] = n * (p - 6 + e)
        if e:
            res_e[(x, y)] = n * e
        if mc2:
            ch2[(x, y)] = n * mc2
        if m2m:
            two[(x, y)] = n * m2m
    return ch0, res_e, ch2, two


def eval_ideal(X: Counter, cols: List[Counter], two: Counter, p: int, t: Q, width: int) -> Dict[str, Tuple[Q, Q]]:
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


def indep_prime_bank(limit: int) -> List[int]:
    primes = [2]
    n = 3
    while n <= limit:
        ok = True
        nm1 = n - 1
        for q in primes:
            if q * q > n:
                break
            if n // q - nm1 // q:
                ok = False
                break
        if ok:
            primes.append(n)
        n += 2
    return primes


def verify_cyclic_rank_through_19(receipt: Dict[str, Any]) -> Tuple[List[int], List[int]]:
    S = [1]
    W = 1
    pp_rows = {r["p"]: r for r in receipt["track2_cyclic_rank_pair_placement"]["explicit_pointwise_5_to_23"]}
    S17_saved: List[int] = []
    g17_saved: List[int] = []
    for p in (5, 7, 11, 13, 17, 19):
        nx = len(S)
        xg = [(S[i + 1] - S[i]) if i + 1 < nx else (W - S[i] + S[0]) for i in range(nx)]
        m1, m2, _, _ = twin_rails(p)
        st = {m1, m2}
        total_u = p * nx
        live = [0 if ((S[u % nx] + W * (u // nx)) % p in st) else 1 for u in range(total_u)]
        kept: List[int] = []
        rank: List[int] = [0] * total_u
        c = 0
        for u in range(total_u):
            rank[u] = c
            if live[u]:
                kept.append(u)
                c += 1
        ny = len(kept)
        assert ny == (p - 2) * nx
        cut = kept + [kept[0] + total_u]
        mlen = [cut[r + 1] - cut[r] for r in range(ny)]
        yg = [sum(xg[(cut[r] + t) % nx] for t in range(mlen[r])) for r in range(ny)]
        assert sum(yg) == p * W

        seen_l = [0] * ny
        seen_m = [0] * ny
        ch2_m = 0
        two_l = 0
        for u in range(total_u):
            u1 = u + 1 if u + 1 < total_u else 0
            u2 = u1 + 1 if u1 + 1 < total_u else 0
            e0, e1, e2 = 1 - live[u], 1 - live[u1], 1 - live[u2]
            if not e0:
                lv = rank[u]
                assert seen_l[lv] == 0 and cut[lv] % nx == u % nx
                seen_l[lv] = 1
                assert (mlen[lv] > 1) == bool(e1)
                if mlen[lv] > 1:
                    assert (mlen[lv] > 2) == bool(e2)
                    if not e2:
                        two_l += 1
            if not e1:
                mv = (rank[u1] - 1) % ny
                assert seen_m[mv] == 0
                seen_m[mv] = 1
                mn = mv + 1 if mv + 1 < ny else 0
                assert (mlen[mv] > 1) == bool(e0) and (mlen[mn] > 1) == bool(e2)
                if e0 and e2:
                    ch2_m += 1
        assert all(seen_l) and all(seen_m)
        ch_cnt = [0, 0, 0, 0]
        lag3_cnt = 0
        lag3_pwrap = 0
        for r in range(ny):
            r1 = r + 1 if r + 1 < ny else 0
            r2 = r1 + 1 if r1 + 1 < ny else 0
            ch_cnt[ch_index(mlen[r] - 1, mlen[r1] - 1)] += 1
            if mlen[r] == 1 and mlen[r1] == 2 and mlen[r2] == 1:
                assert cut[r2] % nx == (cut[r] + 3) % nx
                assert yg[r] == xg[cut[r] % nx] and yg[r2] == xg[(cut[r] + 3) % nx]
                lag3_cnt += 1
                if (cut[r] % nx) + 3 >= nx:
                    lag3_pwrap += 1
        assert ch_cnt[2] == ch2_m
        rec = pp_rows[p]
        assert rec["ny"] == ny and rec["total_board_sites"] == total_u
        assert rec["first_kept_u0"] == kept[0]
        assert rec["pair_placement_discrepancies"] == 0
        assert rec["two_merge_via_left"] == two_l
        assert rec["ch2_via_mid"] == ch2_m
        assert rec["channel_counts"] == ch_cnt
        assert rec["lag3_to_lag2_transport_verified"] == lag3_cnt
        assert rec["lag3_parent_seam_wrap_verified"] == lag3_pwrap
        assert rec["lag2_child_seam_all5_verified"] == 2
        S = [S[u % nx] + W * (u // nx) for u in kept]
        W *= p
        if p == 17:
            S17_saved = list(S)
            g17_saved = list(yg)
    return S17_saved, g17_saved


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions must stay enabled.")

    # 1. Strict zero-float parse & structural receipt checks
    receipt = json.loads(
        RECEIPT_PATH.read_text(encoding="utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
    )
    check_tree_no_floats(receipt)
    assert receipt["mission"] == "P4-TP-UNIFORM-PROMOTION-SURVEY-4"
    assert receipt["version"] == "v3.57A"
    assert receipt["conjecture_status"] == "OPEN_UNDER_OBJECTIVE_LEAN_KERNEL_IF_GATE"
    assert receipt["all_checks_ok"] is True
    op_rec = receipt["native_operator_receipts"]
    assert len(op_rec) >= 7
    for k, v in op_rec.items():
        assert isinstance(v, int) and not isinstance(v, bool) and v > 0, f"Invalid native receipt {k}={v}"

    # 2. Live SHA-256 verification of all 12 pinned upstream files
    pinned = receipt["pinned_upstream_sha256"]
    assert set(pinned.keys()) == set(EXPECTED_PINNED_PATHS.keys())
    for name, path in EXPECTED_PINNED_PATHS.items():
        live_sha = hashlib.sha256(path.read_bytes()).hexdigest()
        assert pinned[name] == live_sha, f"SHA mismatch on {name}"

    # 3. Independent cyclic-rank PairPlacement reconstruction through p = 19 + 1D-CRT control
    S17, g17 = verify_cyclic_rank_through_19(receipt)
    # Recompute 1D-CRT {1, 2} control on S17 -> 19
    W17 = 5 * 7 * 11 * 13 * 17
    n17 = len(g17)
    bad_live = [0 if ((S17[i] + j * W17) % 19 in (1, 2)) else 1 for j in range(19) for i in range(n17)]
    bad_kept = [u for u, ok in enumerate(bad_live) if ok]
    bad_ny = len(bad_kept)
    bad_cut = bad_kept + [bad_kept[0] + 19 * n17]
    bad_lens = [bad_cut[r + 1] - bad_cut[r] for r in range(bad_ny)]
    bad_gaps = [sum(g17[(bad_cut[r] + t) % n17] for t in range(bad_lens[r])) for r in range(bad_ny)]
    _, _, a19, b19 = twin_rails(19)
    b_ch2_tot = b_ch2_vio = b_ch3_tot = b_ch3_vio = 0
    b_ch3_min = 999
    for r in range(bad_ny):
        rn = r + 1 if r + 1 < bad_ny else 0
        c = ch_index(bad_lens[r] - 1, bad_lens[rn] - 1)
        if c == 2:
            b_ch2_tot += 1
            um = bad_cut[rn]
            s_in = g17[(um - 1) % n17] + g17[um % n17]
            if s_in % 19 not in (0, a19, b19) or s_in < a19:
                b_ch2_vio += 1
        elif c == 3:
            b_ch3_tot += 1
            mg = bad_gaps[r] if bad_lens[r] >= 3 else bad_gaps[rn]
            if mg < b_ch3_min:
                b_ch3_min = mg
            if mg < a19 + 2:
                b_ch3_vio += 1
    c_ctrl = receipt["track4_paired_ablations"]["ablation3_1dcrt_control_17_to_19"]
    assert c_ctrl["bad_ch2_total"] == b_ch2_tot and c_ctrl["bad_ch2_resonance_violations"] == b_ch2_vio > 0
    assert c_ctrl["bad_ch3_total"] == b_ch3_tot and c_ctrl["bad_ch3_below_a19_plus_2_violations"] == b_ch3_vio > 0
    assert c_ctrl["bad_ch3_min_merged_gap"] == b_ch3_min

    # Independently verify addressed 37->41 witnesses via #016 bPulse
    w_addr = receipt["track2_cyclic_rank_pair_placement"]["addressed_37_to_41_witness"]
    primes_le37 = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    W37 = 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37
    iso = w_addr["isolated_2merge"]
    kl, km, kr = iso["centers"]
    assert all(not strike(q, k) for k in (kl, km, kr) for q in primes_le37)
    assert (not strike(41, kl)) and strike(41, km) and (not strike(41, kr))
    assert iso["W_parent"] == W37 and iso["merged_gap"] == kr - kl
    assert iso["mid_grid_coord_010"]["t_wave"] * W37 + iso["mid_grid_coord_010"]["r_slot"] == km - 1
    for arm in iso["mid_arms_013"]:
        assert 41 * arm["u_cof"] + arm["rem"] == arm["address"]
        assert bpulse(41, arm["address"]) == arm["bpulse_016"]
    ch2w = w_addr["ch2_bilateral"]
    c1, c2, c3 = ch2w["centers"]
    assert all(not strike(q, k) for k in (c1, c2, c3) for q in primes_le37)
    assert strike(41, c1) and (not strike(41, c2)) and strike(41, c3)
    assert (c3 - c1) % 41 == ch2w["inner_sum_mod_41"]

    # 4. Load sealed X_17, X_31, X_37 from receipt_zerotail.json & verify 37->41 histograms + 41->43 parent ops
    ref_zt = json.loads(
        ZEROTAIL_PATH.read_text(encoding="utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
    )
    zt_cols: Dict[str, List[Counter]] = {}
    for step in ("13->17", "17->19", "29->31", "31->37"):
        zt_cols[step] = [Counter({(x, y): n for x, y, n in h}) for h in ref_zt["counts"][step]["child_histograms"]]
    X17 = sum(zt_cols["13->17"], Counter())
    X31 = sum(zt_cols["29->31"], Counter())
    X37 = sum(zt_cols["31->37"], Counter())

    h41 = receipt["track1_stage_extension_and_asymptotics"]["exact_37_to_41_headline"]
    c41 = [Counter({(x, y): n for x, y, n in h}) for h in h41["child_histograms_37_to_41"]]
    Y41 = sum(c41, Counter())
    assert sum(Y41.values()) == h41["count_Y41"] == 8499244879125 == 39 * sum(X37.values())
    assert sum(x * n for (x, _), n in Y41.items()) == h41["period_W41"] == 50708377254535 == 41 * W37
    assert max(max(pair) for pair in Y41) == h41["max_gap_Y41"] == 91
    assert all(h == Counter({(b, a): n for (a, b), n in h.items()}) for h in c41)
    ch0_41, _, ch2_41, two_41 = parent_ops(X37, 41)
    assert ch0_41 == c41[0]
    assert sum(ch2_41.values()) == sum(c41[2].values()) == h41["exact_ch2_count"] == 7982227671
    assert sum(two_41.values()) == h41["exact_two_merge_count"] == 432481162322

    # Independent 41->43 parent operator check
    ch0_43, res_43, ch2_43, two_43 = parent_ops(Y41, 43)
    p43 = receipt["track1_stage_extension_and_asymptotics"]["exact_full_period_41_to_43_parent_operators"]
    nx41 = sum(Y41.values())
    ny43 = 41 * nx41
    W43 = 43 * h41["period_W41"]
    assert p43["child_count_Y43"] == ny43 and p43["period_W43"] == W43
    assert p43["exact_ch0_count"] == sum(ch0_43.values())
    assert p43["exact_ch2_count"] == sum(ch2_43.values()) == 310734518734
    assert p43["exact_two_merge_count"] == sum(two_43.values()) == 16844648196404
    w43_par = max(x + y for x, y in Y41)
    mu43 = Q(W43, ny43)
    p43_by_th = {r["theta"]: r for r in p43["tilts"]}
    for th in (Q(1, 100), Q(1, 10), Q(13, 20)):
        g = order50_grid(th / mu43, w43_par)
        mx = h_mean(Y41, g)
        MX = 1 + mx
        cx = h_centered(Y41, g, mx, nx41)
        ex = mx * mx
        bt = -Q(12 * 43 - 8, 43 * 43 * 41) * cx
        rt = h_centered(res_43, g, mx, ny43)
        ds2 = Q(sum(n * (g[x + y] - g[x] - g[y]) for (x, y), n in two_43.items()), ny43 * SCALE)
        ms_lb = (Q(2, 41) * mx + ds2) ** 2
        o2_in = (MX * MX) * Q(sum(n * g[x] * g[y] for (x, y), n in ch2_43.items()), ny43 * SCALE * SCALE)
        rc2 = Q(41, 4) * Q(sum(n * g[x] * g[y] for (x, y), n in ch2_43.items()), nx41 * SCALE * SCALE) / ex
        row = p43_by_th[str(th)]
        assert row["Res_e_over_Bulk"] == dec_str_q(rt / bt, 8)
        assert row["o2_inner_over_ms_lb"] == dec_str_q(o2_in / ms_lb, 6)
        assert row["R_Ch2"] == dec_str_q(rc2, 6)

    # 5. Independent exact-Q verification of all 6 exact_rational_spot_checks (17->19, 31->37, 37->41)
    spot_inputs = {
        "17->19": (19, X17, zt_cols["17->19"], 5 * 7 * 11 * 13 * 17 * 19),
        "31->37": (37, X31, zt_cols["31->37"], W37),
        "37->41": (41, X37, c41, 41 * W37),
    }
    spots = receipt["exact_rational_spot_checks"]
    assert len(spots) == 6
    for sp in spots:
        p, X, cols, W_Y = spot_inputs[sp["step"]]
        th = Q(sp["theta"])
        nx = sum(X.values())
        ny = (p - 2) * nx
        Y = sum(cols, Counter())
        _, _, _, two_p = parent_ops(X, p)
        width = max(max(x + y for x, y in X), max(max(pair) for pair in Y))
        g = order50_grid(th / Q(W_Y, ny), width)
        mx, my = h_mean(X, g), h_mean(Y, g)
        MX, MY = 1 + mx, 1 + my
        cx = h_centered(X, g, mx, nx)
        cy = h_centered(Y, g, my, ny)
        ey = my * my
        o = [h_centered(h, g, mx, ny) for h in cols]
        ds2 = Q(sum(n * (g[x + y] - g[x] - g[y]) for (x, y), n in two_p.items()), ny * SCALE)
        ms_lb = (Q(2, p - 2) * mx + ds2) ** 2
        ms = (my - mx) ** 2
        D_nt = Q((p - 2) ** 2, p * p) * cx - o[0] - o[1]
        S_2m = ms_lb - o[2] - o[3]
        lhs_w = MY - Q(p - 4, p - 2) * MX - Q(2, p - 2) * (MX * MX + cx)
        dpure = 4 * MX * (MX - 1) ** 2 / ((p - 2) * (p - 2 * MX))
        assert Q(*sp["CX_rat"]) == cx
        assert Q(*sp["CY_rat"]) == cy
        assert Q(*sp["EY_rat"]) == ey
        assert Q(*sp["D_noTail_rat"]) == D_nt
        assert Q(*sp["S_twoMerge_rat"]) == S_2m
        for idx_o in range(4):
            assert Q(*sp[f"oldCh{idx_o}_rat"]) == o[idx_o]
        assert Q(*sp["ms_2merge_lb_rat"]) == ms_lb
        assert Q(*sp["mshift_sq_rat"]) == ms
        assert Q(*sp["lhs_wake_rat"]) == lhs_w
        assert Q(*sp["dPureCushion_rat"]) == dpure
        assert D_nt > 0 and S_2m > 0 and cy < 0 and lhs_w <= dpure

    # 6. Independent verification of ALL 3 `37->41` TiltPolyCert coefficient tables (181 pairs x 3)
    certs = receipt["track1_stage_extension_and_asymptotics"]["continuous_tilt_poly_certs_all6_post17"]
    assert len(certs) == 6
    for step, cobj in certs.items():
        assert cobj["gain_cap_le_350000"] is True and cobj["error_lt_cost_cap"] is True
        for ch_name in ("noTail", "sink", "negative_cov"):
            assert cobj["channels"][ch_name]["passes_target_with_cost_cap"] is True
    c41_cert = certs["37->41"]
    assert c41_cert["width"] == 91 and c41_cert["width_le_88_v354_checkRange"] is False
    max_t_41 = Q(*c41_cert["max_t_rat"])
    assert max_t_41 == Q(13 * 8499244879125, 20 * 50708377254535) / (1 - Q(13 * 8499244879125, 20 * 50708377254535))
    for ch_name in ("noTail", "sink", "negative_cov"):
        ch_rec = c41_cert["channels"][ch_name]
        rows = ch_rec["compressed_coeffs"]
        cover = Q(*ch_rec["cover_endpoint_rat"])
        assert len(rows) == 181 and ch_rec["degree"] == 180 and cover >= max_t_41
        min_r = None
        for u_val, v_val in rows:
            assert v_val > 0 and u_val > 0
            r_val = Q(u_val, v_val)
            assert r_val > Q(1, FLOORS[ch_name]) + COST_CAP
            if min_r is None or r_val < min_r:
                min_r = r_val
        assert min_r == Q(*ch_rec["compressed_lower_over_EY_rat"])
        for t_pt in (Q(1, 1000), max_t_41, cover):
            num_d, den_d = eval_ideal(X37, c41, two_41, 41, t_pt, 91)[ch_name]
            A_val = Q(0)
            B_val = Q(0)
            y_pow = Q(1)
            for u_val, v_val in reversed(rows):
                A_val = A_val * t_pt + y_pow * u_val
                B_val = B_val * t_pt + y_pow * v_val
                y_pow *= cover - t_pt
            assert A_val * den_d == B_val * num_d

    # Constant-floor arithmetic breakdown check
    cfb = receipt["track1_stage_extension_and_asymptotics"]["constant_floor_breakdown_primes"]
    assert cfb["sink_1_over_800_impossible_from_p"] == 59
    assert Q(4, 53 * 53) > Q(1, 800) > Q(4, 59 * 59)

    # 7. Independent full 9,586-prime Decimal verification of Track 3 WindowReadout obstruction
    primes = indep_prime_bank(100003)
    wr = receipt["track3_global_wake_beta_and_full_chain_audit"]["window_readout_obstruction_audit"]
    spot_by_p = {r["p"]: r for r in wr["spotlight_primes"]}
    with localcontext() as ctx:
        ctx.prec = 50
        d1, d2, d3 = Decimal(1), Decimal(2), Decimal(3)
        th_p = Decimal(13) / Decimal(20)
        mu_d = d1
        ln_N = Decimal(0)
        cnt_aud = p_prod = p_th1 = 0
        for idx, p in enumerate(primes[:-1]):
            if p < 5:
                continue
            dp = Decimal(p)
            mu_d *= dp / (dp - d2)
            ln_N += (dp - d2).ln()
            if p < 17:
                continue
            pn = primes[idx + 1]
            W_tw = max(0, (pn * pn - 2) // 6 - ((p * p + 1) // 6 + 1) + 1)
            ln_3N = d3.ln() + ln_N
            w_req_p = (mu_d * ln_3N) / th_p
            w_req_1 = mu_d * ln_3N
            cnt_aud += 1
            if Decimal(W_tw) >= w_req_p:
                p_prod += 1
            if Decimal(W_tw) >= w_req_1:
                p_th1 += 1
            if p in spot_by_p:
                sr = spot_by_p[p]
                assert sr["p_next"] == pn and sr["W_twin"] == W_tw
                assert sr["W_req_beta_2_13"] == f"{w_req_p:.2f}"
                assert sr["W_req_theta_1"] == f"{w_req_1:.2f}"
        assert cnt_aud == wr["total_primes_audited"] == 9586
        assert p_prod == wr["non_vacuous_passes_beta_2_13"] == 0
        assert p_th1 == wr["non_vacuous_passes_theta_1"] == 0

    # 8. Paired ablation summary checks
    ac = receipt["track4_paired_ablations"]["counts"]
    assert ac["total_post17_cells"] == 84
    assert ac["ab1_2merge_beats_o23"] == 84 and ac["ab1_2merge_beats_o2"] == 84
    assert ac["ab1_dilution_beats_o23"] < 84 and ac["ab1_dilution_beats_o2"] < 84
    assert ac["ab2_noTail_pass"] == 84 and ac["ab2_zoneR_signed_neg"] == 84
    assert ac["ab2_T1_bp_pass"] == 0 and ac["ab2_M_exp_pass"] == 0
    assert ac["ab3_true_o2_beats_true_ms_at_13_20"] == 6
    assert ac["ab3_blind_bernoulli_o2_beats_true_ms_at_13_20"] == 0
    assert ac["wake_MY_le_phi0"] == 84 and ac["wake_step_le_dPure_alone"] == 84

    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
