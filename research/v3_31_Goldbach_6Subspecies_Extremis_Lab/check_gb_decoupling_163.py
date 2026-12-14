#!/usr/bin/env python3
"""Independent exact-integer / Fraction checker for P3-GB-DECOUPLING-PROBE.

Completely independent code path from probe_gb_decoupling_163.py (zero shared imports):
  - Per-number trial division for primes (instead of #171 recursive promotion).
  - Direct per-number roughness tests (instead of first-owner phase ledger).
  - Direct residue-bucket nested (i, j) pair scan for A_k(E) and Avg(P) (instead of bitmask popcount).
  - Direct Python range-length residue counts on [7, P2) for Avg(I) (instead of divmod formula).
  - Literal full-product Model 3 weight evaluation over all odd head primes (no B_all shortcut).
  - Linear-scan Pronic K(a, 2) rung brackets (instead of bisect_right).
  - Literal #169 weightedGramEnergyRat & Diag sums.
  - Independent Part 1 #163 lifted-period & Part 3A signed-pair identity verification.
  - Rebuilds the entire 257-row exact-Fraction headline byte-for-byte and checks zero JSON floats.
"""

import hashlib
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

sys.set_int_max_str_digits(0)

LAB = Path(__file__).resolve().parent
PROBE_RECEIPT = LAB / "receipt_gb_decoupling_163.json"
OUT_RECEIPT = LAB / "receipt_gb_decoupling_163_checker.json"

OPS = {}


def tick(name, n=1):
    OPS[name] = OPS.get(name, 0) + n


def fstr(fr):
    if fr is None:
        return None
    f = Fraction(fr)
    return f"{f.numerator}/{f.denominator}"


def assert_no_floats(obj, path="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden float at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{i}]")


def is_prime_td(n):
    if n < 2:
        return False
    if n == 2 or n == 3:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


PRIME_RANGE_CACHE = {}


def primes_between(a, b):
    key = (a, b)
    if key not in PRIME_RANGE_CACHE:
        PRIME_RANGE_CACHE[key] = [n for n in range(a, b) if is_prime_td(n)]
        tick("trial_division_prime_scans")
    return PRIME_RANGE_CACHE[key]


def is_rough_direct(n, head_primes):
    for p in head_primes:
        if n % p == 0:
            return False
    return True


def build_pronic_rulers_indep(limit):
    fac = set()
    v, n = 1, 0
    while True:
        fac.add(v)
        if v > limit:
            break
        n += 1
        v *= n
    prim = {1}
    v = 1
    for p in primes_between(2, 60):
        v *= p
        prim.add(v)
        if v > limit:
            break
    k2 = set()
    a = 1
    while True:
        v = a * (a + 1)
        k2.add(v)
        if v > limit:
            break
        a += 1
    return {
        "rung_FP_K2": sorted(fac | prim | k2),
        "rung_K2_only": sorted({1} | k2),
    }


def rung_linear(Q, ruler):
    lo = Fraction(0)
    hi = Fraction(0)
    for q in Q:
        below = 1
        above = None
        for r in ruler:
            if r <= q:
                below = r
            else:
                above = r
                break
        hi += Fraction(1, below)
        lo += Fraction(1, above)
    tick("linear_rung_brackets")
    return lo, hi


# Direct nested residue-class pair-step scan on P (cached per unique (c3, P2, max_late))
DIRECT_P_STEP_CACHE = {}


def direct_P_step_table(c3, P2, late):
    key = (c3, P2, late[-1] if late else 0)
    if key not in DIRECT_P_STEP_CACHE:
        P = primes_between(c3 + 1, P2)
        per_q_steps = {}
        A_k_late = {}
        avg_P_late = Fraction(0)
        for q in late:
            buckets = [[] for _ in range(q)]
            for x in P:
                buckets[x % q].append(x)
            max_step = (P2 - 1) // q
            step_counts = [0] * (max_step + 1)
            q_ord_pairs = 0
            for r in range(1, q):
                xs = buckets[r]
                m = len(xs)
                if m >= 2:
                    q_ord_pairs += m * (m - 1)
                    for i in range(m - 1):
                        xi = xs[i]
                        for j in range(i + 1, m):
                            step_counts[(xs[j] - xi) // q] += 1
            n_nz = q - 1
            qk = {}
            for k in range(2, max_step + 1, 2):
                c = step_counts[k]
                if c:
                    qk[k] = c
                    A_k_late[k] = A_k_late.get(k, Fraction(0)) + Fraction(2 * q * c, n_nz)
            assert sum(2 * c for c in qk.values()) == q_ord_pairs
            per_q_steps[q] = (qk, q_ord_pairs)
            avg_P_late += Fraction(q * q_ord_pairs, n_nz)
            tick("direct_nested_pair_scans")
        DIRECT_P_STEP_CACHE[key] = (P, per_q_steps, A_k_late, avg_P_late)
    return DIRECT_P_STEP_CACHE[key]


# Direct range-length Avg(I) table per unique (P2, max_late)
DIRECT_I_AVG_CACHE = {}


def direct_int_window_avg(P2, late):
    key = (P2, late[-1] if late else 0)
    if key not in DIRECT_I_AVG_CACHE:
        tbl = {}
        for q in late:
            sp = 0
            ssq = 0
            for r in range(1, q):
                first = 7 + ((r - 7) % q)
                c = len(range(first, P2, q))
                sp += c * (c - 1)
                ssq += c * c
            n_nz = q - 1
            tbl[q] = (Fraction(q * sp, n_nz), Fraction(q * ssq, n_nz))
        tick("direct_int_window_avgs", len(late))
        DIRECT_I_AVG_CACHE[key] = tbl
    return DIRECT_I_AVG_CACHE[key]


def literal_model_weight(mname, k, E, head):
    """Literal full-product weight over head primes <= C3 (zero shortcuts)."""
    if mname == "M0":
        return Fraction(1, 1)
    w = Fraction(1, 1)
    for p in head:
        if p == 2 or E % p == 0:
            continue
        if mname == "M1a":
            if p >= 5 and k % p == 0:
                f = Fraction(p - 1, p - 2)
                w *= f * f
        elif mname == "M1b":
            if k % p == 0:
                f = Fraction(p - 1, p - 2)
                w *= f * f
        elif mname == "M1c":
            if p == 3:
                w *= Fraction(2, 1) if (k % 3 == 0) else Fraction(0, 1)
            elif k % p == 0:
                f = Fraction(p - 1, p - 2)
                w *= f * f
        elif mname == "M2":
            if k % p == 0:
                w *= Fraction(p - 1, p - 2)
        elif mname == "M3":
            if k % p == 0:
                w *= Fraction(p - 1, p - 2)
            else:
                w *= Fraction((p - 3) * (p - 1), (p - 2) * (p - 2))
    return w


def check_part1_row(row):
    """Independently re-verify a Part 1 #163 lifted-period independence entry."""
    E = row["E"]
    k = row["k"]
    q = row["q"]
    anchor_a = row["anchor_a"]
    head_k = primes_between(2, 100)[:k]
    W_k = 1
    phi_W = 1
    s_W = 1
    for p in head_k:
        W_k *= p
        phi_W *= (p - 1)
        s_W *= (p - (1 if E % p == 0 else 2))
    if W_k != row["W_k"] or phi_W != row["phi_W"] or s_W != row["S_W"]:
        return False
    period = q * W_k
    cnt_I = 0
    cnt_Y = 0
    cnt_P = 0
    cnt_S = 0
    rE = E % q
    for X in range(anchor_a, anchor_a + period):
        if X % period != (X % W_k) + W_k * ((X // W_k) % q):
            return False
        if X % q == rE:
            cnt_I += 1
            yr = is_rough_direct(E - X, head_k)
            xr = is_rough_direct(X, head_k)
            if yr:
                cnt_Y += 1
            if xr:
                cnt_P += 1
                if yr:
                    cnt_S += 1
    tick("indep_163_period_checks")
    return (cnt_I == W_k and cnt_Y == phi_W and cnt_P == phi_W and cnt_S == s_W)


def check_target(E, rulers):
    c3 = 0
    while (c3 + 1) ** 3 <= E:
        c3 += 1
    p0 = c3 + 1
    while not is_prime_td(p0):
        p0 += 1
    P2 = p0 * p0
    sq = isqrt(E)
    window_len = P2 - 7
    head = primes_between(2, c3 + 1)
    late = primes_between(c3 + 1, sq + 1)
    Q = [q for q in late if E % q != 0]
    Qdiv = [q for q in late if E % q == 0]

    P, per_q_steps, A_k_late, avg_P_late = direct_P_step_table(c3, P2, late)
    int_avg_tbl = direct_int_window_avg(P2, late)

    S = [x for x in P if E - x >= 2 and is_rough_direct(E - x, head)]
    s = len(S)
    rho = Fraction(s, len(P))
    rho2 = rho * rho

    hits_S = {q: [x for x in S if (E - x) % q == 0] for q in Q}
    hits_P = {q: [x for x in P if (E - x) % q == 0] for q in Q}
    Udiv = sum(1 for x in S if any((E - x) % q == 0 for q in Qdiv))
    tick("direct_q_scans", len(Q))

    H = sum((Fraction(1, q) for q in Q), Fraction(0))
    e169 = sum((q * (Fraction(len(hits_S[q]), s) - Fraction(1, q)) ** 2 for q in Q), Fraction(0))
    diag = sum(
        (q * (len(hits_S[q]) * (1 - Fraction(1, q)) ** 2 + Fraction(s - len(hits_S[q]), q * q)) for q in Q),
        Fraction(0),
    ) / (s * s)
    u = Fraction(Udiv, s)
    M_margin = 1 - H - u
    Dfirst = Fraction(sum(len(hits_S[q]) for q in Q), s) - H
    pair_mass = sum(q * len(hits_S[q]) * (len(hits_S[q]) - 1) for q in Q)
    budget = s * (s - 1) * (H + 2 * Dfirst) + s * s * (M_margin * M_margin / H - diag)

    # Pronic K(a, 2) brackets
    pronic_pass = {}
    for rn, ruler in rulers.items():
        _, bhi = rung_linear(Q, ruler)
        mu = 1 - bhi - u
        pronic_pass[rn] = bool(bhi + u < 1 and mu > 0 and bhi * e169 < mu * mu)

    # Exact A_k(E), E_k(E), S_k(E)
    A_k = dict(A_k_late)
    avg_P = avg_P_late
    for q in Qdiv:
        qk, q_ord = per_q_steps[q]
        n_nz = q - 1
        avg_P -= Fraction(q * q_ord, n_nz)
        for k, c in qk.items():
            nv = A_k[k] - Fraction(2 * q * c, n_nz)
            if nv:
                A_k[k] = nv
            else:
                del A_k[k]

    E_k = {}
    S_k = {}
    on_P = 0
    for q in Q:
        xp = hits_P[q]
        on_P += q * len(xp) * (len(xp) - 1)
        for i in range(len(xp) - 1):
            xi = xp[i]
            for j in range(i + 1, len(xp)):
                kq = (xp[j] - xi) // q
                E_k[kq] = E_k.get(kq, 0) + 2 * q
        xs = hits_S[q]
        for i in range(len(xs) - 1):
            xi = xs[i]
            for j in range(i + 1, len(xs)):
                kq = (xs[j] - xi) // q
                S_k[kq] = S_k.get(kq, 0) + 2 * q

    DR = Fraction(pair_mass) / (rho2 * avg_P)

    # Independent Part 2 bisection quantities
    W_list = [1]
    phi_list = [1]
    for p in head:
        W_list.append(W_list[-1] * p)
        phi_list.append(phi_list[-1] * (p - 1))

    k_fit_q = {}
    for q in Q:
        kf = 0
        while kf + 1 <= len(head) and q * W_list[kf + 1] <= window_len:
            kf += 1
        k_fit_q[q] = kf

    distinct_kf = sorted(set(k_fit_q.values()))
    # Direct roughness counts on I = [7, P2) and P for each fitting stage + full head
    y_I_cnt = {}
    y_P_cnt = {}
    for kf in distinct_kf + [len(head)]:
        hk = head[:kf]
        y_I_cnt[kf] = sum(1 for x in range(7, P2) if is_rough_direct(E - x, hk))
        y_P_cnt[kf] = sum(1 for x in P if is_rough_direct(E - x, hk))

    full_pair_num = Fraction(0)
    full_pair_den = Fraction(0)
    dr1_num = Fraction(0)
    dr1_den = Fraction(0)
    dr1_L2_num = Fraction(0)
    dr1_L2_den = Fraction(0)
    dr2_num = 0
    avg_I_tot = Fraction(0)
    drP_kf_num = Fraction(0)
    drP_kf_den = Fraction(0)
    for q in Q:
        kf = k_fit_q[q]
        hk = head[:kf]
        Wk = W_list[kf]
        phik = phi_list[kf]
        tq = window_len // (q * Wk)
        nIf = tq * Wk
        nYf = tq * phik
        rp = Fraction(phik, Wk)
        full_pair_num += q * nYf * (nYf - 1)
        full_pair_den += rp * rp * q * nIf * (nIf - 1)

        first = 7 + ((E - 7) % q)
        c_kf = sum(1 for x in range(first, P2, q) if is_rough_direct(E - x, hk))
        c_full = sum(1 for x in range(first, P2, q) if is_rough_direct(E - x, head))
        rho_i_kf = Fraction(y_I_cnt[kf], window_len)
        ap_q, asq_q = int_avg_tbl[q]
        avg_I_tot += ap_q
        dr1_num += q * c_kf * (c_kf - 1)
        dr1_den += rho_i_kf * rho_i_kf * ap_q
        dr1_L2_num += q * c_kf * c_kf
        dr1_L2_den += rho_i_kf * rho_i_kf * asq_q
        dr2_num += q * c_full * (c_full - 1)

        c_pkf = sum(1 for x in hits_P[q] if is_rough_direct(E - x, hk))
        rho_p_kf = Fraction(y_P_cnt[kf], len(P))
        _, q_ord = per_q_steps[q]
        avg_P_q = Fraction(q * q_ord, q - 1)
        drP_kf_num += q * c_pkf * (c_pkf - 1)
        drP_kf_den += rho_p_kf * rho_p_kf * avg_P_q

    rho_i_full = Fraction(y_I_cnt[len(head)], window_len)
    DR_full_pair = full_pair_num / full_pair_den
    DR_1 = dr1_num / dr1_den
    DR_1_L2 = dr1_L2_num / dr1_L2_den
    DR_2 = Fraction(dr2_num) / (rho_i_full * rho_i_full * avg_I_tot)
    DR_P0 = Fraction(on_P, 1) / avg_P
    DR_P_kfit = drP_kf_num / drP_kf_den

    # Models 0..3 via literal full-product weight evaluation
    all_ks = sorted(set(A_k.keys()) | set(E_k.keys()))
    model_ratios = {}
    for mname in ("M0", "M1a", "M1b", "M1c", "M2", "M3"):
        wm = {k: literal_model_weight(mname, k, E, head) for k in all_ks}
        pred_avg = sum((rho2 * v * wm[k] for k, v in A_k.items()), Fraction(0))
        model_ratios[mname + "_avg"] = Fraction(pair_mass) / pred_avg if pred_avg > 0 else None
        if mname == "M3":
            pred_exP = sum((rho2 * Fraction(v) * wm[k] for k, v in E_k.items()), Fraction(0))
            model_ratios["M3_exP"] = Fraction(pair_mass) / pred_exP if pred_exP > 0 else None
    tick("literal_model_evals")

    # S_slices
    S_sl = {
        "k_le_10": 0, "k_11_60": 0, "k_gt_60": 0,
        "div3": 0, "ndiv3": 0, "div5": 0, "ndiv5": 0, "div7": 0, "ndiv7": 0,
    }
    for k, v in S_k.items():
        if k <= 10:
            S_sl["k_le_10"] += v
        elif k <= 60:
            S_sl["k_11_60"] += v
        else:
            S_sl["k_gt_60"] += v
        S_sl["div3" if k % 3 == 0 else "ndiv3"] += v
        S_sl["div5" if k % 5 == 0 else "ndiv5"] += v
        S_sl["div7" if k % 7 == 0 else "ndiv7"] += v

    return {
        "E": E, "S": s, "P_card": len(P), "Q_unsh": len(Q),
        "pair_mass": pair_mass,
        "pair_over_budget": fstr(Fraction(pair_mass) / budget),
        "DR": fstr(DR),
        "DR_full_pair": fstr(DR_full_pair),
        "DR_1_kfit_I": fstr(DR_1),
        "DR_1_L2_kfit_I": fstr(DR_1_L2),
        "DR_2_C3_I": fstr(DR_2),
        "DR_P0_ephas": fstr(DR_P0),
        "DR_P_kfit": fstr(DR_P_kfit),
        "M0_pm_over_avg": fstr(model_ratios["M0_avg"]),
        "M1a_pm_over_avg": fstr(model_ratios["M1a_avg"]),
        "M1b_pm_over_avg": fstr(model_ratios["M1b_avg"]),
        "M1c_pm_over_avg": fstr(model_ratios["M1c_avg"]),
        "M2_pm_over_avg": fstr(model_ratios["M2_avg"]),
        "M3_pm_over_avg": fstr(model_ratios["M3_avg"]),
        "M3_pm_over_exP": fstr(model_ratios["M3_exP"]),
        "pronic_FP_K2_pass": pronic_pass["rung_FP_K2"],
        "pronic_K2_only_pass": pronic_pass["rung_K2_only"],
        "S_slices": S_sl,
    }


def main():
    probe = json.loads(PROBE_RECEIPT.read_text(encoding="utf-8"))
    assert_no_floats(probe, "probe_receipt")

    max_sq = max(isqrt(row["E"] + 12) for row in probe["headline"])
    rulers = build_pronic_rulers_indep(max_sq)

    # Independently verify Part 1 #163 lifted-period entries
    part1_ok = all(check_part1_row(r) for r in probe["part1_lifted_independence_163"])

    # Independently verify Part 3A algebraic identity for all odd primes <= max C3
    max_c3 = max(row["C3"] for row in probe["core37_rows"] + probe["dense_1e8_rows"])
    odd_ps = primes_between(3, max_c3 + 1)
    part3a_ok = all(
        (p - 2) + (p - 2) * (p - 3) == (p - 2) * (p - 2)
        and Fraction(1, p - 1) * Fraction(p - 1, p - 2)
        + Fraction(p - 2, p - 1) * Fraction((p - 3) * (p - 1), (p - 2) * (p - 2)) == 1
        for p in odd_ps
    )
    tick("indep_signed_identity_checks", len(odd_ps))

    # Independently rebuild all 257 headline rows
    rebuilt_by_E = {}
    mine = []
    for row in probe["headline"]:
        E = row["E"]
        if E not in rebuilt_by_E:
            rebuilt_by_E[E] = check_target(E, rulers)
        mine.append(rebuilt_by_E[E])

    probe_bytes = json.dumps(probe["headline"], sort_keys=True, separators=(",", ":")).encode("utf-8")
    mine_bytes = json.dumps(mine, sort_keys=True, separators=(",", ":")).encode("utf-8")
    mismatches = [m["E"] for m, p in zip(mine, probe["headline"]) if m != p]
    mine_sha = hashlib.sha256(mine_bytes).hexdigest()

    checks = {
        "probe_receipt_zero_floats": True,
        "indep_part1_163_period_all_ok": part1_ok,
        "indep_part3a_signed_identity_all_ok": part3a_ok,
        "headline_257_byte_identical": (probe_bytes == mine_bytes),
        "headline_sha256_match": (mine_sha == probe["headline_sha256"]),
        "zero_mismatched_targets": (len(mismatches) == 0),
        "all_257_pair_lt_budget_confirmed": all(Fraction(m["pair_over_budget"]) < 1 for m in mine),
    }

    out = {
        "suite": "P3-GB-DECOUPLING-PROBE independent checker",
        "lab": "v3_31_Goldbach_6Subspecies_Extremis_Lab",
        "all_checks_ok": all(checks.values()),
        "integrity_checks": checks,
        "targets_checked": len(mine),
        "unique_E_checked": len(rebuilt_by_E),
        "part1_rows_checked": len(probe["part1_lifted_independence_163"]),
        "part3a_odd_primes_checked": len(odd_ps),
        "mismatched_E": mismatches[:20],
        "native_operator_receipts": dict(sorted(OPS.items())),
        "headline_sha256": mine_sha,
    }

    assert_no_floats(out, "checker_receipt")
    OUT_RECEIPT.write_text(json.dumps(out, sort_keys=True, indent=1) + "\n", encoding="utf-8")
    print("all_checks_ok", out["all_checks_ok"], "targets", len(mine), "unique_E", len(rebuilt_by_E))
    print("checks", json.dumps(checks))
    print("headline_sha256", mine_sha)
    return 0 if out["all_checks_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
