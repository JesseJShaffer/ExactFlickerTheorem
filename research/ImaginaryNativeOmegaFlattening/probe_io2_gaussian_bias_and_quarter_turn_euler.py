#!/usr/bin/env python3
"""
Probe IO2: Zero-Flip Monotone Gaussian Bias D_P^{Z[i]}, Quarter-Turn Euler Product,
and 2D W^2 Gamorial Odd-Species Identity.
"""

from __future__ import annotations

from typing import Dict, List, Tuple

from mpmath import mp

from io_common import (
    Int2,
    b_pulse_gauss,
    gauss_mul,
    gauss_norm,
    gauss_rotor,
    rational_primes_up_to,
)


def _divisor_weights_w2_gauss(ps: List[Int2], v: int) -> List[Tuple[Int2, int]]:
    entries: List[Tuple[Int2, int]] = [((1, 0), 1)]
    for pi in ps:
        nxt: List[Tuple[Int2, int]] = []
        p2 = gauss_mul(pi, pi)
        for d, c in entries:
            nxt.append((d, c))
            if v - 1 != 0:
                nxt.append((gauss_mul(d, pi), c * (v - 1)))
            if v != 0:
                nxt.append((gauss_mul(d, p2), c * (-v)))
        entries = nxt
    return entries


def _divisor_weights_w_v0_gauss(ps: List[Int2]) -> List[Tuple[Int2, int]]:
    entries: List[Tuple[Int2, int]] = [((1, 0), 1)]
    for pi in ps:
        nxt: List[Tuple[Int2, int]] = []
        for d, c in entries:
            nxt.append((d, c))
            nxt.append((gauss_mul(d, pi), -c))
        entries = nxt
    return entries


def run_probe_io2(gauss_data: Dict[str, object]) -> Dict[str, object]:
    primaries: List[Int2] = gauss_data["primaries"]  # type: ignore[assignment]
    primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    factors_map: Dict[Int2, List[Tuple[Int2, int]]] = gauss_data["factors_map"]  # type: ignore[assignment]
    big_om: Dict[Int2, int] = gauss_data["big_omega_map"]  # type: ignore[assignment]
    mobius_map: Dict[Int2, int] = gauss_data["mobius_map"]  # type: ignore[assignment]

    with mp.workdps(50):
        chi4_seq = [0, 1, 0, -1]
        zeta_qi_2 = mp.zeta(2) * mp.catalan
        recip_qi_2 = 1 / zeta_qi_2

        # 2A: Zero-flip monotone descent of D_P^{Z[i]} over Gaussian primes N(pi) <= 2,000
        primes_2000 = [pi for pi in primes if gauss_norm(pi) <= 2000]
        assert len(primes_2000) == 302
        prod_term = mp.mpf(1)
        dp_prev = zeta_qi_2 - recip_qi_2
        sign_flips = 0
        monotone_failures = 0
        max_peel_err = mp.mpf(0)
        dp_samples: List[Dict[str, object]] = []

        for idx, pi in enumerate(primes_2000, start=1):
            n_pi = mp.mpf(gauss_norm(pi))
            inv_n2 = 1 / (n_pi * n_pi)
            inv_n4 = inv_n2 * inv_n2
            prod_term *= (1 - inv_n2) ** 2
            dp_cur = zeta_qi_2 * prod_term - recip_qi_2
            if dp_cur <= 0:
                sign_flips += 1
            if not (dp_cur < dp_prev):
                monotone_failures += 1
            peel_rhs = (dp_prev + recip_qi_2) * (2 * inv_n2 - inv_n4)
            peel_err = abs((dp_prev - dp_cur) - peel_rhs)
            max_peel_err = max(max_peel_err, peel_err)
            assert peel_err < mp.mpf("1e-35")
            if idx in (1, 2, 3, 4, 10, 50, 150, 302):
                dp_samples.append(
                    {
                        "step": idx,
                        "pi": list(pi),
                        "norm_pi": gauss_norm(pi),
                        "D_P_Zi": float(dp_cur),
                    }
                )
            dp_prev = dp_cur

        assert sign_flips == 0 and monotone_failures == 0

        # Explicit inert pairing verification for p == 3 (mod 4) up to 43
        inert_primes = [p for p in rational_primes_up_to(43) if p % 4 == 3]
        max_inert_pair_err = mp.mpf(0)
        for p in inert_primes:
            p2 = mp.mpf(p) ** (-2)
            p4 = p2 * p2
            lhs = ((1 - p2) ** 2) * ((1 + p2) ** 2)
            rhs = (1 - p4) ** 2
            max_inert_pair_err = max(max_inert_pair_err, abs(lhs - rhs))
            assert lhs < 1

        # 2B: 2D Quarter-Turn Euler product G_{i,Z[i]}(s), conjugate-paired energy & Liouville
        # Pre-extract norms grouped by prime vs primary to keep evaluations instantaneous
        s_points = [
            ("2.0", mp.mpf("2.0")),
            ("2.5", mp.mpf("2.5")),
            ("2.0+3i", mp.mpf("2.0") + 3 * mp.j),
            ("2.0+6.02095i", mp.mpf("2.0") + mp.mpf("6.02095") * mp.j),
        ]
        euler_checks: List[Dict[str, object]] = []
        primary_norms_and_om = [(gauss_norm(a), big_om[a]) for a in primaries]
        prime_norms = [gauss_norm(pi) for pi in primes]

        for label, s_val in s_points:
            # Direct Dirichlet partial sum over N(alpha) <= 10,000
            dir_gi = mp.fsum(
                (mp.j ** om) * (mp.mpf(n_a) ** (-s_val)) for n_a, om in primary_norms_and_om
            )
            eul_gi = mp.fprod(1 / (1 - mp.j * (mp.mpf(n_p) ** (-s_val))) for n_p in prime_norms)
            eul_gmi = mp.fprod(1 / (1 + mp.j * (mp.mpf(n_p) ** (-s_val))) for n_p in prime_norms)
            pair_prod_expected = mp.fprod(1 / (1 + mp.mpf(n_p) ** (-2 * s_val)) for n_p in prime_norms)

            zeta_qi_2s = mp.zeta(2 * s_val) * mp.dirichlet(2 * s_val, chi4_seq)
            zeta_qi_4s = mp.zeta(4 * s_val) * mp.dirichlet(4 * s_val, chi4_seq)
            exact_pair_ratio = zeta_qi_4s / zeta_qi_2s

            dir_eul_diff = float(abs(dir_gi - eul_gi))
            pair_alg_err = float(abs(eul_gi * eul_gmi - pair_prod_expected))
            pair_ratio_err = float(abs(eul_gi * eul_gmi - exact_pair_ratio))
            tol_dir = 2e-3 if mp.re(s_val) == 2 else 2e-5
            assert dir_eul_diff < tol_dir, f"Dirichlet vs Euler mismatch at {label}: {dir_eul_diff}"
            assert pair_alg_err < 1e-40
            assert pair_ratio_err < 1e-10

            euler_checks.append(
                {
                    "s": label,
                    "abs_G_i_dir_minus_euler": dir_eul_diff,
                    "pair_prod_alg_err": pair_alg_err,
                    "pair_prod_vs_zetaQi_4s_over_2s_err": pair_ratio_err,
                }
            )

        # 2D Liouville check at s = 2.5
        s_25 = mp.mpf("2.5")
        dir_liou = mp.fsum(((-1) ** om) * (mp.mpf(n_a) ** (-s_25)) for n_a, om in primary_norms_and_om)
        exact_liou = (mp.zeta(5) * mp.dirichlet(5, chi4_seq)) / (mp.zeta(s_25) * mp.dirichlet(s_25, chi4_seq))
        liou_diff = float(abs(dir_liou - exact_liou))
        assert liou_diff < 1e-5

        # 2D W^2 Gamorial exact trace & 2 O_{W,Z[i]} = S^{(1)} - S^{(-1)}
        # Precompute prefix sums once for V = 2000 and J = 10 (`(4/2000)^20 ~ 1e-54`)
        ps_w: List[Int2] = [(1, 1), (1, 2), (2, 1), (3, 0)]
        v_2d = 2000
        j_max_2d = 10
        prim_2000 = [a for a in primaries if gauss_norm(a) <= v_2d]
        prim_2000_norms = [gauss_norm(a) for a in prim_2000]
        prim_2000_inv2 = [mp.mpf(1) / mp.mpf(na * na) for na in prim_2000_norms]
        prim_2000_nsq = [mp.mpf(na * na) for na in prim_2000_norms]
        z_qi_even = {j: mp.zeta(2 * j) * mp.dirichlet(2 * j, chi4_seq) for j in range(1, j_max_2d + 1)}

        f2_tails_by_j: Dict[int, object] = {}
        cur_pows = [mp.mpf(1) for _ in prim_2000]
        for j in range(1, j_max_2d + 1):
            for idx in range(len(prim_2000)):
                cur_pows[idx] *= prim_2000_inv2[idx]
            f2_tails_by_j[j] = z_qi_even[j] - mp.fsum(cur_pows)

        def eval_f2_2d(r_arg):
            r_hp = +r_arg
            r2 = r_hp * r_hp
            phys = mp.fsum(r2 / (nsq + r2) for nsq in prim_2000_nsq)
            tail = mp.mpf(0)
            r_pow = r2
            sign = mp.mpf(1)
            for j in range(1, j_max_2d + 1):
                tail += sign * r_pow * f2_tails_by_j[j]
                r_pow *= r2
                sign = -sign
            return phys + tail

        # Precompute species weights & tail differences for each v in (-1, 0, 1) once
        stage_meta: Dict[int, Tuple[List[Tuple[object, int]], Dict[int, object]]] = {}
        for v_param in (-1, 0, 1):
            active_items: List[Tuple[object, int, object]] = []
            for a, nsq, inv2 in zip(prim_2000, prim_2000_nsq, prim_2000_inv2):
                acc = 1
                for pi in ps_w:
                    if b_pulse_gauss(pi, a) == 1:
                        if b_pulse_gauss(gauss_mul(pi, pi), a) == 1:
                            acc = 0
                            break
                        acc *= v_param
                if acc != 0:
                    active_items.append((nsq, acc, inv2))

            tail_diffs_v: Dict[int, object] = {}
            cur_v = [mp.mpf(1) for _ in active_items]
            for j in range(1, j_max_2d + 1):
                for idx, (_, _, inv2) in enumerate(active_items):
                    cur_v[idx] *= inv2
                pref = mp.fsum(w * pval for (_, w, _), pval in zip(active_items, cur_v))
                eul = z_qi_even[j]
                for pi in ps_w:
                    nj = mp.mpf(gauss_norm(pi)) ** (-2 * j)
                    eul *= (1 - nj) * (1 + v_param * nj)
                tail_diffs_v[j] = eul - pref
            stage_meta[v_param] = ([(nsq, w) for nsq, w, _ in active_items], tail_diffs_v)

        def eval_stage_s_2d(v_param: int, r_arg):
            r_hp = +r_arg
            r2 = r_hp * r_hp
            active_pairs, tail_diffs_v = stage_meta[v_param]
            phys = mp.fsum(w * (r2 / (nsq + r2)) for nsq, w in active_pairs)
            tail = mp.mpf(0)
            r_pow = r2
            sign = mp.mpf(1)
            for j in range(1, j_max_2d + 1):
                tail += sign * r_pow * tail_diffs_v[j]
                r_pow *= r2
                sign = -sign
            return phys + tail

        gamorial_2d_max_err = mp.mpf(0)
        v0_2term_2d_max_err = mp.mpf(0)
        odd_species_2d_checks: List[Dict[str, object]] = []
        for r_int in (2, 4):
            r_val = mp.mpf(r_int)
            s_vals = {}
            for v in (-1, 0, 1):
                series_v = eval_stage_s_2d(v, r_val)
                div_v = mp.fsum(
                    c * eval_f2_2d(r_val / gauss_norm(d))
                    for d, c in _divisor_weights_w2_gauss(ps_w, v)
                )
                err = abs(series_v - div_v)
                gamorial_2d_max_err = max(gamorial_2d_max_err, err)
                assert err < mp.mpf("1e-25")
                s_vals[v] = series_v
                if v == 0:
                    div_2term = mp.fsum(
                        c * eval_f2_2d(r_val / gauss_norm(d))
                        for d, c in _divisor_weights_w_v0_gauss(ps_w)
                    )
                    err0 = abs(series_v - div_2term)
                    v0_2term_2d_max_err = max(v0_2term_2d_max_err, err0)
                    assert err0 < mp.mpf("1e-25")

            o_w_2d = (s_vals[1] - s_vals[-1]) / 2
            odd_species_2d_checks.append(
                {"R": r_int, "O_W_Zi": float(o_w_2d), "S_m1_Zi": float(s_vals[-1]), "S_p1_Zi": float(s_vals[1])}
            )

    # 2C: Partial sums M_G^{(i)}(X), L_G(X), M_G(X) up to X = 10,000
    thresholds = [100, 500, 1000, 2500, 5000, 10000]
    partial_rows: List[Dict[str, object]] = []
    cur_re = 0
    cur_im = 0
    cur_liou = 0
    cur_mob = 0
    t_idx = 0
    for a in primaries:
        na = gauss_norm(a)
        while t_idx < len(thresholds) and na > thresholds[t_idx]:
            x_lim = thresholds[t_idx]
            sq = x_lim ** 0.5
            partial_rows.append(
                {
                    "X": x_lim,
                    "M_G_i_re": cur_re,
                    "M_G_i_im": cur_im,
                    "M_G_i_re_over_sqrtX": cur_re / sq,
                    "M_G_i_im_over_sqrtX": cur_im / sq,
                    "L_G_X": cur_liou,
                    "M_G_X": cur_mob,
                }
            )
            t_idx += 1
        q = big_om[a] % 4
        if q == 0:
            cur_re += 1
        elif q == 1:
            cur_im += 1
        elif q == 2:
            cur_re -= 1
        else:
            cur_im -= 1
        cur_liou += 1 if (big_om[a] % 2 == 0) else -1
        cur_mob += mobius_map[a]

    while t_idx < len(thresholds):
        x_lim = thresholds[t_idx]
        sq = x_lim ** 0.5
        partial_rows.append(
            {
                "X": x_lim,
                "M_G_i_re": cur_re,
                "M_G_i_im": cur_im,
                "M_G_i_re_over_sqrtX": cur_re / sq,
                "M_G_i_im_over_sqrtX": cur_im / sq,
                "L_G_X": cur_liou,
                "M_G_X": cur_mob,
            }
        )
        t_idx += 1

    return {
        "ok": True,
        "gaussian_primes_in_dp_scan": len(primes_2000),
        "c4_guard_2_recheck_sign_flips": sign_flips,
        "monotone_descent_failures": monotone_failures,
        "max_dp_peel_err": float(max_peel_err),
        "max_inert_pairing_err": float(max_inert_pair_err),
        "dp_samples": dp_samples,
        "euler_product_checks": euler_checks,
        "liouville_2d_diff_at_2_5": liou_diff,
        "gamorial_2d_w2_max_err": float(gamorial_2d_max_err),
        "gamorial_2d_v0_2term_max_err": float(v0_2term_2d_max_err),
        "odd_species_2d_samples": odd_species_2d_checks,
        "partial_sums": partial_rows,
    }
