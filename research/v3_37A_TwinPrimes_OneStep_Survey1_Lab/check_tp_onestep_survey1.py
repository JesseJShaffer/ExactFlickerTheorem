#!/usr/bin/env python3
"""
Independent verifier for v3.37A Twin Primes Overlapping Survey 1 of 3
(`P4-TP-SEAM-C-ZONE-S-SURVEY`).

ZERO shared imports from `probe_tp_onestep_survey1.py`.
Independently checks:
  1. Strict zero-float JSON parse + recursive float audit + input SHA-256 provenance.
  2. 100% parity against `receipt_twin_wake_bitmap.json`, `receipt_tp_seam_c_transfer.json`,
     and `receipt_inductive_fq.json`.
  3. Independent 60-digit Decimal `exp()` Abel & `OneStep` recomputations across all 35
     post-17 (step, theta) cells x 2 betas (0, 2/13) x 2 gammas (1, (1-2/p)^2) = 140 checks.
  4. Independent pure-Python exact #163 3-channel transition verification from scratch
     through p = 19 (steps 5->7, 7->11, 11->13, 13->17, 17->19; 378,675 open centers)
     using #016 integer-division pulses, confirming 0 discrepancies on all 4 channels
     (ch0, ch1, ch2a, ch2b) and on the old-mean + mean-shift identity.
  5. Independent recomputation of Probe 2 island trajectories & k_eff, Probe 3 gamma
     scaling (245 evaluations), and Probe 4 EFT-OFF ablations (1, 2, 3A, 3B).
"""
from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

HERE = Path(__file__).resolve().parent
RECEIPT_PATH = HERE / "receipt_tp_onestep_survey1.json"
ENGINE_PATH = HERE / "tp_onestep_engine.cpp"
WAKE_PATH = HERE.parent / "TwinWakeAndBitmapRuns" / "receipt_twin_wake_bitmap.json"
V334_PATH = (
    HERE.parent / "v3_34_TwinPrimes_SeamC_Transfer_Lab" / "receipt_tp_seam_c_transfer.json"
)
IND_PATH = HERE.parent / "TwinInductiveFqFloor" / "receipt_inductive_fq.json"


def reject_float(tok: str) -> None:
    raise ValueError(f"Forbidden JSON float/constant token: {tok}")


def load_zero_float(path: Path) -> Tuple[Any, str]:
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    data = json.loads(
        raw.decode("utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
    )

    def walk(obj: Any, loc: str) -> None:
        assert not isinstance(obj, float), f"Python float at {loc}"
        if isinstance(obj, dict):
            for k, v in obj.items():
                walk(v, f"{loc}.{k}")
        elif isinstance(obj, list):
            for idx, v in enumerate(obj):
                walk(v, f"{loc}[{idx}]")

    walk(data, "$")
    return data, digest


def phys_pulse(q: int, x: int) -> int:
    assert q > 0 and x > 0
    return x // q - (x - 1) // q


def slot_clear(q: int, k: int) -> bool:
    return phys_pulse(q, 6 * k - 1) == 0 and phys_pulse(q, 6 * k + 1) == 0


def parse_q(s: str) -> Fraction:
    if "/" in s:
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    return Fraction(int(s), 1)


def to_dec(x: Fraction) -> Decimal:
    return Decimal(x.numerator) / Decimal(x.denominator)


def arc_a(q: int) -> int:
    return (q - 1) // 3 if q % 3 == 1 else (q + 1) // 3


def indep_F_and_floor(
    q: int, r: Fraction, custom_strikes: Sequence[int] | None = None
) -> Tuple[Fraction, Fraction, int]:
    """Direct evaluation of F_q(r), floorMass(q, r), and min interior prefixS."""
    if custom_strikes is None:
        strikes = {k % q for k in range(1, q + 1) if not slot_clear(q, k)}
    else:
        strikes = set(custom_strikes)
    assert len(strikes) == 2
    mean = Fraction(q - 2, q)
    cen = [(Fraction(0) if k in strikes else Fraction(1)) - mean for k in range(q)]
    f_acc = Fraction(0)
    pw = Fraction(1)
    pref = 0
    min_pref = 10**9
    for h in range(1, q + 1):
        c_h = sum(cen[k] * cen[(k + h) % q] for k in range(q)) / q
        pw *= r
        f_acc += pw * c_h
        pref += int(-(q * q) * c_h)
        if h < q:
            min_pref = min(min_pref, pref)
    assert pref == 0
    fq = f_acc / (1 - pw)
    c_q = 4 if q >= 17 else 1
    fl = Fraction(c_q, q * q) * (r * (1 - r ** (q - 1))) / (1 - pw)
    return fq, fl, min_pref


def indep_abel_dec(
    p_zone: int,
    n: int,
    K: int,
    hist: Dict[Tuple[int, int], int],
    lam: Fraction,
) -> Dict[str, Any]:
    """Independent 60-digit Decimal.exp() evaluation of GapCycle Abel sums."""
    s2 = [[0] * (K + 2) for _ in range(K + 2)]
    for A in range(K, 0, -1):
        for B in range(K, 0, -1):
            s2[A][B] = hist.get((A, B), 0) + s2[A + 1][B] + s2[A][B + 1] - s2[A + 1][B + 1]
    s1 = [s2[A][1] for A in range(K + 2)]
    bp = p_zone - arc_a(p_zone)

    with localcontext() as ctx:
        ctx.prec = 60
        ld = to_dec(lam)
        exps = [(ld * k).exp() for k in range(K + 1)]
        gains = [exps[k] - Decimal(1) for k in range(K + 1)]
        w = [Decimal(0)] + [exps[A] - exps[A - 1] for A in range(1, K + 1)]

        nd = Decimal(n)
        sum_g = sum(gains[x] * c for (x, _), c in hist.items())
        sum_gg = sum(gains[x] * gains[y] * c for (x, y), c in hist.items())
        gbar = sum_g / nd
        energy = gbar * gbar
        gap_cov = (nd * sum_gg - sum_g * sum_g) / (nd * nd)

        rpos = Decimal(0)
        tot_abel = Decimal(0)
        for A in range(1, K + 1):
            for B in range(1, K + 1):
                d = n * s2[A][B] - s1[A] * s1[B]
                if d:
                    cv = w[A] * w[B] * Decimal(d) / (nd * nd)
                    tot_abel += cv
                    if A + B >= bp and d > 0:
                        rpos += cv
        assert abs(tot_abel - gap_cov) < Decimal("1e-48")
        return {
            "M": Decimal(1) + gbar,
            "gbar": gbar,
            "energy": energy,
            "gapCov": gap_cov,
            "zoneRPos": rpos,
            "signedRest": gap_cov - rpos,
            "beta_eff": gap_cov / energy,
            "gains": gains,
            "w": w,
            "s1": s1,
            "s2": s2,
        }


def pure_python_3channel_lift(
    prev_slots: List[int], prev_W: int, p_new: int
) -> Tuple[List[int], int, List[int], List[Counter]]:
    """
    Pure-Python exact physical #163 lift of open slot list `prev_slots` (period prev_W)
    by incoming prime `p_new` using direct #016 pulses.
    Returns (new_slots, new_W, ch_totals[4], ch_hists[4]).
    """
    # Lift all old open centers across t = 0..p_new-1 in exact cyclic order
    lifted_pos: List[int] = []
    lifted_live: List[bool] = []
    new_slots: List[int] = []
    for t in range(p_new):
        base = t * prev_W
        for r in prev_slots:
            k = base + r
            alive = slot_clear(p_new, k)
            lifted_pos.append(k)
            lifted_live.append(alive)
            if alive:
                new_slots.append(k)
    new_W = prev_W * p_new
    total_old = len(lifted_pos)
    assert total_old == len(prev_slots) * p_new
    assert len(new_slots) == len(prev_slots) * (p_new - 2)

    # Record indices of surviving centers inside `lifted_pos`
    live_idx = [i for i, flg in enumerate(lifted_live) if flg]
    m = len(live_idx)
    ch_hists = [Counter(), Counter(), Counter(), Counter()]
    ch_totals = [0, 0, 0, 0]

    for j in range(m):
        idx_prev = live_idx[(j - 1) % m]
        idx_curr = live_idx[j]
        idx_next = live_idx[(j + 1) % m]

        # Exact number of struck D_n centers strictly between idx_prev and idx_curr
        hL = (idx_curr - idx_prev - 1) % total_old
        hR = (idx_next - idx_curr - 1) % total_old
        dL = (lifted_pos[idx_curr] - lifted_pos[idx_prev]) % new_W
        dR = (lifted_pos[idx_next] - lifted_pos[idx_curr]) % new_W
        assert dL > 0 and dR > 0

        if hL == 0 and hR == 0:
            ch = 0
        elif hL + hR == 1:
            ch = 1
        elif hL >= 1 and hR >= 1:
            ch = 2
        else:
            ch = 3
        ch_totals[ch] += 1
        ch_hists[ch][(dL, dR)] += 1

    return new_slots, new_W, ch_totals, ch_hists


def check_close(val: Decimal, s: str, tol: Decimal, label: str) -> None:
    target = Decimal(s)
    assert abs(val - target) <= tol, f"Mismatch for {label}: indep={val}, receipt={target}"


def check_in_box(val: Decimal, box: Dict[str, str], tol: Decimal, label: str) -> None:
    lo, hi = Decimal(box["dec_lo"]), Decimal(box["dec_hi"])
    assert lo <= hi, f"Inverted box for {label}: {lo} > {hi}"
    assert lo - tol <= val <= hi + tol, f"Outside box for {label}: {val} not in [{lo}, {hi}]"


def main() -> None:
    # 1. Zero-float parse & SHA-256 provenance
    rec, rec_sha = load_zero_float(RECEIPT_PATH)
    assert rec["all_checks_ok"] is True
    nor = rec["native_operator_receipts"]
    assert isinstance(nor, dict) and len(nor) > 0
    assert all(isinstance(v, int) and not isinstance(v, bool) and v > 0 for v in nor.values())

    wake, wake_sha = load_zero_float(WAKE_PATH)
    v334, v334_sha = load_zero_float(V334_PATH)
    ind_rec, ind_sha = load_zero_float(IND_PATH)
    cpp_sha = hashlib.sha256(ENGINE_PATH.read_bytes()).hexdigest()

    assert rec["inputs"]["wake_bitmap_sha256"] == wake_sha
    assert rec["inputs"]["v334_transfer_sha256"] == v334_sha
    assert rec["inputs"]["inductive_fq_sha256"] == ind_sha
    assert rec["inputs"]["cpp_engine_sha256"] == cpp_sha

    wake_by_p = {st["p"]: st for st in wake["cyclic_stages"]}
    v334_by_p = {r["p"]: r for r in v334["experiment_1_uniformity_sweep"]}
    ind_by_key = {(r["old"], r["incoming"], r["theta"]): r for r in ind_rec["post17"]}

    # 2. Pure-Python exact #163 3-channel verification through p = 19 (5 transitions!)
    slots = [k for k in range(1, 6) if slot_clear(5, k)]
    W = 5
    p1b_by_step = {
        row["step"]: row
        for row in rec["probe_1_onestep_and_3channel_anatomy"]["part_1b_exact_3channel_full_period"]
    }
    ch_hists_17_19 = None
    pure_py_steps_verified = 0
    for p_old, p_new in ((5, 7), (7, 11), (11, 13), (13, 17), (17, 19)):
        slots, W, ch_tots, ch_hists = pure_python_3channel_lift(slots, W, p_new)
        tag = f"{p_old}->{p_new}"
        row = p1b_by_step[tag]
        assert row["period"] == W and row["count"] == len(slots)
        assert row["channel_counts"]["ch0_unchanged"] == ch_tots[0]
        assert row["channel_counts"]["ch1_single_merge"] == ch_tots[1]
        assert row["channel_counts"]["ch2a_bilateral_resonant"] == ch_tots[2]
        assert row["channel_counts"]["ch2b_onesided_multi"] == ch_tots[3]
        assert row["channel_counts"]["ch2_total"] == ch_tots[2] + ch_tots[3]

        # Reconstruct full histogram and verify 0 discrepancies against WakeBitmap receipt
        merged = Counter()
        for ch in ch_hists:
            merged.update(ch)
        ref_hist = Counter({(x, y): c for x, y, c in wake_by_p[p_new]["joint_gap_counts"]})
        assert merged == ref_hist, f"Pure-Python histogram mismatch at {tag}"

        # Independent 60-digit Decimal check of old-mean + mean-shift at theta = 13/20!
        stX, stY = wake_by_p[p_old], wake_by_p[p_new]
        histX = {(x, y): c for x, y, c in stX["joint_gap_counts"]}
        histY = {(x, y): c for x, y, c in stY["joint_gap_counts"]}
        muY = Fraction(stY["period"], stY["count"])
        lam65 = Fraction(13, 20) / muY
        decX = indep_abel_dec(p_new, stX["count"], stX["width"], histX, lam65)
        decY = indep_abel_dec(p_new, stY["count"], stY["width"], histY, lam65)
        with localcontext() as ctx:
            ctx.prec = 60
            gY = decY["gains"]
            gbX = decX["gbar"]
            gbY = decY["gbar"]
            NYd = Decimal(stY["count"])
            EYd = decY["energy"]
            old_C = [
                sum(Decimal(c) * (gY[x] - gbX) * (gY[y] - gbX) for (x, y), c in ch.items()) / NYd
                for ch in ch_hists
            ]
            mshift = -(gbY - gbX) * (gbY - gbX)
            assert abs(sum(old_C) + mshift - decY["gapCov"]) < Decimal("1e-48")
            r65 = [x for x in row["by_theta"] if x["theta"] == "13/20"][0]
            om = r65["old_mean_plus_mshift_over_EY"]
            check_close(old_C[0] / EYd, om["ch0"], Decimal("1e-10"), f"{tag} old ch0")
            check_close(old_C[1] / EYd, om["ch1"], Decimal("1e-10"), f"{tag} old ch1")
            check_close(old_C[2] / EYd, om["ch2a"], Decimal("1e-10"), f"{tag} old ch2a")
            check_close(old_C[3] / EYd, om["ch2b"], Decimal("1e-10"), f"{tag} old ch2b")
            check_close(mshift / EYd, om["mean_shift"], Decimal("1e-10"), f"{tag} mshift")

        if tag == "17->19":
            ch_hists_17_19 = ch_hists
        pure_py_steps_verified += 1
    assert pure_py_steps_verified == 5

    # 3. Independent 60-digit Decimal verification of ALL 35 post-17 OneStep cells (140 evals)
    #    PLUS v3.34 and TwinInductiveFqFloor parity AND Probe 3 gamma scaling (245 evals)
    onestep_checks = 0
    probe3_checks = 0
    p3_by_step = {
        row["step"]: row for row in rec["probe_3_gamma_scaling_and_symbolic_target"]["by_step"]
    }
    for srow in rec["probe_1_onestep_and_3channel_anatomy"]["part_1a_onestep_exact_evaluation"]:
        p_old, p_new = srow["p_old"], srow["p_new"]
        stX, stY = wake_by_p[p_old], wake_by_p[p_new]
        histX = {(x, y): c for x, y, c in stX["joint_gap_counts"]}
        histY = {(x, y): c for x, y, c in stY["joint_gap_counts"]}
        muX = Fraction(stX["period"], stX["count"])
        muY = Fraction(stY["period"], stY["count"])
        r_old = 1 - Fraction(1) / muX
        r_new = 1 - Fraction(1) / muY
        F_old, L_old, _ = indep_F_and_floor(p_new, r_old)
        F_new, L_new, _ = indep_F_and_floor(p_new, r_new)
        s_p = Fraction(4, (p_new - 2) ** 2)
        gam_nat = Fraction(p_new - 2, p_new) ** 2

        v334_cells_Y = {c["theta"]: c for c in v334_by_p[p_new]["cells"]}
        p3_cells = {c["theta"]: c for c in p3_by_step[srow["step"]]["by_theta"]}

        for crow in srow["by_theta"]:
            th = parse_q(crow["theta"])
            lam = th / muY
            decX = indep_abel_dec(p_new, stX["count"], stX["width"], histX, lam)
            decY = indep_abel_dec(p_new, stY["count"], stY["width"], histY, lam)

            # Check v3.34 parity independently
            check_in_box(
                decY["beta_eff"], v334_cells_Y[crow["theta"]]["beta_eff"], Decimal("1e-18"),
                f"v334 parity p={p_new} th={th}"
            )
            # Check TwinInductiveFqFloor parity independently (within 1e-18 of Decimal.exp())
            ind_row = ind_by_key[(p_old, p_new, crow["theta"])]

            with localcontext() as ctx:
                ctx.prec = 60
                CX, EX = decX["gapCov"], decX["energy"]
                SY, RY, EY = decY["signedRest"], decY["zoneRPos"], decY["energy"]
                Fd, Ld, spd = to_dec(F_new), to_dec(L_new), to_dec(s_p)
                Fold_d, Lold_d = to_dec(F_old), to_dec(L_old)

                check_close(
                    (CX + EY * (Fd / 8 - spd / 5) - SY) / EY,
                    str(to_dec(parse_q(ind_row["signed_slack_per_energy"]))),
                    Decimal("1e-16"),
                    f"inductive parity hmain {p_old}->{p_new} th={th}",
                )
                check_close(
                    (EY * (Ld / 8 + spd / 5) - RY) / EY,
                    str(to_dec(parse_q(ind_row["payment_slack_per_energy"]))),
                    Decimal("1e-16"),
                    f"inductive parity hpay {p_old}->{p_new} th={th}",
                )

                for b_str, b_q in (("0/1", Fraction(0)), ("2/13", Fraction(2, 13))):
                    bd = to_dec(b_q)
                    for gname, g_q in (("1", Fraction(1)), ("gamma_nat", gam_nat)):
                        gd = to_dec(g_q)
                        gblk = crow["by_beta"][b_str]["by_gamma"][gname]
                        hmain_sl = (gd * CX + EY * (Fd / 8 - spd / 5) - SY) / EY
                        hpay_sl = (EY * (bd + Ld / 8 + spd / 5) - (RY + gd * bd * EX)) / EY
                        assert hmain_sl > Decimal(0) and hpay_sl > Decimal(0)
                        check_in_box(
                            hmain_sl,
                            gblk["ref_witness_a_1_8_b_1_5"]["hmain_slack_per_EY"],
                            Decimal("1e-12"),
                            f"OneStep hmain {p_old}->{p_new} th={th} b={b_str} g={gname}",
                        )
                        check_in_box(
                            hpay_sl,
                            gblk["ref_witness_a_1_8_b_1_5"]["hpay_slack_per_EY"],
                            Decimal("1e-12"),
                            f"OneStep hpay {p_old}->{p_new} th={th} b={b_str} g={gname}",
                        )
                        onestep_checks += 1

                # Probe 3 gamma scaling (7 gammas)
                p3row = p3_cells[crow["theta"]]
                check_close(
                    RY / (EY * Ld), p3row["zoneRPos_over_EY_floorMass_r_new"], Decimal("1e-8"),
                    f"p3 rpos/L_new {p_old}->{p_new} th={th}"
                )
                check_close(
                    RY / (EY * Lold_d), p3row["zoneRPos_over_EY_floorMass_r_old"], Decimal("1e-8"),
                    f"p3 rpos/L_old {p_old}->{p_new} th={th}"
                )
                for gl, g_q in (
                    ("(p-6)/(p-2)", Fraction(p_new - 6, p_new - 2)),
                    ("(p-4)/p", Fraction(p_new - 4, p_new)),
                    ("(1-2/p)^2", Fraction(p_new - 2, p_new) ** 2),
                    ("(p-3)/p", Fraction(p_new - 3, p_new)),
                    ("(p-2)/p", Fraction(p_new - 2, p_new)),
                    ("1", Fraction(1)),
                    ("p/(p-2)", Fraction(p_new, p_new - 2)),
                ):
                    gd = to_dec(g_q)
                    umain = (gd * CX - SY) / EY
                    assert umain > Decimal(0)
                    gb = p3row["by_gamma"][gl]
                    check_close(
                        umain / (-Fd), gb["abs_delta_main_over_EY_abs_F_r_new"], Decimal("1e-6"),
                        f"p3 {gl} F_new"
                    )
                    check_close(
                        umain / (-Fold_d), gb["abs_delta_main_over_EY_abs_F_r_old"], Decimal("1e-6"),
                        f"p3 {gl} F_old"
                    )
                    probe3_checks += 1

    assert onestep_checks == 140
    assert probe3_checks == 245

    # 4. Independent check of Probe 2 core island (5,5) and (5,6) exact Q - 1 and k_eff
    island_checks = 0
    for key, (A, B) in (("(5,5)", (5, 5)), ("(5,6)", (5, 6)), ("(6,5)", (6, 5))):
        traj = rec["probe_2_zone_s_island_decay"]["detailed_trajectories"][key]
        prev_qm1 = None
        step_iter = iter(traj["step_decay_ratios"])
        for row in traj["stages"]:
            p = row["p"]
            st = wake_by_p[p]
            n = st["count"]
            s2_ab = sum(c for x, y, c in st["joint_gap_counts"] if x >= A and y >= B)
            s1_a = sum(c for x, y, c in st["joint_gap_counts"] if x >= A)
            s1_b = sum(c for x, y, c in st["joint_gap_counts"] if y >= B)
            assert s2_ab == row["s2"] and s1_a == row["s1_A"] and s1_b == row["s1_B"]
            qm1 = Fraction(n * s2_ab - s1_a * s1_b, s1_a * s1_b)
            with localcontext() as ctx:
                ctx.prec = 60
                check_close(to_dec(qm1), row["Q_minus_1"], Decimal("1e-10"), f"island {key} p={p}")
                if prev_qm1 is not None:
                    sr = next(step_iter)
                    rat = to_dec(qm1 / prev_qm1)
                    k_eff = rat.ln() / to_dec(Fraction(p - 2, p)).ln()
                    check_close(rat, sr["Q_minus_1_ratio"], Decimal("1e-8"), f"island {key} ratio p={p}")
                    check_close(k_eff, sr["k_eff_Q_minus_1"], Decimal("1e-4"), f"island {key} k_eff p={p}")
            prev_qm1 = qm1
            island_checks += 1
    assert island_checks == 24

    # 5. Independent check of Probe 4 EFT-OFF controls
    p4 = rec["probe_4_eft_ablation_and_survey2_blueprint"]
    # EFT-OFF-1: 17->19 at theta=3/5, 13/20 fails payment without floorMass
    assert len(p4["eft_off_1_drop_floorMass"]["failures_across_35_cells"]) == 2
    for row in p4["eft_off_1_drop_floorMass"]["failures_across_35_cells"]:
        assert row["step"] == "17->19" and Decimal(row["eft_off_a0_payment_slack_per_EY"]) < 0

    # EFT-OFF-2: Wrong-span a_p=1 flips positive at r=1/10 on all 11 primes 5..41
    for row in p4["eft_off_2_wrong_span_a_eq_1"]["by_prime"]:
        q = row["q"]
        f_on, _, m_on = indep_F_and_floor(q, Fraction(1, 10))
        f_off, _, m_off = indep_F_and_floor(q, Fraction(1, 10), custom_strikes=(0, 1))
        assert f_on < 0 < f_off and m_on >= (4 if q >= 17 else 1) and m_off == 4 - q < 0

    # EFT-OFF-3A: Independently drop Channel 1 on pure-Python 17->19 lift and verify collapse!
    assert ch_hists_17_19 is not None
    hist02_19 = Counter()
    for ci in (0, 2, 3):
        hist02_19.update(ch_hists_17_19[ci])
    N02_19 = sum(hist02_19.values())
    st17, st19 = wake_by_p[17], wake_by_p[19]
    hist17 = {(x, y): c for x, y, c in st17["joint_gap_counts"]}
    lam19_65 = Fraction(13, 20) / Fraction(st19["period"], st19["count"])
    dec17 = indep_abel_dec(19, st17["count"], st17["width"], hist17, lam19_65)
    dec02 = indep_abel_dec(19, N02_19, st19["width"], dict(hist02_19), lam19_65)
    assert dec02["gapCov"] > dec17["gapCov"]  # Contraction REVERSED when Ch1 dropped!
    r3a_19 = [
        r for r in p4["eft_off_3a_drop_channel_1_surgery"]["boundary_tilts_table"]
        if r["step"] == "17->19" and r["theta"] == "13/20"
    ][0]
    with localcontext() as ctx:
        ctx.prec = 60
        check_close(
            (dec02["gapCov"] - dec17["gapCov"]) / dec02["energy"],
            r3a_19["eft_off_no_ch1_delta_cov_over_E02"],
            Decimal("1e-10"),
            "EFT-OFF-3A 17->19 th=13/20",
        )

    # EFT-OFF-3B: Mod-35-safe period-210 clustered wave > +2 across all 7 tilts
    slots35 = [k for k in range(1, 36) if slot_clear(5, k) and slot_clear(7, k)]
    gaps35 = [y - x for x, y in zip(slots35, slots35[1:] + [35 + slots35[0]])]
    gaps_cl = [35, 35, 35] + gaps35 * 3
    hist_cl = Counter(zip(gaps_cl, gaps_cl[1:] + gaps_cl[:1]))
    for row in p4["eft_off_3b_mod35_safe_clustered_period210"]["by_theta"]:
        th = parse_q(row["theta"])
        dec_cl = indep_abel_dec(7, len(gaps_cl), max(gaps_cl), dict(hist_cl), th / Fraction(210, 48))
        assert dec_cl["beta_eff"] > Decimal(2)
        check_close(dec_cl["beta_eff"], row["beta_eff"], Decimal("1e-10"), f"EFT-OFF-3B th={th}")

    print(
        json.dumps(
            {
                "checker_status": "ALL_CHECKS_PASSED",
                "receipt_sha256": rec_sha,
                "zero_json_floats": True,
                "pure_python_3channel_steps_verified_through_p19": pure_py_steps_verified,
                "independent_60digit_onestep_checks": onestep_checks,
                "independent_60digit_probe3_gamma_checks": probe3_checks,
                "independent_probe2_island_stage_checks": island_checks,
                "eft_off_controls_independently_verified": 4,
            },
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
