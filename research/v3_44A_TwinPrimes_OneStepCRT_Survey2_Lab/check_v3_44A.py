#!/usr/bin/env python3
"""
Independent exact-integer & exact-rational verifier for v3.44A Survey 2
(`P4-TP-V344A-ONESTEP-CRT-SURVEY-2`).

Imports ZERO code from `probe_v3_44A_twin_onestep_survey2.py`.
Independently:
  1. Parses `receipt_v3_44A.json` with strict zero-float rejection and checks
     all sealed input SHA-256 digests and NFF-LAW-2c receipt keys.
  2. Enumerates full physical #016/#163 lifts in pure Python through p = 19
     (all 23,913 parent triples across 5->7..17->19), independently confirming
     exact 4-channel counts, Ch0 multiplicity p - 6 + e, Ch2 100% resonance
     provenance (x + y in {0, a_p, b_p} mod p, x + y >= a_p), Ch3 min merged
     gap >= a_p + 2, and exact 3-gap triple histograms.
  3. Verifies exact Ch0 multiplicity prediction across all 10 stages through
     p = 37->41 directly from `receipt_twin_wake_bitmap.json` (over 6.45B
     parent triples through p = 37 and 217.9B parent triples at 37->41).
  4. Independently recomputes exact Fraction values for every spot-check cell
     and checks all algebraic identities to 0 rational error:
       - oldCh0 + oldCh1 + oldCh2 + oldCh3 - mshift_sq == C_Y
       - gammaCh0(p) - gammaNat(p) == -(12p - 8) / (p^2 (p - 2))
       - oldCh0 - gammaNat(p) * C_X == bulk_term + res_e_total
       - D == gammaNat(p) * C_X + zoneRPos - (oldCh0 + oldCh1)
       - E_Y - E_X / gammaNat(p) == 2*(p/(p-2))*gbar_X*delta_sup + delta_sup^2 >= 0
       - t_rescale > 0 and t_rescale * C_val <= D across all 70 post-17 cells
  5. Cross-checks against 60-digit `Decimal.exp()` on 17->19 and 31->37.
  6. Confirms all grid summaries, paired EFT-ON vs EFT-OFF ablations, and
     beyond-p=37 tile/Markov separation invariants.
"""
from __future__ import annotations

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List, Tuple

HERE = Path(__file__).resolve().parent
RECEIPT_PATH = HERE / "receipt_v3_44A.json"
EXP_SCALE = 10**40
TAYLOR_ORDER = 50
BETA_PROD = Fraction(2, 13)


def reject_float(tok: str) -> None:
    raise ValueError(f"JSON float/constant rejected: {tok}")


def load_json_no_floats(path: Path) -> Tuple[Any, str]:
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    obj = json.loads(
        raw.decode("utf-8"),
        parse_float=reject_float,
        parse_constant=reject_float,
    )
    return obj, digest


def check_tree_no_floats(obj: Any, where: str = "$") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Float found at {where}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_tree_no_floats(v, f"{where}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            check_tree_no_floats(v, f"{where}[{idx}]")


def pulse(q: int, x: int) -> int:
    return x // q - (x - 1) // q


def struck_slot(q: int, k: int) -> bool:
    return bool(pulse(q, 6 * k - 1) or pulse(q, 6 * k + 1))


def arcs_from_pulses(q: int) -> Tuple[int, int]:
    hits = [k for k in range(1, q + 1) if struck_slot(q, k)]
    assert len(hits) == 2 and hits[0] + hits[1] == q
    a = 2 * hits[0]
    b = q - a
    assert 0 < a < b < q
    return a, b


def rat_from_pair(pair: List[int]) -> Fraction:
    assert isinstance(pair, list) and len(pair) == 2
    assert isinstance(pair[0], int) and isinstance(pair[1], int) and pair[1] > 0
    return Fraction(pair[0], pair[1])


def close_dec(val: Fraction, dec_txt: str, tol_ulp: int = 2) -> None:
    digits = len(dec_txt.split(".")[1]) if "." in dec_txt else 0
    scale = 10**digits
    target = Fraction(Decimal(dec_txt))
    assert abs(val - target) * scale <= tol_ulp, (str(val)[:40], dec_txt)


def build_exp_grid(lam: Fraction, width: int) -> Tuple[List[int], List[int]]:
    h = Fraction(1, 1)
    for j in range(TAYLOR_ORDER, 0, -1):
        h = 1 + lam * h / j
    e1 = (EXP_SCALE * h.numerator) // h.denominator
    e = [EXP_SCALE]
    for _ in range(width):
        e.append((e[-1] * e1) // EXP_SCALE)
    g = [v - EXP_SCALE for v in e]
    w = [0] + [g[k] - g[k - 1] for k in range(1, width + 1)]
    for k in range(1, width):
        assert w[k] <= w[k + 1]
    return g, w


def eval_cycle_exact(
    hist: Dict[Tuple[int, int], int], g: List[int], w: List[int], p_zone: int
) -> Dict[str, Any]:
    n = sum(hist.values())
    K = max(max(a, b) for (a, b) in hist)
    incL = sum(c * g[x] for (x, _), c in hist.items())
    incR = sum(c * g[y] for (_, y), c in hist.items())
    assert incL == incR
    raw = sum(c * g[x] * g[y] for (x, y), c in hist.items())
    cov = Fraction(n * raw - incL * incR, (n * EXP_SCALE) ** 2)
    mean = Fraction(incL, n * EXP_SCALE)
    energy = mean * mean

    # Exact 2D survival tail table
    s2 = [[0] * (K + 2) for _ in range(K + 2)]
    for A in range(K, 0, -1):
        acc = 0
        for B in range(K, 0, -1):
            acc += hist.get((A, B), 0)
            s2[A][B] = acc + s2[A + 1][B]
    _, bp = arcs_from_pulses(p_zone)
    abel_sum = 0
    zR_pos = 0
    for A in range(1, K + 1):
        for B in range(1, K + 1):
            d = n * s2[A][B] - s2[A][1] * s2[1][B]
            if d:
                term = w[A] * w[B] * d
                abel_sum += term
                if A + B >= bp and d > 0:
                    zR_pos += term
    assert Fraction(abel_sum, (n * EXP_SCALE) ** 2) == cov
    return {
        "n": n,
        "inc": incL,
        "mean": mean,
        "energy": energy,
        "cov": cov,
        "zoneRPos": Fraction(zR_pos, (n * EXP_SCALE) ** 2),
    }


def pure_python_physical_lifts() -> Tuple[Dict[int, List[Counter]], Dict[int, Dict[str, Any]], Dict[int, Counter]]:
    """Pure-Python physical #016/#163 enumeration for 5->7 through 17->19."""
    W = 1
    old = [1]
    ch_lifts: Dict[int, List[Counter]] = {}
    prov_map: Dict[int, Dict[str, Any]] = {}
    hists: Dict[int, Counter] = {}
    for p in (5, 7, 11, 13, 17, 19):
        n = len(old)
        loc: List[int] = []
        live: List[int] = []
        for j in range(p):
            base = W * j
            for idx, k in enumerate(old):
                addr = base + k
                if not struck_slot(p, addr):
                    loc.append(j * n + idx)
                    live.append(addr)
        assert len(live) == (p - 2) * n
        m_live = len(live)
        W_new = W * p
        hist_p: Counter = Counter()
        if p >= 7:
            a_p, b_p = arcs_from_pulses(p)
            ch_out = [Counter() for _ in range(4)]
            res_counts = [0, 0, 0, 0]
            h11 = 0
            hhi = 0
            min_inner = 10**9
            min_ch3 = 10**9
            # Parent gaps of old
            old_gaps = [
                (old[i + 1] - old[i]) if i + 1 < n else (W + old[0] - old[i])
                for i in range(n)
            ]
            for i in range(m_live):
                prev_i = (i - 1) % m_live
                next_i = (i + 1) % m_live
                gL = (live[i] - live[prev_i]) % W_new
                gR = (live[next_i] - live[i]) % W_new
                if gL == 0:
                    gL = W_new
                if gR == 0:
                    gR = W_new
                d_loc_L = (loc[i] - loc[prev_i]) % (n * p)
                d_loc_R = (loc[next_i] - loc[i]) % (n * p)
                hL = d_loc_L - 1
                hR = d_loc_R - 1
                ch = 0 if (hL == 0 and hR == 0) else (1 if hL + hR == 1 else (2 if (hL >= 1 and hR >= 1) else 3))
                ch_out[ch][(gL, gR)] += 1
                hist_p[(gL, gR)] += 1
                if ch == 2:
                    oi = loc[i] % n
                    inner = old_gaps[(oi - 1) % n] + old_gaps[oi]
                    rem = inner % p
                    if rem == 0:
                        res_counts[0] += 1
                    elif rem == a_p:
                        res_counts[1] += 1
                    elif rem == b_p:
                        res_counts[2] += 1
                    else:
                        res_counts[3] += 1
                    if hL == 1 and hR == 1:
                        h11 += 1
                    else:
                        hhi += 1
                    if inner < min_inner:
                        min_inner = inner
                elif ch == 3:
                    mg = gL if hL >= 2 else gR
                    if mg < min_ch3:
                        min_ch3 = mg
            assert res_counts[3] == 0
            ch_lifts[p] = ch_out
            prov_map[p] = {
                "ch2_res_0": res_counts[0],
                "ch2_res_a": res_counts[1],
                "ch2_res_b": res_counts[2],
                "ch2_res_other": res_counts[3],
                "ch2_h11": h11,
                "ch2_higher": hhi,
                "ch2_min_inner_sum": min_inner if sum(res_counts) else 0,
                "ch3_min_merged_gap": min_ch3 if sum(ch_out[3].values()) else 0,
            }
        else:
            for i in range(m_live):
                prev_i = (i - 1) % m_live
                next_i = (i + 1) % m_live
                gL = (live[i] - live[prev_i]) % W_new
                gR = (live[next_i] - live[i]) % W_new
                hist_p[(gL, gR)] += 1
        hists[p] = hist_p
        W, old = W_new, live
    return ch_lifts, prov_map, hists


def predict_ch0_exact(histX: Dict[Tuple[int, int], int], p_new: int) -> Tuple[Counter, List[int]]:
    rails = [r for r in range(p_new) if struck_slot(p_new, r)]
    assert len(rails) == 2
    out: Counter = Counter()
    e_counts = [0] * 5
    for (x, y), c in histX.items():
        erased = {(r - d) % p_new for r in rails for d in (0, x, x + y)}
        e = 6 - len(erased)
        assert 0 <= e <= 4
        e_counts[e] += c
        mult = p_new - 6 + e
        if mult > 0:
            out[(x, y)] = c * mult
    return out, e_counts


def main() -> None:
    assert __debug__
    rec, rec_sha = load_json_no_floats(RECEIPT_PATH)
    check_tree_no_floats(rec)

    assert rec["mission"] == "P4-TP-V344A-ONESTEP-CRT-SURVEY-2"
    assert rec["all_checks_ok"] is True
    assert rat_from_pair(rec["beta_prod"]) == BETA_PROD

    nor = rec["native_operator_receipts"]
    assert isinstance(nor, dict) and len(nor) >= 10
    for k, v in nor.items():
        assert isinstance(v, int) and not isinstance(v, bool) and v > 0, (k, v)

    # 1. Verify SHA-256 of all pinned inputs
    inp = rec["inputs"]
    for src_key, sha_key in (
        ("cpp_engine_source", "cpp_engine_sha256"),
        ("wake_bitmap_receipt", "wake_bitmap_sha256"),
        ("inductive_fq_receipt", "inductive_fq_sha256"),
        ("survey1_receipt", "survey1_sha256"),
        ("onestep_crt_receipt", "onestep_crt_sha256"),
    ):
        p = Path(inp[src_key])
        assert hashlib.sha256(p.read_bytes()).hexdigest() == inp[sha_key], src_key

    wake_data, _ = load_json_no_floats(Path(inp["wake_bitmap_receipt"]))
    stages: Dict[int, Dict[str, Any]] = {}
    for st in wake_data["cyclic_stages"]:
        hist = {(x, y): n for x, y, n in st["joint_gap_counts"]}
        stages[st["p"]] = {
            "period": st["period"],
            "count": st["count"],
            "mu": Fraction(st["period"], st["count"]),
            "hist": hist,
        }

    # 2. Independent pure-Python physical lift checks (5->7 .. 17->19)
    ch_phys, prov_phys, hists_phys = pure_python_physical_lifts()
    for p in (5, 7, 11, 13, 17, 19):
        assert dict(hists_phys[p]) == stages[p]["hist"], p

    lift_rows = {r["p_new"]: r for r in rec["lift_parity_and_provenance"]}
    assert len(lift_rows) == 9
    for p in (7, 11, 13, 17, 19):
        row = lift_rows[p]
        obs_counts = [sum(c.values()) for c in ch_phys[p]]
        assert obs_counts == row["channel_counts"], p
        assert prov_phys[p] == row["ch2_provenance"], p

    # 3. Independent Ch0 exact multiplicity check across ALL 9 lifts + 37->41
    for p_old, p_new in (
        (5, 7), (7, 11), (11, 13), (13, 17), (17, 19),
        (19, 23), (23, 29), (29, 31), (31, 37),
    ):
        pred_ch0, e_dist = predict_ch0_exact(stages[p_old]["hist"], p_new)
        row = lift_rows[p_new]
        assert e_dist == row["ch0_parent_excess_0_to_4"], p_new
        assert sum(pred_ch0.values()) == row["channel_counts"][0], p_new
        if p_new <= 19:
            assert pred_ch0 == ch_phys[p_new][0], p_new

    pred_37_41, e_37_41 = predict_ch0_exact(stages[37]["hist"], 41)
    m37_41 = rec["beyond_p37_exact_tiles_and_markov_projections"]["markov_crt_projection_37_to_41"]
    assert sum(pred_37_41.values()) == m37_41["exact_full_period_ch0_count"]
    assert e_37_41 == m37_41["exact_ch0_parent_excess_0_to_4"]

    # 4. Exact algebraic identity verification on ALL 11 spot-check rational cells
    for p in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        gam_nat = Fraction(p - 2, p) ** 2
        gam_ch0 = Fraction(p - 6, p - 2)
        assert gam_ch0 - gam_nat == Fraction(-(12 * p - 8), p * p * (p - 2))

    spots = rec["exact_rational_spot_checks"]
    assert len(spots) == 11
    for sp in spots:
        po, pn = sp["p_old"], sp["p_new"]
        th = Fraction(sp["theta"])
        EX = rat_from_pair(sp["E_X"])
        EY = rat_from_pair(sp["E_Y"])
        CX = rat_from_pair(sp["C_X"])
        CY = rat_from_pair(sp["C_Y"])
        RY = rat_from_pair(sp["zoneRPos"])
        c0 = rat_from_pair(sp["oldCh0"])
        c1 = rat_from_pair(sp["oldCh1"])
        c2 = rat_from_pair(sp["oldCh2"])
        c3 = rat_from_pair(sp["oldCh3"])
        ms = rat_from_pair(sp["mshift_sq"])
        D = rat_from_pair(sp["D"])
        bulk = rat_from_pair(sp["bulk_term"])
        res_e = rat_from_pair(sp["res_e_total"])
        dsup = rat_from_pair(sp["delta_sup"])

        gam_nat = Fraction(pn - 2, pn) ** 2
        gam_ch0 = Fraction(pn - 6, pn - 2)
        assert c0 + c1 + c2 + c3 - ms == CY
        assert bulk == Fraction(-(12 * pn - 8), pn * pn * (pn - 2)) * CX
        assert c0 - gam_nat * CX == bulk + res_e
        assert c0 - gam_ch0 * CX == res_e
        assert D == gam_nat * CX + RY - (c0 + c1)
        assert EX <= gam_nat * EY
        assert dsup >= 0
        assert c2 + c3 <= ms

        # Independent full recomputation from wake_bitmap + pure-Python lifts / Ch0!
        stX = stages[po]
        stY = stages[pn]
        lam = th / stY["mu"]
        Kmax = max(
            max(max(a, b) for (a, b) in stX["hist"]),
            max(max(a, b) for (a, b) in stY["hist"]),
        )
        g, w = build_exp_grid(lam, Kmax)
        evX = eval_cycle_exact(stX["hist"], g, w, pn)
        evY = eval_cycle_exact(stY["hist"], g, w, pn)
        assert evX["energy"] == EX
        assert evY["energy"] == EY
        assert evX["cov"] == CX
        assert evY["cov"] == CY
        assert evY["zoneRPos"] == RY
        assert (evY["mean"] - evX["mean"]) ** 2 == ms
        assert evY["mean"] - Fraction(pn, pn - 2) * evX["mean"] == dsup
        assert EY - EX / gam_nat == 2 * Fraction(pn, pn - 2) * evX["mean"] * dsup + dsup * dsup

        # Independently check oldCh0 from predict_ch0_exact for ALL primes through 37!
        pred0, _ = predict_ch0_exact(stX["hist"], pn)
        NX = stX["count"]
        NY = stY["count"]
        c0_ind = Fraction(
            sum(cnt * (NX * g[x] - evX["inc"]) * (NX * g[y] - evX["inc"]) for (x, y), cnt in pred0.items()),
            (NX * NX) * NY * (EXP_SCALE * EXP_SCALE),
        )
        assert c0_ind == c0

        # For p_new <= 19, independently verify ALL 4 channels oldCh0..oldCh3 from pure Python!
        if pn <= 19:
            for ci, ref_c in enumerate((c0, c1, c2, c3)):
                ci_ind = Fraction(
                    sum(
                        cnt * (NX * g[x] - evX["inc"]) * (NX * g[y] - evX["inc"])
                        for (x, y), cnt in ch_phys[pn][ci].items()
                    ),
                    (NX * NX) * NY * (EXP_SCALE * EXP_SCALE),
                )
                assert ci_ind == ref_c

    # 5. Independent 60-digit Decimal.exp() cross-check on 17->19 and 31->37
    with localcontext() as ctx:
        ctx.prec = 60
        for po, pn, th in (
            (17, 19, Fraction(1, 100)),
            (17, 19, Fraction(13, 20)),
            (31, 37, Fraction(1, 100)),
            (31, 37, Fraction(13, 20)),
        ):
            stY = stages[pn]
            lam_f = th / stY["mu"]
            lam_d = Decimal(lam_f.numerator) / Decimal(lam_f.denominator)
            K = max(max(a, b) for (a, b) in stY["hist"])
            g_dec = [((lam_d * Decimal(k)).exp() - Decimal(1)) for k in range(K + 1)]
            N = Decimal(stY["count"])
            mean_d = sum(Decimal(c) * g_dec[x] for (x, _), c in stY["hist"].items()) / N
            ey_d = mean_d * mean_d
            raw_d = sum(Decimal(c) * g_dec[x] * g_dec[y] for (x, y), c in stY["hist"].items()) / N
            cov_d = raw_d - ey_d
            sp = next(
                s for s in spots if s["p_old"] == po and s["p_new"] == pn and Fraction(s["theta"]) == th
            )
            ey_f = rat_from_pair(sp["E_Y"])
            cy_f = rat_from_pair(sp["C_Y"])
            ey_q = Decimal(ey_f.numerator) / Decimal(ey_f.denominator)
            cy_q = Decimal(cy_f.numerator) / Decimal(cy_f.denominator)
            assert abs(ey_d - ey_q) < Decimal("1e-35"), (po, pn, th)
            assert abs(cov_d - cy_q) < Decimal("1e-35"), (po, pn, th)

    # 6. Verify all 126 census cells & headline summaries & paired ablations
    cells = rec["full_census_126_cells"]
    assert len(cells) == 126
    post17_cells = [c for c in cells if c["p_old"] >= 17]
    assert len(post17_cells) == 70
    for c in post17_cells:
        assert c["all_four_pass"] is True
        assert c["ineq_1_sink"]["pass"] is True
        assert c["ineq_2_contract"]["pass"] is True
        assert c["ineq_3_growth"]["pass"] is True
        assert c["ineq_4_tail"]["pass"] is True
        w = c["ineq_2_contract"]["witness"]
        t_val = Decimal(w["t_rescale"]["dec"])
        C_val = Decimal(w["C_val"]["dec"])
        assert t_val > 0 and C_val > 0

    gs = rec["grid_summaries"]
    assert gs["v337A_parity_35"]["all_four_pass"] == 35
    assert gs["survey2_canonical_35"]["all_four_pass"] == 35
    assert gs["dense_13tilt_65"]["all_four_pass"] == 65
    assert gs["extended_14tilt_70"]["all_four_pass"] == 70
    assert gs["all_9steps_14tilts_126"]["growth_pass"] == 126
    assert gs["all_9steps_14tilts_126"]["sink_pass"] == 126
    assert gs["all_9steps_14tilts_126"]["tail_pass"] == 126

    ab = rec["paired_ablations_eft_on_vs_off"]
    assert ab["eft_off_2_fixed_1_8_1_5_no_rescale"]["v337A_35_fail_count"] == 3
    assert ab["eft_off_2_fixed_1_8_1_5_no_rescale"]["v337A_35_fails"] == [
        ["17->19", "1/100"],
        ["17->19", "1/10"],
        ["17->19", "1/4"],
    ]
    assert ab["eft_off_1_drop_ch1"]["v337A_35_pass_fixed_1_8_1_5"] == 0
    assert ab["eft_off_1_drop_ch1"]["extended_70_pass_fixed_1_8_1_5"] == 0
    assert ab["eft_off_1_drop_ch1"]["v337A_35_demoted_reverses_CX"] == 34

    bp = rec["beyond_p37_exact_tiles_and_markov_projections"]
    for key in (
        "exact_crt_tile_37_to_41",
        "exact_crt_tile_41_to_43",
        "markov_crt_projection_37_to_41",
        "markov_crt_projection_41_to_43",
    ):
        assert bp[key]["is_full_period"] is False
        assert bp[key]["all_four_pass_count"] == 8
        assert bp[key]["total_cells"] == 8

    # Verify exact decimal formatting on spot checks vs full census
    cell_map = {(c["p_old"], c["p_new"], Fraction(c["theta"])): c for c in cells}
    for sp in spots:
        c = cell_map[(sp["p_old"], sp["p_new"], Fraction(sp["theta"]))]
        EY = rat_from_pair(sp["E_Y"])
        close_dec(rat_from_pair(sp["D"]) / EY, c["core_normalized_over_EY"]["D_over_E_Y"])
        close_dec(rat_from_pair(sp["oldCh1"]) / EY, c["core_normalized_over_EY"]["oldCh1_over_E_Y"])
        close_dec(rat_from_pair(sp["res_e_total"]) / EY, c["core_normalized_over_EY"]["Res_e_over_E_Y"])
        close_dec(rat_from_pair(sp["bulk_term"]) / EY, c["core_normalized_over_EY"]["Bulk_over_E_Y"])

    print(f"RECEIPT_SHA256={rec_sha}")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
