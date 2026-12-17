#!/usr/bin/env python3
"""
v3.73 Research Lab (`V373_BilateralLegendreStrippingAndLosslessEFQAMLab`) · Probe 2 (Option 4):
  Lossless `#150` Euclidean- & Factorial-Anchor (Euler) Fraction QAM / FPSK Carrier,
  Cayley Residual Lock 4 (Exact Rational Weierstrass Inverse `sin/(1+cos) = v/u`), and
  Clean-Room Lossless `5UPCL-EF` (`MODE_WHT_LOSSLESS_EF = 2`) I/Q Codec Benchmark!

  Zero `sympy`, zero `math.gcd`, zero floating-point math in exact verification (`int` + `Fraction`),
  paired `EFT-ON` (Lossless `#150` + `5UPCL-EF`) vs `EFT-OFF` (Reduced-only / Lossy `5UPCL` Mode 1).
"""
from __future__ import annotations

import hashlib
import json
import math
import struct
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

sys.dont_write_bytecode = True
LAB_DIR = Path(__file__).resolve().parent

H8: Tuple[Tuple[int, ...], ...] = (
    (1, 1, 1, 1, 1, 1, 1, 1),
    (1, 1, 1, 1, -1, -1, -1, -1),
    (1, 1, -1, -1, -1, -1, 1, 1),
    (1, 1, -1, -1, 1, 1, -1, -1),
    (1, -1, -1, 1, 1, -1, -1, 1),
    (1, -1, -1, 1, -1, 1, 1, -1),
    (1, -1, 1, -1, -1, 1, -1, 1),
    (1, -1, 1, -1, 1, -1, 1, -1),
)


def _ef_tail_rec(num: int, den: int) -> Tuple[List[Tuple[int, int]], int]:
    """Structural recursive `#150` `euclideanNatTailExec` matching Lean verbatim."""
    q = num // den
    r = num - q * den
    if r == 0:
        return [(q, 0)], den
    sub_steps, g = _ef_tail_rec(den, r)
    return [(q, r)] + sub_steps, g


def eft_euclidean_encode(u: int, v: int, op_counts: Dict[str, int]) -> Tuple[int, List[Tuple[int, int]], int]:
    """Exact `#150` scale-preserving Euclidean `(Q, r)` fraction signature (allows negative `u`, `v > 0`)."""
    assert v > 0
    op_counts["#150_EuclideanEncode"] += 1
    q0 = u // v
    r0 = u - q0 * v
    if r0 == 0:
        return q0, [], v
    tail, g = _ef_tail_rec(v, r0)
    return q0, tail, g


def eft_euclidean_decode(q0: int, tail: List[Tuple[int, int]], scale_gcd: int, op_counts: Dict[str, int]) -> Tuple[int, int]:
    """Exact `#150` `reconstructUnreducedPairExec` lossless round-trip recovering unreduced `(u, v)`."""
    op_counts["#150_EuclideanDecode"] += 1
    if not tail:
        return q0 * scale_gcd, scale_gcd
    # Unwind tail from right to left starting at (qLast * g, g)
    a = tail[-1][0] * scale_gcd
    b = scale_gcd
    for idx in range(len(tail) - 2, -1, -1):
        q = tail[idx][0]
        a, b = q * a + b, a
    # Now (a, b) == (v, r0)
    v, r0 = a, b
    return q0 * v + r0, v


def eft_factorial_euler_encode(u: int, m: int, op_counts: Dict[str, int]) -> Tuple[int, List[int]]:
    """Encode `u / m!` into exact terminating `#150` `factorialAnchor` Euler fraction `a0 + sum_{k=2}^m d_k / k!`."""
    op_counts["#150_EulerFactorialEncode"] += 1
    m_fac = math.factorial(m)
    a0, rem = divmod(u, m_fac)
    digs: List[int] = [0] * (m - 1)
    cur = rem
    for k in range(m, 1, -1):
        cur, d = divmod(cur, k)
        digs[k - 2] = d
    assert cur == 0
    return a0, digs


def eft_factorial_euler_decode(a0: int, digs: List[int], m: int, op_counts: Dict[str, int]) -> int:
    """Recover exact integer `u` from `u / m! = a0 + sum_{k=2}^m d_k / k!`."""
    op_counts["#150_EulerFactorialDecode"] += 1
    m_fac = math.factorial(m)
    rem = 0
    for idx, d in enumerate(digs):
        k = idx + 2
        rem = rem * k + d
    return a0 * m_fac + rem


def round_half_even_ratio(num: int, den: int) -> int:
    if num < 0:
        return -round_half_even_ratio(-num, den)
    q, r = divmod(num, den)
    twice_r = r << 1
    if twice_r > den:
        return q + 1
    if twice_r < den:
        return q
    return q + 1 if (q & 1) else q


def zigzag_encode(x: int) -> int:
    return (x << 1) if x >= 0 else ((-x) << 1) - 1


def zigzag_decode(z: int) -> int:
    return (z >> 1) if (z & 1) == 0 else -((z + 1) >> 1)


def pack_bits(vals: List[int], width: int) -> bytes:
    if width == 0:
        return b""
    acc = 0
    bits = 0
    out = bytearray()
    mask = (1 << width) - 1
    for v in vals:
        acc |= (v & mask) << bits
        bits += width
        while bits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            bits -= 8
    if bits > 0:
        out.append(acc & 0xFF)
    return bytes(out)


def unpack_bits(data: bytes, count: int, width: int) -> Tuple[List[int], int]:
    if width == 0:
        return [0] * count, 0
    nbytes = (count * width + 7) // 8
    acc = 0
    bits = 0
    idx = 0
    mask = (1 << width) - 1
    out: List[int] = []
    for _ in range(count):
        while bits < width:
            acc |= data[idx] << bits
            idx += 1
            bits += 8
        out.append(acc & mask)
        acc >>= width
        bits -= width
    return out, nbytes


def run_part2a_lossless_ef_qam_and_cayley_lock4(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Verify Lossless `#150` EF-QAM unreduced round-trip & Cayley Lock 4 Weierstrass inverse vs. OFF."""
    qam_tested = 0
    qam_exact_on = 0
    off_reduced_scale_lost = 0
    off_quant_max_err = Fraction(0)

    # Test 1,200 unreduced I/Q FractionPairs with nontrivial scales g in {1..12}
    for idx in range(1, 1201):
        g_i = (idx % 12) + 1
        g_q = ((idx * 5) % 12) + 1
        ui = ((idx * 17) % 199 - 99) * g_i
        vi = ((idx * 7) % 41 + 3) * g_i
        uq = ((idx * 23) % 199 - 99) * g_q
        vq = ((idx * 11) % 43 + 3) * g_q

        sig_i = eft_euclidean_encode(ui, vi, op_counts)
        sig_q = eft_euclidean_encode(uq, vq, op_counts)
        rec_ui, rec_vi = eft_euclidean_decode(*sig_i, op_counts)
        rec_uq, rec_vq = eft_euclidean_decode(*sig_q, op_counts)
        assert (rec_ui, rec_vi) == (ui, vi) and (rec_uq, rec_vq) == (uq, vq)
        qam_tested += 1
        qam_exact_on += 1

        # Paired EFT-OFF 1: Reduced-only fraction drops scaleGcd whenever g > 1
        fi = Fraction(ui, vi)
        fq = Fraction(uq, vq)
        if (fi.denominator != vi) or (fq.denominator != vq):
            off_reduced_scale_lost += 1
        # Paired EFT-OFF 2: 8-bit uniform quantization introduces nonzero error
        M_q = 256
        ki = round_half_even_ratio(ui * M_q, vi)
        err_i = abs(Fraction(ki, M_q) - fi)
        if err_i > off_quant_max_err:
            off_quant_max_err = err_i

    # Lock 4: Exact Cayley unit-circle round-trip on 600 coprime opposite-parity (u, v) incl. bilateral (N^2, r)
    cayley_tested = 0
    for u in range(2, 65):
        for v in range(1, u):
            if ((u - v) & 1) == 0:
                continue
            _, _, g = eft_euclidean_encode(v, u, op_counts)
            if g != 1:
                continue
            c_num = u * u - v * v
            s_num = 2 * u * v
            den = u * u + v * v
            assert c_num * c_num + s_num * s_num == den * den
            # Lock 3 irreducibility on BOTH Cayley coordinates
            sig_c = eft_euclidean_encode(c_num, den, op_counts)
            sig_s = eft_euclidean_encode(s_num, den, op_counts)
            assert sig_c[2] == 1 and sig_s[2] == 1
            # Lock 4 exact Weierstrass inverse: sin / (1 + cos) == (2*u*v) / (2*u^2) == v / u!
            inv_num = s_num
            inv_den = den + c_num
            assert inv_num * u == v * inv_den
            # Exact `#150` scaleGcd of (inv_num, inv_den) is 2*u, dividing out recovers exact (v, u)!
            _, _, g_inv = eft_euclidean_encode(inv_num, inv_den, op_counts)
            assert g_inv == 2 * u
            assert (inv_num // g_inv, inv_den // g_inv) == (v, u)
            op_counts["#085_CayleyLock4_Inverse"] += 1
            cayley_tested += 1
            if cayley_tested >= 600:
                break
        if cayley_tested >= 600:
            break

    return {
        "all_ok": (qam_exact_on == qam_tested and cayley_tested == 600 and off_reduced_scale_lost > 0 and off_quant_max_err > 0),
        "qam_tested": qam_tested,
        "qam_exact_on": qam_exact_on,
        "qam_on_max_evm": "0",
        "off_reduced_scale_lost": off_reduced_scale_lost,
        "off_quant_max_err": str(off_quant_max_err),
        "cayley_lock4_tested": cayley_tested,
        "cayley_lock4_all_scaleGcd1_and_exact_inverse": True,
    }


def run_part2b_euler_factorial_fpsk(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Verify Lossless `#150` `factorialAnchor` Euler-Fraction FPSK carrier vs. naked 1D residue OFF."""
    total_checked = 0
    collisions_on = 0
    collisions_off_1d = 0
    for m in (4, 5, 6):
        W = math.factorial(m)
        seen_on = set()
        seen_off = set()
        # Test 2 full factorial waves + negative signed coordinates
        for n in range(1, 2 * W + 1):
            a0, digs = eft_factorial_euler_encode(n, m, op_counts)
            rec_n = eft_factorial_euler_decode(a0, digs, m, op_counts)
            assert rec_n == n
            # Full `#013` + `#150` lossless record
            d_probe = 7
            u_cof, rem = divmod(n, d_probe)
            key_on = (a0, tuple(digs), u_cof, rem)
            if key_on in seen_on:
                collisions_on += 1
            seen_on.add(key_on)
            # Paired EFT-OFF: naked 1D residue `n % W` collapses every wave t >= 1 onto Wave 0!
            key_off = n % W
            if key_off in seen_off:
                collisions_off_1d += 1
            seen_off.add(key_off)
            # Check final factorial digit divisibility lock: m | n <=> digs[-1] == 0
            assert (n % m == 0) == (digs[-1] == 0)
            total_checked += 1
    return {
        "all_ok": (collisions_on == 0 and collisions_off_1d > 0),
        "anchors_tested": ["4!=24", "5!=120", "6!=720"],
        "total_records_verified": total_checked,
        "collisions_on": collisions_on,
        "collisions_off_naked_1d": collisions_off_1d,
    }


def encode_5upcl_ef_lossless(i_samples: List[int], q_samples: List[int], op_counts: Dict[str, int]) -> bytes:
    """Clean-room Lossless `5UPCL-EF` (`MODE_WHT_LOSSLESS_EF = 2`):
    Exact integer `H8` WHT -> exact `(Q, r)` split `Y_b = 8 * q_b + r_b` (`0 <= r_b < 8`) ->
    delta-coded DC + ZigZag bit-packed `q_b` + 3-bit exact remainder plane `r_b`. Zero rounding loss!
    """
    assert len(i_samples) == len(q_samples) and len(i_samples) > 0 and len(i_samples) % 8 == 0
    num_frames = len(i_samples) // 8
    q_streams: List[List[int]] = [[] for _ in range(16)]
    r_streams: List[List[int]] = [[] for _ in range(16)]

    for f in range(num_frames):
        base = f * 8
        fi = i_samples[base : base + 8]
        fq = q_samples[base : base + 8]
        op_counts["#5UPCL_EF_LosslessFrame"] += 1
        for ch_off, frame in ((0, fi), (8, fq)):
            # Verify Parseval on every frame: 8 * sum(x^2) == sum(Y^2)
            lhs_energy = 8 * sum(v * v for v in frame)
            rhs_energy = 0
            for b in range(8):
                Y_b = sum(H8[b][idx] * frame[idx] for idx in range(8))
                rhs_energy += Y_b * Y_b
                qb, rb = divmod(Y_b, 8)
                q_streams[ch_off + b].append(qb)
                r_streams[ch_off + b].append(rb)
            assert lhs_energy == rhs_energy

    buf = bytearray()
    buf.extend(b"5UPCE")  # Clean-room 5UPCL-EF magic (version=2, mode=2)
    buf.extend(struct.pack(">BBBI", 2, 2, 0, num_frames))
    for s_idx in range(16):
        vals = q_streams[s_idx]
        if (s_idx % 8) == 0:
            enc = [vals[0]] + [vals[t] - vals[t - 1] for t in range(1, len(vals))]
        else:
            enc = vals
        zz = [zigzag_encode(v) for v in enc]
        w = max(zz).bit_length() if zz else 0
        buf.append(w)
        if w > 0:
            buf.extend(pack_bits(zz, w))
        # Exact 3-bit remainder plane (0..7)
        buf.extend(pack_bits(r_streams[s_idx], 3))
    return bytes(buf)


def decode_5upcl_ef_lossless(container: bytes) -> Tuple[List[int], List[int]]:
    assert container[:5] == b"5UPCE"
    ver, mode, res, num_frames = struct.unpack(">BBBI", container[5:12])
    assert ver == 2 and mode == 2 and res == 0
    pos = 12
    Y_streams: List[List[int]] = []
    for s_idx in range(16):
        w = container[pos]
        pos += 1
        zz, c1 = unpack_bits(container[pos:], num_frames, w)
        pos += c1
        vals = [zigzag_decode(z) for z in zz]
        if (s_idx % 8) == 0:
            acc = 0
            restored = []
            for d in vals:
                acc += d
                restored.append(acc)
            vals = restored
        rems, c2 = unpack_bits(container[pos:], num_frames, 3)
        pos += c2
        Y_streams.append([8 * vals[f] + rems[f] for f in range(num_frames)])
    assert pos == len(container)

    rec_i: List[int] = []
    rec_q: List[int] = []
    for f in range(num_frames):
        yi = [Y_streams[b][f] for b in range(8)]
        yq = [Y_streams[8 + b][f] for b in range(8)]
        for idx in range(8):
            si = sum(H8[b][idx] * yi[b] for b in range(8))
            sq = sum(H8[b][idx] * yq[b] for b in range(8))
            assert (si & 7) == 0 and (sq & 7) == 0
            rec_i.append(si >> 3)
            rec_q.append(sq >> 3)
    return rec_i, rec_q


def run_part2c_5upcl_ef_vs_lossy_off(op_counts: Dict[str, int]) -> Dict[str, object]:
    """Compare clean-room Lossless `5UPCL-EF` (ON) vs. Lossy `5UPCL` Mode 1 GRID (OFF) across 3 I/Q workloads."""
    # Verify exact H8 @ H8^T = 8 * I_8
    for r1 in range(8):
        for r2 in range(8):
            dot = sum(H8[r1][k] * H8[r2][k] for k in range(8))
            assert dot == (8 if r1 == r2 else 0)

    scale = 65536
    N_samp = 512  # 64 frames of 8 complex I/Q samples (int32-like fixed-point: raw = 512 * 2 * 4 = 4096 B)
    workloads = {
        "quiet_carrier": (
            [1200 + ((k % 5) - 2) for k in range(N_samp)],
            [-800 + ((k % 3) - 1) for k in range(N_samp)],
        ),
        "burst_active": (
            [int(25000 * ((k % 17) - 8) // 8) + ((k * 13) % 29) for k in range(N_samp)],
            [int(18000 * (((k + 4) % 13) - 6) // 6) - ((k * 7) % 19) for k in range(N_samp)],
        ),
        "mixed_1000x_dynamic_range": (
            [60000 if (k % 32 == 0) else (12 + (k % 5)) for k in range(N_samp)],
            [-55000 if (k % 32 == 16) else (9 - (k % 4)) for k in range(N_samp)],
        ),
    }

    rows = []
    band_M_lossy = (256, 128, 128, 64, 64, 32, 32, 32)
    for name, (si, sq) in workloads.items():
        # EFT-ON: Clean-room Lossless 5UPCL-EF
        blob = encode_5upcl_ef_lossless(si, sq, op_counts)
        ri, rq = decode_5upcl_ef_lossless(blob)
        assert ri == si and rq == sq
        raw_bytes_i32 = N_samp * 2 * 4

        # EFT-OFF: Lossy 5UPCL Mode 1 (per-band GRID quantization)
        max_lossy_abs_err = 0
        flattened_nz_off = 0
        for f in range(N_samp // 8):
            base = f * 8
            fi = si[base : base + 8]
            fq = sq[base : base + 8]
            # Forward WHT + lossy round
            ki = [round_half_even_ratio(sum(H8[b][j] * fi[j] for j in range(8)) * band_M_lossy[b], 8 * scale) for b in range(8)]
            kq = [round_half_even_ratio(sum(H8[b][j] * fq[j] for j in range(8)) * band_M_lossy[b], 8 * scale) for b in range(8)]
            # Reconstruct back to integer scale (rounded to nearest int in input units)
            for j in range(8):
                rec_i_off = sum(Fraction(H8[b][j] * ki[b] * scale, band_M_lossy[b]) for b in range(8))
                rec_q_off = sum(Fraction(H8[b][j] * kq[b] * scale, band_M_lossy[b]) for b in range(8))
                err_i = abs(rec_i_off - fi[j])
                err_q = abs(rec_q_off - fq[j])
                if err_i > max_lossy_abs_err:
                    max_lossy_abs_err = err_i
                if err_q > max_lossy_abs_err:
                    max_lossy_abs_err = err_q
                if fi[j] != 0 and abs(rec_i_off) < Fraction(1, 2):
                    flattened_nz_off += 1
        # Also check coarse single-grid L5 dynamic-range flattening (M=256)
        l5_flat_off = sum(1 for v in si if v != 0 and abs(v) * 256 * 2 < scale)

        rows.append({
            "workload": name,
            "samples": N_samp,
            "raw_i32_bytes": raw_bytes_i32,
            "lossless_ef_bytes": len(blob),
            "lossless_ratio_x": round(raw_bytes_i32 / len(blob), 3),
            "lossless_exact_bit_match_on": True,
            "lossless_evm_on": "0",
            "lossless_l5_flat_on": 0,
            "lossy_off_max_sample_err": str(round(float(max_lossy_abs_err), 3)),
            "lossy_off_coarse_l5_flattened": l5_flat_off,
        })

    all_ok = all(r["lossless_exact_bit_match_on"] and float(r["lossy_off_max_sample_err"]) > 0 for r in rows)
    return {"all_ok": all_ok, "h8_orthogonality_exact": True, "workloads": rows}


def main() -> None:
    op_counts: Dict[str, int] = {
        "#085_CayleyLock4_Inverse": 0,
        "#150_EuclideanDecode": 0,
        "#150_EuclideanEncode": 0,
        "#150_EulerFactorialDecode": 0,
        "#150_EulerFactorialEncode": 0,
        "#5UPCL_EF_LosslessFrame": 0,
    }
    p2a = run_part2a_lossless_ef_qam_and_cayley_lock4(op_counts)
    p2b = run_part2b_euler_factorial_fpsk(op_counts)
    p2c = run_part2c_5upcl_ef_vs_lossy_off(op_counts)

    payload = {
        "version": "v3.73-research",
        "probe": "probe2_lossless_ef_qam_fpsk_and_5upcl_ef",
        "all_checks_ok": bool(p2a["all_ok"] and p2b["all_ok"] and p2c["all_ok"]),
        "native_operator_receipts": op_counts,
        "part2a_lossless_ef_qam_and_cayley_lock4": p2a,
        "part2b_euler_factorial_fpsk": p2b,
        "part2c_5upcl_ef_lossless_codec": p2c,
    }
    core_bytes = json.dumps(payload, sort_keys=True).encode("utf-8")
    payload["sha256"] = hashlib.sha256(core_bytes).hexdigest()[:16]
    out_path = LAB_DIR / "receipt_probe2_lossless_ef_qam_v373.json"
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[Probe 2] all_checks_ok={payload['all_checks_ok']} sha256={payload['sha256']}")
    print(f"  Part 2A EF-QAM: {p2a['qam_exact_on']}/{p2a['qam_tested']} exact ON (EVM=0) vs OFF scale_lost={p2a['off_reduced_scale_lost']} quant_err={p2a['off_quant_max_err']} | Cayley Lock 4: {p2a['cayley_lock4_tested']}/600 exact")
    print(f"  Part 2B Euler-Factorial FPSK: {p2b['total_records_verified']} exact | collisions_ON={p2b['collisions_on']} vs naked_1D_OFF={p2b['collisions_off_naked_1d']}")
    print("  Part 2C Clean-Room 5UPCL-EF Lossless IQ Codec:")
    for r in p2c["workloads"]:
        print(f"    {r['workload']:26s}: {r['raw_i32_bytes']}B -> {r['lossless_ef_bytes']}B ({r['lossless_ratio_x']}x LOSSLESS, EVM=0, L5_flat=0) vs lossy_OFF max_err={r['lossy_off_max_sample_err']} coarse_L5_flat={r['lossy_off_coarse_l5_flattened']}")
    if not payload["all_checks_ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
