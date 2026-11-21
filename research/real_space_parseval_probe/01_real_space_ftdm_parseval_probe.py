#!/usr/bin/env python3
"""
ExactFlickerTheorem — Real-Space Continuance & Minor-Arc Parseval Falsification Probe
=====================================================================================
Tests whether smooth real-space (R) continuances of P_A, FTDM multi-depth (von Mangoldt),
signed Catalan (chi_4), and G1 owner-3 rail carriers beat the Binary Goldbach L^2
Parseval minor-arc barrier, alongside a Ternary Goldbach positive control.

Resource Guardrails:
  - Multiprocessing strictly capped at --workers <= 6.
  - Precomputed exact integer carriers cached under precomputed_5up_carriers/.
  - Chunked CSV ledgers rotated at <= 40 MB per shard + JSONL checkpoint resumability.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import resource
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Guardrails & Constants
# ---------------------------------------------------------------------------
MAX_WORKERS_HARD_CAP = 6
MAX_SHARD_BYTES = 40 * 1024 * 1024  # 40 MB per CSV shard
PRIMORIAL_LIGHTHOUSES = {
    30: 30,
    210: 210,
    2310: 2310,
    30030: 30030,
}


@dataclass
class JobSummary:
    scale_X: int
    n_fft: int
    signal: str
    window: str
    arc_mode: str
    Q_param: int
    delta_param: float
    major_arc_fraction: float
    targets_tested: int
    max_fft_direct_rel_err: float
    parseval_L2_minor: float
    sup_minor: float
    major_main_min: float
    major_main_mean: float
    actual_minor_err_max: float
    binary_parseval_ratio_mean: float
    binary_parseval_ratio_worst: float
    actual_err_ratio_worst: float
    ternary_targets_tested: int
    ternary_parseval_ratio_mean: float
    ternary_parseval_ratio_worst: float
    beats_binary_parseval: bool
    beats_ternary_parseval: bool
    elapsed_sec: float


# ---------------------------------------------------------------------------
# Step 1: Exact Integer 5UP / FTDM Carrier Precomputation
# ---------------------------------------------------------------------------
def build_or_load_exact_carrier(max_n: int, cache_dir: Path) -> Dict[str, np.ndarray]:
    """
    Precompute exact integer arrays up to max_n:
      - lpf: least prime factor (exact uint32)
      - is_prime: 1 iff exact species P_A (uint8)
      - is_prime_power_base: p if n = p^e (e >= 1), else 0 (uint32)
      - chi4: signed Catalan character in {-1, 0, +1} (int8)
    """
    cache_dir.mkdir(parents=True, exist_ok=True)
    cache_path = cache_dir / f"exact_ftdm_carrier_N{max_n}.npz"
    if cache_path.exists():
        with np.load(cache_path) as data:
            return {k: data[k].copy() for k in data.files}

    lpf = np.zeros(max_n + 1, dtype=np.uint32)
    is_prime = np.zeros(max_n + 1, dtype=np.uint8)
    pp_base = np.zeros(max_n + 1, dtype=np.uint32)

    limit = math.isqrt(max_n)
    for i in range(2, max_n + 1):
        if lpf[i] == 0:
            lpf[i] = i
            is_prime[i] = 1
            if i <= limit:
                start = i * i
                # Fill smallest prime factor where unset
                sl = lpf[start : max_n + 1 : i]
                sl[sl == 0] = i
            # Mark exact prime powers p^e (multi-depth V_{p,e} support)
            pw = i
            while pw <= max_n:
                pp_base[pw] = i
                pw *= i

    idx = np.arange(max_n + 1, dtype=np.uint32)
    chi4 = np.zeros(max_n + 1, dtype=np.int8)
    chi4[idx % 4 == 1] = 1
    chi4[idx % 4 == 3] = -1

    tmp_path = cache_dir / f".tmp_{os.getpid()}_{cache_path.name}"
    np.savez_compressed(
        tmp_path,
        lpf=lpf,
        is_prime=is_prime,
        pp_base=pp_base,
        chi4=chi4,
    )
    os.replace(tmp_path, cache_path)
    return {
        "lpf": lpf,
        "is_prime": is_prime,
        "pp_base": pp_base,
        "chi4": chi4,
    }


# ---------------------------------------------------------------------------
# Step 2: Real-Space Smooth Windows & Signal Builders
# ---------------------------------------------------------------------------
def make_window(X: int, kind: str) -> np.ndarray:
    """Return length-(X+1) real window psi(n/X) supported on [1, X]."""
    u = np.arange(X + 1, dtype=np.float64) / float(X)
    w = np.zeros(X + 1, dtype=np.float64)
    if kind == "flat":
        w[1 : X + 1] = 1.0
    elif kind == "hann":
        w[1 : X + 1] = 0.5 * (1.0 - np.cos(2.0 * math.pi * u[1 : X + 1]))
    elif kind == "bump":
        # C^infty compactly supported bump exp(-1 / (u*(1-u))) normalized to peak 1
        interior = (u > 0.0) & (u < 1.0)
        ui = u[interior]
        raw = np.exp(-1.0 / (ui * (1.0 - ui)))
        w[interior] = raw / np.exp(-4.0)
    else:
        raise ValueError(f"Unknown window kind: {kind}")
    return w


def build_signal_array(
    X: int,
    signal_name: str,
    window_kind: str,
    carrier: Dict[str, np.ndarray],
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Return (f_real, w_raw) of length X+1.
    Excludes p=2 so all binary sums E >= 6 live strictly on odd-prime physical rails.
    """
    is_p = carrier["is_prime"][: X + 1]
    pp_base = carrier["pp_base"][: X + 1]
    chi4 = carrier["chi4"][: X + 1]

    odd_mask = np.zeros(X + 1, dtype=bool)
    odd_mask[3 : X + 1 : 2] = True

    w_raw = np.zeros(X + 1, dtype=np.float64)
    if signal_name == "prime_sharp":
        w_raw[odd_mask & (is_p == 1)] = 1.0
        psi = make_window(X, "flat")
    elif signal_name == "prime_smooth":
        w_raw[odd_mask & (is_p == 1)] = 1.0
        psi = make_window(X, window_kind)
    elif signal_name == "ftdm_depth_von_mangoldt":
        mask = odd_mask & (pp_base > 0)
        w_raw[mask] = np.log(pp_base[mask].astype(np.float64))
        psi = make_window(X, window_kind)
    elif signal_name == "catalan_chi4_smooth":
        mask = odd_mask & (is_p == 1)
        w_raw[mask] = chi4[mask].astype(np.float64)
        psi = make_window(X, window_kind)
    elif signal_name == "g1_owner3_smooth":
        # G1 physical rail: odd primes p >= 5 with p == 2 (mod 3)
        idx = np.arange(X + 1, dtype=np.uint32)
        mask = odd_mask & (is_p == 1) & (idx >= 5) & (idx % 3 == 2)
        w_raw[mask] = 1.0
        psi = make_window(X, window_kind)
    else:
        raise ValueError(f"Unknown signal: {signal_name}")

    return w_raw * psi, w_raw


# ---------------------------------------------------------------------------
# Step 3: Major-Arc Mask Construction (Farey & Primorial Lighthouse)
# ---------------------------------------------------------------------------
def divisors_up_to(n: int, q_max: int) -> List[int]:
    divs = []
    for d in range(1, min(n, q_max) + 1):
        if n % d == 0:
            divs.append(d)
    return divs


def build_major_arc_mask(
    n_fft: int,
    X: int,
    arc_mode: str,
    Q_param: int,
    delta_param: float,
) -> np.ndarray:
    """
    Build boolean major-arc mask M on FFT bins k in [0, n_fft - 1].
    Bin k lies in M iff |k/n_fft - a/q|_{R/Z} <= delta_param / (q * X)
    for some reduced fraction a/q with q in the allowed denominator set.
    """
    mask = np.zeros(n_fft, dtype=bool)
    if arc_mode == "farey":
        q_list = list(range(1, Q_param + 1))
    elif arc_mode == "primorial":
        # Include 4 * W_s so mod-4 Catalan peaks and primorial wheel harmonics are captured
        W_base = 30030 if X >= 65536 else 2310
        q_list = divisors_up_to(4 * W_base, Q_param)
    else:
        raise ValueError(f"Unknown arc_mode: {arc_mode}")

    for q in q_list:
        half_width_bins = (delta_param / (float(q) * float(X))) * float(n_fft)
        rad = int(math.floor(half_width_bins)) + 1
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            center_exact = (float(a) * float(n_fft)) / float(q)
            c_int = int(round(center_exact))
            for offset in range(-rad, rad + 1):
                k = (c_int + offset) % n_fft
                # Exact toroidal distance check
                diff = abs((k / float(n_fft)) - (a / float(q)))
                diff = min(diff, 1.0 - diff)
                if diff <= delta_param / (float(q) * float(X)):
                    mask[k] = True
    return mask


# ---------------------------------------------------------------------------
# Step 4: Residual Target Selection (All 6 Mod-12 Even Rails)
# ---------------------------------------------------------------------------
def select_residual_targets(
    X: int,
    signal_name: str,
    is_prime: np.ndarray,
    per_rail: int = 8,
) -> Tuple[List[int], List[int]]:
    """
    Select residual even targets E = 2M in [0.75*X, 1.25*X] where BOTH M and E-3
    are composite (matching ExactFlickerTheorem's AntiShield residual predicate),
    balanced across all 6 mod-12 rails (or rails 4 & 10 for g1_owner3_smooth).
    Also returns odd ternary targets N in [1.35*X, 1.65*X].
    """
    lo_E = max(200, int(0.75 * X))
    if lo_E % 2 == 1:
        lo_E += 1
    hi_E = int(1.25 * X)

    allowed_rails = [4, 10] if signal_name == "g1_owner3_smooth" else [0, 2, 4, 6, 8, 10]
    buckets: Dict[int, List[int]] = {r: [] for r in allowed_rails}

    # Scan outward from X so targets sit squarely inside the smooth window's support
    step = 2
    candidates = []
    mid_E = X if X % 2 == 0 else X - 1
    max_span = min(mid_E - lo_E, hi_E - mid_E)
    for d in range(0, max_span + 1, step):
        if d == 0:
            candidates.append(mid_E)
        else:
            candidates.append(mid_E + d)
            candidates.append(mid_E - d)

    for E in candidates:
        r = E % 12
        if r not in buckets or len(buckets[r]) >= per_rail:
            continue
        M = E // 2
        if E - 3 < len(is_prime) and M < len(is_prime):
            if is_prime[M] == 0 and is_prime[E - 3] == 0:
                buckets[r].append(E)
        if all(len(v) >= per_rail for v in buckets.values()):
            break

    even_targets = sorted(E for rail_list in buckets.values() for E in rail_list)

    # Odd targets for Ternary positive control (around 1.5*X, away from zero edges)
    mid_N = int(1.5 * X)
    if mid_N % 2 == 0:
        mid_N += 1
    odd_targets = [mid_N + 2 * j for j in range(-6, 7)]
    if signal_name == "g1_owner3_smooth":
        # Sum of three primes == 2 (mod 3) must satisfy N == 0 (mod 3)
        odd_targets = [N for N in range(mid_N - 36, mid_N + 37, 2) if N % 3 == 0][:12]

    return even_targets, odd_targets


# ---------------------------------------------------------------------------
# Step 5: Worker Execution & Exact Verification
# ---------------------------------------------------------------------------
def evaluate_job(args_tuple) -> Tuple[JobSummary, List[Dict]]:
    X, signal_name, window_kind, arc_mode, cache_dir_str, per_rail, master_max_n = args_tuple
    t0 = time.perf_counter()
    cache_dir = Path(cache_dir_str)
    carrier = build_or_load_exact_carrier(master_max_n, cache_dir)

    f, _ = build_signal_array(X, signal_name, window_kind, carrier)

    # Next power of 2 strictly greater than 3*X (zero wraparound for BOTH Binary & Ternary)
    n_fft = 1 << (3 * X + 1).bit_length()

    S = np.fft.fft(f, n=n_fft)

    # Scale-linked major arc parameters: Q ~ (log X)^2, delta ~ log X
    logX = math.log(float(X))
    Q_param = max(12, int(round(logX * logX)))
    if arc_mode == "primorial":
        Q_param = max(Q_param, 60)
    delta_param = max(2.0, logX)

    mask_M = build_major_arc_mask(n_fft, X, arc_mode, Q_param, delta_param)
    mask_m = ~mask_M

    # Exact Parseval L^2 energy on minor arcs and L^infty sup on minor arcs
    abs2_minor = np.abs(S[mask_m]) ** 2
    parseval_L2_minor = float(np.sum(abs2_minor) / float(n_fft))
    sup_minor = float(np.sqrt(np.max(abs2_minor))) if abs2_minor.size > 0 else 0.0

    # Binary Goldbach: Full convolution & Major-arc reconstruction
    S2 = S * S
    R_bin_fft = np.fft.ifft(S2).real
    S2_major = np.zeros_like(S2)
    S2_major[mask_M] = S2[mask_M]
    M_bin_fft = np.fft.ifft(S2_major).real

    # Ternary Goldbach positive control: Full & Major-arc reconstruction
    S3 = S2 * S
    R_tern_fft = np.fft.ifft(S3).real
    S3_major = np.zeros_like(S3)
    S3_major[mask_M] = S3[mask_M]
    M_tern_fft = np.fft.ifft(S3_major).real
    ternary_parseval_bound = sup_minor * parseval_L2_minor

    even_targets, odd_targets = select_residual_targets(
        X, signal_name, carrier["is_prime"], per_rail=per_rail
    )

    target_rows: List[Dict] = []
    max_rel_err = 0.0
    bin_ratios = []
    actual_ratios = []
    major_vals = []
    actual_errs = []

    for idx_t, E in enumerate(even_targets):
        r_fft = float(R_bin_fft[E])
        m_fft = float(M_bin_fft[E])
        err_actual = abs(r_fft - m_fft)

        # Arithmetic accuracy audit: verify exact direct dot-product against FFT
        if idx_t < 12:
            a_lo = max(0, E - X)
            a_hi = min(X, E)
            r_direct = float(np.dot(f[a_lo : a_hi + 1], f[E - a_lo : E - a_hi - 1 if E - a_hi > 0 else None : -1]))
            rel_err = abs(r_fft - r_direct) / max(1.0, abs(r_direct))
            if rel_err > max_rel_err:
                max_rel_err = rel_err
            if rel_err > 1e-7:
                raise RuntimeError(
                    f"FFT/Direct mismatch at X={X}, E={E}, sig={signal_name}: "
                    f"fft={r_fft}, direct={r_direct}, rel_err={rel_err}"
                )

        m_abs = abs(m_fft)
        rho_bin = parseval_L2_minor / m_abs if m_abs > 1e-12 else float("inf")
        rho_act = err_actual / m_abs if m_abs > 1e-12 else float("inf")

        bin_ratios.append(rho_bin)
        actual_ratios.append(rho_act)
        major_vals.append(m_abs)
        actual_errs.append(err_actual)

        target_rows.append(
            {
                "scale_X": X,
                "signal": signal_name,
                "window": window_kind,
                "arc_mode": arc_mode,
                "E": E,
                "E_mod12": E % 12,
                "R_exact_smoothed": round(r_fft, 6),
                "M_major_arc": round(m_fft, 6),
                "E_actual_minor": round(err_actual, 6),
                "E_parseval_L2": round(parseval_L2_minor, 6),
                "rho_bin_parseval": round(rho_bin, 6),
                "rho_actual_err": round(rho_act, 6),
            }
        )

    # Ternary positive control ratios
    tern_ratios = []
    for N in odd_targets:
        m3_abs = abs(float(M_tern_fft[N]))
        rho_t = ternary_parseval_bound / m3_abs if m3_abs > 1e-12 else float("inf")
        tern_ratios.append(rho_t)

    summary = JobSummary(
        scale_X=X,
        n_fft=n_fft,
        signal=signal_name,
        window=window_kind,
        arc_mode=arc_mode,
        Q_param=Q_param,
        delta_param=round(delta_param, 4),
        major_arc_fraction=round(float(np.mean(mask_M)), 6),
        targets_tested=len(even_targets),
        max_fft_direct_rel_err=max_rel_err,
        parseval_L2_minor=round(parseval_L2_minor, 4),
        sup_minor=round(sup_minor, 4),
        major_main_min=round(min(major_vals), 4) if major_vals else 0.0,
        major_main_mean=round(float(np.mean(major_vals)), 4) if major_vals else 0.0,
        actual_minor_err_max=round(max(actual_errs), 4) if actual_errs else 0.0,
        binary_parseval_ratio_mean=round(float(np.mean(bin_ratios)), 4) if bin_ratios else float("inf"),
        binary_parseval_ratio_worst=round(max(bin_ratios), 4) if bin_ratios else float("inf"),
        actual_err_ratio_worst=round(max(actual_ratios), 4) if actual_ratios else float("inf"),
        ternary_targets_tested=len(odd_targets),
        ternary_parseval_ratio_mean=round(float(np.mean(tern_ratios)), 4) if tern_ratios else float("inf"),
        ternary_parseval_ratio_worst=round(max(tern_ratios), 4) if tern_ratios else float("inf"),
        beats_binary_parseval=bool(bin_ratios and max(bin_ratios) < 1.0),
        beats_ternary_parseval=bool(tern_ratios and max(tern_ratios) < 1.0),
        elapsed_sec=round(time.perf_counter() - t0, 3),
    )
    return summary, target_rows


# ---------------------------------------------------------------------------
# Step 6: Sharded CSV Writer (<= 40 MB) & Verdict Report
# ---------------------------------------------------------------------------
class ShardedCSVWriter:
    def __init__(self, out_dir: Path, prefix: str, fieldnames: List[str]):
        self.out_dir = out_dir
        self.prefix = prefix
        self.fieldnames = fieldnames
        self.shard_idx = 0
        self._fh = None
        self._writer = None
        self._open_next()

    def _open_next(self):
        if self._fh:
            self._fh.close()
        self.shard_idx += 1
        path = self.out_dir / f"{self.prefix}_shard_{self.shard_idx:03d}.csv"
        exists = path.exists() and path.stat().st_size > 0
        self._fh = open(path, "a", newline="", encoding="utf-8")
        self._writer = csv.DictWriter(self._fh, fieldnames=self.fieldnames)
        if not exists:
            self._writer.writeheader()
            self._fh.flush()
        self._path = path

    def write_rows(self, rows: List[Dict]):
        for row in rows:
            if self._path.stat().st_size >= MAX_SHARD_BYTES:
                self._open_next()
            self._writer.writerow(row)
        self._fh.flush()

    def close(self):
        if self._fh:
            self._fh.close()
            self._fh = None


def compute_log_slope(xs: List[int], ys: List[float]) -> float:
    """Linear slope of rho against log(X). Positive => barrier worsens with scale."""
    if len(xs) < 2:
        return float("nan")
    lx = np.log(np.array(xs, dtype=np.float64))
    y = np.array(ys, dtype=np.float64)
    if np.any(~np.isfinite(y)):
        return float("nan")
    slope, _ = np.polyfit(lx, y, 1)
    return float(slope)


def write_markdown_report(summaries: List[JobSummary], out_path: Path) -> None:
    lines = [
        "# Real-Space Continuance & Minor-Arc Parseval Probe — Verdict Ledger",
        "",
        "## Per-Scale Measurements",
        "",
        "| Scale $X$ | Signal | Arc Mode | $|\\mathfrak{M}|/N$ | $\\rho_{\\text{bin}}$ (Mean) | $\\rho_{\\text{bin}}$ (Worst) | $\\rho_{\\text{actual}}$ (Worst) | $\\rho_{\\text{tern}}$ (Mean) | Binary Pass? | Ternary Pass? | FFT Rel Err |",
        "|---:|:---|:---|---:|---:|---:|---:|---:|:---:|:---:|---:|",
    ]
    for s in sorted(summaries, key=lambda r: (r.arc_mode, r.signal, r.scale_X)):
        lines.append(
            f"| {s.scale_X:,} | `{s.signal}` | `{s.arc_mode}` | {s.major_arc_fraction:.4f} "
            f"| {s.binary_parseval_ratio_mean:.3f} | {s.binary_parseval_ratio_worst:.3f} "
            f"| {s.actual_err_ratio_worst:.4f} | {s.ternary_parseval_ratio_mean:.4f} "
            f"| {'PASS' if s.beats_binary_parseval else 'FAIL'} "
            f"| {'PASS' if s.beats_ternary_parseval else 'FAIL'} "
            f"| {s.max_fft_direct_rel_err:.2e} |"
        )

    lines += [
        "",
        "## Scaling Slopes vs. $\\ln X$ (Negative Slope Required to Break Barrier)",
        "",
        "| Signal | Arc Mode | Binary $\\rho_{\\text{bin}}$ Slope vs $\\ln X$ | Ternary $\\rho_{\\text{tern}}$ Slope vs $\\ln X$ | Verdict |",
        "|:---|:---|---:|---:|:---|",
    ]
    groups: Dict[Tuple[str, str], List[JobSummary]] = {}
    for s in summaries:
        groups.setdefault((s.signal, s.arc_mode), []).append(s)

    for (sig, amode), rows in sorted(groups.items()):
        rows_sorted = sorted(rows, key=lambda r: r.scale_X)
        xs = [r.scale_X for r in rows_sorted]
        bin_slope = compute_log_slope(xs, [r.binary_parseval_ratio_mean for r in rows_sorted])
        tern_slope = compute_log_slope(xs, [r.ternary_parseval_ratio_mean for r in rows_sorted])
        verdict = (
            "CANDIDATE BREAKTHROUGH (investigate further)"
            if (bin_slope < 0 and rows_sorted[-1].beats_binary_parseval)
            else "PARSEVAL WALL CONFIRMED (grows ~ c * ln X)"
        )
        lines.append(
            f"| `{sig}` | `{amode}` | {bin_slope:+.4f} | {tern_slope:+.4f} | {verdict} |"
        )

    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# Main Entry Point
# ---------------------------------------------------------------------------
def main() -> int:
    parser = argparse.ArgumentParser(
        description="Test whether smooth real-space FTDM signals beat the Binary Goldbach Parseval barrier."
    )
    parser.add_argument(
        "--scales",
        type=int,
        nargs="+",
        default=[16384, 32768, 65536, 131072, 262144],
        help="List of scales X to test (default: 2^14 through 2^18).",
    )
    parser.add_argument(
        "--window",
        choices=["bump", "hann", "flat"],
        default="bump",
        help="Real-space smooth window function psi(n/X) (default: bump).",
    )
    parser.add_argument(
        "--arc-modes",
        nargs="+",
        choices=["farey", "primorial"],
        default=["farey", "primorial"],
        help="Major-arc denominator families to compare.",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=6,
        help="Worker processes (hard-capped at 6).",
    )
    parser.add_argument(
        "--ram-limit-gb",
        type=float,
        default=7.5,
        help="Soft virtual-memory cap per process in GB (default: 7.5).",
    )
    parser.add_argument(
        "--per-rail",
        type=int,
        default=8,
        help="Residual targets sampled per mod-12 rail.",
    )
    parser.add_argument(
        "--out-dir",
        type=str,
        default="research/real_space_parseval_probe",
        help="Output workspace directory.",
    )
    args = parser.parse_args()

    workers = max(1, min(args.workers, MAX_WORKERS_HARD_CAP))
    out_dir = Path(args.out_dir)
    cache_dir = out_dir / "precomputed_5up_carriers"
    out_dir.mkdir(parents=True, exist_ok=True)

    # Apply soft memory guardrail (Linux)
    try:
        mem_bytes = int(args.ram_limit_gb * (1024**3))
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        if hard == resource.RLIM_INFINITY or mem_bytes < hard:
            resource.setrlimit(resource.RLIMIT_AS, (mem_bytes, hard))
    except (ValueError, OSError):
        pass

    signals = [
        "prime_sharp",
        "prime_smooth",
        "ftdm_depth_von_mangoldt",
        "catalan_chi4_smooth",
        "g1_owner3_smooth",
    ]

    # Step 1: Precompute max carrier once before spawning workers
    max_X = max(args.scales)
    master_max_n = 2 * max_X + 16
    print(f"[PRECOMPUTE] Building/loading exact FTDM carrier up to {master_max_n:,} ...")
    build_or_load_exact_carrier(master_max_n, cache_dir)

    # Resumability via JSONL checkpoint
    ckpt_path = out_dir / "checkpoint_summaries.jsonl"
    completed_keys = set()
    summaries: List[JobSummary] = []
    if ckpt_path.exists():
        for line in ckpt_path.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            rec = json.loads(line)
            summaries.append(JobSummary(**rec))
            completed_keys.add((rec["scale_X"], rec["signal"], rec["window"], rec["arc_mode"]))
        print(f"[RESUME] Loaded {len(completed_keys)} completed jobs from checkpoint.")

    pending_jobs = []
    for X in sorted(args.scales):
        for sig in signals:
            for amode in args.arc_modes:
                key = (X, sig, args.window, amode)
                if key not in completed_keys:
                    pending_jobs.append(
                        (X, sig, args.window, amode, str(cache_dir), args.per_rail, master_max_n)
                    )
    csv_fields = [
        "scale_X", "signal", "window", "arc_mode", "E", "E_mod12",
        "R_exact_smoothed", "M_major_arc", "E_actual_minor",
        "E_parseval_L2", "rho_bin_parseval", "rho_actual_err",
    ]
    csv_writer = ShardedCSVWriter(out_dir, "target_ledger", csv_fields)

    print(f"[RUN] Dispatching {len(pending_jobs)} jobs across {workers} workers (cap={MAX_WORKERS_HARD_CAP}) ...")
    try:
        with ProcessPoolExecutor(max_workers=workers) as pool, open(ckpt_path, "a", encoding="utf-8") as ckpt_fh:
            futures = {pool.submit(evaluate_job, job): job for job in pending_jobs}
            for fut in as_completed(futures):
                summary, rows = fut.result()
                summaries.append(summary)
                csv_writer.write_rows(rows)
                ckpt_fh.write(json.dumps(asdict(summary)) + "\n")
                ckpt_fh.flush()
                print(
                    f"  [DONE] X={summary.scale_X:>7,} | {summary.signal:<24} | {summary.arc_mode:<9} "
                    f"| rho_bin={summary.binary_parseval_ratio_mean:>6.2f} "
                    f"| rho_act={summary.actual_err_ratio_worst:>6.4f} "
                    f"| rho_tern={summary.ternary_parseval_ratio_mean:>6.4f} "
                    f"| err={summary.max_fft_direct_rel_err:.1e} ({summary.elapsed_sec}s)"
                )
    finally:
        csv_writer.close()

    # Final artifacts
    (out_dir / "verdict_summary.json").write_text(
        json.dumps([asdict(s) for s in summaries], indent=2), encoding="utf-8"
    )
    report_path = out_dir / "verdict_summary.md"
    write_markdown_report(summaries, report_path)
    print(f"\n[COMPLETE] Wrote {report_path} and sharded CSV ledgers in {out_dir}/")
    return 0


if __name__ == "__main__":
    sys.exit(main())