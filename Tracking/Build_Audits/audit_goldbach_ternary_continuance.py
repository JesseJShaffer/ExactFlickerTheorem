"""Replay the positive controls and widen the target clip on each saved FFT grid."""

import json
import math
import runpy
from pathlib import Path

import numpy as np


PROBE_DIR = Path(__file__).resolve().parents[2] / "research" / "real_space_parseval_probe"


def audit_grid():
    probe = runpy.run_path(str(PROBE_DIR / "01_real_space_ftdm_parseval_probe.py"))
    jobs = [json.loads(line) for line in (PROBE_DIR / "checkpoint_summaries.jsonl").read_text().splitlines()]
    grid_jobs = sorted({(j["scale_X"], j["arc_mode"]) for j in jobs})
    saved = {(j["scale_X"], j["arc_mode"], j["signal"]): j for j in jobs}
    with np.load(PROBE_DIR / "precomputed_5up_carriers" / "exact_ftdm_carrier_N524304.npz") as source:
        carrier = {key: source[key] for key in source.files}
    results = {}
    for scale, mode in grid_jobs:
        n_fft = 1 << (3 * scale + 1).bit_length()
        reference = saved[scale, mode, "prime_sharp"]
        major = probe["build_major_arc_mask"](n_fft, scale, mode, reference["Q_param"], reference["delta_param"])
        for name in ("prime_sharp", "prime_smooth", "ftdm_depth_von_mangoldt", "catalan_chi4_smooth", "g1_owner3_smooth"):
            job = saved[scale, mode, name]
            signal, _ = probe["build_signal_array"](scale, name, job["window"], carrier)
            spectrum = np.fft.fft(signal, n_fft)
            minor = np.abs(spectrum[~major])
            bound = minor.max() * np.dot(minor, minor) / n_fft
            main = np.fft.ifft(np.where(major, spectrum**3, 0)).real
            _, sample = probe["select_residual_targets"](scale, name, carrier["is_prime"])
            sampled_max = float(np.max(bound / np.abs(main[sample])))
            assert abs(sampled_max - job["ternary_parseval_ratio_worst"]) < 0.000051
            low = (27 * scale + 19) // 20
            high = 33 * scale // 20
            targets = np.arange(low | 1, high + 1, 2)
            if name == "g1_owner3_smooth":
                targets = targets[targets % 3 == 0]
            ratios = bound / np.abs(main[targets])
            worst = int(np.argmax(ratios))
            summary = results.setdefault(name, dict(tested=0, passed=0, worst=0, where=None))
            summary["tested"] += len(targets)
            summary["passed"] += int(np.count_nonzero(ratios < 1))
            if ratios[worst] > summary["worst"]:
                summary["worst"] = float(ratios[worst])
                summary["where"] = (scale, mode, int(targets[worst]))
    print(f"Reproduced {len(jobs)} saved worst ratios at their reported precision.")
    for name, result in sorted(results.items()):
        print(name, result)


def exact_odd_prime_count():
    # Integer time-domain convolution, independent of the FFT and its major-arc mask.
    limit = 1024
    primes = [n for n in range(3, limit + 1, 2)
              if all(n % d for d in range(3, math.isqrt(n) + 1, 2))]
    pairs = [0] * (2 * limit + 1)
    for p in primes:
        for q in primes:
            pairs[p + q] += 1
    counts = [0] * (3 * limit + 1)
    for p in primes:
        for m, value in enumerate(pairs):
            counts[m + p] += value
    signal = np.zeros(limit + 1)
    signal[primes] = 1
    fft_counts = np.fft.ifft(np.fft.fft(signal, 4096)**3).real[:len(counts)]
    error = float(np.max(np.abs(np.asarray(counts) - fft_counts)))
    assert error < 1e-7
    assert np.array_equal(np.rint(fft_counts).astype(int), counts)
    assert counts[7] == 0 and counts[9] == 1
    print(f"Integer cubic coefficient cross-check at all {len(counts)} targets, max error {error:.2e}.")


if __name__ == "__main__":
    exact_odd_prime_count()
    audit_grid()
