#!/usr/bin/env python3
"""
GRH53b Probe: Matching O(M^-5) Gram Upper Bound via sin^2(pi*(j+1)/(M+1)),
Stechkin 1/sqrt(5) Lemma on Functional Symmetry, and Ramanujan Integer Parseval.
"""
import json
import math
from pathlib import Path

ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
OUT = ROOT / "Python/grh_stage10_research/probe_grh53b_twosided_gram_m5_and_stechkin_toeplitz.json"


def d2_energy_sin2(M: int, w: float, b_phi: float = 1.0) -> tuple[float, float]:
    # c_j = sin^2(pi*(j+1)/(M+1)) for 0 <= j < M, extended by 0 outside [0, M)
    c = [math.sin(math.pi * (j + 1) / (M + 1)) ** 2 for j in range(M)]
    norm_sq = sum(x * x for x in c)
    # Extended sequence indices -2..M+1
    def c_ext(idx: int) -> float:
        return c[idx] if 0 <= idx < M else 0.0
    # Symbol = w * b_phi * (4*sin^2(theta/2) + (2*cosh(w/2) - 2))^2
    # Rayleigh numerator <= w*b_phi * 2 * (sum |d2 c|^2 + (2*cosh(w/2)-2)^2 * norm_sq)
    d2_sq = 0.0
    for j in range(-1, M + 1):
        d2 = c_ext(j + 1) - 2.0 * c_ext(j) + c_ext(j - 1)
        d2_sq += d2 * d2
    shift = 2.0 * math.cosh(w / 2.0) - 2.0
    ray_upper = 2.0 * w * b_phi * (d2_sq / norm_sq + shift * shift)
    # Exact Toeplitz quadratic form Re <c, G c> via Fourier integral / finite cos sum:
    # Actually G_{j,k} = 1/(2pi) int cos((j-k)theta) symbol(theta) dtheta:
    # symbol(theta) = w*b_phi * ((a0) - 4*a1 cos theta + 2 cos(2 theta)) where a0 = 4 cosh^2(w/2) + 2, a1 = 2 cosh(w/2)
    ch = math.cosh(w / 2.0)
    g0 = 4.0 * ch * ch + 2.0
    g1 = -4.0 * ch
    g2 = 1.0
    exact_num = 0.0
    for j in range(M):
        for k in range(M):
            diff = abs(j - k)
            gk = g0 if diff == 0 else (g1 if diff == 1 else (g2 if diff == 2 else 0.0))
            exact_num += c[j] * c[k] * gk
    exact_ray = w * b_phi * exact_num / norm_sq
    return exact_ray, ray_upper


def main() -> None:
    L = math.log(27720.0)
    m5_rows = []
    for M in [16, 32, 64, 128, 192, 256]:
        w = L / (M + 2)
        exact_ray, ray_up = d2_energy_sin2(M, w)
        m5_rows.append({
            "M": M,
            "w": w,
            "exact_rayleigh": exact_ray,
            "analytic_upper": ray_up,
            "M5_times_exact_ray": (M ** 5) * exact_ray,
            "M5_times_upper": (M ** 5) * ray_up,
        })
        assert exact_ray <= ray_up + 1e-15

    # Stechkin (1970) 1/sqrt(5) check across grid
    kappa = 1.0 / math.sqrt(5.0)
    min_stechkin = 1e9
    for sigma in [1.0001, 1.01, 1.05, 1.2, 1.5, 2.0, 4.0]:
        s1 = 0.5 * (1.0 + math.sqrt(1.0 + 4.0 * sigma * sigma))
        for beta in [0.5, 0.6, 0.75, 0.9, 0.99, 0.9999]:
            for gamma in [0.0, 0.01, 0.1, 0.5, 2.0, 10.0, 50.0]:
                val = lambda s: (s - beta) / ((s - beta) ** 2 + gamma ** 2) + (s - 1.0 + beta) / ((s - 1.0 + beta) ** 2 + gamma ** 2)
                margin = val(sigma) - kappa * val(s1)
                if margin < min_stechkin:
                    min_stechkin = margin
                assert margin >= -1e-15

    # Ramanujan projector integer Parseval & parabolic tail check
    for q in [6, 30]:
        vals = [(i * i + 3 * i + 1) % 17 - 8 for i in range(q)]
        Msum = sum(vals)
        proj = [q * v - Msum for v in vals]
        assert sum(proj) == 0
        assert sum(x * x for x in proj) == q * q * sum(v * v for v in vals) - q * Msum * Msum
        for r in range(q + 1):
            assert q * r * (q - r) * 4 <= q ** 3

    out = {
        "coscaled_upper_H27720": m5_rows,
        "stechkin_min_margin": min_stechkin,
        "all_checks_ok": True,
    }
    OUT.write_text(json.dumps(out, indent=2))
    print("GRH53b probe OK: min_stechkin=", min_stechkin, "M=256 M5*ray=", m5_rows[-1]["M5_times_exact_ray"])


if __name__ == "__main__":
    main()
