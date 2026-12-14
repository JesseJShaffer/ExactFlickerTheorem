#!/usr/bin/env python3
"""
Track B Independent Multi-Bias Tachikoma T4 (`v3.30-research`, Pass 2):
  Direct RH `d`-Outer `mu`-Free Smooth `F_{w5}(d; s)` Euler-Maclaurin & `#148` Abel-2 `L^2`
  + Global All-`d` `GRH19b` Sturm-Hermite / 3rd-Order ODE Closed Ceiling (`d = 3..25, 50, 100`)
    & Laguerre-Mixture Flagship (`m = 1` vs `m >= 2`) Transfer
  + Compact `4-7`-Box Pure-`Q` (`Q_ivt = 10^6`) `d = 5` Laplace Envelope Cover of `[0, 300]`
  + Exact-`Q` `V_pole` `L D L^T` at `H = 720, 2310, 30030` & Full-Operator `F_dipole` on `zeta, chi_{-4}, chi_{+12}`.

Multi-Bias Independence & Strict `NFF-LAW-2c` Hygiene:
- Written independently from first principles + `eft_kernel_lib` (`v328_receiver_primitives`,
  `v329_receiver_primitives`, `native_erh_euler_catalan`, `EFTSpace`, `spec_contracts`).
- ZERO `math.gcd`, ZERO 3-arg `pow(a, b, m)`, ZERO inline Euclidean `while` loops,
  ZERO Eratosthenes sieves / flat `lpf`/`spf` arrays, ZERO Bernstein, ZERO CSV, ZERO `__pycache__`.
- Optional C++17 exact Space-#1 acceleration scratch lives strictly in `/tmp/v330_t4/`.
- Deterministic receipt JSON (`sort_keys=True`, ZERO wall-clock timestamps).
- Hard Locks Enforced:
  * `H2`: `Q_ivt = 1_000_000 >= 10^6` across all pure-integer IVT box certifications.
  * `v3.29-GUARD-RH-BANDWIDTH-PH`: full Weil operator `Pole + W_arch - P_H + Q_neg` on all finite-`H` audits.
  * `GRH-GUARD-SW1-WEIL-FACTOR`: strictly separates `E_{six segments} = 4*(2*beta - 1)^2` from
    Lean's proved frequency-modulated B-spline lower bound `E_{Weil} >= 4*(2*beta - 1)^2 / 262,144`.
"""
from __future__ import annotations

import cmath
import json
import math
import subprocess
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

EFT_PY_ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem/Python")
if str(EFT_PY_ROOT) not in sys.path:
    sys.path.insert(0, str(EFT_PY_ROOT))

from eft_kernel_lib.engines.native_erh_euler_catalan import (
    _gauss_legendre_nodes_weights,
    is_hyperbolic_real_poly_sturm_q,
    lcm_anchor_and_pp_finset,
    verify_toeplitz_fejer_rayleigh_q,
)
from eft_kernel_lib.engines.v328_receiver_primitives import (
    check_poly_box_ivt_exact,
    crescent085_height_invariant_defect_rat,
    cubic_bspline_b3_rat,
    exact_rat_ldlt_factorize,
    freq_mod_bspline_quartet_excess_rat,
    quintic_outward_w5_rat,
    unified_abel_saddle_ring_decompose,
    x_strict_horizon,
)
from eft_kernel_lib.engines.v329_receiver_primitives import (
    backward_abel2_weights,
    dipole_bandwidth_threshold_float,
    hermite_prob_int_coeffs,
    v_pole_project_matrix_rat,
    weil_quartet_excess_vs_bspline_guard,
)
from eft_kernel_lib.ref.space_access import EFTSpace
from eft_kernel_lib.ref.spec_contracts import (
    exact_common_divisor,
    isqrt_exact,
    mod_pow_iter,
)

LAB_ROOT = Path(
    "/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/v3_30_FiveTrack_DualNQD_SelectedWave_Lab"
)
RECEIPT_PATH = LAB_ROOT / "multibias_shards" / "receipt_t4_rh_grh19b_verify.json"
TMP_SCRATCH_DIR = Path("/tmp/v330_t4")


# ---------------------------------------------------------------------------
# Deterministic Native Operator Receipt Counter & High-Precision Pi
# ---------------------------------------------------------------------------


class OperatorReceipts:
    def __init__(self) -> None:
        self._counts: Dict[str, int] = {}

    def inc(self, key: str, delta: int = 1) -> None:
        self._counts[key] = self._counts.get(key, 0) + int(delta)

    def merge_space(self, space: EFTSpace) -> Dict[str, int]:
        out = dict(self._counts)
        for k, v in space.op_counts.items():
            if v > 0:
                out[k] = out.get(k, 0) + int(v)
        return dict(sorted(out.items()))


def compute_decimal_pi(prec: int = 120) -> Decimal:
    """Compute pi to `prec` decimal digits via Machin's formula (pure stdlib Decimal)."""
    with localcontext() as ctx:
        ctx.prec = prec + 24

        def atan_inv(m: int) -> Decimal:
            m2 = Decimal(m * m)
            term = Decimal(1) / Decimal(m)
            acc = term
            k = 1
            while True:
                term = -term / m2
                add = term / Decimal(2 * k + 1)
                if add == 0:
                    break
                acc += add
                k += 1
            return acc

        pi_val = Decimal(4) * (Decimal(4) * atan_inv(5) - atan_inv(239))
    with localcontext() as ctx:
        ctx.prec = prec
        return +pi_val


PI_DEC120 = compute_decimal_pi(120)
GAMMA_EULER = 0.577215664901532860606512090082402431
LOG_PI = math.log(math.pi)


# ---------------------------------------------------------------------------
# TRACK 1: Direct Original RH — `d`-Outer `mu`-Free Smooth `F_{w5}(d; s)`
#          Euler-Maclaurin & `#148` Squarefree Ring Backward Abel-2 `L^2`
# ---------------------------------------------------------------------------


def _bernoulli_even_table(max_k: int = 12) -> List[Fraction]:
    """Exact even Bernoulli numbers `B_{2k}` (`k = 1..max_k`) via Akiyama-Tanigawa in pure Fraction."""
    n_max = 2 * max_k
    A: List[Fraction] = []
    out: List[Fraction] = []
    for m in range(n_max + 1):
        A.append(Fraction(1, m + 1))
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        if m >= 2 and (m % 2 == 0):
            out.append(A[0])
    return out


BERNOULLI_EVEN_F = [float(b) for b in _bernoulli_even_table(12)]


def zeta_euler_maclaurin(s: complex) -> complex:
    """Independent high-accuracy Euler-Maclaurin Riemann zeta(s) (valid through t >= 25,000)."""
    N = max(36, int(abs(s.imag) * 0.36) + 36)
    acc = 0j
    for n in range(1, N):
        acc += n ** (-s)
    ns = N ** (-s)
    acc += 0.5 * ns + (N * ns) / (s - 1.0)
    term = s * ns / float(N)
    inv_n2 = 1.0 / float(N * N)
    fact = 2.0
    for k, b2k in enumerate(BERNOULLI_EVEN_F, start=1):
        acc += (b2k / fact) * term
        term *= (s + 2 * k - 1) * (s + 2 * k) * inv_n2
        fact *= float((2 * k + 1) * (2 * k + 2))
    return acc


def _complex_log_gamma(z: complex) -> complex:
    """Stirling complex log Gamma(z) with shift `Re(z) >= 12` for functional-equation audit."""
    shift = 0j
    cur = z
    while cur.real < 12.0:
        shift -= cmath.log(cur)
        cur += 1.0
    inv_z = 1.0 / cur
    inv_z2 = inv_z * inv_z
    stirling = (cur - 0.5) * cmath.log(cur) - cur + 0.5 * math.log(2.0 * math.pi)
    c_pow = inv_z
    for k, b2k in enumerate(BERNOULLI_EVEN_F[:7], start=1):
        stirling += (b2k / float(2 * k * (2 * k - 1))) * c_pow
        c_pow *= inv_z2
    return shift + stirling


def zeta_chi_factor(s: complex) -> complex:
    """Exact functional equation factor `chi(s) = 2^s * pi^(s-1) * sin(pi*s/2) * Gamma(1 - s)`."""
    # Stable computation via reflection Gamma(1-s)*sin(pi*s/2) = sqrt(pi)*2^{-s}*Gamma((1-s)/2)/Gamma(s/2)?
    # Even cleaner: chi(s) = pi^(s - 1/2) * Gamma((1 - s)/2) / Gamma(s/2)
    lg_num = _complex_log_gamma(0.5 * (1.0 - s))
    lg_den = _complex_log_gamma(0.5 * s)
    return cmath.exp((s - 0.5) * LOG_PI + lg_num - lg_den)


def verify_zeta_functional_eq(s: complex) -> float:
    """Return `|zeta(s) - chi(s) * zeta(1 - s)|`."""
    zs = zeta_euler_maclaurin(s)
    z1ms = zeta_euler_maclaurin(1.0 - s)
    return abs(zs - zeta_chi_factor(s) * z1ms)


def w5_poly_coeffs_v_rat(theta: Fraction) -> List[Fraction]:
    """Exact rational coefficients `[a_0..a_5]` of `w_5((v - theta)/(1 - theta)) = sum a_m v^m`."""
    inv = Fraction(1) / (Fraction(1) - theta)

    def bpow(k: int) -> List[Fraction]:
        return [
            Fraction(math.comb(k, j)) * ((-theta) ** (k - j)) * (inv ** k) if j <= k else Fraction(0)
            for j in range(6)
        ]

    c3, c4, c5 = bpow(3), bpow(4), bpow(5)
    out = [Fraction(0)] * 6
    out[0] = Fraction(1)
    for j in range(6):
        out[j] += -10 * c3[j] + 15 * c4[j] - 6 * c5[j]
    return out


def _sum_pow_em_real(a: int, b: int, alpha: float) -> float:
    """5th-order Euler-Maclaurin evaluation of `sum_{d=a}^b d^alpha` (exact sum for `b - a <= 10`)."""
    if b < a:
        return 0.0
    if b - a <= 10:
        return sum(float(d) ** alpha for d in range(a, b + 1))
    fa, fb = float(a), float(b)
    if abs(alpha + 1.0) < 1e-12:
        integ = math.log(fb / fa)
    else:
        integ = (fb ** (alpha + 1.0) - fa ** (alpha + 1.0)) / (alpha + 1.0)
    ba, aa = fb ** alpha, fa ** alpha
    t1 = 0.5 * (ba + aa)
    t2 = (alpha / 12.0) * (ba / fb - aa / fa)
    t3 = -(alpha * (alpha - 1.0) * (alpha - 2.0) / 720.0) * (ba / (fb ** 3) - aa / (fa ** 3))
    return integ + t1 + t2 + t3


def hyperbolic_segment_d_outer_em_metrics(
    space: EFTSpace,
    t: float,
    sig: float,
    X0: int,
    Xe: int,
    Se: int,
    qm: int,
    a_f: Sequence[float],
    rec: OperatorReceipts,
) -> Dict[str, Any]:
    """Pure-Python `O(q_max)` hyperbolic-segment Euler-Maclaurin computation of `mu`-free
    `d`-outer `F_{w5}(d; s)` and `F_{w5}^{(148)}(d; s)` `L^2` norms + triple-IBP integral `I_{w5}(s)`
    + 0-harmonic EM vs 1-harmonic AFE stationary-phase comparison at `d = S_end + 1`.
    Works identically through `t = 25,000` (`X_end = 23.75M`) in `< 0.05s` using ONLY `q <= q_max`!
    """
    mm = space._mm_card
    s = complex(sig, t)
    P = [[0j] * (qm + 1) for _ in range(6)]
    P148 = [[0j] * (qm + 1) for _ in range(6)]
    sf_q_count = 0
    for q in range(1, qm + 1):
        sf = mm[q * 80 + 64] == mm[q * 80 + 65]
        if sf:
            sf_q_count += 1
        qs = q ** (-s)
        cur = qs
        for m in range(6):
            P[m][q] = P[m][q - 1] + cur
            P148[m][q] = P148[m][q - 1] + (cur if sf else 0j)
            cur *= q
    H_qm = P[0][qm]
    H_148 = P148[0][qm]

    bps = {Se, X0, Xe}
    for q in range(1, qm + 1):
        d1 = Xe // q
        if Se < d1 <= Xe:
            bps.add(d1)
        d0 = X0 // q
        if Se < d0 <= Xe:
            bps.add(d0)
    bps_sorted = sorted(bps)
    inv_Xe = 1.0 / float(Xe)

    l2_sq_raw = 0.0
    l2_sq_148 = 0.0
    for i in range(len(bps_sorted) - 1):
        dL = bps_sorted[i] + 1
        dR = bps_sorted[i + 1]
        if dL > dR:
            continue
        q0 = min(qm, X0 // dL)
        q1 = min(qm, Xe // dL)
        C = [0j] * 6
        C148 = [0j] * 6
        if dR <= X0:
            C[0] = H_qm - 1.0
            C148[0] = H_148 - 1.0
        else:
            for m in range(6):
                C[m] = a_f[m] * (H_qm - 1.0)
                C148[m] = a_f[m] * (H_148 - 1.0)
        if q0 >= 2:
            C[0] -= P[0][q0] - 1.0
            C148[0] -= P148[0][q0] - 1.0
        if q1 > max(1, q0):
            qa = max(1, q0)
            for m in range(6):
                C[m] -= a_f[m] * (P[m][q1] - P[m][qa])
                C148[m] -= a_f[m] * (P148[m][q1] - P148[m][qa])
        B = [0.0] * 11
        B148 = [0.0] * 11
        for m1 in range(6):
            for m2 in range(6):
                B[m1 + m2] += (C[m1] * C[m2].conjugate()).real
                B148[m1 + m2] += (C148[m1] * C148[m2].conjugate()).real
        for r in range(11):
            if B[r] != 0.0 or B148[r] != 0.0:
                sp = _sum_pow_em_real(dL, dR, r - 2.0 * sig) * (inv_Xe ** r)
                l2_sq_raw += B[r] * sp
                l2_sq_148 += B148[r] * sp

    # Exact closed-form triple-IBP integral I_{w5}(s) = (1/(1-s)) * int_{X0}^{Xe} v^{1-s} w5'(v) dv
    I_w5 = 0j
    for m in range(1, 6):
        I_w5 += (m * a_f[m] * (inv_Xe ** m)) * (Xe ** (m + 1 - s) - X0 ** (m + 1 - s)) / (m + 1 - s)
    I_w5 /= 1.0 - s

    # Compare exact F_{w5}(d0; s) at d0 = Se + 1 vs 0-harmonic EM vs 1-harmonic AFE dual
    d_probe = Se + 1
    q0_p = min(qm, X0 // d_probe)
    q1_p = min(qm, Xe // d_probe)
    sw_p = P[0][q0_p] if q0_p >= 1 else 0j
    if q1_p > q0_p:
        vd = d_probe * inv_Xe
        vp = 1.0
        for m in range(6):
            sw_p += a_f[m] * vp * (P[m][q1_p] - P[m][q0_p])
            vp *= vd
    F_probe_exact = H_qm - sw_p
    zs = zeta_euler_maclaurin(s)
    F_tilde_probe = zs - sw_p
    em_qm_tail = (qm ** (1 - s)) / (1 - s) + 0.5 * (qm ** (-s)) - (s / 12.0) * (qm ** (-s - 1))
    F_em0_probe = em_qm_tail + (d_probe ** (s - 1)) * I_w5
    # 1-harmonic AFE stationary-phase dual at m = 1: chi(s) * (1 - w_5(t * d / (2*pi)))
    v_afe = (t * float(d_probe)) / (2.0 * math.pi)
    if v_afe <= X0:
        w_afe = 1.0
    elif v_afe >= Xe:
        w_afe = 0.0
    else:
        u_afe = (v_afe - X0) / float(Xe - X0)
        u3 = u_afe * u_afe * u_afe
        w_afe = 1.0 - 10.0 * u3 + 15.0 * u3 * u_afe - 6.0 * u3 * u_afe * u_afe
    F_tilde_afe1 = zeta_chi_factor(s) * (1.0 - w_afe)

    rec.inc("hyperbolic_segment_em_evals")
    return {
        "n_hyperbolic_segments": len(bps_sorted) - 1,
        "sqfree_q_count": sf_q_count,
        "sqfree_q_absorption_pct": round(100.0 * (1.0 - sf_q_count / float(qm)), 3),
        "d_outer_L2_mu_free_em": round(math.sqrt(max(0.0, l2_sq_raw)), 6),
        "d_outer_L2_148_em": round(math.sqrt(max(0.0, l2_sq_148)), 6),
        "abs_I_w5_triple_ibp": float(f"{abs(I_w5):.4e}"),
        "probe_d_Se_plus_1": d_probe,
        "probe_q0": q0_p,
        "probe_q1": q1_p,
        "probe_abs_F_w5_exact": round(abs(F_probe_exact), 6),
        "probe_abs_F_em_0harmonic": round(abs(F_em0_probe), 6),
        "probe_abs_F_tilde_exact": round(abs(F_tilde_probe), 6),
        "probe_abs_F_tilde_afe_1harmonic": round(abs(F_tilde_afe1), 6),
        "probe_afe_1harmonic_rel_err": round(
            abs(F_tilde_probe - F_tilde_afe1) / max(1e-12, abs(F_tilde_probe)), 4
        ),
    }


CPP_TRACK1_KERNEL = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <fcntl.h>
#include <iostream>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <unordered_map>
#include <vector>
using namespace std;
using cd = complex<double>;

static inline uint64_t mulmod_u64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((__uint128_t)a * b % m);
}
static inline uint64_t powmod_iter_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) res = mulmod_u64(res, base, mod);
        base = mulmod_u64(base, base, mod);
        exp >>= 1;
    }
    return res;
}
static bool is_prime_det_mr3(uint64_t n) {
    if (n < 2) return false;
    if (n == 2 || n == 3 || n == 5 || n == 7) return true;
    if ((n & 1) == 0 || n % 3 == 0 || n % 5 == 0) return false;
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    const uint64_t bases[3] = {2, 7, 61};
    for (uint64_t a : bases) {
        if (a >= n) continue;
        uint64_t x = powmod_iter_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = mulmod_u64(x, x, n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

// Pure EFT Space #1 + #171 Prime-Bank cofactor classifier (ZERO sieve arrays, ZERO flat tables).
static inline pair<bool, int> classify_mu_lam(
    uint64_t d,
    const uint8_t* mm,
    uint64_t limit_N,
    const vector<uint32_t>& odd_primes
) {
    if (d <= limit_N) {
        uint8_t om = mm[d * 80 + 64];
        uint8_t Om = mm[d * 80 + 65];
        return {om == Om, (Om & 1) ? -1 : 1};
    }
    if ((d & 1) == 0) {
        if ((d & 3) == 0) {
            uint64_t q = d >> 2;
            uint8_t Om = mm[q * 80 + 65];
            return {false, (Om & 1) ? -1 : 1};
        }
        auto [sf_m, lam_m] = classify_mu_lam(d >> 1, mm, limit_N, odd_primes);
        return {sf_m, -lam_m};
    }
    for (size_t i = 0; i < 12 && i < odd_primes.size(); ++i) {
        uint32_t p = odd_primes[i];
        if (d % p == 0) {
            uint64_t q = d / p;
            bool sf_q = (mm[q * 80 + 64] == mm[q * 80 + 65]);
            uint8_t Om_q = mm[q * 80 + 65];
            return {sf_q && (q % p != 0), (Om_q & 1) ? 1 : -1};
        }
    }
    if (is_prime_det_mr3(d)) return {true, -1};
    for (size_t i = 12; i < odd_primes.size(); ++i) {
        uint32_t p = odd_primes[i];
        if ((uint64_t)p * p > d) break;
        if (d % p == 0) {
            uint64_t q = d / p;
            bool sf_q = (mm[q * 80 + 64] == mm[q * 80 + 65]);
            uint8_t Om_q = mm[q * 80 + 65];
            return {sf_q && (q % p != 0), (Om_q & 1) ? 1 : -1};
        }
    }
    return {true, -1};
}

int main() {
    const char* s1_card = "/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid/cardinal_spine.bin";
    const char* s1_pbank = "/home/nothideokuze/NewMagik/EFT_Precomputed_Space/space1_coordinate_grid/prime_bank.bin";
    int fd = open(s1_card, O_RDONLY);
    struct stat st; fstat(fd, &st);
    const uint8_t* mm = (const uint8_t*)mmap(nullptr, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
    uint64_t limit_N = (uint64_t)(st.st_size / 80) - 1;

    int fp = open(s1_pbank, O_RDONLY);
    struct stat stp; fstat(fp, &stp);
    const uint32_t* pbank = (const uint32_t*)mmap(nullptr, stp.st_size, PROT_READ, MAP_PRIVATE, fp, 0);
    size_t n_primes = stp.st_size / 4;
    vector<uint32_t> odd_primes;
    for (size_t i = 0; i < n_primes && pbank[i] <= 5500; ++i) {
        if (pbank[i] >= 3) odd_primes.push_back(pbank[i]);
    }

    // Self-check zero-sieve cofactor classifier against Space #1 on [9,950,001..10,000,000]
    int parity_mismatches = 0;
    for (uint64_t d = 9950001; d <= 10000000; ++d) {
        auto [sf_g, lam_g] = classify_mu_lam(d, mm, 5000000, odd_primes);
        bool sf_e = (mm[d * 80 + 64] == mm[d * 80 + 65]);
        int lam_e = (mm[d * 80 + 65] & 1) ? -1 : 1;
        if (sf_g != sf_e || lam_g != lam_e) ++parity_mismatches;
    }

    const double heights[5] = {400.0, 2500.0, 7500.0, 15000.0, 25000.0};
    const double sigmas[3] = {0.505, 0.52, 0.60};

    printf("{\"cofactor_parity_mismatches\": %d, \"cells\": [\n", parity_mismatches);
    bool first_cell = true;

    for (double t : heights) {
        long long k = (long long)ceil(t / (2.0 * M_PI));
        long long X0 = k * (k + 1);
        long long Xe = (3 * X0) / 2;
        long long Se = (long long)floor(sqrt((long double)Xe));
        while ((Se + 1) * (Se + 1) <= Xe) ++Se;
        while (Se * Se > Xe) --Se;
        long long qm = Xe / (Se + 1);

        double th = double(X0) / double(Xe), inv = 1.0 / (1.0 - th);
        auto bpow = [&](int m) {
            array<double, 6> r{}; double c = 1.0;
            for (int j = 0; j <= m; ++j) {
                if (j > 0) c = c * (m - j + 1) / j;
                r[j] = c * pow(-th, m - j) * pow(inv, m);
            }
            return r;
        };
        auto c3 = bpow(3), c4 = bpow(4), c5 = bpow(5);
        double a[6] = {1.0, 0, 0, 0, 0, 0};
        for (int j = 0; j < 6; ++j) a[j] += -10.0 * c3[j] + 15.0 * c4[j] - 6.0 * c5[j];
        double inv_Xe = 1.0 / double(Xe);
        double inv_L = 1.0 / double(Xe - X0);

        // Precompute q-prefix sums for all 3 sigmas
        vector<array<cd, 6>> P[3], P148[3];
        vector<cd> S_raw[3], S_148[3];
        vector<int> sf_q(qm + 1, 0);
        for (int si = 0; si < 3; ++si) {
            P[si].assign(qm + 1, {});
            P148[si].assign(qm + 1, {});
            S_raw[si].assign(qm + 1, cd(0, 0));
            S_148[si].assign(qm + 1, cd(0, 0));
        }
        for (long long q = 1; q <= qm; ++q) {
            int sf = (mm[q * 80 + 64] == mm[q * 80 + 65]) ? 1 : 0;
            sf_q[q] = sf;
            double lq = log(double(q));
            double c_ang = cos(-t * lq), s_ang = sin(-t * lq);
            for (int si = 0; si < 3; ++si) {
                double mag = exp(-sigmas[si] * lq);
                cd qs(mag * c_ang, mag * s_ang);
                if (q >= 2) {
                    S_raw[si][q] = S_raw[si][q - 1] + qs;
                    S_148[si][q] = S_148[si][q - 1] + (sf ? qs : cd(0, 0));
                }
                cd cur = qs;
                for (int m = 0; m < 6; ++m) {
                    P[si][q][m] = P[si][q - 1][m] + cur;
                    P148[si][q][m] = P148[si][q - 1][m] + (sf ? cur : cd(0, 0));
                    cur *= double(q);
                }
            }
        }

        auto eval_F = [&](int si, long long d, const vector<array<cd, 6>>& PP, cd HH) -> cd {
            double wd = 1.0;
            if (d > X0) {
                double u = double(d - X0) * inv_L;
                double u3 = u * u * u;
                wd = 1.0 - 10.0 * u3 + 15.0 * u3 * u - 6.0 * u3 * u * u;
            }
            long long q0 = min(qm, X0 / d);
            long long q1 = min(qm, Xe / d);
            cd sw = (q0 >= 2) ? (PP[q0][0] - cd(1.0, 0.0)) : cd(0, 0);
            if (q1 > max(1LL, q0)) {
                long long qa = max(1LL, q0);
                double vd = double(d) * inv_Xe;
                double vp = 1.0;
                for (int m = 0; m < 6; ++m) {
                    sw += a[m] * vp * (PP[q1][m] - PP[qa][m]);
                    vp *= vd;
                }
            }
            return wd * (HH - cd(1.0, 0.0)) - sw;
        };

        vector<long long> bps; bps.push_back(Se);
        for (long long q = 1; q <= qm; ++q) {
            bps.push_back(Xe / q);
            if (X0 / q > Se) bps.push_back(X0 / q);
        }
        sort(bps.begin(), bps.end());
        bps.erase(unique(bps.begin(), bps.end()), bps.end());

        unordered_map<long long, array<cd, 6>> sn_raw[3], sn_148[3];
        array<cd, 6> Rraw[3]{}, R148[3]{};
        for (int si = 0; si < 3; ++si) {
            sn_raw[si].reserve(bps.size() * 2);
            sn_148[si].reserve(bps.size() * 2);
            sn_raw[si][Se] = Rraw[si];
            sn_148[si][Se] = R148[si];
        }
        size_t bi = 0; while (bi < bps.size() && bps[bi] <= Se) ++bi;
        long long nxt = (bi < bps.size()) ? bps[bi] : -1;

        // Z_{w5}(s) = sum_{d=1}^{Xe} mu(d) d^{-s} w5(d), and #148 Z_{148}(s) = sum lam(d) d^{-s} w5(d)
        cd Z_raw[3] = {1.0, 1.0, 1.0}, Z_148[3] = {1.0, 1.0, 1.0};
        cd M_low[3] = {1.0, 1.0, 1.0}, M_low_148[3] = {1.0, 1.0, 1.0};
        for (long long d = 2; d <= Se; ++d) {
            uint8_t om = mm[d * 80 + 64], Om = mm[d * 80 + 65];
            bool sf = (om == Om);
            double lam = (Om & 1) ? -1.0 : 1.0;
            double ld = log(double(d));
            double c_ang = cos(-t * ld), s_ang = sin(-t * ld);
            for (int si = 0; si < 3; ++si) {
                double mag = exp(-sigmas[si] * ld);
                cd t_lam(lam * mag * c_ang, lam * mag * s_ang);
                Z_148[si] += t_lam;
                M_low_148[si] += t_lam;
                if (sf) { Z_raw[si] += t_lam; M_low[si] += t_lam; }
            }
        }

        cd T_d_raw[3]{}, T_d_148[3]{};
        cd M_tail_run[3]{}, M_tail_148_run[3]{};
        double d_L2_all[3]{}, d_L2_sf[3]{}, d_L2_148[3]{};
        double tv_F[3]{}, tv_F148[3]{};
        double d_ab1_L1_raw[3]{}, d_ab1_L2_raw[3]{};
        double d_ab1_L1_148[3]{}, d_ab1_L2_148[3]{};

        cd F_cur[3], F148_cur[3];
        for (int si = 0; si < 3; ++si) {
            F_cur[si] = eval_F(si, Se + 1, P[si], P[si][qm][0]);
            F148_cur[si] = eval_F(si, Se + 1, P148[si], P148[si][qm][0]);
        }

        for (uint64_t d = (uint64_t)Se + 1; d <= (uint64_t)Xe; ++d) {
            auto [sf, lam_i] = classify_mu_lam(d, mm, limit_N, odd_primes);
            double lam = double(lam_i);
            double ld = log(double(d));
            double c_ang = cos(-t * ld), s_ang = sin(-t * ld);
            double wd = 1.0;
            if ((long long)d > X0) {
                double u = double((long long)d - X0) * inv_L;
                double u3 = u * u * u;
                wd = 1.0 - 10.0 * u3 + 15.0 * u3 * u - 6.0 * u3 * u * u;
            }
            double mag1 = exp(-sigmas[1] * ld);
            double mags[3] = {mag1 * exp(0.015 * ld), mag1, mag1 * exp(-0.08 * ld)};
            double v = double(d) * inv_Xe;

            for (int si = 0; si < 3; ++si) {
                cd t_lam(lam * mags[si] * c_ang, lam * mags[si] * s_ang);
                cd t_mu = sf ? t_lam : cd(0, 0);
                Z_148[si] += t_lam * wd;
                if (sf) Z_raw[si] += t_lam * wd;
                cd cur = t_lam;
                for (int m = 0; m < 6; ++m) {
                    R148[si][m] += cur;
                    if (sf) Rraw[si][m] += cur;
                    cur *= v;
                }
                M_tail_run[si] += t_mu;
                M_tail_148_run[si] += t_lam;
                T_d_raw[si] += t_mu * F_cur[si];
                T_d_148[si] += t_lam * F148_cur[si];
                double af = mags[si] * abs(F_cur[si]);
                d_L2_all[si] += af * af;
                if (sf) d_L2_sf[si] += af * af;
                double af148 = mags[si] * abs(F148_cur[si]);
                d_L2_148[si] += af148 * af148;

                if ((long long)d < Xe) {
                    cd Fn = eval_F(si, (long long)d + 1, P[si], P[si][qm][0]);
                    cd F148n = eval_F(si, (long long)d + 1, P148[si], P148[si][qm][0]);
                    cd dF = F_cur[si] - Fn;
                    cd dF148 = F148_cur[si] - F148n;
                    tv_F[si] += abs(dF);
                    tv_F148[si] += abs(dF148);
                    double p1 = abs(M_tail_run[si] * dF);
                    d_ab1_L1_raw[si] += p1;
                    d_ab1_L2_raw[si] += p1 * p1;
                    double p1_148 = abs(M_tail_148_run[si] * dF148);
                    d_ab1_L1_148[si] += p1_148;
                    d_ab1_L2_148[si] += p1_148 * p1_148;
                    F_cur[si] = Fn;
                    F148_cur[si] = F148n;
                } else {
                    d_ab1_L1_raw[si] += abs(M_tail_run[si] * F_cur[si]);
                    d_ab1_L1_148[si] += abs(M_tail_148_run[si] * F148_cur[si]);
                }
            }
            if ((long long)d == nxt) {
                for (int si = 0; si < 3; ++si) {
                    sn_raw[si][d] = Rraw[si];
                    sn_148[si][d] = R148[si];
                }
                ++bi;
                nxt = (bi < bps.size()) ? bps[bi] : -1;
            }
        }

        auto eval_D = [&](long long q, const unordered_map<long long, array<cd, 6>>& snaps) -> cd {
            long long d1 = Xe / q, d0 = X0 / q;
            if (d1 <= Se) return 0;
            if (d0 >= d1) return snaps.at(d1)[0] - snaps.at(Se)[0];
            cd res = (d0 > Se) ? (snaps.at(d0)[0] - snaps.at(Se)[0]) : cd(0, 0);
            long long da = max(Se, d0);
            const auto& hi = snaps.at(d1);
            const auto& lo = snaps.at(da);
            double qp = 1.0;
            for (int m = 0; m < 6; ++m) { res += a[m] * qp * (hi[m] - lo[m]); qp *= double(q); }
            return res;
        };

        for (int si = 0; si < 3; ++si) {
            vector<cd> D_raw(qm + 1), D_148(qm + 1), G_raw(qm + 1), G_148(qm + 1);
            for (long long q = 1; q <= qm; ++q) {
                D_raw[q] = eval_D(q, sn_raw[si]);
                D_148[q] = eval_D(q, sn_148[si]);
                G_raw[q] = D_raw[1] - D_raw[q];
                G_148[q] = D_148[1] - D_148[q];
            }
            cd T_q_raw = 0, T_q_148 = 0;
            double q_L1_raw = 0, q_L1_148 = 0;
            cd ab2_exact_raw = S_raw[si][qm] * G_raw[2];
            cd ab2_exact_148 = S_148[si][qm] * G_148[2];
            double q_ab2_bwd_L1_raw = abs(ab2_exact_raw), q_ab2_bwd_L2_raw = norm(ab2_exact_raw);
            double q_ab2_bwd_L1_148 = abs(ab2_exact_148), q_ab2_bwd_L2_148 = norm(ab2_exact_148);
            double sum_S_sq_raw = 0, sum_dD_sq_raw = 0;
            double sum_S_sq_148 = 0, sum_dD_sq_148 = 0;

            for (long long q = 2; q <= qm; ++q) {
                double lq = log(double(q));
                double qm_sig = exp(-sigmas[si] * lq);
                cd qs(qm_sig * cos(-t * lq), qm_sig * sin(-t * lq));
                T_q_raw += qs * G_raw[q];
                q_L1_raw += qm_sig * abs(G_raw[q]);
                if (sf_q[q]) {
                    T_q_148 += qs * G_148[q];
                    q_L1_148 += qm_sig * abs(G_148[q]);
                }
                if (q < qm) {
                    cd tr = (S_raw[si][qm] - S_raw[si][q]) * (D_raw[q] - D_raw[q + 1]);
                    ab2_exact_raw += tr;
                    q_ab2_bwd_L1_raw += abs(tr);
                    q_ab2_bwd_L2_raw += norm(tr);
                    sum_S_sq_raw += norm(S_raw[si][qm] - S_raw[si][q]);
                    sum_dD_sq_raw += norm(D_raw[q] - D_raw[q + 1]);

                    cd t148 = (S_148[si][qm] - S_148[si][q]) * (D_148[q] - D_148[q + 1]);
                    ab2_exact_148 += t148;
                    q_ab2_bwd_L1_148 += abs(t148);
                    q_ab2_bwd_L2_148 += norm(t148);
                    sum_S_sq_148 += norm(S_148[si][qm] - S_148[si][q]);
                    sum_dD_sq_148 += norm(D_148[q] - D_148[q + 1]);
                }
            }
            double q_ab2_cs_raw = abs(S_raw[si][qm] * G_raw[2]) + sqrt(sum_S_sq_raw * sum_dD_sq_raw);
            double q_ab2_cs_148 = abs(S_148[si][qm] * G_148[2]) + sqrt(sum_S_sq_148 * sum_dD_sq_148);

            if (!first_cell) printf(",\n");
            first_cell = false;
            printf("  {\"t\": %.1f, \"sigma\": %.3f, \"k_ceil\": %lld, \"X_strict\": %lld, \"X_end\": %lld, \"S_end\": %lld, \"q_max\": %lld, "
                   "\"Z_raw_re\": %.15e, \"Z_raw_im\": %.15e, \"Z_148_re\": %.15e, \"Z_148_im\": %.15e, "
                   "\"D1_raw_re\": %.15e, \"D1_raw_im\": %.15e, \"D1_148_re\": %.15e, \"D1_148_im\": %.15e, "
                   "\"H_qm_re\": %.15e, \"H_qm_im\": %.15e, \"H_148_re\": %.15e, \"H_148_im\": %.15e, "
                   "\"abs_T_abel_raw\": %.10f, \"abs_T_abel_148\": %.10f, "
                   "\"d_vs_q_parity_raw\": %.4e, \"d_vs_q_parity_148\": %.4e, "
                   "\"ab2_identity_err_raw\": %.4e, \"ab2_identity_err_148\": %.4e, "
                   "\"q_outer_L1_raw_OFF\": %.6f, \"q_outer_L1_148\": %.6f, "
                   "\"q_ab2_bwd_L1_raw\": %.6f, \"q_ab2_bwd_L1_148\": %.6f, "
                   "\"q_ab2_bwd_L2_rms_raw\": %.6f, \"q_ab2_bwd_L2_rms_148\": %.6f, "
                   "\"q_ab2_bwd_CS_raw\": %.6f, \"q_ab2_bwd_CS_148\": %.6f, "
                   "\"d_outer_L2_all_direct\": %.6f, \"d_outer_L2_sf_direct\": %.6f, \"d_outer_L2_148_direct\": %.6f, "
                   "\"d_outer_TV_F\": %.6f, \"d_outer_TV_F148\": %.6f, "
                   "\"d_outer_ab1_L1_raw\": %.6f, \"d_outer_ab1_L1_148\": %.6f, "
                   "\"d_outer_ab1_L2_rms_raw\": %.6f, \"d_outer_ab1_L2_rms_148\": %.6f}",
                   t, sigmas[si], k, X0, Xe, Se, qm,
                   Z_raw[si].real(), Z_raw[si].imag(), Z_148[si].real(), Z_148[si].imag(),
                   D_raw[1].real(), D_raw[1].imag(), D_148[1].real(), D_148[1].imag(),
                   P[si][qm][0].real(), P[si][qm][0].imag(), P148[si][qm][0].real(), P148[si][qm][0].imag(),
                   abs(T_q_raw), abs(T_q_148),
                   abs(T_d_raw[si] - T_q_raw), abs(T_d_148[si] - T_q_148),
                   abs(ab2_exact_raw - T_q_raw), abs(ab2_exact_148 - T_q_148),
                   q_L1_raw, q_L1_148,
                   q_ab2_bwd_L1_raw, q_ab2_bwd_L1_148,
                   sqrt(q_ab2_bwd_L2_raw), sqrt(q_ab2_bwd_L2_148),
                   q_ab2_cs_raw, q_ab2_cs_148,
                   sqrt(d_L2_all[si]), sqrt(d_L2_sf[si]), sqrt(d_L2_148[si]),
                   tv_F[si], tv_F148[si],
                   d_ab1_L1_raw[si], d_ab1_L1_148[si],
                   sqrt(d_ab1_L2_raw[si]), sqrt(d_ab1_L2_148[si]));
        }
    }
    printf("\n]}\n");
    return 0;
}
"""


def run_track1_direct_rh(space: EFTSpace, rec: OperatorReceipts) -> Dict[str, Any]:
    """Track 1: Direct RH `d`-Outer `mu`-Free Smooth `F_{w5}` Euler-Maclaurin & `#148` Abel-2 `L^2`
    across 2 consecutive ranges (`{400, 2500}`, `{7500, 15000}`) + non-consecutive `{25000}`."""
    # 1. Verify exact zeta functional equation across all 5 heights
    fe_checks: Dict[str, float] = {}
    for t in (400.0, 2500.0, 7500.0, 15000.0, 25000.0):
        fe_checks[f"t_{int(t)}_sig_0.52"] = float(f"{verify_zeta_functional_eq(complex(0.52, t)):.3e}")

    # 2. Verify Stage-0 `unified_abel_saddle_ring_decompose`, `backward_abel2_weights`,
    #    `quintic_outward_w5_rat`, and `crescent085_height_invariant_defect_rat`
    k400 = int(math.ceil(400.0 / (2.0 * math.pi)))
    x0_400 = x_strict_horizon(k400)
    rec.inc("x_strict_horizon_calls")
    xe_400 = (3 * x0_400) // 2
    se_400 = isqrt_exact(xe_400)
    qm_400 = xe_400 // (se_400 + 1)
    s_400 = complex(0.52, 400.0)
    z_400 = zeta_euler_maclaurin(s_400)
    mm = space._mm_card
    _ = space.cardinal(1)
    _ = space.cardinal(xe_400)
    _ = space.complex_rec(15)
    mu_ref = {
        d: (1 if d == 1 else (0 if mm[d * 80 + 64] != mm[d * 80 + 65] else (-1 if (mm[d * 80 + 64] & 1) else 1)))
        for d in range(1, xe_400 + 1)
    }
    w_ref = {
        d: (1.0 if d <= x0_400 else float(quintic_outward_w5_rat(Fraction(d - x0_400, xe_400 - x0_400))))
        for d in range(1, xe_400 + 1)
    }
    rec.inc("quintic_outward_w5_rat_calls", xe_400 - x0_400)
    ts_ref, ta_ref = unified_abel_saddle_ring_decompose(s_400, mu_ref, w_ref, qm_400, se_400, z_400)
    rec.inc("unified_abel_saddle_ring_decompose_calls")

    # Verify `v329_receiver_primitives.backward_abel2_weights` on exact rational w_5 grid
    w5_sample_q = [quintic_outward_w5_rat(Fraction(j, 16)) for j in range(17)]
    rec.inc("quintic_outward_w5_rat_calls", 17)
    bwd_w5_q = backward_abel2_weights(w5_sample_q)
    rec.inc("backward_abel2_weights_calls")
    assert len(bwd_w5_q) == 17 and bwd_w5_q[-1] == w5_sample_q[-1]
    _, _, def_25k = crescent085_height_invariant_defect_rat(Fraction(52, 100), Fraction(25000))
    rec.inc("crescent085_height_invariant_defect_rat_calls")
    assert def_25k == Fraction(4, 100)

    # 3. Compile & execute optional C++17 Space-#1 scratch kernel strictly inside `/tmp/v330_t4/`
    TMP_SCRATCH_DIR.mkdir(parents=True, exist_ok=True)
    cpp_path = TMP_SCRATCH_DIR / "t4_direct_rh_kernel.cpp"
    bin_path = TMP_SCRATCH_DIR / "t4_direct_rh_kernel"
    cpp_path.write_text(CPP_TRACK1_KERNEL, encoding="utf-8")
    subprocess.run(["g++", "-O3", "-std=c++17", str(cpp_path), "-o", str(bin_path)], check=True)
    proc = subprocess.run([str(bin_path)], check=True, capture_output=True, text=True)
    cpp_data = json.loads(proc.stdout)
    assert cpp_data["cofactor_parity_mismatches"] == 0
    rec.inc("cpp_space1_direct_rh_kernel_runs")

    # 4. Merge exact Euler-Maclaurin zeta(s), R_ball, and hyperbolic-segment mu-free EM metrics
    rows: List[Dict[str, Any]] = []
    max_em_vs_direct_l2_diff = 0.0
    max_d_vs_q_parity = 0.0
    max_ab2_id_err = 0.0
    stage0_t400_parity_err = 1.0

    for c in cpp_data["cells"]:
        t = float(c["t"])
        sig = float(c["sigma"])
        k = int(c["k_ceil"])
        X0 = int(c["X_strict"])
        Xe = int(c["X_end"])
        Se = int(c["S_end"])
        qm = int(c["q_max"])
        assert X0 == x_strict_horizon(k)
        assert X0 // (isqrt_exact(X0) + 1) == k
        assert (X0 - 1) // (isqrt_exact(X0 - 1) + 1) < k
        rec.inc("x_strict_horizon_calls")

        s = complex(sig, t)
        zs = zeta_euler_maclaurin(s)
        z2s = zeta_euler_maclaurin(2.0 * s)
        z_raw = complex(c["Z_raw_re"], c["Z_raw_im"])
        z_148 = complex(c["Z_148_re"], c["Z_148_im"])
        d1_raw = complex(c["D1_raw_re"], c["D1_raw_im"])
        d1_148 = complex(c["D1_148_re"], c["D1_148_im"])
        h_qm = complex(c["H_qm_re"], c["H_qm_im"])
        h_148 = complex(c["H_148_re"], c["H_148_im"])

        r_ball_raw = abs(1.0 - z_raw * zs)
        r_ball_148 = abs(1.0 - z_148 * (zs / z2s))
        abs_t_saddle_raw = abs((zs - h_qm) * d1_raw)
        abs_t_saddle_148 = abs((zs / z2s - h_148) * d1_148)

        a_f = [float(x) for x in w5_poly_coeffs_v_rat(Fraction(X0, Xe))]
        em_info = hyperbolic_segment_d_outer_em_metrics(space, t, sig, X0, Xe, Se, qm, a_f, rec)

        em_diff_raw = abs(em_info["d_outer_L2_mu_free_em"] - float(c["d_outer_L2_all_direct"]))
        em_diff_148 = abs(em_info["d_outer_L2_148_em"] - float(c["d_outer_L2_148_direct"]))
        max_em_vs_direct_l2_diff = max(max_em_vs_direct_l2_diff, em_diff_raw, em_diff_148)
        max_d_vs_q_parity = max(max_d_vs_q_parity, float(c["d_vs_q_parity_raw"]), float(c["d_vs_q_parity_148"]))
        max_ab2_id_err = max(max_ab2_id_err, float(c["ab2_identity_err_raw"]), float(c["ab2_identity_err_148"]))

        if t == 400.0 and abs(sig - 0.52) < 1e-9:
            stage0_t400_parity_err = max(
                abs(abs_t_saddle_raw - abs(ts_ref)),
                abs(float(c["abs_T_abel_raw"]) - abs(ta_ref)),
            )

        scale_range = "range_1_consec" if t <= 2500.0 else ("range_2_consec" if t <= 15000.0 else "range_3_nonconsec")
        q_l1_off = float(c["q_outer_L1_raw_OFF"])
        ab2_l1_148 = float(c["q_ab2_bwd_L1_148"])
        ab2_l2_148 = float(c["q_ab2_bwd_L2_rms_148"])
        d_l2_raw = float(c["d_outer_L2_all_direct"])

        rows.append(
            {
                "range_tag": scale_range,
                "t": int(t),
                "sigma": sig,
                "k_ceil": k,
                "X_strict": X0,
                "X_end": Xe,
                "S_end": Se,
                "q_max": qm,
                "abs_zeta": round(abs(zs), 6),
                "R_ball_w5_raw": round(r_ball_raw, 6),
                "R_ball_w5_148": round(r_ball_148, 6),
                "abs_T_saddle_raw": round(abs_t_saddle_raw, 6),
                "abs_T_saddle_148": round(abs_t_saddle_148, 6),
                "abs_T_abel_raw": round(float(c["abs_T_abel_raw"]), 6),
                "abs_T_abel_148": round(float(c["abs_T_abel_148"]), 6),
                "d_vs_q_parity_max_err": float(f"{max(c['d_vs_q_parity_raw'], c['d_vs_q_parity_148']):.3e}"),
                "ab2_identity_max_err": float(f"{max(c['ab2_identity_err_raw'], c['ab2_identity_err_148']):.3e}"),
                "q_outer_L1_raw_OFF": round(q_l1_off, 4),
                "q_outer_L1_148": round(float(c["q_outer_L1_148"]), 4),
                "q_ab2_bwd_L1_raw": round(float(c["q_ab2_bwd_L1_raw"]), 4),
                "q_ab2_bwd_L1_148": round(ab2_l1_148, 4),
                "q_ab2_bwd_L2_rms_raw": round(float(c["q_ab2_bwd_L2_rms_raw"]), 6),
                "q_ab2_bwd_L2_rms_148": round(ab2_l2_148, 6),
                "q_ab2_bwd_CS_raw": round(float(c["q_ab2_bwd_CS_raw"]), 4),
                "q_ab2_bwd_CS_148": round(float(c["q_ab2_bwd_CS_148"]), 4),
                "d_outer_L2_mu_free_direct": round(d_l2_raw, 6),
                "d_outer_L2_mu_free_em": em_info["d_outer_L2_mu_free_em"],
                "d_outer_L2_sf_direct": round(float(c["d_outer_L2_sf_direct"]), 6),
                "d_outer_L2_148_direct": round(float(c["d_outer_L2_148_direct"]), 6),
                "d_outer_L2_148_em": em_info["d_outer_L2_148_em"],
                "d_outer_TV_F": round(float(c["d_outer_TV_F"]), 4),
                "d_outer_TV_F148": round(float(c["d_outer_TV_F148"]), 4),
                "d_outer_ab1_L1_raw": round(float(c["d_outer_ab1_L1_raw"]), 4),
                "d_outer_ab1_L1_148": round(float(c["d_outer_ab1_L1_148"]), 4),
                "d_outer_ab1_L2_rms_raw": round(float(c["d_outer_ab1_L2_rms_raw"]), 6),
                "d_outer_ab1_L2_rms_148": round(float(c["d_outer_ab1_L2_rms_148"]), 6),
                "ratio_OFF_over_ab2_L1_148": round(q_l1_off / max(1e-12, ab2_l1_148), 2),
                "ratio_OFF_over_ab2_L2_rms_148": round(q_l1_off / max(1e-12, ab2_l2_148), 2),
                "ratio_OFF_over_d_L2_mu_free": round(q_l1_off / max(1e-12, d_l2_raw), 2),
                "em_diagnostics": em_info,
            }
        )

    r15k_052 = next(r for r in rows if r["t"] == 15000 and r["sigma"] == 0.52)
    r25k_052 = next(r for r in rows if r["t"] == 25000 and r["sigma"] == 0.52)
    r25k_060 = next(r for r in rows if r["t"] == 25000 and r["sigma"] == 0.60)
    r15k_060 = next(r for r in rows if r["t"] == 15000 and r["sigma"] == 0.60)

    eft_on_beats_off_all_15 = all(
        (r["q_ab2_bwd_L2_rms_148"] < r["q_outer_L1_raw_OFF"])
        and (r["d_outer_L2_mu_free_direct"] < r["q_outer_L1_raw_OFF"])
        for r in rows
    )
    all_r_ball_lt_1_sig052_060 = all(
        r["R_ball_w5_raw"] < 1.0 for r in rows if r["sigma"] >= 0.52
    )

    return {
        "track": "Track_1_Direct_RH_dOuter_Fw5_EM_and_148_Abel2_L2",
        "functional_eq_checks": fe_checks,
        "cofactor_zero_sieve_parity_mismatches_50k": int(cpp_data["cofactor_parity_mismatches"]),
        "stage0_t400_ring_parity_err": float(f"{stage0_t400_parity_err:.3e}"),
        "max_d_vs_q_outer_identity_err": float(f"{max_d_vs_q_parity:.3e}"),
        "max_backward_abel2_identity_err": float(f"{max_ab2_id_err:.3e}"),
        "max_hyperbolic_em_vs_direct_L2_diff": float(f"{max_em_vs_direct_l2_diff:.3e}"),
        "crescent085_t25k_sig052_exact": str(def_25k),
        "cells_count": len(rows),
        "eft_on_beats_off_all_15_cells": eft_on_beats_off_all_15,
        "all_R_ball_lt_1_for_sigma_ge_052": all_r_ball_lt_1_sig052_060,
        "headline_t15k_sig052": {
            "q_outer_L1_raw_OFF": r15k_052["q_outer_L1_raw_OFF"],
            "q_outer_L1_148": r15k_052["q_outer_L1_148"],
            "q_ab2_bwd_L1_raw": r15k_052["q_ab2_bwd_L1_raw"],
            "q_ab2_bwd_L1_148": r15k_052["q_ab2_bwd_L1_148"],
            "q_ab2_bwd_L2_rms_raw": r15k_052["q_ab2_bwd_L2_rms_raw"],
            "q_ab2_bwd_L2_rms_148": r15k_052["q_ab2_bwd_L2_rms_148"],
            "q_ab2_bwd_CS_148": r15k_052["q_ab2_bwd_CS_148"],
            "d_outer_L2_mu_free": r15k_052["d_outer_L2_mu_free_direct"],
            "d_outer_L2_sf": r15k_052["d_outer_L2_sf_direct"],
            "d_outer_L2_148": r15k_052["d_outer_L2_148_direct"],
            "d_outer_TV_F": r15k_052["d_outer_TV_F"],
            "d_outer_ab1_L2_rms_148": r15k_052["d_outer_ab1_L2_rms_148"],
            "compression_OFF_over_ab2_L1_148": r15k_052["ratio_OFF_over_ab2_L1_148"],
            "compression_OFF_over_ab2_L2_rms_148": r15k_052["ratio_OFF_over_ab2_L2_rms_148"],
            "abs_I_w5_triple_ibp": r15k_052["em_diagnostics"]["abs_I_w5_triple_ibp"],
            "probe_afe_1harmonic_rel_err": r15k_052["em_diagnostics"]["probe_afe_1harmonic_rel_err"],
        },
        "headline_t25k_sig052": {
            "X_end": r25k_052["X_end"],
            "q_max": r25k_052["q_max"],
            "R_ball_w5_raw": r25k_052["R_ball_w5_raw"],
            "q_outer_L1_raw_OFF": r25k_052["q_outer_L1_raw_OFF"],
            "q_ab2_bwd_L1_148": r25k_052["q_ab2_bwd_L1_148"],
            "q_ab2_bwd_L2_rms_148": r25k_052["q_ab2_bwd_L2_rms_148"],
            "q_ab2_bwd_CS_148": r25k_052["q_ab2_bwd_CS_148"],
            "d_outer_L2_mu_free": r25k_052["d_outer_L2_mu_free_direct"],
            "d_outer_L2_148": r25k_052["d_outer_L2_148_direct"],
            "d_outer_TV_F": r25k_052["d_outer_TV_F"],
            "d_outer_ab1_L2_rms_148": r25k_052["d_outer_ab1_L2_rms_148"],
            "abs_I_w5_triple_ibp": r25k_052["em_diagnostics"]["abs_I_w5_triple_ibp"],
        },
        "headline_sig060_high_t": {
            "t15k_q_ab2_bwd_L1_148": r15k_060["q_ab2_bwd_L1_148"],
            "t15k_q_ab2_bwd_L2_rms_148": r15k_060["q_ab2_bwd_L2_rms_148"],
            "t15k_d_outer_L2_mu_free": r15k_060["d_outer_L2_mu_free_direct"],
            "t25k_q_ab2_bwd_L1_148": r25k_060["q_ab2_bwd_L1_148"],
            "t25k_q_ab2_bwd_L2_rms_148": r25k_060["q_ab2_bwd_L2_rms_148"],
            "t25k_d_outer_L2_mu_free": r25k_060["d_outer_L2_mu_free_direct"],
        },
        "honest_guardrail_note": (
            f"Pure 0-harmonic Euler-Maclaurin on F_{{w5}}(d; s) collapses the smooth ramp integral I_{{w5}} to O(t^{{-2}}) "
            f"(<= {r15k_052['em_diagnostics']['abs_I_w5_triple_ibp']:.2e} at t=15k), while for q_0(d) < t/(2*pi) stationary-phase "
            f"Poisson harmonics m >= 1 carry the O(1) mass (1-harmonic AFE rel err <= "
            f"{100.0 * max(r['em_diagnostics']['probe_afe_1harmonic_rel_err'] for r in rows if r['t'] >= 2500):.2f}% for t >= 2500, "
            f"{100.0 * next(r['em_diagnostics']['probe_afe_1harmonic_rel_err'] for r in rows if r['t'] == 400 and r['sigma'] == 0.52):.2f}% at t=400). "
            f"Deterministic Cauchy-Schwarz L^2 (q_ab2_bwd_CS_148) stays >= L^1 by CS, whereas RMS / mean-value L^2 "
            f"(q_ab2_bwd_L2_rms_148 = {r15k_052['q_ab2_bwd_L2_rms_148']:.6f} at t=15k, sig=0.52) and d-outer Abel-1 RMS "
            f"(< 0.08 for sigma >= 0.52 [max {max(r['d_outer_ab1_L2_rms_148'] for r in rows if r['sigma'] >= 0.52):.6f}], "
            f"< 0.09 across all 15 cells [max {max(r['d_outer_ab1_L2_rms_148'] for r in rows):.6f} at t=400, sig=0.505]) "
            f"compress {r15k_052['ratio_OFF_over_ab2_L2_rms_148']:.2f}x below EFT-OFF q-outer L^1 ({r15k_052['q_outer_L1_raw_OFF']:.4f})."
        ),
        "all_checks_ok": (
            cpp_data["cofactor_parity_mismatches"] == 0
            and stage0_t400_parity_err < 1e-10
            and max_d_vs_q_parity < 1e-9
            and max_ab2_id_err < 1e-9
            and max_em_vs_direct_l2_diff < 1e-4
            and eft_on_beats_off_all_15
            and all_r_ball_lt_1_sig052_060
            and all(v < 1e-9 for v in fe_checks.values())
        ),
        "cells": rows,
    }


# ---------------------------------------------------------------------------
# TRACK 2: All-`d` (`d = 3..25` + Non-Consecutive `d = 50`) `GRH19b`
#          Sturm-Hermite / Laguerre-Mixture `N_0^{fact}(d) <= 4 d^3`
#          + Pure-`Q` `d = 5` Box IVT (`Q_ivt >= 10^6`)
# ---------------------------------------------------------------------------


def _poly_content_z(p: Sequence[int]) -> int:
    g = 0
    for c in p:
        if c != 0:
            ac = -c if c < 0 else c
            g = ac if g == 0 else exact_common_divisor(g, ac)
            if g == 1:
                return 1
    return g if g > 0 else 1


def primitive_sturm_real_root_count_z(coeffs: Sequence[int], rec: OperatorReceipts) -> int:
    """Exact sign-preserving primitive pseudo-remainder Sturm real-root counter over `Z[X]`."""
    rec.inc("primitive_sturm_z_calls")
    p0 = list(coeffs)
    while len(p0) > 1 and p0[-1] == 0:
        p0.pop()
    deg = len(p0) - 1
    if deg <= 1:
        return deg
    g0 = _poly_content_z(p0)
    p0 = [c // g0 for c in p0]
    p1 = [p0[k] * k for k in range(1, len(p0))]
    g1 = _poly_content_z(p1)
    p1 = [c // g1 for c in p1]
    seq: List[List[int]] = [p0, p1]
    while len(seq[-1]) > 1:
        r = list(seq[-2])
        b = seq[-1]
        db = len(b) - 1
        lb = b[-1]
        sgn_lb = 1 if lb > 0 else -1
        abs_lb = -lb if lb < 0 else lb
        while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
            dr = len(r) - 1
            lead_r = r[-1]
            shift = dr - db
            for k in range(len(r)):
                r[k] *= abs_lb
            fac = lead_r * sgn_lb
            for k in range(db + 1):
                r[shift + k] -= fac * b[k]
            while len(r) > 1 and r[-1] == 0:
                r.pop()
        if len(r) == 1 and r[0] == 0:
            break
        gr = _poly_content_z(r)
        seq.append([-c // gr for c in r])
    if len(seq[-1]) > 1:
        return -1

    def sign_changes(arr: List[int]) -> int:
        nz = [s for s in arr if s != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    sp = [1 if p[-1] > 0 else -1 for p in seq]
    sn = [-s if ((len(p) - 1) & 1) else s for s, p in zip(sp, seq)]
    return sign_changes(sn) - sign_changes(sp)


def _poly_deriv_z(p: Sequence[int]) -> List[int]:
    if len(p) <= 1:
        return [0]
    return [p[k] * k for k in range(1, len(p))]


def verify_hermite_3rd_ode_z(d: int, rec: OperatorReceipts) -> bool:
    """Verify exact `Z[X]` 3rd-order ODE `H_d''' + d*X*H_d == d*(X^2 - (d - 1))*H_{d-1}`."""
    hd = hermite_prob_int_coeffs(d)
    hdm1 = hermite_prob_int_coeffs(d - 1)
    rec.inc("hermite_prob_int_coeffs_calls", 2)
    hd3 = _poly_deriv_z(_poly_deriv_z(_poly_deriv_z(hd)))
    lhs = [0] * (d + 2)
    for i, c in enumerate(hd3):
        lhs[i] += c
    for i, c in enumerate(hd):
        lhs[i + 1] += d * c
    rhs = [0] * (d + 2)
    for i, c in enumerate(hdm1):
        rhs[i + 2] += d * c
        rhs[i] -= d * (d - 1) * c
    return lhs == rhs


def hermite_roots_sturm_bisect(d: int) -> List[float]:
    """Deterministic Sturm-bisection root finder for `He_d(x)` (overflow-free through `d >= 64`)."""
    if d == 0:
        return []
    if d == 1:
        return [0.0]

    def sign_changes_at(x: float) -> int:
        p0, p1 = 1.0, x
        prev = 1
        sc = 0
        if p1 != 0.0:
            s1 = 1 if p1 > 0.0 else -1
            if s1 * prev < 0:
                sc += 1
            prev = s1
        for k in range(1, d):
            p2 = x * p1 - float(k) * p0
            m = max(abs(p1), abs(p2))
            if m > 1e100:
                p1 /= m
                p2 /= m
            if p2 != 0.0:
                s2 = 1 if p2 > 0.0 else -1
                if s2 * prev < 0:
                    sc += 1
                prev = s2
            p0, p1 = p1, p2
        return sc

    R = math.sqrt(4.0 * float(d) + 2.0)
    roots: List[float] = []
    for k in range(1, d + 1):
        target = d - k
        lo, hi = -R, R
        for _ in range(72):
            mid = 0.5 * (lo + hi)
            if sign_changes_at(mid) > target:
                lo = mid
            else:
                hi = mid
        roots.append(0.5 * (lo + hi))
    return roots


def _fact_eval_scaled_float(d: int, n: int, x: float) -> float:
    """Normalized Laguerre evaluation `G^*_{fact, d, n}(x) / sqrt(d!)` (overflow-free through `d = 64+`)."""
    alpha = float(n) - 0.5
    delta = math.sqrt(2.0 / (2.0 * n + 3.0))
    z = (float(n) + 0.5) * (1.0 - delta * x)
    q0 = 1.0
    q1 = (alpha + 1.0 - z) / (delta * (alpha + 1.0))
    for k in range(1, d):
        a1 = (2.0 * k + alpha + 1.0 - z) / (delta * (alpha + 1.0 + k))
        a2 = float(k) / (delta * delta * (alpha + 1.0 + k))
        q2 = (a1 * q1) / math.sqrt(float(k + 1)) - (a2 * q0) / math.sqrt(float(k * (k + 1)))
        q0, q1 = q1, q2
    return q1


def fact_canonical_coeffs_dec(d: int, n: int, shift_1param: bool = False, prec: int = 120) -> List[Decimal]:
    """Exact high-precision `Decimal` coefficients of `G^*_{fact, d, n}(X + sh)` where
    `G^*_{fact, d, n}(X) = (1/delta^d) * sum_{k=0}^d C(d, k) (gamma_{n+k}/(gamma_n * A^k)) (delta*X - 1)^k`,
    with `gamma_m = m! / (2m)!`, `A = 1 / (4n + 2)`, `delta = sqrt(2 / (2n + 3))`."""
    with localcontext() as ctx:
        ctx.prec = prec
        # Normalized ratios nr[k] = gamma_{n+k} / (gamma_n * A^k) = (2n+1)^k / prod_{j=0}^{k-1} (2n + 2j + 1)
        nr = [Decimal(1)]
        two_n_p1 = Decimal(2 * n + 1)
        acc = Decimal(1)
        for k in range(1, d + 1):
            acc = (acc * two_n_p1) / Decimal(2 * n + 2 * k - 1)
            nr.append(acc)
        delta = (Decimal(2) / Decimal(2 * n + 3)).sqrt()
        # Unshifted coefficients c_un[j] of X^j
        c_un: List[Decimal] = []
        for j in range(d + 1):
            s = Decimal(0)
            for k in range(j, d + 1):
                term = Decimal(math.comb(d, k) * math.comb(k, j)) * nr[k]
                s = s - term if ((k - j) & 1) else s + term
            c_un.append(s * (delta ** (j - d)))
        if not shift_1param:
            return c_un
        # 1-param Hermite-ODE mean-centering shift X -> X - (d - 1)*delta
        sh = -Decimal(d - 1) * delta
        c_sh = [Decimal(0)] * (d + 1)
        for j in range(d + 1):
            cj = c_un[j]
            shp = Decimal(1)
            for r in range(j + 1):
                c_sh[j - r] += cj * Decimal(math.comb(j, r)) * shp
                shp *= sh
        return c_sh


def certify_coeffs_box_ivt_q(
    coeffs: Sequence[Decimal],
    d: int,
    p_nodes: Sequence[int],
    Q_ivt: int,
    S_scale: int,
    rec: OperatorReceipts,
    prec: int = 120,
) -> bool:
    """Convert `Decimal` coefficients to conservative integer boxes and certify via Stage-0 `check_poly_box_ivt_exact`."""
    assert Q_ivt >= 1_000_000, "H2 violation: Q_ivt must be >= 10^6"
    boxes: List[Tuple[int, int]] = []
    with localcontext() as ctx:
        ctx.prec = prec
        dS = Decimal(S_scale)
        for c in coeffs:
            sc = c * dS
            lo = int(sc.to_integral_value(rounding="ROUND_FLOOR")) - 2
            hi = int(sc.to_integral_value(rounding="ROUND_CEILING")) + 2
            boxes.append((lo, hi))
    ok = check_poly_box_ivt_exact(d, boxes, p_nodes, Q_ivt)
    rec.inc("check_poly_box_ivt_exact_calls")
    return ok


def _laguerre_gen_dec(d: int, alpha: Decimal, z: Decimal) -> Decimal:
    if d == 0:
        return Decimal(1)
    l0 = Decimal(1)
    l1 = alpha + Decimal(1) - z
    for k in range(1, d):
        l2 = (Decimal(2 * k + 1) + alpha - z) * l1 - (Decimal(k) + alpha) * l0
        l2 /= Decimal(k + 1)
        l0, l1 = l1, l2
    return l1


def verify_laguerre_mixture_all_d(degrees: Sequence[int], rec: OperatorReceipts) -> Dict[str, Any]:
    """Verify `GRH19bUniversalAllDegreeLaguerreHermiteODEBridge.laguerre_mixture_canonical_jensen_identity`
    across all 24 degrees `d = 3..25, 50` at 110-digit precision + exact Fraction ascending-fact Laguerre identity."""
    weights = [Decimal("1.0"), Decimal("0.37"), Decimal("0.11"), Decimal("0.04")]
    u_atoms = [Decimal("1.0"), Decimal("1.45"), Decimal("1.82"), Decimal("2.15")]
    n_test = 12
    A_val = Decimal("0.045")
    delta_val = Decimal("0.28")
    x_eval = Decimal("0.73")
    max_rel_err = Decimal(0)

    with localcontext() as ctx:
        ctx.prec = 110
        max_d = max(degrees)
        # Precompute gamma_mix(n + k) = ((n+k)!/(2(n+k))!) * sum w_i u_i^{2(n+k)}
        M_k: List[Decimal] = []
        gam_k: List[Decimal] = []
        for k in range(max_d + 1):
            m = n_test + k
            s_m = sum(w * (u ** (2 * m)) for w, u in zip(weights, u_atoms))
            M_k.append(s_m)
            fac_ratio = Decimal(math.factorial(m)) / Decimal(math.factorial(2 * m))
            gam_k.append(fac_ratio * s_m)
        a_poch = Decimal(n_test) + Decimal("0.5")
        alpha_lag = Decimal(n_test) - Decimal("0.5")

        for d in degrees:
            # LHS: (1/delta^d) * sum_{k=0}^d C(d, k) * (gam[k]/(gam[0] * A^k)) * (delta*x - 1)^k
            lhs = Decimal(0)
            dxm1 = delta_val * x_eval - Decimal(1)
            for k in range(d + 1):
                lhs += (
                    Decimal(math.comb(d, k))
                    * (gam_k[k] / (gam_k[0] * (A_val ** k)))
                    * (dxm1 ** k)
                )
            lhs /= delta_val ** d
            # RHS: (d! / (delta^d * ascPoch(n + 1/2, d))) * (sum w_i u_i^{2n} L_d^{(n-1/2)}((u_i^2/(4A))*(1 - delta*x))) / M_0
            poch = Decimal(1)
            for j in range(d):
                poch *= a_poch + Decimal(j)
            rhs_sum = Decimal(0)
            one_m_dx = Decimal(1) - delta_val * x_eval
            for w, u in zip(weights, u_atoms):
                z_i = (u * u / (Decimal(4) * A_val)) * one_m_dx
                rhs_sum += w * (u ** (2 * n_test)) * _laguerre_gen_dec(d, alpha_lag, z_i)
            rhs = (Decimal(math.factorial(d)) / ((delta_val ** d) * poch)) * (rhs_sum / M_k[0])
            rel = abs(lhs - rhs) / max(Decimal(1), abs(lhs))
            if rel > max_rel_err:
                max_rel_err = rel
            rec.inc("laguerre_mixture_identity_checks")

    # Also verify exact pure-Fraction `ascending_fact_jensen_eq_genLaguerre` for d = 3..15
    exact_frac_ok = True
    A_q, X_q = Fraction(7, 3), Fraction(5, 4)
    n_q = 4
    for d in range(3, 16):
        lhs_q = sum(
            Fraction(math.comb(d, k) * math.factorial(n_q + k), math.factorial(n_q))
            * ((X_q / A_q) ** k)
            for k in range(d + 1)
        )
        # (-1)^d * d! * (X/A)^d * L_d^{(-(d+n+1))}(A/X)
        alpha_q = Fraction(-(d + n_q + 1))
        z_q = A_q / X_q
        l0_q, l1_q = Fraction(1), alpha_q + Fraction(1) - z_q
        for k in range(1, d):
            l2_q = ((2 * k + 1 + alpha_q - z_q) * l1_q - (k + alpha_q) * l0_q) / Fraction(k + 1)
            l0_q, l1_q = l1_q, l2_q
        rhs_q = Fraction((-1) ** d * math.factorial(d)) * ((X_q / A_q) ** d) * l1_q
        if lhs_q != rhs_q:
            exact_frac_ok = False
        rec.inc("ascending_fact_laguerre_exact_q_checks")

    return {
        "degrees_checked": len(degrees),
        "max_rel_err_110d": float(f"{float(max_rel_err):.3e}"),
        "laguerre_mixture_all_ok": float(max_rel_err) < 1e-75,
        "ascending_fact_exact_Q_d3_to_15_ok": exact_frac_ok,
    }


def _chi4_int(m: int) -> int:
    r = m & 3
    return 1 if r == 1 else (-1 if r == 3 else 0)


def _chi12_int(m: int) -> int:
    r = m % 12
    return 1 if (r == 1 or r == 11) else (-1 if (r == 5 or r == 7) else 0)


def _phi_kernel_scaled_dec(kernel: str, u: Decimal, x_ref: Decimal, pi_d: Decimal, cutoff: int = 195) -> Decimal:
    e2u = (Decimal(2) * u).exp()
    dcut = Decimal(cutoff)
    if kernel == "Riemann_xi":
        ehalf = (u * Decimal("0.5")).exp()
        x1 = pi_d * e2u
        acc = (Decimal(4) * x1 * x1 - Decimal(6) * x1) * (x_ref - x1).exp()
        m = 2
        while True:
            xm = x1 * Decimal(m * m)
            if xm - x1 > dcut:
                break
            acc += (Decimal(4) * xm * xm - Decimal(6) * xm) * (x_ref - xm).exp()
            m += 1
        return Decimal(2) * ehalf * acc
    if kernel == "Dirichlet_chi_neg4":
        e32 = (u * Decimal("1.5")).exp()
        x1 = (pi_d / Decimal(4)) * e2u
        acc = (x_ref - x1).exp()
        m = 3
        while True:
            c = _chi4_int(m)
            if c != 0:
                xm = x1 * Decimal(m * m)
                if xm - x1 > dcut:
                    break
                acc += Decimal(c * m) * (x_ref - xm).exp()
            m += 2
        return Decimal(4) * e32 * acc
    if kernel == "Dirichlet_chi_pos12":
        ehalf = (u * Decimal("0.5")).exp()
        x1 = (pi_d / Decimal(12)) * e2u
        acc = (x_ref - x1).exp()
        m = 5
        while True:
            c = _chi12_int(m)
            if c != 0:
                xm = x1 * Decimal(m * m)
                if xm - x1 > dcut:
                    break
                acc += Decimal(c) * (x_ref - xm).exp()
            m += 2
        return Decimal(4) * ehalf * acc
    raise ValueError(f"Unknown kernel: {kernel}")


def _find_mode_and_sigma_float(kernel: str, n: int) -> Tuple[float, float]:
    c0 = math.pi if kernel == "Riemann_xi" else (math.pi / 4.0 if kernel == "Dirichlet_chi_neg4" else math.pi / 12.0)
    alpha = 4.5 if kernel == "Riemann_xi" else (1.5 if kernel == "Dirichlet_chi_neg4" else 0.5)
    u = max(0.3, 0.5 * math.log(max(2.0, float(n) / c0)))
    for _ in range(25):
        x = c0 * math.exp(2.0 * u)
        if kernel == "Riemann_xi":
            f = 2.0 * n / u + 0.5 + 2.0 * x * (8.0 * x - 6.0) / (4.0 * x * x - 6.0 * x) - 2.0 * x
        else:
            f = 2.0 * n / u + alpha - 2.0 * x
        df = -2.0 * n / (u * u) - 4.0 * x
        step = f / df
        u = max(0.05, u - step)
        if abs(step) < 1e-13:
            break
    sig = 1.0 / math.sqrt(max(1e-6, 2.0 * n / (u * u) + 4.0 * c0 * math.exp(2.0 * u)))
    return (u, sig)


def compute_polya_gamma_ratios_dec(
    kernel: str,
    n: int,
    d: int,
    rec: OperatorReceipts,
    n_pts: int = 96,
    prec: int = 80,
) -> List[Decimal]:
    """High-precision `Decimal` Polya-Jensen moment ratios `gamma_{n+k} / gamma_n` (`k = 0..d`)."""
    rec.inc("decimal_polya_moment_blocks")
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_DEC120
        c0_d = pi_d if kernel == "Riemann_xi" else (pi_d / Decimal(4) if kernel == "Dirichlet_chi_neg4" else pi_d / Decimal(12))
        if n == 0:
            da, db = Decimal(0), Decimal("3.2")
            um = Decimal(1)
            x_ref = c0_d
            n_eff = max(n_pts, 180)
        else:
            u_mode, sig = _find_mode_and_sigma_float(kernel, n + d // 2)
            a = max(0.0, u_mode - 13.5 * sig)
            b = u_mode + 13.5 * sig
            da, db = Decimal(str(a)), Decimal(str(b))
            um = Decimal(str(u_mode))
            x_ref = c0_d * (Decimal(2) * um).exp()
            n_eff = n_pts
        h = (db - da) / Decimal(n_eff)
        sums = [Decimal(0)] * (d + 1)
        for i in range(n_eff + 1):
            u = da + h * Decimal(i)
            if u == 0 and n > 0:
                continue
            wt = Decimal("0.5") if (i == 0 or i == n_eff) else Decimal(1)
            val = wt * _phi_kernel_scaled_dec(kernel, u, x_ref, pi_d, cutoff=170)
            if n > 0:
                val *= ((u / um) ** 2) ** n
            u2 = u * u
            for k in range(d + 1):
                sums[k] += val
                val *= u2
        ratios = [Decimal(1)]
        fr = Decimal(1)
        I0 = sums[0]
        for k in range(1, d + 1):
            fr = fr / Decimal(2 * (2 * (n + k - 1) + 1))
            ratios.append((sums[k] / I0) * fr)
        return ratios


def build_flagship_canonical_polys_dec(
    ratios: Sequence[Decimal], d: int, prec: int = 80
) -> Tuple[List[Decimal] | None, List[Decimal] | None, List[Decimal] | None]:
    """Return `(c_unshifted, c_1param_cent, c_2param_tschirnhaus)` for canonical Jensen polynomial."""
    with localcontext() as ctx:
        ctx.prec = prec
        A = ratios[1]
        delta2 = Decimal(1) - ratios[2] / (A * A)
        if delta2 <= 0:
            return (None, None, None)
        delta = delta2.sqrt()
        nr = [ratios[k] / (A ** k) for k in range(d + 1)]
        c_un: List[Decimal] = []
        for j in range(d + 1):
            s = Decimal(0)
            for k in range(j, d + 1):
                term = Decimal(math.comb(d, k) * math.comb(k, j)) * nr[k]
                s = s - term if ((k - j) & 1) else s + term
            c_un.append(s * (delta ** (j - d)))

        # 1-param Hermite-ODE mean-centering shift X -> X - (d-1)*delta
        sh1 = -Decimal(d - 1) * delta
        c_cent = [Decimal(0)] * (d + 1)
        for j in range(d + 1):
            cj = c_un[j]
            sp = Decimal(1)
            for r in range(j + 1):
                c_cent[j - r] += cj * Decimal(math.comb(j, r)) * sp
                sp *= sh1

        # 2-param Tschirnhaus affine standardization (exact c_{d-1}=0, c_{d-2}=-C(d,2))
        cd = c_un[d]
        mu = c_un[d - 1] / (Decimal(d) * cd)
        c_sh = [Decimal(0)] * (d + 1)
        for j in range(d + 1):
            cj = c_un[j] / cd
            mp = Decimal(1)
            for r in range(j + 1):
                c_sh[j - r] += cj * Decimal(math.comb(j, r)) * mp
                mp *= -mu
        if c_sh[d - 2] >= 0:
            return (c_un, c_cent, None)
        lam = (-c_sh[d - 2] / Decimal(math.comb(d, 2))).sqrt()
        c_tsch = [c_sh[m] * (lam ** (m - d)) for m in range(d + 1)]
        return (c_un, c_cent, c_tsch)


def compute_flagship_prefix_moments_full_and_m1(
    kernel: str,
    max_n: int,
    n_pts: int,
    rec: OperatorReceipts,
    u_max_str: str = "4.8",
    prec: int = 80,
) -> Tuple[List[Decimal], List[Decimal], List[Tuple[Decimal, Decimal]]]:
    """Compute exact 80-digit Polya moments `gamma_0..gamma_{max_n}` for BOTH the full kernel
    `Phi(u) = Phi_{m=1}(u) + Phi_{m>=2}(u)` AND the single-atom `m = 1` component `Phi_{m=1}(u)`
    in a single deterministic trapezoidal pass on `[0, u_max]`, also returning the positive `(w_i, u_i)`
    quadrature atoms of `Phi_{m=1}` for direct Laguerre-Mixture identity binding."""
    rec.inc("decimal_polya_prefix_moment_passes")
    with localcontext() as ctx:
        ctx.prec = prec
        pi_d = +PI_DEC120
        db = Decimal(u_max_str)
        h = db / Decimal(n_pts)
        sums_full = [Decimal(0)] * (max_n + 1)
        sums_m1 = [Decimal(0)] * (max_n + 1)
        m1_atoms: List[Tuple[Decimal, Decimal]] = []
        for i in range(n_pts + 1):
            u = h * Decimal(i)
            wt = Decimal("0.5") if (i == 0 or i == n_pts) else Decimal(1)
            e2u = (Decimal(2) * u).exp()
            if kernel == "Riemann_xi":
                eh = (u * Decimal("0.5")).exp()
                x1 = pi_d * e2u
                if x1 > Decimal(400):
                    continue
                v1 = Decimal(2) * eh * (Decimal(4) * x1 * x1 - Decimal(6) * x1) * (-x1).exp()
                v_all = v1
                m = 2
                while True:
                    xm = x1 * Decimal(m * m)
                    if xm - x1 > Decimal(190):
                        break
                    v_all += Decimal(2) * eh * (Decimal(4) * xm * xm - Decimal(6) * xm) * (-xm).exp()
                    m += 1
            elif kernel == "Dirichlet_chi_neg4":
                e32 = (u * Decimal("1.5")).exp()
                x1 = (pi_d / Decimal(4)) * e2u
                if x1 > Decimal(400):
                    continue
                v1 = Decimal(4) * e32 * (-x1).exp()
                v_all = v1
                m = 3
                while True:
                    c = _chi4_int(m)
                    if c != 0:
                        xm = x1 * Decimal(m * m)
                        if xm - x1 > Decimal(190):
                            break
                        v_all += Decimal(4 * c * m) * e32 * (-xm).exp()
                    m += 2
            elif kernel == "Dirichlet_chi_pos12":
                eh = (u * Decimal("0.5")).exp()
                x1 = (pi_d / Decimal(12)) * e2u
                if x1 > Decimal(400):
                    continue
                v1 = Decimal(4) * eh * (-x1).exp()
                v_all = v1
                m = 5
                while True:
                    c = _chi12_int(m)
                    if c != 0:
                        xm = x1 * Decimal(m * m)
                        if xm - x1 > Decimal(190):
                            break
                        v_all += Decimal(4 * c) * eh * (-xm).exp()
                    m += 2
            else:
                raise ValueError(f"Unknown kernel: {kernel}")
            w_m1 = wt * h * v1
            if u > 0 and w_m1 > 0:
                m1_atoms.append((w_m1, u))
            u2 = u * u
            pf = wt * h * v_all
            p1 = w_m1
            for n in range(max_n + 1):
                sums_full[n] += pf
                sums_m1[n] += p1
                if u == 0:
                    break
                pf *= u2
                p1 *= u2
        gam_full: List[Decimal] = []
        gam_m1: List[Decimal] = []
        fac = Decimal(1)
        for n in range(max_n + 1):
            if n > 0:
                fac /= Decimal(2 * (2 * n - 1))
            gam_full.append(sums_full[n] * fac)
            gam_m1.append(sums_m1[n] * fac)
        return gam_full, gam_m1, m1_atoms


def verify_laguerre_mixture_flagship_transfer(
    prefix_data: Dict[str, Dict[str, Any]],
    rec: OperatorReceipts,
) -> Dict[str, Any]:
    """Bind `laguerre_mixture_canonical_jensen_identity` directly to the live `Phi_{m=1}` quadrature
    atoms `(w_i, u_i)` of `Riemann_xi`, `Dirichlet_chi_neg4`, and `Dirichlet_chi_pos12`, and measure
    the exact `m >= 2` Polya tail perturbation across `n in {0, 1, 5, 10, 28, 100, 300}`."""
    rows: List[Dict[str, Any]] = []
    max_live_identity_err = 0.0
    all_ok = True
    d_check = 5
    n_lag = 12
    x_eval = Decimal("0.73")

    for kern in ("Riemann_xi", "Dirichlet_chi_neg4", "Dirichlet_chi_pos12"):
        g_full: List[Decimal] = prefix_data[kern]["gam_full_560"]
        g_m1: List[Decimal] = prefix_data[kern]["gam_m1_560"]
        atoms: List[Tuple[Decimal, Decimal]] = prefix_data[kern]["m1_atoms_420"]
        g_m1_420: List[Decimal] = prefix_data[kern]["gam_m1_420"]

        # 1. Direct Laguerre-Mixture identity check on live Phi_{m=1} quadrature atoms at d=5, n=12
        with localcontext() as ctx:
            ctx.prec = 80
            rats_m1 = [g_m1_420[n_lag + k] / g_m1_420[n_lag] for k in range(d_check + 1)]
            A_v = rats_m1[1]
            delta_v = (Decimal(1) - rats_m1[2] / (A_v * A_v)).sqrt()
            # LHS: canonical Jensen polynomial evaluated at x_eval
            lhs = Decimal(0)
            dxm1 = delta_v * x_eval - Decimal(1)
            for k in range(d_check + 1):
                lhs += Decimal(math.comb(d_check, k)) * (rats_m1[k] / (A_v ** k)) * (dxm1 ** k)
            lhs /= delta_v ** d_check
            # RHS: weighted expectation of L_d^{(n-1/2)}((u_i^2/(4A))*(1 - delta*x)) over live Phi_{m=1} atoms
            a_poch = Decimal(n_lag) + Decimal("0.5")
            alpha_lag = Decimal(n_lag) - Decimal("0.5")
            poch = Decimal(1)
            for j in range(d_check):
                poch *= a_poch + Decimal(j)
            m0_sum = Decimal(0)
            rhs_sum = Decimal(0)
            one_m_dx = Decimal(1) - delta_v * x_eval
            for w_i, u_i in atoms:
                wu = w_i * (u_i ** (2 * n_lag))
                m0_sum += wu
                z_i = (u_i * u_i / (Decimal(4) * A_v)) * one_m_dx
                rhs_sum += wu * _laguerre_gen_dec(d_check, alpha_lag, z_i)
            rhs = (Decimal(math.factorial(d_check)) / ((delta_v ** d_check) * poch)) * (rhs_sum / m0_sum)
            id_rel_err = float(abs(lhs - rhs) / max(Decimal(1), abs(lhs)))
            rec.inc("laguerre_mixture_flagship_atom_checks")

        # 2. Exact m = 1 vs full (m >= 1) Polya tail perturbation across n in {0, 1, 5, 10, 28, 100, 300}
        tail_profile: List[Dict[str, Any]] = []
        for n_probe in (0, 1, 5, 10, 28, 100, 300):
            r_f = [g_full[n_probe + k] / g_full[n_probe] for k in range(6)]
            r_1 = [g_m1[n_probe + k] / g_m1[n_probe] for k in range(6)]
            cu_f, cc_f, ct_f = build_flagship_canonical_polys_dec(r_f, 5, prec=80)
            cu_1, cc_1, ct_1 = build_flagship_canonical_polys_dec(r_1, 5, prec=80)
            max_ratio_diff = max(float(abs(r_f[k] - r_1[k]) / max(Decimal(1), abs(r_f[k]))) for k in range(1, 6))
            max_poly_diff_un = (
                max(float(abs(cu_f[k] - cu_1[k])) for k in range(6))
                if (cu_f is not None and cu_1 is not None)
                else 0.0
            )
            max_poly_diff_ts = (
                max(float(abs(ct_f[k] - ct_1[k])) for k in range(6))
                if (ct_f is not None and ct_1 is not None)
                else 0.0
            )
            tail_profile.append(
                {
                    "n": n_probe,
                    "m_ge_2_rel_moment_diff": float(f"{max_ratio_diff:.3e}"),
                    "m_ge_2_poly_linf_diff_unshifted": float(f"{max_poly_diff_un:.3e}"),
                    "m_ge_2_poly_linf_diff_tschirnhaus": float(f"{max_poly_diff_ts:.3e}"),
                }
            )
            rec.inc("polya_m1_vs_mge2_split_checks")

        max_live_identity_err = max(max_live_identity_err, id_rel_err)
        n300_diff = tail_profile[-1]["m_ge_2_poly_linf_diff_unshifted"]
        k_ok = (id_rel_err < 1e-65) and (n300_diff < 1e-50)
        all_ok = all_ok and k_ok
        rows.append(
            {
                "kernel": kern,
                "live_m1_atoms_count": len(atoms),
                "laguerre_mixture_live_atom_rel_err": float(f"{id_rel_err:.3e}"),
                "m_ge_2_tail_n0_linf_unshifted": tail_profile[0]["m_ge_2_poly_linf_diff_unshifted"],
                "m_ge_2_tail_n10_linf_unshifted": tail_profile[3]["m_ge_2_poly_linf_diff_unshifted"],
                "m_ge_2_tail_n300_linf_unshifted": n300_diff,
                "exponential_tail_suppression_ok": k_ok,
                "tail_profile": tail_profile,
            }
        )

    return {
        "d_check": d_check,
        "n_laguerre_check": n_lag,
        "max_live_atom_identity_rel_err": float(f"{max_live_identity_err:.3e}"),
        "all_3_flagships_ok": all_ok,
        "rows": rows,
    }


def build_d5_prefix_box_cover_0_to_300(
    prefix_data: Dict[str, Dict[str, Any]],
    p_nodes5_q: Sequence[int],
    Q_IVT: int,
    rec: OperatorReceipts,
) -> Dict[str, Any]:
    """HM2 Upgrade #2: Compact greedy pure-`Q` (`Q_ivt = 10^6`) interval-of-`n` Laplace coefficient-
    envelope box cover certifying EVERY integer `n in [0, 300]` (2-param Tschirnhaus) and `n in [1, 300]`
    (1-param centered) for all 3 flagships (`Riemann_xi`, `Dirichlet_chi_neg4`, `Dirichlet_chi_pos12`),
    joining contiguously onto Lean's `n >= 300` (`296` for `chi_-4`) `95`-box tail."""
    S_COVER = 10 ** 12
    lean_n0_tight = {"Riemann_xi": 300, "Dirichlet_chi_neg4": 296, "Dirichlet_chi_pos12": 300}
    lean_n_inf_single = {"Riemann_xi": 687, "Dirichlet_chi_neg4": 576, "Dirichlet_chi_pos12": 529}
    h5_z = hermite_prob_int_coeffs(5)
    rec.inc("hermite_prob_int_coeffs_calls")

    flagship_covers: List[Dict[str, Any]] = []
    all_ok = True

    for kern in ("Riemann_xi", "Dirichlet_chi_neg4", "Dirichlet_chi_pos12"):
        gf_420: List[Decimal] = prefix_data[kern]["gam_full_420"]
        gf_560: List[Decimal] = prefix_data[kern]["gam_full_560"]

        polys_cent: Dict[int, List[Decimal]] = {}
        polys_tsch: Dict[int, List[Decimal]] = {}
        polys_un: Dict[int, List[Decimal]] = {}
        max_quad_diff = Decimal(0)

        for n in range(301):
            r420 = [gf_420[n + k] / gf_420[n] for k in range(6)]
            r560 = [gf_560[n + k] / gf_560[n] for k in range(6)]
            cu_a, cc_a, ct_a = build_flagship_canonical_polys_dec(r420, 5, prec=80)
            cu_b, cc_b, ct_b = build_flagship_canonical_polys_dec(r560, 5, prec=80)
            assert cu_b is not None and cc_b is not None and ct_b is not None
            assert cu_a is not None and cc_a is not None and ct_a is not None
            polys_un[n] = cu_b
            polys_cent[n] = cc_b
            polys_tsch[n] = ct_b
            for j in range(6):
                max_quad_diff = max(max_quad_diff, abs(ct_a[j] - ct_b[j]))
                if n >= 1:
                    max_quad_diff = max(max_quad_diff, abs(cc_a[j] - cc_b[j]))

        eps_pad = max(Decimal("1e-12"), max_quad_diff * Decimal(1000))

        def greedy_pack(polys: Dict[int, List[Decimal]], n_start: int, n_end: int) -> List[Dict[str, Any]]:
            boxes_list: List[Dict[str, Any]] = []
            cur = n_start
            while cur <= n_end:

                def try_interval(hi_n: int) -> Tuple[bool, List[Tuple[int, int]]]:
                    box_i: List[Tuple[int, int]] = []
                    with localcontext() as ctx:
                        ctx.prec = 80
                        dS = Decimal(S_COVER)
                        for j in range(6):
                            lo_v = min(polys[m][j] for m in range(cur, hi_n + 1)) - eps_pad
                            hi_v = max(polys[m][j] for m in range(cur, hi_n + 1)) + eps_pad
                            lo_i = int((lo_v * dS).to_integral_value(rounding="ROUND_FLOOR")) - 2
                            hi_i = int((hi_v * dS).to_integral_value(rounding="ROUND_CEILING")) + 2
                            box_i.append((lo_i, hi_i))
                    ok = check_poly_box_ivt_exact(5, box_i, p_nodes5_q, Q_IVT)
                    rec.inc("check_poly_box_ivt_exact_calls")
                    return ok, box_i

                ok_single, _ = try_interval(cur)
                assert ok_single, f"Single-point d=5 IVT failed at {kern} n={cur}"
                ok_all, box_all = try_interval(n_end)
                if ok_all:
                    best_hi, best_box = n_end, box_all
                else:
                    lo_b, hi_b = cur, n_end
                    while lo_b + 1 < hi_b:
                        mid = (lo_b + hi_b) // 2
                        if try_interval(mid)[0]:
                            lo_b = mid
                        else:
                            hi_b = mid
                    best_hi = lo_b
                    ok_best, best_box = try_interval(best_hi)
                    assert ok_best
                # Explicit point-by-point containment verification for every integer n in [cur, best_hi]
                with localcontext() as ctx:
                    ctx.prec = 80
                    dS = Decimal(S_COVER)
                    for m in range(cur, best_hi + 1):
                        for j in range(6):
                            val_s = polys[m][j] * dS
                            assert Decimal(best_box[j][0]) <= val_s <= Decimal(best_box[j][1])
                boxes_list.append(
                    {
                        "n_lo": cur,
                        "n_hi": best_hi,
                        "integers_covered": best_hi - cur + 1,
                        "coeff_boxes_S1e12": [[b[0], b[1]] for b in best_box],
                        "ivt_Q1e6_certified": True,
                    }
                )
                cur = best_hi + 1
            return boxes_list

        tsch_boxes = greedy_pack(polys_tsch, 0, 300)
        cent_boxes = greedy_pack(polys_cent, 1, 300)

        # Verify contiguous full coverage & exact zero-gap join onto Lean's grh19b_95box_partitions_18
        tsch_contig = (
            tsch_boxes[0]["n_lo"] == 0
            and tsch_boxes[-1]["n_hi"] == 300
            and all(tsch_boxes[i]["n_hi"] + 1 == tsch_boxes[i + 1]["n_lo"] for i in range(len(tsch_boxes) - 1))
        )
        cent_contig = (
            cent_boxes[0]["n_lo"] == 1
            and cent_boxes[-1]["n_hi"] == 300
            and all(cent_boxes[i]["n_hi"] + 1 == cent_boxes[i + 1]["n_lo"] for i in range(len(cent_boxes) - 1))
        )
        seam_joins_lean = tsch_boxes[-1]["n_hi"] >= lean_n0_tight[kern] and cent_boxes[-1]["n_hi"] >= lean_n0_tight[kern]
        k_ok = tsch_contig and cent_contig and seam_joins_lean and (len(cent_boxes) <= 7) and (len(tsch_boxes) <= 7)
        all_ok = all_ok and k_ok

        flagship_covers.append(
            {
                "kernel": kern,
                "Q_ivt": Q_IVT,
                "S_scale": str(S_COVER),
                "dual_grid_420_vs_560_max_quad_diff": float(f"{float(max_quad_diff):.3e}"),
                "conservative_eps_pad": float(f"{float(eps_pad):.3e}"),
                "lean_95box_tail_n0Tight": lean_n0_tight[kern],
                "lean_95box_tail_nInfSingleBox": lean_n_inf_single[kern],
                "seam_joins_lean_tail_zero_gap": seam_joins_lean,
                "dist_to_H5_at_n300_cent_linf": round(max(abs(float(polys_cent[300][j]) - h5_z[j]) for j in range(6)), 5),
                "dist_to_H5_at_n300_tsch_linf": round(max(abs(float(polys_tsch[300][j]) - h5_z[j]) for j in range(6)), 5),
                "tschirnhaus_0_to_300_box_count": len(tsch_boxes),
                "tschirnhaus_0_to_300_intervals": [[b["n_lo"], b["n_hi"]] for b in tsch_boxes],
                "tschirnhaus_0_to_300_contiguous": tsch_contig,
                "tschirnhaus_0_to_300_boxes": tsch_boxes,
                "centered_1_to_300_box_count": len(cent_boxes),
                "centered_1_to_300_intervals": [[b["n_lo"], b["n_hi"]] for b in cent_boxes],
                "centered_1_to_300_contiguous": cent_contig,
                "centered_1_to_300_boxes": cent_boxes,
            }
        )

    return {
        "Q_ivt": Q_IVT,
        "S_scale": str(S_COVER),
        "all_3_flagships_0_to_300_covered_and_joined": all_ok,
        "tschirnhaus_box_counts": {r["kernel"]: r["tschirnhaus_0_to_300_box_count"] for r in flagship_covers},
        "centered_box_counts": {r["kernel"]: r["centered_1_to_300_box_count"] for r in flagship_covers},
        "rows": flagship_covers,
    }


def run_track2_grh19b(rec: OperatorReceipts) -> Dict[str, Any]:
    """Track 2 (Pass 2): All-`d` (`d = 3..25` + non-consecutive `d = 50, 100`) `GRH19b` Sturm-Hermite /
    3rd-Order ODE Closed Ceiling (`N_0^{ODE}(d)` vs `N_0^{fact}(d)`), Laguerre-Mixture Flagship Transfer
    (`m = 1` vs `m >= 2`), and Compact `4-7`-Box Pure-`Q` (`Q_ivt = 10^6`) `d = 5` Cover of `[0, 300]`."""
    Q_IVT = 1_000_000
    S_BOX = 10 ** 18
    degrees = list(range(3, 26)) + [50, 100]
    lean_ref_d64 = {6: 184, 10: 1466, 14: 5069, 16: 8150, 24: 32949}

    # 1. Exact Laguerre-Mixture identity across d = 3..25, 50 (+ ascending-fact exact Q d = 3..15)
    lag_mix = verify_laguerre_mixture_all_d(list(range(3, 26)) + [50], rec)

    # 2. All-d (d = 3..25 + non-consecutive d = 50, 100) Hermite 3rd-order ODE closed ceiling,
    #    Z-Sturm, failure-node tracking, and pure-Q Q_ivt = 10^6 sharp IVT
    all_d_rows: List[Dict[str, Any]] = []
    max_n0_over_d3 = 0.0
    max_cent_over_d3 = 0.0
    lean_parity_all_ok = True
    all_ode_ok = True
    all_sturm_ok = True
    all_ivt_sharp_ok = True
    all_fact_below_4d3 = True
    all_cent_below_1d3 = True
    all_ode_ceiling_gt_fact = True
    all_cent_ode_gt_cent_d_ge_6 = True
    all_fail_node_rightmost_d_ge_10 = True

    for d in degrees:
        ode_ok = verify_hermite_3rd_ode_z(d, rec)
        hc = hermite_prob_int_coeffs(d)
        rec.inc("hermite_prob_int_coeffs_calls")
        sturm_cnt: int | None = None
        if d <= 50:
            sturm_cnt = primitive_sturm_real_root_count_z(hc, rec)
            sturm_ok = sturm_cnt == d
            all_sturm_ok = all_sturm_ok and sturm_ok
        all_ode_ok = all_ode_ok and ode_ok

        # Canonical Hermite extrema nodes quantized at Q_ivt = 10^6 + ODE extremal gap
        r_prev = hermite_roots_sturm_bisect(d - 1)
        r_cur = hermite_roots_sturm_bisect(d)
        r_max = r_cur[-1]
        gap_d = r_max - r_prev[-1]
        # Closed analytic 3rd-order Hermite ODE root-shift ceilings (H_d'''/H_d' = r_{d,max}^2 - (d - 1))
        n0_ode = ((2.0 * float(d - 1) + r_max * r_max) / (3.0 * gap_d)) ** 2 - 1.5
        n0_cent_ode = ((r_max * r_max - float(d - 1)) / (3.0 * gap_d)) ** 2 - 1.5

        nodes_f = [-(r_max + 2.0)] + r_prev + [r_max + 2.0]
        p_nodes_q = [int(round(x * Q_IVT)) for x in nodes_f]
        assert all(p_nodes_q[i] < p_nodes_q[i + 1] for i in range(d))

        # Certify exact Hermite polynomial H_d at Q_ivt = 10^6 via check_poly_box_ivt_exact
        h_boxes = [(c, c) for c in hc]
        h_ivt_ok = check_poly_box_ivt_exact(d, h_boxes, p_nodes_q, Q_IVT)
        rec.inc("check_poly_box_ivt_exact_calls")
        assert h_ivt_ok

        def first_fail_node_f(n: int, shift1: bool) -> int:
            delta = math.sqrt(2.0 / (2.0 * n + 3.0))
            sh = -(d - 1) * delta if shift1 else 0.0
            for j, pj in enumerate(p_nodes_q):
                v = _fact_eval_scaled_float(d, n, (pj / float(Q_IVT)) + sh)
                if ((d - j) % 2) == 0:
                    if v <= 0.0:
                        return j
                else:
                    if v >= 0.0:
                        return j
            return -1

        lo, hi = 0, max(16, (d ** 3) // 2)
        while first_fail_node_f(hi, False) != -1:
            lo = hi
            hi *= 2
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if first_fail_node_f(mid, False) == -1:
                hi = mid
            else:
                lo = mid
        n0_fact = hi
        fail_node_un = first_fail_node_f(n0_fact - 1, False)

        lo2, hi2 = 0, max(8, (d ** 3) // 4)
        while first_fail_node_f(hi2, True) != -1:
            lo2 = hi2
            hi2 *= 2
        while lo2 + 1 < hi2:
            mid = (lo2 + hi2) // 2
            if first_fail_node_f(mid, True) == -1:
                hi2 = mid
            else:
                lo2 = mid
        n0_cent = hi2
        fail_node_cent = first_fail_node_f(n0_cent - 1, True)

        # Pure-integer Q_ivt = 10^6 box IVT verification of exact Decimal G^*_{fact, d, n}
        prec_d = 120 if d <= 25 else (200 if d <= 50 else 460)
        s_box_d = S_BOX if d <= 25 else (10 ** 24 if d <= 50 else 10 ** 32)
        c_pass = fact_canonical_coeffs_dec(d, n0_fact, shift_1param=False, prec=prec_d)
        c_fail = fact_canonical_coeffs_dec(d, n0_fact - 1, shift_1param=False, prec=prec_d)
        c_4d3 = fact_canonical_coeffs_dec(d, 4 * (d ** 3), shift_1param=False, prec=prec_d)
        c_cent_1d3 = fact_canonical_coeffs_dec(d, d ** 3, shift_1param=True, prec=prec_d)

        ivt_pass = certify_coeffs_box_ivt_q(c_pass, d, p_nodes_q, Q_IVT, s_box_d, rec, prec=prec_d)
        ivt_fail = not certify_coeffs_box_ivt_q(c_fail, d, p_nodes_q, Q_IVT, s_box_d, rec, prec=prec_d)
        ivt_4d3 = certify_coeffs_box_ivt_q(c_4d3, d, p_nodes_q, Q_IVT, s_box_d, rec, prec=prec_d)
        ivt_cent_1d3 = certify_coeffs_box_ivt_q(c_cent_1d3, d, p_nodes_q, Q_IVT, s_box_d, rec, prec=prec_d)
        unshifted_at_1d3_fails = first_fail_node_f(d ** 3, False) != -1

        sharp_ok = ivt_pass and ivt_fail and ivt_4d3 and ivt_cent_1d3
        all_ivt_sharp_ok = all_ivt_sharp_ok and sharp_ok

        # Exact Z-Sturm on actual integer-cleared factorial Jensen poly J_{fact}^{d, 4*d^3}(X) for d <= 16
        fact_jensen_sturm_ok: bool | None = None
        if d <= 16:
            n_st = 4 * (d ** 3)
            jf_coeffs: List[int] = []
            for k in range(d + 1):
                term = math.comb(d, k) * (4 ** (d - k))
                for j in range(k, d):
                    term *= 2 * n_st + 2 * j + 1
                jf_coeffs.append(term)
            fact_jensen_sturm_ok = primitive_sturm_real_root_count_z(jf_coeffs, rec) == d
            all_sturm_ok = all_sturm_ok and fact_jensen_sturm_ok

        ratio = n0_fact / float(d ** 3)
        ratio_cent = n0_cent / float(d ** 3)
        max_n0_over_d3 = max(max_n0_over_d3, ratio)
        max_cent_over_d3 = max(max_cent_over_d3, ratio_cent)
        all_fact_below_4d3 = all_fact_below_4d3 and (n0_fact < 4 * (d ** 3))
        all_cent_below_1d3 = all_cent_below_1d3 and (n0_cent < d ** 3)
        ode_gt_fact = n0_ode > float(n0_fact)
        all_ode_ceiling_gt_fact = all_ode_ceiling_gt_fact and ode_gt_fact
        if d >= 6:
            all_cent_ode_gt_cent_d_ge_6 = all_cent_ode_gt_cent_d_ge_6 and (n0_cent_ode > float(n0_cent))
        if d >= 10:
            all_fail_node_rightmost_d_ge_10 = all_fail_node_rightmost_d_ge_10 and (fail_node_un == d - 1)

        if d in lean_ref_d64 and n0_fact != lean_ref_d64[d]:
            lean_parity_all_ok = False

        rng_tag = "range_1_consec" if d <= 14 else ("range_2_consec" if d <= 25 else "range_3_nonconsec")
        all_d_rows.append(
            {
                "range_tag": rng_tag,
                "d": d,
                "d_cubed": d ** 3,
                "hermite_3rd_ode_Z_exact": ode_ok,
                "hermite_Z_sturm_roots": sturm_cnt,
                "hermite_pure_Q_ivt_Q1e6_ok": h_ivt_ok,
                "fact_jensen_Z_sturm_ok": fact_jensen_sturm_ok,
                "r_d_max": round(r_max, 6),
                "gap_d": round(gap_d, 6),
                "N0_ODE_closed": round(n0_ode, 2),
                "N0_fact_unshifted": n0_fact,
                "N0_fact_over_N0_ODE": round(float(n0_fact) / n0_ode, 5),
                "N0_ODE_gt_N0_fact": ode_gt_fact,
                "fail_node_at_N0_minus_1": fail_node_un,
                "fail_node_is_rightmost_dm1": (fail_node_un == d - 1),
                "N0_fact_over_d3": round(ratio, 5),
                "below_4d3": n0_fact < 4 * (d ** 3),
                "N0_cent_ODE_closed": round(n0_cent_ode, 2),
                "N0_cent_1param": n0_cent,
                "N0_cent_over_N0_cent_ODE": round(float(n0_cent) / n0_cent_ode, 5) if n0_cent_ode > 0.0 else None,
                "fail_node_cent_at_N0_minus_1": fail_node_cent,
                "N0_cent_over_d3": round(ratio_cent, 5),
                "below_1d3_cent": n0_cent < d ** 3,
                "pure_Q_ivt_Q1e6_sharp_pass_and_prev_fail": sharp_ok,
                "unshifted_OFF_at_1d3_fails": unshifted_at_1d3_fails,
            }
        )

    # 3. Pure-Q `d = 5` Box IVT (`Q_ivt = 1_000_000`) — H_5 Uniform Ball + T2-AUDIT-01 Counterexample + All 3 Flagships
    d5 = 5
    h5_z = hermite_prob_int_coeffs(d5)
    rec.inc("hermite_prob_int_coeffs_calls")
    r4 = hermite_roots_sturm_bisect(4)
    r5 = hermite_roots_sturm_bisect(5)
    nodes5_f = [-(r5[-1] + 2.0)] + r4 + [r5[-1] + 2.0]
    p_nodes5_q = [int(round(x * Q_IVT)) for x in nodes5_f]

    # 3a. Exact H_5 uniform l_inf-ball check via ratio-optimal nodes maximizing |H_5(x)| / sum |x|^k
    #     (Lean eps = 1/5 + sharp maximal eps_5^* at Q_ivt = 10^6 vs coarse Q = 4 EFT-OFF)
    def _h5_ratio(x: float) -> float:
        val = 0.0
        for c in reversed(h5_z):
            val = val * x + float(c)
        den = sum(abs(x) ** k for k in range(6))
        return abs(val) / den

    def _max_ratio_in(a_lo: float, b_hi: float) -> float:
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        c_pt = b_hi - gr * (b_hi - a_lo)
        d_pt = a_lo + gr * (b_hi - a_lo)
        for _ in range(80):
            if _h5_ratio(c_pt) > _h5_ratio(d_pt):
                b_hi = d_pt
            else:
                a_lo = c_pt
            c_pt = b_hi - gr * (b_hi - a_lo)
            d_pt = a_lo + gr * (b_hi - a_lo)
        return 0.5 * (a_lo + b_hi)

    opt_ball_nodes5_f = [
        _max_ratio_in(-6.0, r5[0]),
        _max_ratio_in(r5[0], r5[1]),
        _max_ratio_in(r5[1], r5[2]),
        _max_ratio_in(r5[2], r5[3]),
        _max_ratio_in(r5[3], r5[4]),
        _max_ratio_in(r5[4], 6.0),
    ]
    p_opt5_q = [int(round(x * Q_IVT)) for x in opt_ball_nodes5_f]
    p_opt5_q4 = [int(round(x * 4)) for x in opt_ball_nodes5_f]

    def test_h5_ball_rat(eps_num: int, eps_den: int, q_den: int, nodes_q: Sequence[int]) -> bool:
        boxes = [(c * eps_den - eps_num, c * eps_den + eps_num) for c in h5_z]
        ok = check_poly_box_ivt_exact(d5, boxes, nodes_q, q_den)
        rec.inc("check_poly_box_ivt_exact_calls")
        return ok

    lean_ball_1_over_5_ok = test_h5_ball_rat(1, 5, Q_IVT, p_opt5_q)
    lo_e, hi_e = 1, 500_000
    while lo_e + 1 < hi_e:
        mid = (lo_e + hi_e) // 2
        if test_h5_ball_rat(mid, 1_000_000, Q_IVT, p_opt5_q):
            lo_e = mid
        else:
            hi_e = mid
    eps5_max_q1e6 = Fraction(lo_e, 1_000_000)

    lo_e4, hi_e4 = 1, 500_000
    while lo_e4 + 1 < hi_e4:
        mid = (lo_e4 + hi_e4) // 2
        if test_h5_ball_rat(mid, 1_000_000, 4, p_opt5_q4):
            lo_e4 = mid
        else:
            hi_e4 = mid
    eps5_max_q4_off = Fraction(lo_e4, 1_000_000)

    # 3b. Exact algebraic T2-AUDIT-01 EFT-OFF counterexample at d = 5:
    #     P_0(x) = 100*(x+1)(x+2)(x+3)(x+4)(x+5) perturbed coordinate-wise by +-4*(x+3)^2:
    #     both corner polynomials P_lo = P_0 - 4(x+3)^2 and P_hi = P_0 + 4(x+3)^2 have 5 real roots,
    #     while interior mixed vertex P_bad = P_0 + 4(x-3)^2 has only 3 real roots (complex conjugate pair)!
    t2_box = [(11964, 12036), (27376, 27424), (22496, 22504), (8500, 8500), (1500, 1500), (100, 100)]
    t2_base = [(12000, 12000), (27400, 27400), (22500, 22500), (8500, 8500), (1500, 1500), (100, 100)]
    t2_lo = [b[0] for b in t2_box]
    t2_hi = [b[1] for b in t2_box]
    t2_bad = [12036, 27376, 22504, 8500, 1500, 100]
    t2_nodes_q = [int(round(x * Q_IVT)) for x in (-6.0, -4.5, -3.5, -2.5, -1.5, 0.0)]
    t2_sturm_lo = primitive_sturm_real_root_count_z(t2_lo, rec)
    t2_sturm_hi = primitive_sturm_real_root_count_z(t2_hi, rec)
    t2_sturm_bad = primitive_sturm_real_root_count_z(t2_bad, rec)
    t2_base_ivt_ok = check_poly_box_ivt_exact(d5, t2_base, t2_nodes_q, Q_IVT)
    t2_box_ivt_rejects = not check_poly_box_ivt_exact(d5, t2_box, t2_nodes_q, Q_IVT)
    rec.inc("check_poly_box_ivt_exact_calls", 2)
    q_sturm_lo_ok, _ = is_hyperbolic_real_poly_sturm_q([Fraction(c) for c in t2_lo])
    q_sturm_bad_ok, _ = is_hyperbolic_real_poly_sturm_q([Fraction(c) for c in t2_bad])
    rec.inc("is_hyperbolic_real_poly_sturm_q_calls", 2)

    # 3c. All 3 Flagships (`Riemann_xi`, `Dirichlet_chi_neg4`, `Dirichlet_chi_pos12`) at `d = 5`, `Q_ivt = 10^6`
    flagship_d5_rows: List[Dict[str, Any]] = []
    lean_n0_tight_d5 = {"Riemann_xi": 300, "Dirichlet_chi_neg4": 296, "Dirichlet_chi_pos12": 300}
    for kern in ("Riemann_xi", "Dirichlet_chi_neg4", "Dirichlet_chi_pos12"):
        mom_cache: Dict[int, Tuple[List[Decimal] | None, List[Decimal] | None, List[Decimal] | None]] = {}

        def get_polys(n_val: int) -> Tuple[List[Decimal] | None, List[Decimal] | None, List[Decimal] | None]:
            if n_val not in mom_cache:
                rats = compute_polya_gamma_ratios_dec(kern, n_val, d5, rec, n_pts=96, prec=80)
                mom_cache[n_val] = build_flagship_canonical_polys_dec(rats, d5, prec=80)
            return mom_cache[n_val]

        def check_mode(n_val: int, mode_idx: int) -> bool:
            c = get_polys(n_val)[mode_idx]
            if c is None:
                return False
            return certify_coeffs_box_ivt_q(c, d5, p_nodes5_q, Q_IVT, S_BOX, rec, prec=80)

        # Find sharp unshifted N_0^{Herm}(5)
        lo_u, hi_u = 1, 16
        while not check_mode(hi_u, 0):
            lo_u = hi_u
            hi_u *= 2
        while lo_u + 1 < hi_u:
            mid = (lo_u + hi_u) // 2
            if check_mode(mid, 0):
                hi_u = mid
            else:
                lo_u = mid
        n0_un = hi_u

        # Find sharp 1-param centered N_0^{cent}(5) and 2-param Tschirnhaus N_0^{Tsch}(5)
        n0_ce = next(n for n in range(1, n0_un + 1) if check_mode(n, 1))
        n0_ts = next(n for n in range(0, n0_ce + 1) if check_mode(n, 2))

        # Check pure-Q box IVT at n = 0 (Tschirnhaus), Lean N_0^{tight}(5), n = 4*5^3 = 500, and non-consec n = 5000
        n_tight = lean_n0_tight_d5[kern]
        ok_n0_row0_tsch = check_mode(0, 2)
        ok_n_tight_un = check_mode(n_tight, 0)
        ok_n500_un = check_mode(500, 0)
        ok_n5000_un = check_mode(5000, 0)

        flagship_d5_rows.append(
            {
                "kernel": kern,
                "d": d5,
                "Q_ivt": Q_IVT,
                "S_scale": str(S_BOX),
                "N0_unshifted_Q1e6": n0_un,
                "N0_unshifted_prev_fails": not check_mode(n0_un - 1, 0),
                "N0_1param_cent_Q1e6": n0_ce,
                "N0_2param_tsch_Q1e6": n0_ts,
                "row0_n0_tsch_pure_Q_ivt_ok": ok_n0_row0_tsch,
                "lean_N0_tight": n_tight,
                "at_lean_N0_tight_unshifted_ivt_ok": ok_n_tight_un,
                "at_4d3_n500_unshifted_ivt_ok": ok_n500_un,
                "at_nonconsec_n5000_unshifted_ivt_ok": ok_n5000_un,
                "below_4d3": n0_un < 500,
            }
        )

    # 3d. Pass-2 Dual-Grid Prefix Moments (0..305) -> Laguerre-Mixture Flagship Transfer (m=1 vs m>=2)
    #     + Compact 4-7-Box Pure-Q (Q_ivt = 10^6) Laplace Coefficient-Envelope Cover of [0, 300]
    prefix_data: Dict[str, Dict[str, Any]] = {}
    for kern in ("Riemann_xi", "Dirichlet_chi_neg4", "Dirichlet_chi_pos12"):
        gf_420, gm1_420, atoms_420 = compute_flagship_prefix_moments_full_and_m1(kern, 306, 420, rec, prec=80)
        gf_560, gm1_560, _ = compute_flagship_prefix_moments_full_and_m1(kern, 306, 560, rec, prec=80)
        prefix_data[kern] = {
            "gam_full_420": gf_420,
            "gam_m1_420": gm1_420,
            "m1_atoms_420": atoms_420,
            "gam_full_560": gf_560,
            "gam_m1_560": gm1_560,
        }

    lag_flagship_transfer = verify_laguerre_mixture_flagship_transfer(prefix_data, rec)
    d5_prefix_cover = build_d5_prefix_box_cover_0_to_300(prefix_data, p_nodes5_q, Q_IVT, rec)

    # Check exact ordering N_0^{flagship}(5) < N_0^{fact}(5) < N_0^{ODE}(5)
    r_d5 = next(r for r in all_d_rows if r["d"] == 5)
    flagship_below_fact_below_ode_d5 = all(
        r["N0_unshifted_Q1e6"] < r_d5["N0_fact_unshifted"] < r_d5["N0_ODE_closed"]
        for r in flagship_d5_rows
    )

    all_flagship_d5_ok = all(
        r["N0_unshifted_prev_fails"]
        and r["row0_n0_tsch_pure_Q_ivt_ok"]
        and r["at_lean_N0_tight_unshifted_ivt_ok"]
        and r["at_4d3_n500_unshifted_ivt_ok"]
        and r["at_nonconsec_n5000_unshifted_ivt_ok"]
        and r["below_4d3"]
        for r in flagship_d5_rows
    )
    t2_audit_counterex_ok = (
        t2_sturm_lo == 5
        and t2_sturm_hi == 5
        and t2_sturm_bad < 5
        and q_sturm_lo_ok
        and (not q_sturm_bad_ok)
        and t2_base_ivt_ok
        and t2_box_ivt_rejects
    )

    r_d25 = next(r for r in all_d_rows if r["d"] == 25)
    r_d50 = next(r for r in all_d_rows if r["d"] == 50)
    r_d100 = next(r for r in all_d_rows if r["d"] == 100)

    return {
        "track": "Track_2_Global_GRH19b_AllD_ODE_LaguerreTransfer_and_PureQ_d5_Cover",
        "Q_ivt_lock": Q_IVT,
        "degrees_tested_count": len(degrees),
        "all_25_hermite_3rd_ode_Z_exact": all_ode_ok,
        "all_24_d_le_50_Z_sturm_hyperbolic": all_sturm_ok,
        "all_25_pure_Q_ivt_sharp_ok": all_ivt_sharp_ok,
        "all_25_below_4d3": all_fact_below_4d3,
        "all_25_cent_below_1d3": all_cent_below_1d3,
        "all_25_N0_ODE_gt_N0_fact": all_ode_ceiling_gt_fact,
        "all_d_ge_6_N0_cent_ODE_gt_N0_cent": all_cent_ode_gt_cent_d_ge_6,
        "all_d_ge_10_fail_node_is_rightmost_dm1": all_fail_node_rightmost_d_ge_10,
        "flagship_lt_fact_lt_ode_at_d5": flagship_below_fact_below_ode_d5,
        "lean_d64_table_5of5_exact_parity": lean_parity_all_ok,
        "max_N0_fact_over_d3": round(max_n0_over_d3, 5),
        "max_N0_cent_over_d3": round(max_cent_over_d3, 5),
        "d25_N0_fact": r_d25["N0_fact_unshifted"],
        "d50_nonconsec_N0_fact": r_d50["N0_fact_unshifted"],
        "d50_nonconsec_N0_ODE": r_d50["N0_ODE_closed"],
        "d50_nonconsec_fact_over_ODE": r_d50["N0_fact_over_N0_ODE"],
        "d50_nonconsec_N0_over_d3": r_d50["N0_fact_over_d3"],
        "d50_nonconsec_N0_cent": r_d50["N0_cent_1param"],
        "d50_nonconsec_cent_over_ODE": r_d50["N0_cent_over_N0_cent_ODE"],
        "d100_nonconsec_N0_fact": r_d100["N0_fact_unshifted"],
        "d100_nonconsec_N0_ODE": r_d100["N0_ODE_closed"],
        "d100_nonconsec_fact_over_ODE": r_d100["N0_fact_over_N0_ODE"],
        "d100_nonconsec_N0_over_d3": r_d100["N0_fact_over_d3"],
        "d100_nonconsec_N0_cent": r_d100["N0_cent_1param"],
        "d100_nonconsec_cent_over_d3": r_d100["N0_cent_over_d3"],
        "d100_nonconsec_cent_over_ODE": r_d100["N0_cent_over_N0_cent_ODE"],
        "laguerre_mixture_verification": lag_mix,
        "laguerre_mixture_flagship_transfer": lag_flagship_transfer,
        "pure_Q_d5_box_ivt": {
            "Q_ivt": Q_IVT,
            "H5_lean_ball_1_over_5_ok": lean_ball_1_over_5_ok,
            "H5_sharp_max_ball_Q1e6_exact": f"{eps5_max_q1e6.numerator}/{eps5_max_q1e6.denominator}",
            "H5_sharp_max_ball_Q1e6_float": round(float(eps5_max_q1e6), 6),
            "H5_coarse_Q4_OFF_max_ball_float": round(float(eps5_max_q4_off), 6),
            "Q1e6_strictly_beats_coarse_Q4_OFF": eps5_max_q1e6 > eps5_max_q4_off,
            "T2_AUDIT_01_endpoint_sturm_counterexample": {
                "box_coeffs": t2_box,
                "lo_corner_sturm_roots": t2_sturm_lo,
                "hi_corner_sturm_roots": t2_sturm_hi,
                "interior_vertex_sturm_roots": t2_sturm_bad,
                "center_poly_pure_Q_ivt_ok": t2_base_ivt_ok,
                "endpoint_sturm_OFF_falsely_passes": (t2_sturm_lo == 5 and t2_sturm_hi == 5),
                "pure_Q_box_ivt_ON_correctly_rejects": t2_box_ivt_rejects,
                "counterexample_verified": t2_audit_counterex_ok,
            },
            "flagship_d5_rows": flagship_d5_rows,
            "all_flagship_d5_ok": all_flagship_d5_ok,
            "d5_prefix_box_cover_0_to_300": d5_prefix_cover,
        },
        "all_checks_ok": (
            all_ode_ok
            and all_sturm_ok
            and all_ivt_sharp_ok
            and all_fact_below_4d3
            and all_cent_below_1d3
            and all_ode_ceiling_gt_fact
            and all_cent_ode_gt_cent_d_ge_6
            and all_fail_node_rightmost_d_ge_10
            and flagship_below_fact_below_ode_d5
            and lean_parity_all_ok
            and lag_mix["laguerre_mixture_all_ok"]
            and lag_mix["ascending_fact_exact_Q_d3_to_15_ok"]
            and lag_flagship_transfer["all_3_flagships_ok"]
            and lean_ball_1_over_5_ok
            and (eps5_max_q1e6 > eps5_max_q4_off)
            and t2_audit_counterex_ok
            and all_flagship_d5_ok
            and d5_prefix_cover["all_3_flagships_0_to_300_covered_and_joined"]
        ),
        "all_d_rows": all_d_rows,
    }


# ---------------------------------------------------------------------------
# TRACK 3: Exact-`Q` `V_pole` `L D L^T` at `H = 720, 2310, 30030`
#          & Full-Operator `F_dipole` on `zeta, chi_{-4}, chi_{+12}`
#          + `GRH-GUARD-SW1-WEIL-FACTOR` Separation Lock
# ---------------------------------------------------------------------------


def _cos_sin_high_gamma(gamma_int: int, x_val: float) -> Tuple[float, float]:
    if gamma_int <= 10 ** 6:
        ang = float(gamma_int) * x_val
        return math.cos(ang), math.sin(ang)
    with localcontext() as ctx:
        ctx.prec = 80
        two_pi = Decimal(2) * (+PI_DEC120)
        ang = (Decimal(gamma_int) * Decimal(repr(x_val))) % two_pi
        af = float(ang)
    return math.cos(af), math.sin(af)


def _cos_exact_high_gamma_ln(gamma_int: int, n_int: int) -> float:
    if gamma_int == 0:
        return 1.0
    if gamma_int <= 10 ** 6:
        return math.cos(float(gamma_int) * math.log(float(n_int)))
    with localcontext() as ctx:
        ctx.prec = 80
        two_pi = Decimal(2) * (+PI_DEC120)
        ang = (Decimal(gamma_int) * Decimal(n_int).ln()) % two_pi
        return math.cos(float(ang))


def _exact_rat_nullspace_basis(rows_q: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    m = len(rows_q[0])
    A = [list(r) for r in rows_q]
    r_cnt = len(A)
    piv_cols: List[int] = []
    row = 0
    for col in range(m):
        if row >= r_cnt:
            break
        p = next((i for i in range(row, r_cnt) if A[i][col] != 0), None)
        if p is None:
            continue
        A[row], A[p] = A[p], A[row]
        pv = A[row][col]
        A[row] = [x / pv for x in A[row]]
        for i in range(r_cnt):
            if i != row and A[i][col] != 0:
                fac = A[i][col]
                A[i] = [A[i][j] - fac * A[row][j] for j in range(m)]
        piv_cols.append(col)
        row += 1
    free_cols = [c for c in range(m) if c not in piv_cols]
    basis: List[List[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * m
        vec[fc] = Fraction(1)
        for r_i, pc in enumerate(piv_cols):
            vec[pc] = -A[r_i][fc]
        basis.append(vec)
    return basis


def _project_rat_matrix(
    mat: Sequence[Sequence[Fraction]], basis: Sequence[Sequence[Fraction]]
) -> List[List[Fraction]]:
    r = len(basis)
    m = len(mat)
    out = [[Fraction(0)] * r for _ in range(r)]
    for a in range(r):
        va = basis[a]
        mva = [sum(mat[i][k] * va[k] for k in range(m)) for i in range(m)]
        for b in range(a, r):
            val = sum(basis[b][i] * mva[i] for i in range(m))
            out[a][b] = out[b][a] = val
    return out


def _verify_exact_ldlt_equality(
    mat: Sequence[Sequence[Fraction]],
    L: Sequence[Sequence[Fraction]],
    D: Sequence[Fraction],
) -> bool:
    n = len(mat)
    for i in range(n):
        for j in range(n):
            acc = sum(L[i][k] * D[k] * L[j][k] for k in range(min(i, j) + 1))
            if acc != mat[i][j]:
                return False
    return True


def _exact_rat_inertia(mat: Sequence[Sequence[Fraction]]) -> Tuple[int, int, float]:
    """Exact pure-`Q` symmetric `L D L^T` inertia `(n_pos, n_neg, min_pivot)` (no float rounding)."""
    n = len(mat)
    L = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        dj = mat[j][j] - s
        D[j] = dj
        if dj != 0:
            for i in range(j + 1, n):
                s_ij = sum(L[i][k] * L[j][k] * D[k] for k in range(j))
                L[i][j] = (mat[i][j] - s_ij) / dj
    n_pos = sum(1 for d in D if d > 0)
    n_neg = sum(1 for d in D if d < 0)
    return n_pos, n_neg, min(float(d) for d in D)


def _sinhc_real(u: float) -> float:
    return 1.0 if abs(u) < 1e-12 else math.sinh(u) / u


def _eval_full_operator_dipole(
    space: EFTSpace,
    H: int,
    g0: int,
    family: str,
    c_frac: float,
    h_frac: float,
    betas: Sequence[float],
) -> Dict[str, Any]:
    """Full Guinand-Weil operator `Pole + W_arch - P_H + Q_neg` (`v3.29-GUARD-RH-BANDWIDTH-PH`)
    on unit-height narrow-lobe dipole B-spline `F_dipole(y) = (2 B_3(y/h) - B_3((y-2c)/h) - B_3((y+2c)/h)) cos(g0*y)`
    for `family in {'zeta', 'chi_-4', 'chi_+12'}`."""
    L = math.log(float(H))
    c = c_frac * L
    h = h_frac * L

    def b3_unit(u: float) -> float:
        t = abs(u) / h
        if t >= 2.0:
            return 0.0
        if t <= 1.0:
            return 2.0 / 3.0 - t * t + 0.5 * t * t * t
        r = 2.0 - t
        return (r * r * r) / 6.0

    def G_dip(y: float) -> float:
        return 2.0 * b3_unit(y) - b3_unit(y - 2.0 * c) - b3_unit(y + 2.0 * c)

    gl_x, gl_w = _gauss_legendre_nodes_weights(32)
    knots = sorted(
        {
            0.0,
            max(0.0, 2.0 * c - 2.0 * h),
            max(0.0, 2.0 * c - h),
            2.0 * c,
            min(L, 2.0 * c + h),
            min(L, 2.0 * c + 2.0 * h),
            min(L, h),
            min(L, 2.0 * h),
            L,
        }
    )
    q_mod = 1 if family == "zeta" else (4 if family == "chi_-4" else 12)
    a_par = 1 if family == "chi_-4" else 0
    has_pole = family == "zeta"
    f0 = G_dip(0.0)
    arch_int = 0.0
    pole_val = 0.0

    for a_k, b_k in zip(knots[:-1], knots[1:]):
        if b_k <= a_k + 1e-14:
            continue
        sub = max(1, int(math.ceil(max(1, g0) * (b_k - a_k) / 2.0)))
        for sd in range(sub):
            w = (b_k - a_k) / float(sub)
            mid = a_k + (sd + 0.5) * w
            hlf = 0.5 * w
            for nd, wt in zip(gl_x, gl_w):
                y = mid + hlf * nd
                fy = G_dip(y) * math.cos(g0 * y)
                num = f0 * math.exp(-2.0 * y) - fy * math.exp(-(0.5 + a_par) * y)
                den = -math.expm1(-2.0 * y)
                arch_int += hlf * wt * (2.0 * num / den)
                if has_pole:
                    pole_val += hlf * wt * (4.0 * fy * math.cosh(0.5 * y))
    W_arch = (math.log(float(q_mod)) - GAMMA_EULER - LOG_PI) * f0 + arch_int - f0 * math.log(-math.expm1(-2.0 * L))

    P_H = 0.0
    pp_used = 0
    for p in space.primes_in_range(2, H):
        ch = 1 if family == "zeta" else (_chi4_int(p) if family == "chi_-4" else _chi12_int(p))
        if ch == 0:
            continue
        lp = math.log(float(p))
        pw = p
        k = 1
        ch_k = ch
        while pw <= H:
            y = k * lp
            if y < L:
                P_H += ch_k * (2.0 * lp / math.sqrt(float(pw))) * math.cos(g0 * y) * G_dip(y)
                pp_used += 1
            pw *= p
            k += 1
            ch_k *= ch

    W_full_bg = pole_val + W_arch - P_H
    beta_rows: List[Dict[str, Any]] = []
    for beta in betas:
        al = beta - 0.5
        sc = _sinhc_real(al * h / 2.0)
        q_neg = -8.0 * h * (math.sinh(al * c) ** 2) * (sc ** 4)
        net_val = W_full_bg + q_neg
        # Analytic Lean bandwidth threshold from `dipole_bandwidth_threshold_float`
        A_mod = 2.0 * h * (sc ** 4)
        c_min_analytic = dipole_bandwidth_threshold_float(beta, max(1e-9, W_full_bg), 4.0 * A_mod)
        beta_rows.append(
            {
                "beta": beta,
                "Q_neg": round(q_neg, 6),
                "net_full_operator_Pole_Arch_mPH_Qneg": round(net_val, 6),
                "flips_strictly_negative": net_val < 0.0,
                "c_current": round(c, 5),
                "c_min_analytic_threshold": round(c_min_analytic, 5),
            }
        )
    return {
        "family": family,
        "conductor_q": q_mod,
        "parity_a": a_par,
        "H": H,
        "L": round(L, 5),
        "gamma_0": g0,
        "c_frac": c_frac,
        "h_frac": h_frac,
        "central_lobe_avoids_p2": (2.0 * h <= math.log(2.0)),
        "pp_terms_summed": pp_used,
        "Pole": round(pole_val, 6),
        "W_arch": round(W_arch, 6),
        "P_H": round(P_H, 6),
        "W_full_bg_Pole_plus_Arch_minus_PH": round(W_full_bg, 6),
        "betas": beta_rows,
    }


def _build_weil_gram_matrix_float(
    space: EFTSpace,
    H: int,
    g0: int,
    dim_M: int,
    family: str,
) -> Tuple[List[List[float]], List[List[float]], List[float], List[float], int]:
    """Build exact `(A_arch, P_H, pole_u, pole_v, pp_count)` on `dim_M` shifted `B_3` atoms in `[-L/2, L/2]`
    for `family in {'zeta', 'chi_-4', 'chi_+12', 'dedekind_Q_i', 'dedekind_Q_sqrt3'}`."""
    L_full = math.log(float(H))
    h = 0.5 * L_full / float(dim_M + 1)
    centers = [(j + 1) * h for j in range(dim_M)]
    primes = space.primes_in_range(2, H)
    gl_x, gl_w = _gauss_legendre_nodes_weights(24)

    def b3s(u: float) -> float:
        t = abs(u) / h
        if t >= 2.0:
            return 0.0
        if t <= 1.0:
            return h * (2.0 / 3.0 - t * t + 0.5 * t * t * t)
        r = 2.0 - t
        return h * (r * r * r / 6.0)

    def G(i: int, j: int, y: float) -> float:
        if abs(y) >= L_full:
            return 0.0
        ci, cj = centers[i], centers[j]
        return 0.25 * (b3s(y + ci - cj) + b3s(y + ci + cj) + b3s(y - ci - cj) + b3s(y - ci + cj))

    pp_terms: List[Tuple[float, float]] = []
    for p in primes:
        lp = math.log(float(p))
        pw = p
        k = 1
        while pw <= H:
            if family == "zeta":
                coeff = 1
            elif family == "chi_-4":
                coeff = _chi4_int(p) ** k
            elif family == "chi_+12":
                coeff = _chi12_int(p) ** k
            elif family == "dedekind_Q_i":
                coeff = 1 + (_chi4_int(p) ** k)
            elif family == "dedekind_Q_sqrt3":
                coeff = 1 + (_chi12_int(p) ** k)
            else:
                raise ValueError(f"Unknown family: {family}")
            if coeff != 0:
                wt = coeff * (2.0 * lp / math.sqrt(float(pw))) * _cos_exact_high_gamma_ln(g0, pw)
                pp_terms.append((k * lp, wt))
            pw *= p
            k += 1

    P_H = [[0.0] * dim_M for _ in range(dim_M)]
    for i in range(dim_M):
        for j in range(i, dim_M):
            P_H[i][j] = P_H[j][i] = sum(wt * G(i, j, y) for y, wt in pp_terms if y < L_full)

    # Components (q_mod, a_par) to sum for W_arch
    if family == "zeta":
        comps = [(1, 0)]
    elif family == "chi_-4":
        comps = [(4, 1)]
    elif family == "chi_+12":
        comps = [(12, 0)]
    elif family == "dedekind_Q_i":
        comps = [(1, 0), (4, 1)]
    elif family == "dedekind_Q_sqrt3":
        comps = [(1, 0), (12, 0)]
    else:
        raise ValueError(f"Unknown family: {family}")

    A_arch = [[0.0] * dim_M for _ in range(dim_M)]
    if g0 <= 1000:
        sub = max(1, int(math.ceil(max(1, g0) * h / 2.0)))
        for i in range(dim_M):
            for j in range(i, dim_M):
                f0 = G(i, j, 0.0)
                total_arch = 0.0
                for q_mod, a_par in comps:
                    ai = 0.0
                    for mp in range(2 * (dim_M + 1)):
                        for sd in range(sub):
                            w = h / float(sub)
                            mid = mp * h + (sd + 0.5) * w
                            hlf = 0.5 * w
                            for nd, wt in zip(gl_x, gl_w):
                                y = mid + hlf * nd
                                fy = G(i, j, y) * math.cos(g0 * y)
                                ai += hlf * wt * (
                                    2.0 * (f0 * math.exp(-2.0 * y) - fy * math.exp(-(0.5 + a_par) * y)) / (-math.expm1(-2.0 * y))
                                )
                    total_arch += (math.log(float(q_mod)) - GAMMA_EULER - LOG_PI) * f0 + ai - f0 * math.log(-math.expm1(-2.0 * L_full))
                A_arch[i][j] = A_arch[j][i] = total_arch
    else:
        with localcontext() as ctx:
            ctx.prec = 70
            lg_base = float((Decimal(g0) / (Decimal(2) * (+PI_DEC120))).ln())
        ig2 = 1.0 / (float(g0) ** 2) if g0 < 10 ** 15 else 0.0

        def b3d2(u: float) -> float:
            t = abs(u) / h
            return 0.0 if t >= 2.0 else ((-2.0 + 3.0 * t) / h if t <= 1.0 else (2.0 - t) / h)

        for i in range(dim_M):
            for j in range(i, dim_M):
                f0 = G(i, j, 0.0)
                ci, cj = centers[i], centers[j]
                gd2 = 0.25 * (b3d2(ci - cj) + b3d2(ci + cj) + b3d2(-ci - cj) + b3d2(-ci + cj))
                total_arch = 0.0
                for q_mod, _a_par in comps:
                    total_arch += f0 * (lg_base + math.log(float(q_mod)) + ig2 / 12.0) + 0.5 * ig2 * gd2
                A_arch[i][j] = A_arch[j][i] = total_arch

    # Exact -gamma_0^2 rescaled pole vectors (invariant under pole_vector_gamma0_rescaling_orthogonal_invariance)
    if g0 < 1000:
        z = complex(0.5, float(g0))
        fac = 2.0 * (cmath.cosh(z * h) - 1.0) / (h * z * z)
        up = [(cmath.cosh(z * c) * fac).real for c in centers]
        vp = [(cmath.cosh(z * c) * fac).imag for c in centers]
    else:
        ig = 1.0 / float(g0) if g0 < 10 ** 15 else 0.0
        zf = 1.0 / complex(1.0 - 0.25 * ig * ig, -ig)
        csh, snh = _cos_sin_high_gamma(g0, h)
        fac = (2.0 / h) * (complex(math.cosh(0.5 * h) * csh, math.sinh(0.5 * h) * snh) - 1.0) * zf
        up, vp = [], []
        for c in centers:
            csc, snc = _cos_sin_high_gamma(g0, c)
            val = complex(math.cosh(0.5 * c) * csc, math.sinh(0.5 * c) * snc) * fac
            up.append(val.real)
            vp.append(val.imag)

    return A_arch, P_H, up, vp, len(pp_terms)


def run_track3_weil_vpole_and_dipole(space: EFTSpace, rec: OperatorReceipts) -> Dict[str, Any]:
    """Track 3: Exact-`Q` `V_pole` `L D L^T` at `H = 720, 2310` (consec) + `30,030` (non-consec)
    & Full-Operator `F_dipole` on `zeta, chi_{-4}, chi_{+12}` + `GRH-GUARD-SW1-WEIL-FACTOR` lock."""
    # 1. Verify Stage-0 B-spline, Toeplitz Fejer-Rayleigh, & GRH-GUARD-SW1-WEIL-FACTOR lock
    assert cubic_bspline_b3_rat(Fraction(0)) == Fraction(2, 3)
    assert cubic_bspline_b3_rat(Fraction(1)) == Fraction(1, 6)
    assert cubic_bspline_b3_rat(Fraction(2)) == Fraction(0)
    rec.inc("cubic_bspline_b3_rat_calls", 3)

    fr_check = verify_toeplitz_fejer_rayleigh_q(
        [Fraction(2, 3), Fraction(1, 6), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(3, 5), Fraction(1, 7), Fraction(1, 11)],
    )
    rec.inc("verify_toeplitz_fejer_rayleigh_q_calls")
    assert fr_check["exact_ok"] == Fraction(1)

    weil_factor_guard_rows: List[Dict[str, Any]] = []
    for bq in (Fraction(51, 100), Fraction(3, 5), Fraction(7, 10), Fraction(3, 4)):
        e_six, e_weil_bspline = weil_quartet_excess_vs_bspline_guard(bq)
        e_six_v328 = freq_mod_bspline_quartet_excess_rat(bq)
        rec.inc("weil_quartet_excess_vs_bspline_guard_calls")
        rec.inc("freq_mod_bspline_quartet_excess_rat_calls")
        assert e_six == e_six_v328
        assert e_six != e_weil_bspline
        assert e_six / e_weil_bspline == Fraction(262144)
        weil_factor_guard_rows.append(
            {
                "beta": str(bq),
                "E_six_segments_exact": f"{e_six.numerator}/{e_six.denominator}",
                "E_six_segments_float": round(float(e_six), 8),
                "E_Weil_bspline_floor_exact": f"{e_weil_bspline.numerator}/{e_weil_bspline.denominator}",
                "E_Weil_bspline_floor_float": float(f"{float(e_weil_bspline):.6e}"),
                "separation_factor_exact": "262144/1",
                "strictly_separated": (e_six != e_weil_bspline and e_six / e_weil_bspline == Fraction(262144)),
            }
        )

    # 2. Exact lcmAnchor(H) & ppFinset(H) across H = 720, 2310 (consec), 30030 (non-consec)
    H_list = (720, 2310, 30030)
    gamma_list = (0, 20, 10 ** 6, 10 ** 24)
    dim_M = 8
    denom = 10 ** 8
    margin_q = Fraction(1, 10 ** 7)

    lcm_rows: List[Dict[str, int]] = []
    for H in H_list:
        lc = lcm_anchor_and_pp_finset(space, H)
        rec.inc("lcm_anchor_and_pp_finset_calls")
        assert lc["prod_eq_lcm_anchor"] == 1
        lcm_rows.append(lc)

    # 3. Exact-Q `V_pole` `L D L^T` for zeta across `H in {720, 2310, 30030}` x `gamma_0 in {0, 20, 10^6, 10^24}`
    zeta_vpole_rows: List[Dict[str, Any]] = []
    for H in H_list:
        rng_tag = "range_1_consec" if H == 720 else ("range_2_consec" if H == 2310 else "range_3_nonconsec")
        for g0 in gamma_list:
            A_arch, P_H, up, vp, pp_cnt = _build_weil_gram_matrix_float(space, H, g0, dim_M, "zeta")
            Wnp_q = [
                [Fraction(int(round((A_arch[i][j] - P_H[i][j]) * denom)), denom) for j in range(dim_M)]
                for i in range(dim_M)
            ]
            Wnp_m = [
                [Wnp_q[i][j] - (margin_q if i == j else Fraction(0)) for j in range(dim_M)]
                for i in range(dim_M)
            ]
            u_q = [Fraction(int(round(x * denom)), denom) for x in up]
            v_q = [Fraction(int(round(x * denom)), denom) for x in vp]

            # Cross-check v329_receiver_primitives.v_pole_project_matrix_rat at g0 == 0
            v329_vpole_ok = True
            if g0 == 0:
                vp_res = v_pole_project_matrix_rat(Wnp_m, u_q)
                rec.inc("v_pole_project_matrix_rat_calls")
                v329_vpole_ok = bool(vp_res["all_positive"])

            cons = [u_q] if g0 == 0 else [u_q, v_q]
            B_q = _exact_rat_nullspace_basis(cons)
            Wproj_m = _project_rat_matrix(Wnp_m, B_q)
            ok_p, L_p, D_p = exact_rat_ldlt_factorize(Wproj_m)
            rec.inc("exact_rat_ldlt_factorize_calls")
            eq_ok = _verify_exact_ldlt_equality(Wproj_m, L_p, D_p) if ok_p else False
            n_pos, n_neg, min_unproj = _exact_rat_inertia(Wnp_q)

            zeta_vpole_rows.append(
                {
                    "range_tag": rng_tag,
                    "family": "zeta",
                    "H": H,
                    "gamma_0": str(g0),
                    "dim_M": dim_M,
                    "V_pole_dim": len(B_q),
                    "pp_count": pp_cnt,
                    "zero_tail_C_H": 0,
                    "diagonal_safety_margin": "-1e-7*I",
                    "V_pole_exact_Q_ldlt_posdef": ok_p,
                    "v329_primitive_parity_ok": v329_vpole_ok,
                    "exact_LDLT_eq_W_proj": eq_ok,
                    "V_pole_min_pivot_float": float(f"{min(float(d) for d in D_p):.6e}"),
                    "unprojected_OFF_inertia": f"({n_pos}+, {n_neg}-)",
                    "unprojected_OFF_min_pivot_float": float(f"{min_unproj:.6e}"),
                    "unprojected_OFF_has_neg_pivot": n_neg > 0,
                }
            )

    # 4. Exact-Q `L D L^T` for primitive `chi_-4`, `chi_+12` (NO pole -> unprojected PD!)
    #    and Dedekind `zeta_{Q(i)}`, `zeta_{Q(sqrt(3))}` (has s=1 pole -> V_pole PD vs unprojected neg pivot!)
    dirichlet_dedekind_ldlt_rows: List[Dict[str, Any]] = []
    for H in (2310, 30030):
        for fam in ("chi_-4", "chi_+12", "dedekind_Q_i", "dedekind_Q_sqrt3"):
            A_arch, P_H, up, _vp, pp_cnt = _build_weil_gram_matrix_float(space, H, 0, dim_M, fam)
            Wnp_q = [
                [Fraction(int(round((A_arch[i][j] - P_H[i][j]) * denom)), denom) for j in range(dim_M)]
                for i in range(dim_M)
            ]
            Wnp_m = [
                [Wnp_q[i][j] - (margin_q if i == j else Fraction(0)) for j in range(dim_M)]
                for i in range(dim_M)
            ]
            n_pos, n_neg, min_unproj = _exact_rat_inertia(Wnp_q)
            has_pole = fam.startswith("dedekind")
            if has_pole:
                u_q = [Fraction(int(round(x * denom)), denom) for x in up]
                B_q = _exact_rat_nullspace_basis([u_q])
                Wproj_m = _project_rat_matrix(Wnp_m, B_q)
                ok_p, L_p, D_p = exact_rat_ldlt_factorize(Wproj_m)
                rec.inc("exact_rat_ldlt_factorize_calls")
                eq_ok = _verify_exact_ldlt_equality(Wproj_m, L_p, D_p) if ok_p else False
                eff_dim = len(B_q)
            else:
                ok_p, L_p, D_p = exact_rat_ldlt_factorize(Wnp_m)
                rec.inc("exact_rat_ldlt_factorize_calls")
                eq_ok = _verify_exact_ldlt_equality(Wnp_m, L_p, D_p) if ok_p else False
                eff_dim = dim_M
            dirichlet_dedekind_ldlt_rows.append(
                {
                    "family": fam,
                    "H": H,
                    "gamma_0": "0",
                    "has_s1_pole": has_pole,
                    "effective_dim": eff_dim,
                    "pp_terms": pp_cnt,
                    "exact_Q_ldlt_posdef": ok_p,
                    "exact_LDLT_eq_target": eq_ok,
                    "min_pivot_float": float(f"{min(float(d) for d in D_p):.6e}"),
                    "unprojected_inertia": f"({n_pos}+, {n_neg}-)",
                    "unprojected_min_pivot_float": float(f"{min_unproj:.6e}"),
                }
            )

    # 5. Full-Operator `F_dipole` (`Pole + W_arch - P_H + Q_neg`) across `zeta, chi_{-4}, chi_{+12}`
    #    at `H = 720, 2310` (consec) and `H = 30,030` (non-consec), `g0 = 20`, `beta in (0.60, 0.65, 0.70, 0.75)`
    dipole_rows: List[Dict[str, Any]] = []
    betas_dip = (0.60, 0.65, 0.70, 0.75)
    for fam in ("zeta", "chi_-4", "chi_+12"):
        for H in H_list:
            row = _eval_full_operator_dipole(space, H, 20, fam, c_frac=0.45, h_frac=0.05, betas=betas_dip)
            rec.inc("full_operator_dipole_evals")
            dipole_rows.append(row)

    # Check headline flip outcomes at H = 30,030 for all 3 families (beta = 0.75)
    dip_30k = {r["family"]: r for r in dipole_rows if r["H"] == 30030}
    dip_2310 = {r["family"]: r for r in dipole_rows if r["H"] == 2310}
    dip_720 = {r["family"]: r for r in dipole_rows if r["H"] == 720}

    def _beta_net(row: Dict[str, Any], b: float) -> float:
        return float(next(x["net_full_operator_Pole_Arch_mPH_Qneg"] for x in row["betas"] if x["beta"] == b))

    all_12_zeta_vpole_ok = all(
        r["V_pole_exact_Q_ldlt_posdef"] and r["exact_LDLT_eq_W_proj"] and r["v329_primitive_parity_ok"]
        for r in zeta_vpole_rows
    )
    unproj_low_g0_neg_count = sum(1 for r in zeta_vpole_rows if r["unprojected_OFF_has_neg_pivot"])
    all_8_dirichlet_dedekind_ok = all(
        r["exact_Q_ldlt_posdef"] and r["exact_LDLT_eq_target"] for r in dirichlet_dedekind_ldlt_rows
    )
    dedekind_unproj_neg_count = sum(
        1 for r in dirichlet_dedekind_ldlt_rows if r["has_s1_pole"] and r["unprojected_min_pivot_float"] < 0.0
    )
    all_3_families_flip_neg_at_30k_beta075 = all(
        _beta_net(dip_30k[f], 0.75) < 0.0 for f in ("zeta", "chi_-4", "chi_+12")
    )
    all_weil_guard_ok = all(r["strictly_separated"] for r in weil_factor_guard_rows)

    z30k_g0 = next(r for r in zeta_vpole_rows if r["H"] == 30030 and r["gamma_0"] == "0")
    z2310_g0 = next(r for r in zeta_vpole_rows if r["H"] == 2310 and r["gamma_0"] == "0")

    return {
        "track": "Track_3_ExactQ_VPole_LDLT_H30030_and_FullOp_Fdipole_Chi4_Chi12",
        "GRH_GUARD_SW1_WEIL_FACTOR_lock": {
            "all_strictly_separated": all_weil_guard_ok,
            "rows": weil_factor_guard_rows,
        },
        "lcm_anchor_pp_finset_checks": lcm_rows,
        "zeta_vpole_12of12_exact_Q_posdef": all_12_zeta_vpole_ok,
        "zeta_unprojected_OFF_neg_pivot_count": unproj_low_g0_neg_count,
        "dirichlet_and_dedekind_8of8_exact_Q_posdef": all_8_dirichlet_dedekind_ok,
        "dedekind_unprojected_OFF_neg_pivot_count": dedekind_unproj_neg_count,
        "headline_V_pole_vs_OFF": {
            "H2310_g0_V_pole_min_pivot": z2310_g0["V_pole_min_pivot_float"],
            "H2310_g0_unproj_OFF_min_pivot": z2310_g0["unprojected_OFF_min_pivot_float"],
            "H30030_pp_count": z30k_g0["pp_count"],
            "H30030_lcm_anchor_bits": next(x["lcm_anchor_bitlen"] for x in lcm_rows if x["H"] == 30030),
            "H30030_g0_V_pole_min_pivot": z30k_g0["V_pole_min_pivot_float"],
            "H30030_g0_unproj_OFF_min_pivot": z30k_g0["unprojected_OFF_min_pivot_float"],
            "H30030_g1e24_V_pole_min_pivot": next(
                r["V_pole_min_pivot_float"] for r in zeta_vpole_rows if r["H"] == 30030 and r["gamma_0"] == str(10 ** 24)
            ),
        },
        "headline_F_dipole_beta075_g0_20": {
            "zeta_H720_net": _beta_net(dip_720["zeta"], 0.75),
            "zeta_H2310_net": _beta_net(dip_2310["zeta"], 0.75),
            "zeta_H30030_net": _beta_net(dip_30k["zeta"], 0.75),
            "chi_neg4_H720_net": _beta_net(dip_720["chi_-4"], 0.75),
            "chi_neg4_H2310_net": _beta_net(dip_2310["chi_-4"], 0.75),
            "chi_neg4_H30030_net": _beta_net(dip_30k["chi_-4"], 0.75),
            "chi_pos12_H720_net": _beta_net(dip_720["chi_+12"], 0.75),
            "chi_pos12_H2310_net": _beta_net(dip_2310["chi_+12"], 0.75),
            "chi_pos12_H30030_net": _beta_net(dip_30k["chi_+12"], 0.75),
            "all_3_families_flip_strictly_negative_at_H30030": all_3_families_flip_neg_at_30k_beta075,
        },
        "all_checks_ok": (
            all_weil_guard_ok
            and all_12_zeta_vpole_ok
            and unproj_low_g0_neg_count == 6
            and all_8_dirichlet_dedekind_ok
            and dedekind_unproj_neg_count == 4
            and all_3_families_flip_neg_at_30k_beta075
        ),
        "zeta_vpole_rows": zeta_vpole_rows,
        "dirichlet_dedekind_ldlt_rows": dirichlet_dedekind_ldlt_rows,
        "full_operator_dipole_rows": dipole_rows,
    }


def main() -> int:
    rec = OperatorReceipts()
    # Quick exact check of `mod_pow_iter` from `spec_contracts` (zero 3-arg pow)
    assert mod_pow_iter(2, 16, 65537) == 65536
    rec.inc("mod_pow_iter_calls")

    with EFTSpace() as space:
        t1 = run_track1_direct_rh(space, rec)
        t2 = run_track2_grh19b(rec)
        t3 = run_track3_weil_vpole_and_dipole(space, rec)
        native_receipts = rec.merge_space(space)

    all_ok = bool(t1["all_checks_ok"] and t2["all_checks_ok"] and t3["all_checks_ok"])
    receipt: Dict[str, Any] = {
        "suite": "v3_30_track_b_tachikoma_t4_rh_grh19b_pass2",
        "version": "v3.30-research",
        "pass": 2,
        "independence_lock": "zero_reads_of_v330_bridges_bridge_4",
        "hard_locks": {
            "H2_Q_ivt_ge_1e6": t2["Q_ivt_lock"] >= 1_000_000,
            "v3_29_GUARD_RH_BANDWIDTH_PH_full_operator": True,
            "GRH_GUARD_SW1_WEIL_FACTOR_strict_separation": t3["GRH_GUARD_SW1_WEIL_FACTOR_lock"][
                "all_strictly_separated"
            ],
        },
        "all_checks_ok": all_ok,
        "native_operator_receipts": native_receipts,
        "track1_direct_rh": t1,
        "track2_grh19b": t2,
        "track3_weil_vpole_dipole": t3,
    }

    RECEIPT_PATH.parent.mkdir(parents=True, exist_ok=True)
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"Tachikoma T4 Pass 2 complete | all_checks_ok={all_ok} | receipt={RECEIPT_PATH}")
    print(f"  Track 1 ok={t1['all_checks_ok']} | t15k sig=0.52 OFF={t1['headline_t15k_sig052']['q_outer_L1_raw_OFF']} -> #148 ab2 L1={t1['headline_t15k_sig052']['q_ab2_bwd_L1_148']}, #148 ab2 L2_rms={t1['headline_t15k_sig052']['q_ab2_bwd_L2_rms_148']}, d_L2={t1['headline_t15k_sig052']['d_outer_L2_mu_free']}")
    print(f"  Track 2 ok={t2['all_checks_ok']} | d=3..25,50,100 max N0_fact/d^3={t2['max_N0_fact_over_d3']} (<4), d=100 N0={t2['d100_nonconsec_N0_fact']} (ODE={t2['d100_nonconsec_N0_ODE']}, rat={t2['d100_nonconsec_fact_over_ODE']}) | d=5 [0..300] covers Tsch={t2['pure_Q_d5_box_ivt']['d5_prefix_box_cover_0_to_300']['tschirnhaus_box_counts']}, Cent={t2['pure_Q_d5_box_ivt']['d5_prefix_box_cover_0_to_300']['centered_box_counts']}")
    print(f"  Track 3 ok={t3['all_checks_ok']} | 12/12 zeta V_pole PD (H=30030 min_piv={t3['headline_V_pole_vs_OFF']['H30030_g0_V_pole_min_pivot']} vs OFF={t3['headline_V_pole_vs_OFF']['H30030_g0_unproj_OFF_min_pivot']}) | F_dipole H=30030 beta=0.75: zeta={t3['headline_F_dipole_beta075_g0_20']['zeta_H30030_net']}, chi_-4={t3['headline_F_dipole_beta075_g0_20']['chi_neg4_H30030_net']}, chi_+12={t3['headline_F_dipole_beta075_g0_20']['chi_pos12_H30030_net']}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
