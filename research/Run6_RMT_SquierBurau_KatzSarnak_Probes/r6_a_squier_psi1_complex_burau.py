#!/usr/bin/env python3
"""
Probe R6-A — Exact Pure-GaussInt Squier Unitary & Symplectic Complex Timing Burau x Hecke psi_1 Bridge:
  Native EFT Manifest (NFF-LAW-1):
    - `FTDM_Orthogonal_WaveModulator/SignedFTDMGaussBurauBridge.lean` (`burauStep` over `CommRing R`)
    - `RiemannHypothesis/Research/GaussianNineChannelFPSKAndHRegBridge.lean` (`psi_1(alpha) = alpha^4 / N(alpha)^2`)
    - `RiemannHypothesis/Research/GaussianFPSKPhaseKeyingBridge.lean` (`FPSK` Gaussian primes)
    - `ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.lean` (`R ⊕ S^2 ⊕ C^3` decoupled absorber blocks)
    - Pure integer-division pulses from `v4_common.py` (strictly pure-pulse, native EFT only).

  Verifies symbolically & over exact Q[i] (`sympy`):
    A1) Exact identity `Re(psi_1(u + iv)) > 0 <-> u^4 + v^4 > 6 u^2 v^2 <-> H_3(s_pi) > 0`
        across ALL primary Gaussian primes `u > v > 0, N(pi) <= 1,000` (smallest prime in 3x3 cone: `4 + i`, N=17).
        Exact Squier unitarity `M_k(t) H_3(s) M_k(t)^dag = H_3(s)`, Yang-Baxter braid laws, Hermitian gap-norm
        conservation `d^dag H_3(s)^{-1} d` on Pven-driven prime-gap words, and `|lambda| = 1` spectral zero lock.
    A2) `R6-GUARD-S1`: Proves `det(-i H_3(i)) == 0` with nullvector `(1, 0, 1)^T` (3x3 `B_4` has NO symplectic
        switch!), while even-dimensional `2x2` (`B_3`, `det = +1`, `Sp(2, Z)`) and `4x4` (`B_5`, `det = +1`, `Sp(4, Z)`)
        are exact non-degenerate symplectic switches; verifies `2x2` unitary cone `u^2 > 3 v^2` admits `2 + i` (N=5)!
    A3) Species-decoupled block operator `W_frame = W_R(s_{4+i}) ⊕ W_S(s_{5+2i}) ⊕ W_C(s_{6+i})` (`9x9` unitary),
        pure-GaussInt order-3 Complex Newton annihilation `Delta_{1,omega}^3(omega^j D(Wj+r)^2) == 0`,
        and exact CFKRS-style Cayley rotor offset autocorrelation `det(I - z W) det(I - omega z W)`.
"""

from __future__ import annotations

from typing import Dict, List, Tuple

import numpy as np
import sympy as sp

from v4_common import Int2, gauss_norm


def _squier_H(n_dim: int, s_val: sp.Expr) -> sp.Matrix:
    sb = sp.simplify(1 / s_val)
    a = sp.simplify(s_val + sb)
    M = sp.zeros(n_dim, n_dim)
    for i in range(n_dim):
        M[i, i] = a
        if i + 1 < n_dim:
            M[i, i + 1] = -sb
            M[i + 1, i] = -s_val
    return M


def _burau_gen(n_dim: int, k_idx: int, t_val: sp.Expr) -> sp.Matrix:
    """
    Standard reduced Burau generator `M_{k_idx}(t)` on `n_dim = n - 1` strands (`1 <= k_idx <= n_dim`),
    matching `SignedFTDMGaussBurauBridge.burauStep` at `n_dim = 3, k_idx = 2`:
      column `j = k_idx - 1` becomes `[..., 1 (at j-1), -t (at j), t (at j+1), ...]`.
    """
    M = sp.eye(n_dim)
    j = k_idx - 1
    M[j, j] = -t_val
    if j - 1 >= 0:
        M[j - 1, j] = 1
    if j + 1 < n_dim:
        M[j + 1, j] = t_val
    return M


def _mat_dag_qi(A: sp.Matrix) -> sp.Matrix:
    return A.T.applyfunc(sp.conjugate)


def _cayley_s_t(u: int, v: int) -> Tuple[sp.Expr, sp.Expr]:
    denom = u * u + v * v
    s = sp.Rational(u * u - v * v, denom) + sp.I * sp.Rational(2 * u * v, denom)
    t = sp.simplify(s * s)
    return s, t


def run_r6_a(gauss_data: Dict[str, object]) -> Dict[str, object]:
    # --- A1: Symbolic Squier verification + All Gaussian primes N <= 1000 cone <-> Re(psi_1) > 0 ---
    s_sym = sp.Symbol("s", nonzero=True)
    t_sym = s_sym ** 2
    sb_sym = 1 / s_sym
    H3_sym = _squier_H(3, s_sym)
    M3_syms = [_burau_gen(3, k, t_sym) for k in (1, 2, 3)]
    for M in M3_syms:
        M_dag = M.T.subs({s_sym: sb_sym})
        assert sp.simplify(M * H3_sym * M_dag - H3_sym) == sp.zeros(3)
    assert sp.simplify(M3_syms[0] * M3_syms[1] * M3_syms[0] - M3_syms[1] * M3_syms[0] * M3_syms[1]) == sp.zeros(3)
    assert sp.simplify(M3_syms[1] * M3_syms[2] * M3_syms[1] - M3_syms[2] * M3_syms[1] * M3_syms[2]) == sp.zeros(3)
    assert sp.simplify(M3_syms[0] * M3_syms[2] - M3_syms[2] * M3_syms[0]) == sp.zeros(3)

    # Scan all split Gaussian primes u > v > 0 with N(pi) <= 1000 from pure-pulse gauss_data
    g_primes: List[Int2] = gauss_data["primes"]  # type: ignore[assignment]
    split_uv_primes: List[Int2] = []
    for a, b in g_primes:
        na = a * a + b * b
        if na > 1000:
            break
        if a > 0 and b > 0:
            u, v = (a, b) if a > b else (b, a)
            if u > v and (u, v) not in split_uv_primes:
                split_uv_primes.append((u, v))
    split_uv_primes.sort(key=lambda z: (z[0] * z[0] + z[1] * z[1], z[0], z[1]))

    in_3x3_cone: List[Int2] = []
    in_2x2_cone: List[Int2] = []
    psi1_cone_equiv_checks = 0
    for u, v in split_uv_primes:
        # Exact psi_1(u + iv) = (u + iv)^4 / (u^2 + v^2)^2 -> Re = (u^4 - 6 u^2 v^2 + v^4) / N^2
        re_psi1_num = u ** 4 - 6 * (u ** 2) * (v ** 2) + v ** 4
        cone3_cond = (u ** 4 + v ** 4) > 6 * (u ** 2) * (v ** 2)
        s_val, t_val = _cayley_s_t(u, v)
        # Check t_val == (u + iv)^4 / (u^2 + v^2)^2 identically!
        psi1_exact = sp.simplify(((u + sp.I * v) ** 4) / ((u * u + v * v) ** 2))
        assert sp.simplify(t_val - psi1_exact) == 0
        # Check leading principal minors of H3(s_val)
        a_val = sp.Rational(2 * (u * u - v * v), u * u + v * v)
        minors3 = [a_val, a_val * a_val - 1, a_val * (a_val * a_val - 2)]
        h3_pd = all(m > 0 for m in minors3)
        assert (re_psi1_num > 0) == cone3_cond == h3_pd
        psi1_cone_equiv_checks += 1
        if cone3_cond:
            in_3x3_cone.append((u, v))
        # Check 2x2 cone: a > 1 <-> u^2 > 3 v^2
        cone2_cond = (u * u) > 3 * (v * v)
        h2_pd = (a_val > 0) and (a_val * a_val - 1 > 0)
        assert cone2_cond == h2_pd
        if cone2_cond:
            in_2x2_cone.append((u, v))

    assert in_2x2_cone[0] == (2, 1)  # N = 5
    assert in_3x3_cone[0] == (4, 1)  # N = 17
    assert (2, 1) not in in_3x3_cone

    # Verify exact gap-norm conservation & |lambda| = 1 lock for prime seed (4, 1) (N = 17)
    s17, t17 = _cayley_s_t(4, 1)
    H3_17 = _squier_H(3, s17)
    H3_17_inv = H3_17.inv()
    gens17 = [_burau_gen(3, k, t17) for k in (1, 2, 3)]
    # Prime-gap crossing word of length 12
    word_seq = [0, 1, 2, 1, 0, 2, 1, 1, 0, 2, 0, 1]
    W17 = sp.eye(3)
    for idx in word_seq:
        W17 = sp.simplify(gens17[idx] * W17)
    assert sp.simplify(_mat_dag_qi(W17) * H3_17_inv * W17 - H3_17_inv) == sp.zeros(3)
    d_vec = sp.Matrix([3, 5, 7])
    e_before = sp.simplify((_mat_dag_qi(d_vec) * H3_17_inv * d_vec)[0, 0])
    Wd = sp.simplify(W17 * d_vec)
    e_after = sp.simplify((_mat_dag_qi(Wd) * H3_17_inv * Wd)[0, 0])
    assert sp.simplify(e_before - e_after) == 0
    W17_np = np.array(W17.evalf(30).tolist(), dtype=np.complex128)
    eigs17 = np.linalg.eigvals(W17_np)
    max_eig_unit_err_17 = float(np.max(np.abs(np.abs(eigs17) - 1.0)))
    assert max_eig_unit_err_17 < 1e-13

    # --- A2: R6-GUARD-S1 (3x3 symplectic singularity) vs exact Sp(2, Z) & Sp(4, Z) ---
    J3 = sp.simplify(-sp.I * _squier_H(3, sp.I))
    det_J3 = int(J3.det())
    null_vec3 = sp.Matrix([1, 0, 1])
    assert det_J3 == 0 and J3 * null_vec3 == sp.zeros(3, 1)

    J2 = sp.simplify(-sp.I * _squier_H(2, sp.I))
    assert int(J2.det()) == 1
    for k in (1, 2):
        Mk2 = _burau_gen(2, k, -1)
        assert sp.simplify(Mk2 * J2 * Mk2.T - J2) == sp.zeros(2)

    J4 = sp.simplify(-sp.I * _squier_H(4, sp.I))
    assert int(J4.det()) == 1
    for k in (1, 2, 3, 4):
        Mk4 = _burau_gen(4, k, -1)
        assert sp.simplify(Mk4 * J4 * Mk4.T - J4) == sp.zeros(4)

    # Verify 2x2 smallest prime seed (2, 1) (N = 5)
    s5, t5 = _cayley_s_t(2, 1)
    H2_5 = _squier_H(2, s5)
    minors2_5 = [sp.simplify(H2_5[:k, :k].det()) for k in (1, 2)]
    assert minors2_5 == [sp.Rational(6, 5), sp.Rational(11, 25)]
    for k in (1, 2):
        Mk2_5 = _burau_gen(2, k, t5)
        assert sp.simplify(Mk2_5 * H2_5 * _mat_dag_qi(Mk2_5) - H2_5) == sp.zeros(2)

    # --- A3: Species-decoupled 9x9 W_frame = W_R(4+i) ⊕ W_S(5+2i) ⊕ W_C(6+i) + Complex Newton ---
    seeds3 = [(4, 1), (5, 2), (6, 1)]
    for uv in seeds3:
        assert uv in in_3x3_cone
    blocks_np = []
    for b_idx, (u, v) in enumerate(seeds3):
        sb_v, tb_v = _cayley_s_t(u, v)
        gs = [_burau_gen(3, k, tb_v) for k in (1, 2, 3)]
        Wb = sp.eye(3)
        for step in (b_idx % 3, (b_idx + 1) % 3, (b_idx + 2) % 3, b_idx % 3):
            Wb = sp.simplify(gs[step] * Wb)
        Hb = _squier_H(3, sb_v)
        assert sp.simplify(Wb * Hb * _mat_dag_qi(Wb) - Hb) == sp.zeros(3)
        blocks_np.append(np.array(Wb.evalf(25).tolist(), dtype=np.complex128))

    W_frame = np.zeros((9, 9), dtype=np.complex128)
    for i, B in enumerate(blocks_np):
        W_frame[3 * i : 3 * (i + 1), 3 * i : 3 * (i + 1)] = B
    eigs_frame = np.linalg.eigvals(W_frame)
    max_eig_unit_err_frame = float(np.max(np.abs(np.abs(eigs_frame) - 1.0)))
    assert max_eig_unit_err_frame < 1e-13

    # Exact order-3 Complex Newton annihilation on squared pseudoprime track f(j) = omega^j * D * (W*j + r)^2
    omega, _ = _cayley_s_t(3, 1)  # (4+3i)/5 on Cayley circle
    D_sf, W_anc, r_res = 7, 30, 11
    track = [sp.simplify((omega ** j) * D_sf * ((W_anc * j + r_res) ** 2)) for j in range(10)]
    # Apply Delta_{1, omega} three times: (Delta f)(j) = f(j+1) - omega * f(j)
    cur = track
    for _ in range(3):
        cur = [sp.simplify(cur[j + 1] - omega * cur[j]) for j in range(len(cur) - 1)]
    assert all(val == 0 for val in cur)

    # Exact Cayley rotor offset autocorrelation det(I - z W_frame) det(I - omega z W_frame) on z = e^{i theta}
    omega_c = complex(omega.evalf(25))
    z_test = complex((_cayley_s_t(5, 1)[0]).evalf(25))
    det_prod = complex(
        np.linalg.det(np.eye(9) - z_test * W_frame)
        * np.linalg.det(np.eye(9) - (omega_c * z_test) * W_frame)
    )
    # Must match product of the three decoupled 3x3 block factors identically!
    det_blocks = 1.0 + 0.0j
    for B in blocks_np:
        det_blocks *= complex(
            np.linalg.det(np.eye(3) - z_test * B) * np.linalg.det(np.eye(3) - (omega_c * z_test) * B)
        )
    decoupled_det_err = float(abs(det_prod - det_blocks))
    assert decoupled_det_err < 1e-12

    return {
        "ok": True,
        "psi1_cone3_equiv_prime_checks": psi1_cone_equiv_checks,
        "split_primes_le_1000_in_3x3_cone": len(in_3x3_cone),
        "split_primes_le_1000_in_2x2_cone": len(in_2x2_cone),
        "smallest_gauss_prime_2x2_cone": list(in_2x2_cone[0]),
        "smallest_gauss_prime_3x3_cone": list(in_3x3_cone[0]),
        "smallest_3x3_prime_psi1": str(t17),
        "max_eig_unit_err_3x3_prime17": max_eig_unit_err_17,
        "r6_guard_s1_3x3_symplectic_det": det_J3,
        "sp2_det": int(J2.det()),
        "sp4_det": int(J4.det()),
        "prime_2_plus_i_2x2_minors": [str(m) for m in minors2_5],
        "species_decoupled_9x9_seeds": [list(z) for z in seeds3],
        "max_eig_unit_err_9x9_frame": max_eig_unit_err_frame,
        "complex_newton_order3_sq_track_exact_zero_len": len(cur),
        "cfkrs_rotor_decoupled_det_err": decoupled_det_err,
    }
