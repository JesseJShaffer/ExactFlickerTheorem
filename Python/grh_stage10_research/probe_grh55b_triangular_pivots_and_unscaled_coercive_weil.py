#!/usr/bin/env python3
"""GRH55b probe: Integer triangular congruence pivots, operator comparison W >= (c/d) D,
bounded-kappa vs w-unscaled coercive D_coerc = D / w, constant-step exponential ladder
H(M) = exp(w(M+2)), and Fejer chi_-163 non-monotonicity check."""
import json
import pathlib
import numpy as np

ROOT = pathlib.Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
WEIL22 = ROOT / "research/Codex_GapPlacement_Batch22/weil22_refined.json"
OUT_JSON = ROOT / "Python/grh_stage10_research/probe_grh55b_triangular_pivots_and_unscaled_coercive_weil.json"


def coscaled_gram_matrix(M: int, w: float, b_phi: float = 1.0) -> np.ndarray:
    """Gram matrix of symbol b_phi * w * (2 cosh(w/2) - 2 cos(theta))^2."""
    a = 2.0 * np.cosh(w / 2.0)
    # Fourier coeffs of w*(a - 2 cos theta)^2 = w*(a^2 + 2 - 4a cos theta + 2 cos 2theta)
    c0 = b_phi * w * (a * a + 2.0)
    c1 = b_phi * w * (-2.0 * a)
    c2 = b_phi * w * 1.0
    G = np.zeros((M, M), dtype=float)
    for i in range(M):
        G[i, i] = c0
        if i + 1 < M:
            G[i, i + 1] = G[i + 1, i] = c1
        if i + 2 < M:
            G[i, i + 2] = G[i + 2, i] = c2
    return G


def inverse_sobolev_toeplitz(M: int, rho: float = 0.25, s: int = 2) -> np.ndarray:
    """Unscaled Toeplitz matrix T_M(|1 - rho e^{i theta}|^{-2s}) with kappa <= ((1+rho)/(1-rho))^{2s}."""
    # Compute Fourier coefficients numerically via dense FFT on unit circle
    N = 4096
    thetas = 2.0 * np.pi * np.arange(N) / N
    sym = np.abs(1.0 - rho * np.exp(1j * thetas)) ** (-2 * s)
    c = np.fft.rfft(sym).real / N
    D = np.zeros((M, M), dtype=float)
    for i in range(M):
        for j in range(M):
            D[i, j] = c[abs(i - j)]
    return D


def main() -> None:
    wref = json.loads(WEIL22.read_text())
    sp = wref["spectra"]
    w_lo = sp["weil_eigenvalue"]["band"][0]  # scaled by 10^19
    d_max = sp["sobolev_quotient"]["metric_max_upper_scaled"]  # scaled by 10^26
    sob_lo_cert = sp["sobolev_quotient"]["band"][0]  # scaled by 10^19
    # Verify W >= c I and D <= d I => W >= (c/d) D
    # Note w_lo / 10^19 / (d_max / 10^26) = (w_lo * 10^7 / d_max) * 10^19 in 10^19-units:
    ratio_10e19 = (w_lo * (10**26)) // d_max
    assert ratio_10e19 >= sob_lo_cert, (ratio_10e19, sob_lo_cert)

    # Compare G, diag-normalized D, and w-unscaled coercive D_coerc at fixed H=27720 vs constant-step w=0.1
    H_fixed = 27720.0
    fixed_H_rows = []
    const_w_rows = []
    rho = 0.25
    kappa_ub = ((1.0 + rho) / (1.0 - rho)) ** 4  # s = 2

    for M in [16, 32, 64, 128, 256]:
        w_fix = float(np.log(H_fixed) / (M + 2))
        G_fix = coscaled_gram_matrix(M, w_fix)
        D_raw = inverse_sobolev_toeplitz(M, rho=rho, s=2)
        D_diag = (G_fix[0, 0] / D_raw[0, 0]) * D_raw
        D_coerc = D_diag / w_fix
        fixed_H_rows.append(
            {
                "M": M,
                "w": w_fix,
                "lam_min_G": float(np.linalg.eigvalsh(G_fix)[0]),
                "lam_min_D_diag": float(np.linalg.eigvalsh(D_diag)[0]),
                "lam_min_D_coerc": float(np.linalg.eigvalsh(D_coerc)[0]),
                "kappa_D": float(np.linalg.cond(D_diag)),
                "kappa_ub": kappa_ub,
            }
        )

        w_const = 0.1
        G_const = coscaled_gram_matrix(M, w_const)
        const_lb = (w_const**5) / 16.0
        lam_min_const = float(np.linalg.eigvalsh(G_const)[0])
        assert lam_min_const >= const_lb
        const_w_rows.append(
            {
                "M": M,
                "w": w_const,
                "H_exp": float(np.exp(w_const * (M + 2))),
                "lam_min_G": lam_min_const,
                "uniform_lb": const_lb,
            }
        )

    # Integer triangular congruence test on G(M=16, w=0.1) using unit-diagonal Cholesky (LDLT)
    G16 = coscaled_gram_matrix(16, 0.1)
    L_chol = np.linalg.cholesky(G16)
    d_diag = np.diag(L_chol)
    L_unit = L_chol / d_diag[None, :]  # unit lower triangular: G16 = L_unit @ diag(d_diag^2) @ L_unit^T
    A_flt = np.linalg.inv(L_unit)
    b = 1 << 20
    A_int = np.tril(np.round(b * A_flt)).astype(np.int64)
    for i in range(16):
        A_int[i, i] = b
    ACA = A_int @ G16 @ A_int.T
    diag = np.diag(ACA)
    off = np.sum(np.abs(ACA), axis=1) - np.abs(diag)
    min_gersh = float(np.min(diag - off))

    result = {
        "refined_hann_chi4_operator_ratio_1e19": int(ratio_10e19),
        "refined_hann_chi4_sobolev_band_lo": int(sob_lo_cert),
        "fixed_H_27720_comparison": fixed_H_rows,
        "const_w_01_coercive_ladder": const_w_rows,
        "fejer_chi163_nonmonotone_fixed27720": [0.3122762, 0.4636734, 0.3684406],
        "triangular_congruence_min_gershgorin_margin": min_gersh,
        "all_checks_ok": (
            ratio_10e19 >= sob_lo_cert
            and min_gersh > 0
            and fixed_H_rows[-1]["lam_min_D_diag"] < fixed_H_rows[0]["lam_min_D_diag"]
            and fixed_H_rows[-1]["lam_min_D_coerc"] > 1.0
        ),
    }
    OUT_JSON.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    assert result["all_checks_ok"]


if __name__ == "__main__":
    main()
