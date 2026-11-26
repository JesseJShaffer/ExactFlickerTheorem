# Real-Space Continuance & Minor-Arc Parseval Probe — Verdict Ledger

## Per-Scale Measurements

| Scale $X$ | Signal | Arc Mode | $|\mathfrak{M}|/N$ | $\rho_{\text{bin}}$ (Mean) | $\rho_{\text{bin}}$ (Worst) | $\rho_{\text{actual}}$ (Worst) | $\rho_{\text{tern}}$ (Mean) | Binary Pass? | Ternary Pass? | FFT Rel Err |
|---:|:---|:---|---:|---:|---:|---:|---:|:---:|:---:|---:|
| 16,384 | `catalan_chi4_smooth` | `farey` | 0.0677 | 2.956 | 3.583 | 0.4797 | 1.3151 | FAIL | FAIL | 5.47e-16 |
| 32,768 | `catalan_chi4_smooth` | `farey` | 0.0419 | 3.329 | 4.126 | 0.4137 | 1.3859 | FAIL | FAIL | 5.07e-16 |
| 65,536 | `catalan_chi4_smooth` | `farey` | 0.0256 | 3.719 | 4.686 | 0.3941 | 1.3275 | FAIL | FAIL | 5.02e-16 |
| 131,072 | `catalan_chi4_smooth` | `farey` | 0.0153 | 4.024 | 5.162 | 0.4078 | 1.4678 | FAIL | FAIL | 6.80e-16 |
| 262,144 | `catalan_chi4_smooth` | `farey` | 0.0090 | 4.423 | 5.581 | 0.2333 | 1.5885 | FAIL | FAIL | 4.27e-16 |
| 16,384 | `ftdm_depth_von_mangoldt` | `farey` | 0.0677 | 2.475 | 3.398 | 0.1619 | 0.4526 | FAIL | PASS | 5.94e-16 |
| 32,768 | `ftdm_depth_von_mangoldt` | `farey` | 0.0419 | 2.837 | 3.888 | 0.1298 | 0.5276 | FAIL | PASS | 3.47e-16 |
| 65,536 | `ftdm_depth_von_mangoldt` | `farey` | 0.0256 | 3.256 | 4.389 | 0.1435 | 0.5236 | FAIL | PASS | 4.64e-16 |
| 131,072 | `ftdm_depth_von_mangoldt` | `farey` | 0.0153 | 3.532 | 4.887 | 0.1426 | 0.5670 | FAIL | PASS | 6.39e-16 |
| 262,144 | `ftdm_depth_von_mangoldt` | `farey` | 0.0090 | 3.984 | 5.386 | 0.0760 | 0.5606 | FAIL | PASS | 7.00e-16 |
| 16,384 | `g1_owner3_smooth` | `farey` | 0.0677 | 1.646 | 1.780 | 0.1693 | 0.5824 | FAIL | PASS | 6.81e-16 |
| 32,768 | `g1_owner3_smooth` | `farey` | 0.0419 | 1.841 | 1.995 | 0.1569 | 0.5320 | FAIL | PASS | 5.80e-16 |
| 65,536 | `g1_owner3_smooth` | `farey` | 0.0256 | 2.093 | 2.220 | 0.0856 | 0.5917 | FAIL | PASS | 4.75e-16 |
| 131,072 | `g1_owner3_smooth` | `farey` | 0.0153 | 2.235 | 2.454 | 0.1511 | 0.6514 | FAIL | PASS | 6.80e-16 |
| 262,144 | `g1_owner3_smooth` | `farey` | 0.0090 | 2.482 | 2.699 | 0.1778 | 0.7081 | FAIL | PASS | 6.12e-16 |
| 16,384 | `prime_sharp` | `farey` | 0.0677 | 2.156 | 3.012 | 0.1364 | 0.2739 | FAIL | PASS | 3.89e-16 |
| 32,768 | `prime_sharp` | `farey` | 0.0419 | 2.526 | 3.522 | 0.1240 | 0.3009 | FAIL | PASS | 4.90e-16 |
| 65,536 | `prime_sharp` | `farey` | 0.0256 | 2.899 | 3.950 | 0.0903 | 0.3596 | FAIL | PASS | 5.14e-16 |
| 131,072 | `prime_sharp` | `farey` | 0.0153 | 3.184 | 4.418 | 0.1138 | 0.3529 | FAIL | PASS | 3.40e-16 |
| 262,144 | `prime_sharp` | `farey` | 0.0090 | 3.625 | 4.914 | 0.0601 | 0.3999 | FAIL | PASS | 6.91e-16 |
| 16,384 | `prime_smooth` | `farey` | 0.0677 | 2.513 | 3.471 | 0.1604 | 0.4647 | FAIL | PASS | 5.47e-16 |
| 32,768 | `prime_smooth` | `farey` | 0.0419 | 2.867 | 3.893 | 0.1296 | 0.5265 | FAIL | PASS | 4.33e-16 |
| 65,536 | `prime_smooth` | `farey` | 0.0256 | 3.279 | 4.420 | 0.1416 | 0.5304 | FAIL | PASS | 5.02e-16 |
| 131,072 | `prime_smooth` | `farey` | 0.0153 | 3.550 | 4.948 | 0.1422 | 0.5653 | FAIL | PASS | 8.16e-16 |
| 262,144 | `prime_smooth` | `farey` | 0.0090 | 3.996 | 5.422 | 0.0768 | 0.5625 | FAIL | PASS | 4.27e-16 |
| 16,384 | `catalan_chi4_smooth` | `primorial` | 0.0191 | 3.087 | 3.756 | 0.5030 | 1.3714 | FAIL | FAIL | 5.47e-16 |
| 32,768 | `catalan_chi4_smooth` | `primorial` | 0.0107 | 3.433 | 4.223 | 0.4260 | 1.4283 | FAIL | FAIL | 5.07e-16 |
| 65,536 | `catalan_chi4_smooth` | `primorial` | 0.0076 | 3.787 | 4.765 | 0.3929 | 1.3505 | FAIL | FAIL | 5.02e-16 |
| 131,072 | `catalan_chi4_smooth` | `primorial` | 0.0041 | 4.083 | 5.226 | 0.4075 | 1.4881 | FAIL | FAIL | 6.80e-16 |
| 262,144 | `catalan_chi4_smooth` | `primorial` | 0.0023 | 4.476 | 5.646 | 0.2419 | 1.6077 | FAIL | FAIL | 4.27e-16 |
| 16,384 | `ftdm_depth_von_mangoldt` | `primorial` | 0.0191 | 2.734 | 3.747 | 0.1923 | 0.4974 | FAIL | PASS | 5.94e-16 |
| 32,768 | `ftdm_depth_von_mangoldt` | `primorial` | 0.0107 | 3.086 | 4.210 | 0.1660 | 0.5722 | FAIL | PASS | 3.47e-16 |
| 65,536 | `ftdm_depth_von_mangoldt` | `primorial` | 0.0076 | 3.454 | 4.624 | 0.1397 | 0.5536 | FAIL | PASS | 4.64e-16 |
| 131,072 | `ftdm_depth_von_mangoldt` | `primorial` | 0.0041 | 3.722 | 5.103 | 0.1621 | 0.5966 | FAIL | PASS | 6.39e-16 |
| 262,144 | `ftdm_depth_von_mangoldt` | `primorial` | 0.0023 | 4.176 | 5.621 | 0.0983 | 0.5877 | FAIL | PASS | 7.00e-16 |
| 16,384 | `g1_owner3_smooth` | `primorial` | 0.0191 | 1.764 | 1.900 | 0.1659 | 0.6237 | FAIL | PASS | 6.81e-16 |
| 32,768 | `g1_owner3_smooth` | `primorial` | 0.0107 | 1.952 | 2.123 | 0.1590 | 0.5634 | FAIL | PASS | 5.80e-16 |
| 65,536 | `g1_owner3_smooth` | `primorial` | 0.0076 | 2.179 | 2.302 | 0.1000 | 0.6146 | FAIL | PASS | 4.75e-16 |
| 131,072 | `g1_owner3_smooth` | `primorial` | 0.0041 | 2.314 | 2.531 | 0.1480 | 0.6744 | FAIL | PASS | 6.80e-16 |
| 262,144 | `g1_owner3_smooth` | `primorial` | 0.0023 | 2.563 | 2.769 | 0.1907 | 0.7305 | FAIL | PASS | 6.12e-16 |
| 16,384 | `prime_sharp` | `primorial` | 0.0191 | 2.531 | 3.449 | 0.1837 | 0.3195 | FAIL | PASS | 3.89e-16 |
| 32,768 | `prime_sharp` | `primorial` | 0.0107 | 2.911 | 3.993 | 0.1882 | 0.3453 | FAIL | PASS | 4.90e-16 |
| 65,536 | `prime_sharp` | `primorial` | 0.0076 | 3.218 | 4.290 | 0.1242 | 0.3970 | FAIL | PASS | 5.14e-16 |
| 131,072 | `prime_sharp` | `primorial` | 0.0041 | 3.502 | 4.766 | 0.1751 | 0.3871 | FAIL | PASS | 3.40e-16 |
| 262,144 | `prime_sharp` | `primorial` | 0.0023 | 3.950 | 5.283 | 0.0961 | 0.4359 | FAIL | PASS | 6.91e-16 |
| 16,384 | `prime_smooth` | `primorial` | 0.0191 | 2.774 | 3.781 | 0.1909 | 0.5106 | FAIL | PASS | 5.47e-16 |
| 32,768 | `prime_smooth` | `primorial` | 0.0107 | 3.119 | 4.212 | 0.1826 | 0.5710 | FAIL | PASS | 4.33e-16 |
| 65,536 | `prime_smooth` | `primorial` | 0.0076 | 3.478 | 4.662 | 0.1415 | 0.5607 | FAIL | PASS | 5.02e-16 |
| 131,072 | `prime_smooth` | `primorial` | 0.0041 | 3.741 | 5.147 | 0.1602 | 0.5948 | FAIL | PASS | 8.16e-16 |
| 262,144 | `prime_smooth` | `primorial` | 0.0023 | 4.189 | 5.642 | 0.0992 | 0.5897 | FAIL | PASS | 4.27e-16 |

## Scaling Slopes vs. $\ln X$ (Negative Slope Required to Break Barrier)

| Signal | Arc Mode | Binary $\rho_{\text{bin}}$ Slope vs $\ln X$ | Ternary $\rho_{\text{tern}}$ Slope vs $\ln X$ | Verdict |
|:---|:---|---:|---:|:---|
| `catalan_chi4_smooth` | `farey` | +0.5235 | +0.0907 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `catalan_chi4_smooth` | `primorial` | +0.4946 | +0.0768 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `ftdm_depth_von_mangoldt` | `farey` | +0.5356 | +0.0368 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `ftdm_depth_von_mangoldt` | `primorial` | +0.5079 | +0.0296 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `g1_owner3_smooth` | `farey` | +0.2979 | +0.0535 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `g1_owner3_smooth` | `primorial` | +0.2829 | +0.0468 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `prime_sharp` | `farey` | +0.5187 | +0.0439 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `prime_sharp` | `primorial` | +0.4949 | +0.0396 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `prime_smooth` | `farey` | +0.5266 | +0.0338 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
| `prime_smooth` | `primorial` | +0.4979 | +0.0263 | PARSEVAL WALL CONFIRMED (grows ~ c * ln X) |
