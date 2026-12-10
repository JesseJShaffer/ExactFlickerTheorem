"""ExactFlickerTheorem (EFT) Shared Python + C++17 Exact-Integer Kernel Library (`v3.29-research`).

Architecture:
- `eft_kernel_lib.ref`: 100% pure Python-3 stdlib reference layer with `@lean_spec` contracts.
- `eft_kernel_lib.native`: Programmatically documented C++17 exact-integer builder & fast kernels
  (compiled binaries live outside `.git` under `$EFT_SPACE_DIR/bin/`).
- `eft_kernel_lib.engines`: Ten core operational engines pulling strictly from Precomputed Spaces #1 & #2:
  1. `species_filters` (`#023`, `#027`, `#068`, `#146`, `#162`)
  2. `flicker_engine` (`#016`, `#043`, `#161`, `#163`, `#165`, `#166`, `#171`)
  3. `shadow_wave_burau` (`#049`, `#052`, `#088`, `#170`, `#172`)
  4. `newtonian_transforms` (`#085`, `RW-2`, `P37-D`, `Lemniscate inv3D`, `!0`)
  5. `omc_mur_shield` (`#067-#071`, all 9 OMC variations, 3-Universe Adapters, `p5_2d_diag_m2`, `T5`)
  6. `inverse_flicker_wave` (`16-M3` Flicker + Inverse Flicker full wave, `wOrth`, `24-M1` pullback & quartet excess)
  7. `semiprime_witness_secant` (`#107/#108` Semiprime Witness, `OvercomingSelbergParity`, Return/Packing, `C_3` Secant)
  8. `cubic_polynomial_solvers` (`17-M1` Cardano band-collapse, `17-M3` Fuss-Catalan cubic solver, `24-M4`/`25-M4b` RSC cubic)
  9. `native_erh_euler_catalan` (`GRH42` PrimeEX `M_D^(2K)`, `GRH48b`/`41-M2a` Pure-Q Fejer-Weil, `15-M5` Lemniscate, `GRH19b` GORZ)
  10. `v328_receiver_primitives` (`v3.28.0` compiled Lean receivers: `Phi_beta`, `A.7` Extremis, clamped `rho_eff`, signed OMC telescope, `#084` wall, `K_q=2`, `self-QR`, `(2a)/(2c)`, `17-M3`, Unified `#084+#159` Ring, `h_90`, `#085` `2*sigma-1`, cubic B-spline `L D L^T`, `16-M3` quartet, pure-int IVT)
"""
from __future__ import annotations

__version__ = "3.29.0-research"
