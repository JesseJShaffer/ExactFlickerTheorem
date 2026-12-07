# Gap Evolution & First-Incidence Limit Suite (`00`–`11` + AVX2 Rust Kernel)

Self-contained staging subfolder queued as **`Run 39C`** (immediately after Stage 1 / `Run 39B` native EFT testing).

## Contents
- **Pullback & Merit-20 Orchestrator Core (`00`–`03c`):** `00_pullback_orchestrator.py`, `01_lucas_pullback_scout.py`, `02_omc_gap_decomposer.py`, `03_primorial_shear_record_hunter.py`, `03b_stepback_merit20_ratchet.py`, `03c_burau_tensor_state_planner.py`.
- **Native AVX2 Rust Ray Accelerator:** `fiveiber_gap_ray_avx2.rs`, `libfiveiber_gap_ray_avx2.so`, `fiveiber_targeted_resolver_v2.py`.
- **First-Incidence Normalization, Burau Wiring & RSC Two-Pattern Evolution (`08`–`11`):**
  - `08_primorial_shear_burau_merit20_lab.py` (with `prime_gaps_merit20/{checkpoints,logs,precompute}/` for `p53 / p71 / p109`)
  - `09_first_incidence_derivative_normalizer.py` → `first_incidence_norm_lab/` (`820` proven first occurrences from `allgaps.sql`, `792` contiguous to `g = 1,584`, `R^2 = 0.9947`)
  - `10_first_incidence_burau_wiring_bridge.py` + `research_crt_decollimation_qmax_tradeoff.py` (`W_2S` `rmse = 0.633` nats / log-free `W2_dyS` `0.916` bits, targeting `g = 1,586`)
  - `11_rsc_two_pattern_classifier.py` → `rsc_two_pattern_lab/` (`787` contiguous gaps audited: `d_K_all t = -29.83`, `d_P2 t = +23.25`, Pattern 1 evolution `66.7% -> 43.6% -> 27.3% -> 20.0%` across `sqrt(p1)/H` clash bands!)
- **Reference Database:** `allgaps.sql` (local SQLite prime-gap database; kept locally in this folder).

## Run Order (from inside this folder)
1. `python3 -B 09_first_incidence_derivative_normalizer.py`
2. `python3 -B 10_first_incidence_burau_wiring_bridge.py`
3. `python3 -B 11_rsc_two_pattern_classifier.py`
4. `python3 -B 08_primorial_shear_burau_merit20_lab.py` / `00_pullback_orchestrator.py`
