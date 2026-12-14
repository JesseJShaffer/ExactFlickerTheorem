# Codex Batch 15 Strict-EFT Prompt & Verification Specification

**Created:** `2026-11-26`  
**Supersedes Seed:** Section 3 of [Codex_Batch14_Strict_EFT_Prompt.md](Codex_Batch14_Strict_EFT_Prompt.md)  
**Verified Upstream Baseline:** `8,928`-job unified build PASS (`152/152` canonical `< 900`L `--strict-mathlib`, `GRH43a`/`GRH43b`, `G2.49` `618`L, `G2.50` `313`L, `G2.51` `326`L, `R14` `548`L).

---

## Copy-Pasteable Strict-EFT Codex Batch 15 Prompt

```text
You are executing Codex GapPlacement Batch 15 inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Codex_GapPlacement_Batch15/`.

HARD WORKSPACE & EPISTEMIC RULES (NON-NEGOTIABLE):
1. File Isolation: Write ONLY inside `ExactFlickerTheorem/research/Codex_GapPlacement_Batch15/`. Do NOT edit any `.lean` file, `lakefile.toml`, `Tracking/`, or canonical specsheets. Do NOT run `git commit` or `git push`.
2. Mandatory 3-Way Epistemic Separation:
   - Tier (A): Universal all-scale exact identities (proved symbolically / true for all parameters to infinity; zero finite cutoffs baked into claims).
   - Tier (B): Exact mathematical scope conditions where a sufficient bound holds or breaks (state exact witness & boundary).
   - Tier (C): Verified finite computational domains only (exact integers / mpmath floats, SHA-256 receipts, never extrapolated as universal proof).
3. Enforce All 8 ExactFlickerTheorem (EFT) Invariants (NO Generic Fallbacks):
   - Pure PA-PA (`1 & 1` only) from exact `Φ_{0→t}` (`A.1 + A.3 + A.4`); never dilute with partial `P-2`/`SQ-A` or black-box prime filters.
   - Disjoint LPF/GPF first-ownership (`#067` `minFac` / quotient-shear): zero double-counting, never cite raw-strike `log log E` overlap blowup.
   - Full uncollapsed OMC 6-cardinality conservation + Subset-2 tensor + `F37` + chiral `χ_4` Catalan weight `χ_4(n)/n^2` (`#150` `RationalPincer` / Abel summation; NEVER cancel `χ_4(x_L) * χ_4(E - x_L)`).
   - `A.7` One-Arm Ratchet Repeating Middle (Midpoint Inside-Out + Extremis Outside-In) respecting `GB-GUARD-12`/`13`/`15`/`16` (cubic `k = 3`, `R = 2`, `W = F - U` on anchored factorial rungs; explicitly check first uncovered lag after interior advances and factorial promotion seams).
   - Master factorial anchor `N!` + K-orials (`7!/3! = 840`) + Primorial `P_k#` / K-orial contributor limits (`G2.49`: `P_4# = 210` is first `P-4`; rough `n < korialPrimeProd m (r+1) => ω(n) <= r`) + `X^k` reciprocity (`G2.41b`) + `#024` `x^2`-absorbers (`sqFreePart * sqRootPart^2`).
   - 3-pair Mod-12 split (`E00/E06`, `E04/E10` `8/8` square immunity, `E02/E08` progressive `M_N = 4 W_N` extinction) & `#149` Twin `8/8` Mod-30 square immunity (`{3, 21}` struck).
   - Mirrored Smooth Flicker Model-B `r = -1` cancellation (`omcModelBRankWeight (-1)` / `twinModelBRankWeight (-1)`, annihilating `B + ell > 0` powered terms).
4. Audit, Runtime & Custody Requirements:
   - Emit `prospective_batch15_spec.json` BEFORE running heavy sweeps; rebuild byte-for-byte (`byte_identical = true` for `t1`–`t5`); emit `b15_batch.py`, `batch15_summary.csv`, `batch15_audit.json`, `ARITHMETIC_IDENTITIES_Batch15.md`, and `REPORT_Codex_GapPlacement_Batch15.md`.
   - Enforce `soundness_violations = 0`. Keep Goldbach measured runtime share strictly `< 25%` of total batch CPU/wall time.

FIVE REQUIRED TRACKS:

- Track T1 (Legendre `10^{10}`–`10^{11}` Local Occupancy & `LEG-GUARD-03`/`04` Endpoint Weight Attack):
  1. Extend Batch 14's exact `#017` `gcd`-reduced clipped quotient clock + `#125` orthogonal `depthBandH` (`H_e = p D_e - D_{e-1}`) + `lastCutGroupedCap` across wider physical anchors `{2310, 4620, 30030, 60060}` up to shells in `10^{10}`–`10^{11}`, measuring `(K/m) * Cbar / (m+1)` and explaining the `10^8 -> 10^9` sub-`S^{-4/5}` deceleration from B14.
  2. Pair with `G2.50` (`LegendreFTDMPrimorialPincerBridge.lean`): decompose trimmed dense cofactor endpoint weights by `korialPrimeProd` distinct-contributor count (`ω`) and `#125` `depthBandH`, computing exact `#150` `RationalPincer` enclosures on `κ_trim` (avoiding assuming empirical `O(1)` flatness per `LEG-GUARD-03`/`04`).

- Track T2 (Twin Primes `β ∈ [0.20, 0.34]`, Mod-`2310` vs Mod-`210` Fréchet & Gate 4 Inert-Champion `InertSmall`):
  1. Sweep `β ∈ [0.20, 0.34]` and `γ ∈ [0.40, 0.45]` comparing aligned Mod-`2310` (`135` twin-admissible classes) vs Mod-`210` (`15` twin-admissible classes out of `48` units, `R14`) Fréchet quotient cells (`⌊x / W⌋`) using `#149` Mod-30 square immunity and `G2.47` two-level grouped occupancy.
  2. On Gate 4 Inert-Champion Korial-3 carriers `S_mm ⊆ [q^2, q^3)` (`D ∈ {163, 10343, 77683, 85507}`), partition `S_mm`, `InertSmall_lo`, `InertSmall_hi`, and `S_bothComp` across the `15` Mod-210 twin-admissible classes (`SplitSmall = 0`), log `twinModelBRankWeight (-1)` invariance (zero squares in `S_mm`), and record per-class vs global Chernoff `L_mm` survival (`R13a→R14`).

- Track T3 (`10^9` Active `H1` Cofactor Producer — 32-Bit Middle-Conductor Upgrade):
  1. Upgrade the reused H1 middle-conductor index representation from 16-bit to 32-bit (eliminating the `78,498`-entry overflow at `10^9`) so `C_{feas} = C_+`, `Fine-14` (`e = ρ + 2s + 3c`), and both centered and uncentered Cauchy–Schwarz prime floors run cleanly through `S = 10^9`.
  2. Cross-check `LEG-GUARD-03`/`04` trimmed dense endpoint concentration with `korialPrimeProd` distinct-contributor strata (`ω = 1, 2, 3, ...`) at `S = 10^9`.

- Track T4 (Goldbach `13!` Full Slide, Non-Empty Local Apertures & Chiral Catalan × `Model-B` — Strictly `< 25%` Runtime):
  1. Respecting `GB-GUARD-15`/`16`, run cubic `k = 3` (`R = 2`, exact `W = F - U`) and `W0↔W0` / `W0↔W1` half-bridge checks at promotion seams up to `13! = 6,227,020,800` (check first uncovered lag after interior advances + promotion seam).
  2. Diagnose exact width/offset conditions guaranteeing `F > U` (preventing isolated `F = U = 4` empty local apertures like `E = 479,001,610` in `W0–W0` width `720`).
  3. On `G2.51` fixtures (`GoldbachOMCCatalanSmoothFlickerPincerBridge.lean`), record unweighted `W(E)` vs `omcModelBRankWeight (-1)` (`2 * sqf_upper`) vs chiral `χ_4` Catalan prefix sums `C_s(X)` (`#150` `RationalPincer` Abel width) strictly separated from unweighted cardinalities.

- Track T5 (Stage 10 Untruncated PrimeEX `M_D^{PX}(v)` & `GRH45` `lcmAnchor` Gabor–Weil Companion):
  1. Extending `GRH43a` (`r_D^{PX}` untruncated `ζ(s)/ζ(2s)·L(s, χ)`) and `GRH42`, scan odd real primitive discriminants up to `D ≤ 500,000` (with 50+ digit `mpmath` precision) to find discriminants satisfying BOTH `D > 64π²` AND `L(1, χ_{-D}) < 0.24732` (plus the `M_D^{PX}` `n = 1` threshold `(π^2/6) * 0.24732`), comparing single-integrated `M_D(v)`, iterated `M_D^{(2)}(v)`, and complete PrimeEX `M_D^{PX}(v)`.
  2. In `GRH34`/`GRH43b` Gabor–Weil Toeplitz matrices (`AllDimWeilToeplitzSpectralAndSquarorialEngine.lean`), test whether splitting by `GRH43b`'s `k`-free Euler factor (`k = 2, 3`) and `lcmAnchor B` improves `λ_min - C_tail` margins under explicit `RH-GUARD-25a/b/c` guardrails.
```
