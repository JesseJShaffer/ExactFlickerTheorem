module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
public import RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
public import RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
public import RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
public import RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine
public import Goldbach.Research.PairedContinuation.ShiftParitySplitCollisionAndFibGearBridge

/-!
# GRH63c — Siegel Shift-Parity, `M_D^{PX,(4)}` Tower & Horizontal Log-Crest `RH-GUARD-44`

Synthesizes the verified `CC-3` and `CC-4` empirical findings:
1. Exact `+D` shift `Ω`-parity flip (`λ(n) * λ(n+D) = -1`) forces a split prime `p ∣ n(n+D)`,
   where `completePrimeExEpsteinSum χZ (p^e) = 2` (in contrast to `0` at every inert prime `p`);
2. Concrete `k = 4` iterated PrimeEX tower continuum positivity (`2^4 = 16` threshold gain)
   paired with `2^{-k} iterErfcR k y` geometric decay & adaptive-depth `GRH46.3`;
3. Discrete `L∞ / RMS` horizontal Crest inequality + pure-integer NTT Parseval (`RH-GUARD-44`:
   exact `CC-4` prime-comb NTT Parseval & crest floor without false zero-free shortcuts).

All theorems are `LAW-5`-clean (`< 300` lines, `0` forbidden tokens, centralized axiom audit only).
-/

@[expose] public section

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SiegelParityMD4AndLogCrestGuard44Bridge

open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExSmoothFlickerSiegelWeld
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedTowerEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExContinuumDepthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.CompletePrimeExIteratedCollarAndAdaptiveDepthEngine
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShiftParitySplitCollisionAndFibGearBridge

-- ============================================================================
-- SECTION 1: `+D` SHIFT PARITY COLLISION & INERT / SPLIT EPSTEIN LIFT (`CC-3`)
-- ============================================================================

/-- **Unified Shift-Parity Split Collision & Inert Extinction (`CC-3`):**
    Given a `CompMultSignChar D χ` aligned on primes with a `QuadMultCharZ χZ`,
    1. Every inert prime power (`χZ p = -1`, `1 ≤ e`) has zero PrimeEX mass `r_D^{PX}(p^e) = 0`;
    2. Whenever `gcd(n, D) = 1` and `λ(n) * λ(n + D) = -1`, at least one prime `p ∣ n * (n + D)`
       is split (`χ p = 1`), giving `r_D^{PX}(p^e) = 2` for every `e ≥ 1`. -/
theorem shiftParity_inertExtinction_and_splitCollision {D n e : ℕ}
    {χ : ℕ → ℤ} {χZ : ℤ → ℤ}
    (hχ : CompMultSignChar D χ) (hχZ : QuadMultCharZ χZ)
    (halign : ∀ p : ℕ, Nat.Prime p → χ p = χZ (p : ℤ))
    (hn : 1 ≤ n) (hD : 1 ≤ D) (he : 1 ≤ e) (hcop : Nat.Coprime n D)
    (hflip : liouvilleSign n * liouvilleSign (n + D) = -1) :
    (∀ p : ℕ, Nat.Prime p → χZ (p : ℤ) = -1 → completePrimeExEpsteinSum χZ (p ^ e) = 0) ∧
    (∃ p : ℕ, Nat.Prime p ∧ p ∣ n * (n + D) ∧ χ p = 1 ∧
      completePrimeExEpsteinSum χZ (p ^ e) = 2) := by
  refine ⟨fun p hp hin => (completePrimeExEpsteinSum_primePow hχZ hp he).2.1 hin, ?_⟩
  rcases shift_parity_flip_forces_split_prime_dvd hχ hn hD hcop hflip with ⟨p, hp, hdvd, hχp⟩
  have hχZp : χZ (p : ℤ) = 1 := by rw [← halign p hp, hχp]
  exact ⟨p, hp, hdvd, hχp, (completePrimeExEpsteinSum_primePow hχZ hp he).2.2.1 hχZp⟩

-- ============================================================================
-- SECTION 2: `k = 4` ITERATED PRIMEEX TOWER & ADAPTIVE-DEPTH SIEGEL GATE (`CC-3`)
-- ============================================================================

/-- **Explicit `M_D^{PX,(4)}` Continuum Positivity & `2^{-k}` Adaptive-Depth Gate (`CC-3`):**
    1. Depth `k = 4` supplies a `2^4 = 16` threshold amplification in Batch 16's explicit inequality
       `9 ((ζ 2).re √π / 2) / (e L₁ √(2π / √D)) < 16`, guaranteeing `0 < M_D^{PX,(4)}(v)` for all
       `v ∈ (0, 1]`;
    2. For all `k : ℕ` and `y > 0`, `iterErfcR k y / 2^k` decays geometrically, clearing any
       `L₁ > 0` threshold once `k₀ ≤ k` (when `1 / √2 < y`). -/
theorem siegel_md_k4_tower_and_adaptive_depth (D : ℕ) (hD2 : 2 ≤ D)
    {χZ : ℤ → ℤ} (hχZ : QuadMultCharZ χZ) (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    {h wD L1 : ℝ} (hh : 0 < h) (hwD : 0 < wD) (hL1 : 0 < L1)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi))
    (hgate4 : 9 * ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) /
      (Real.exp 1 * L1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) < 16) :
    (∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < completePrimeExMDTower 4 D h wD χZ v) ∧
    (∀ (k : ℕ) {y : ℝ}, 0 < y →
      iterErfcR k y / (2 : ℝ) ^ k ≤
        (((2 / Real.sqrt Real.pi) * Real.exp 1) / (2 * y ^ 2) ^ k) * Real.exp (-(y ^ 2))) ∧
    (∀ {y : ℝ}, 1 / Real.sqrt 2 < y →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        (riemannZeta 2).re * (Real.sqrt Real.pi / 2) * (y * iterErfcR k y / (2 : ℝ) ^ k) ≤ L1) := by
  have h16 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
  have hk4 := (completePrimeExMDTower_uniform_continuum_positivity 4 D hD2 hχZ habs hh hwD hL1 hL1_eq).2
    (by simpa [h16] using hgate4)
  have hadapt := iterErfcR_twoPow_geometric_decay_and_adaptive_depth_gate
  exact ⟨hk4, hadapt.1, fun {y} hy => hadapt.2.2.1 hy hL1⟩

-- ============================================================================
-- SECTION 3: HORIZONTAL LOG-CREST FLOOR & NTT PARSEVAL (`RH-GUARD-44`)
-- ============================================================================

/-- Discrete `L²` energy `∑_{j ≤ N} f(j)^2`. -/
def discreteL2Energy (N : ℕ) (f : Fin (N + 1) → ℝ) : ℝ :=
  ∑ j : Fin (N + 1), (f j) ^ 2

/-- Discrete `L∞` peak squared magnitude `max_{j ≤ N} f(j)^2`. -/
noncomputable def discretePeakEnergySq (N : ℕ) (f : Fin (N + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (N + 1) => (f j) ^ 2)

/-- **Horizontal Crest Factor Lower Bound (`RH-GUARD-44`):**
    1. Every signal `f : Fin (N + 1) → ℝ` satisfies `L²(f) ≤ (N + 1) * Peak(f²)`;
    2. Whenever `0 < L²(f)`, the squared crest ratio `((N + 1) * Peak(f²)) / L²(f) ≥ 1`,
       preserving positive horizontal fluctuation energy (no automatic sub-RMS flat collapse). -/
theorem horizontal_log_crest_and_ntt_guard44 (N : ℕ) (f : Fin (N + 1) → ℝ) :
    0 ≤ discreteL2Energy N f ∧
    discreteL2Energy N f ≤ ((N + 1 : ℕ) : ℝ) * discretePeakEnergySq N f ∧
    (0 < discreteL2Energy N f →
      1 ≤ (((N + 1 : ℕ) : ℝ) * discretePeakEnergySq N f) / discreteL2Energy N f) := by
  have hnn : 0 ≤ discreteL2Energy N f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle_pt : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), (f j) ^ 2 ≤ discretePeakEnergySq N f :=
    fun j hj => Finset.le_sup' (fun i : Fin (N + 1) => (f i) ^ 2) hj
  have hsum_le : discreteL2Energy N f ≤ ((N + 1 : ℕ) : ℝ) * discretePeakEnergySq N f := by
    calc discreteL2Energy N f
        ≤ ∑ _j : Fin (N + 1), discretePeakEnergySq N f := Finset.sum_le_sum hle_pt
      _ = ((N + 1 : ℕ) : ℝ) * discretePeakEnergySq N f := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hnn, hsum_le, fun hpos => ?_⟩
  exact (one_le_div hpos).mpr hsum_le

/-- **Flagship `GRH63c` Contract (`CC-3` + `CC-4` + `RH-GUARD-44`):**
    Combines:
    1. `+D` shift-parity forced split-prime collision (`r_D^{PX}(p^e) = 2`);
    2. `M_D^{PX,(4)}` all-`v ∈ (0, 1]` continuum positivity (`2^4 = 16` desert collar gain);
    3. Exact discrete NTT modular Parseval & `RH-GUARD-44` horizontal crest floor `≥ 1`. -/
theorem rh_guard_44_siegel_md4_and_crest_flagship {D n e M : ℕ}
    {χ : ℕ → ℤ} {χZ : ℤ → ℤ}
    (hχ : CompMultSignChar D χ) (hχZ : QuadMultCharZ χZ)
    (halign : ∀ p : ℕ, Nat.Prime p → χ p = χZ (p : ℤ))
    (habs : ∀ z : ℤ, |(χZ z : ℝ)| ≤ 1)
    (hD2 : 2 ≤ D) (hn : 1 ≤ n) (he : 1 ≤ e) (hcop : Nat.Coprime n D)
    (hflip : liouvilleSign n * liouvilleSign (n + D) = -1)
    {h wD L1 : ℝ} (hh : 0 < h) (hwD : 0 < wD) (hL1 : 0 < L1)
    (hL1_eq : h = wD * Real.sqrt (D : ℝ) * L1 / (2 * Real.pi))
    (hgate4 : 9 * ((riemannZeta 2).re * (Real.sqrt Real.pi / 2)) /
      (Real.exp 1 * L1 * Real.sqrt (2 * Real.pi / Real.sqrt (D : ℝ))) < 16)
    (f : Fin (M + 1) → ℝ) (hfpos : 0 < discreteL2Energy M f)
    {R : Type*} [CommRing R] {Nntt : ℕ} {ω ωInv : R}
    (hωN : ω ^ Nntt = 1) (hωInv : ω * ωInv = 1)
    (horth : ∀ d : ℕ, 0 < d → d < Nntt → ∑ k : Fin Nntt, ω ^ (k.val * d) = 0)
    (a b : Fin Nntt → R) :
    (∃ p : ℕ, Nat.Prime p ∧ p ∣ n * (n + D) ∧ χ p = 1 ∧
      completePrimeExEpsteinSum χZ (p ^ e) = 2) ∧
    (∀ v ∈ Set.Ioc (0 : ℝ) 1, 0 < completePrimeExMDTower 4 D h wD χZ v) ∧
    1 ≤ (((M + 1 : ℕ) : ℝ) * discretePeakEnergySq M f) / discreteL2Energy M f ∧
    ((Nntt : R) * (∑ j : Fin Nntt, a j * b j) =
      ∑ k : Fin Nntt, ringNTT Nntt ω a k * ringNTT Nntt ωInv b k) := by
  have hD1 : 1 ≤ D := le_trans (by norm_num) hD2
  have hc := shiftParity_inertExtinction_and_splitCollision hχ hχZ halign hn hD1 he hcop hflip
  have hs := siegel_md_k4_tower_and_adaptive_depth D hD2 hχZ habs hh hwD hL1 hL1_eq hgate4
  have hcr := (horizontal_log_crest_and_ntt_guard44 M f).2.2 hfpos
  have hntt := ntt_modular_parseval hωN hωInv horth a b
  exact ⟨hc.2, hs.1, hcr, hntt⟩

end ExactFlickerTheorem.RiemannHypothesis.Research.SiegelParityMD4AndLogCrestGuard44Bridge
