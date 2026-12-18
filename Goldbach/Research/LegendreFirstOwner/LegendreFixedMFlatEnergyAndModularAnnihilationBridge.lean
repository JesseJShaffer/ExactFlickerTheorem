import Goldbach.Research.LegendreFirstOwner.FixedParentChartHarmonic
import Goldbach.Research.LegendreFirstOwner.OuroborosReciprocalCollisionIdentity
import Goldbach.Research.ShiftedGammaPrimeRails.OperationalPowerLadderTShell

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.LemniscateOuroboros
open ExactFlickerTheorem.Research.ShiftedGammaPrimeRailsAndGoldbachBridge

variable {N b p P x m a d k t : ℕ}

/-!
# `v3.80.0` Module 1 — Fixed-`M` Flat Second-Moment Wall (`E_flat < 1/ρ`), Separated Stopping-Time Crossing, Exact Species Dyadic Support Floor, Discrete Integer `null_cost` Optimality & Signed 2-Adic Modular Annihilation Tower

Pure-discrete (`ℕ` / `ℤ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of the parity-breaking & algebraic discoveries verified in
`ParityBreakAndOption2ProbeLab_v380` (`W1`, `W2`, `W4`, `v380_addons.py`, `recompute_independent.py`):

1. **Fixed-`M` Flat Second-Moment Wall (Zero `r_p` Circularity!) & Separated Stopping-Time Crossing:**
   - `quadFlatEnergy_ge_inv_rho_of_prime_free` & `shell_prime_of_quadFlatEnergy_lt_inv_rho`:
     proves `quadCount P_acc N P = 0 → 1 ≤ heightRate * quadFlatEnergy` with fixed denominator `M²`.
   - `quad_stopping_time_prefix_and_crossing_bound`: separates strict prefix `(a, p_* - 1]`
     (`r_{p-1}, r_p ≥ θ * M`) from the single crossing strike `p_*` (`r_{p_* - 1} ≥ θ * M`, `r_{p_*} < θ * M`).
2. **Exact Species Support Floors (Paley–Zygmund + Open-Gap-Free + Power-of-Two Dyadic!):**
   - `support_floor_of_open_gap_free` & `exact_species_dyadic_support_floor`: proves
     `((3 * 2^j - 1) * C₁ - 2 * C₂) ≤ 2 * (2^j)^2 * quadCount P_acc N b` (`100/100` wins over PZ on landmarks!).
   - `quadCount_ge_paley_zygmund`: pure-`ℚ` Paley–Zygmund lower bound `C₁² ≤ M * (C₁ + 2 C₂)`.
3. **Discrete Integer-Constrained Quadratic Energy Optimality (`null_cost`):**
   - `integer_energy_greedy_optimal_of_threshold` & `integer_energy_dominates_continuous_cauchy`:
     exact Lagrangian threshold optimality of greedy marginal-cost allocation `(2j + 1) w_i` under
     individual owner capacities `k_i ≤ h_i`, strictly dominating continuous Cauchy `m² / ∑(1/w_i)`.
4. **Signed 2-Adic Modular Annihilation Tower, Width-`210` Zero-Wrap & Tetrahedral `yTrim`:**
   - `annulusTowerPoly_dvd_two_pow_triangular` (`2^(d*(d+1)/2) ∣ ∏_{j=1}^d (2^j - 2^k)`, `∀ k > d`).
   - `annulusTowerScore_modEq_two_pow_triangular` (`Z_d(S) ≡ D_d * π(S) [ZMOD 2^(d*(d+1)/2)]`, `b = 1`).
   - `width210_primeCount_eq_signed_61_mul_Z3_mod64` (`π(S) = ((61 * Z₃(S)) % 64).toNat` with
     `[2309, 2311)` signed clamping regression witness) + `tetrahedral_yTrim_ordered_triples_eq`.
-/

-- ============================================================================
-- Section 1: Fixed-`M` Flat Second-Moment Wall & Separated Stopping-Time Crossing
-- ============================================================================

/-- Fixed-`M` flat second-moment band energy (ZERO `r_p` in the denominator!). -/
def quadFlatBandEnergy (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b a d : ℕ) : ℚ :=
  (∑ p ∈ quadPrimes P_acc a d, (p : ℚ) * ((quadFiber P_acc N p).card : ℚ) ^ 2) /
    (quadCount P_acc N b : ℚ) ^ 2

/-- Full fixed-`M` flat second-moment energy over accepted primes `(b, P]`. -/
def quadFlatEnergy (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b P : ℕ) : ℚ :=
  quadFlatBandEnergy P_acc N b b P

/-- Exact first-owner depletion telescoping over `(a, d]` in `ℚ`. -/
theorem quadCount_sub_eq_sum_quadFiber (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (had : a ≤ d) :
    (quadCount P_acc N a : ℚ) - (quadCount P_acc N d : ℚ) =
      ∑ p ∈ quadPrimes P_acc a d, ((quadFiber P_acc N p).card : ℚ) := by
  have htel := quad_telescope (N := N) P_acc had (fun t => (t : ℚ))
  rw [← htel]
  refine sum_congr rfl fun p hp => ?_
  have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  have htick := quad_rung_tick (N := N) P_acc hpr
  have hcast : (quadCount P_acc N p : ℚ) + ((quadFiber P_acc N p).card : ℚ) =
      (quadCount P_acc N (p - 1) : ℚ) := by exact_mod_cast htick
  linarith

/-- Pure-`ℚ` weighted Cauchy–Schwarz inequality for positive rational weights `w i > 0`:
`(∑ i ∈ I, f i)^2 ≤ (∑ i ∈ I, 1 / w i) * (∑ i ∈ I, w i * (f i)^2)`. -/
theorem weighted_cauchy_schwarz_rat {ι : Type*} (I : Finset ι) (w f : ι → ℚ)
    (hw : ∀ i ∈ I, 0 < w i) :
    (∑ i ∈ I, f i) ^ 2 ≤
      (∑ i ∈ I, (1 : ℚ) / w i) * (∑ i ∈ I, w i * (f i) ^ 2) := by
  set A : ℚ := ∑ i ∈ I, (1 : ℚ) / w i
  set B : ℚ := ∑ i ∈ I, f i
  set C : ℚ := ∑ i ∈ I, w i * (f i) ^ 2
  have hA_nn : 0 ≤ A := sum_nonneg fun i hi => by have := hw i hi; positivity
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hI_emp : I = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hterm : (0 : ℚ) < (1 : ℚ) / w i := by have := hw i hi; positivity
      have hle := single_le_sum (f := fun j => (1 : ℚ) / w j)
        (fun j hj => by have := hw j hj; positivity) hi
      linarith
    subst hI_emp; simp [A, B, C]
  · have hnn : 0 ≤ ∑ i ∈ I, ((1 : ℚ) / w i) * (B - A * w i * f i) ^ 2 :=
      sum_nonneg fun i hi => by have := hw i hi; positivity
    have hexp : ∑ i ∈ I, ((1 : ℚ) / w i) * (B - A * w i * f i) ^ 2 =
        B ^ 2 * A - 2 * A * B * B + A ^ 2 * C := by
      have hterm : ∀ i ∈ I, ((1 : ℚ) / w i) * (B - A * w i * f i) ^ 2 =
          B ^ 2 * ((1 : ℚ) / w i) - 2 * A * B * f i + A ^ 2 * (w i * (f i) ^ 2) := by
        intro i hi
        have hwi0 : w i ≠ 0 := (hw i hi).ne'
        field_simp [hwi0]; ring
      rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have hmul : 0 ≤ A * (A * C - B ^ 2) := by
      have : A * (A * C - B ^ 2) = B ^ 2 * A - 2 * A * B * B + A ^ 2 * C := by ring
      linarith
    have hsub : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hmul hA_pos
    linarith

/-- **HEADLINE 1A — Fixed-`M` Flat Prime-Free Wall (ZERO `r_p` Circularity!):**
if `0 < quadCount P_acc N b`, `b ≤ P`, and `quadCount P_acc N P = 0`, then
`1 ≤ heightRate (quadPrimes P_acc b P) * quadFlatEnergy P_acc N b P`! -/
theorem quadFlatEnergy_ge_inv_rho_of_prime_free (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (hb : b ≤ P) (hzero : quadCount P_acc N P = 0) :
    (1 : ℚ) ≤ heightRate (quadPrimes P_acc b P) * quadFlatEnergy P_acc N b P := by
  have htel := quadCount_sub_eq_sum_quadFiber (N := N) P_acc hb
  rw [hzero, Nat.cast_zero, sub_zero] at htel
  have hcs := weighted_cauchy_schwarz_rat (quadPrimes P_acc b P)
    (fun p => (p : ℚ)) (fun p => ((quadFiber P_acc N p).card : ℚ))
    (fun p hp => Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hp).1).2.pos)
  rw [← htel] at hcs
  have hm2_pos : (0 : ℚ) < (quadCount P_acc N b : ℚ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm)
  unfold quadFlatEnergy quadFlatBandEnergy heightRate
  rw [mul_div_assoc', one_le_div hm2_pos]
  exact hcs

/-- **HEADLINE 1B — Direct Fixed-`M` Legendre Prime Receiver (ZERO `r_p` Circularity!):** -/
theorem shell_prime_of_quadFlatEnergy_lt_inv_rho (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hn : 1 < N) (hm : 0 < quadCount P_acc N b) (hb : b ≤ N)
    (hlt : heightRate (quadPrimes P_acc b N) * quadFlatEnergy P_acc N b N < 1) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos P_acc hn
  by_contra h0
  have hzero : quadCount P_acc N N = 0 := Nat.le_zero.mp (Nat.le_of_not_gt h0)
  have hge := quadFlatEnergy_ge_inv_rho_of_prime_free P_acc hm hb hzero
  linarith

/-- **HEADLINE 1C — Separated Stopping-Time Prefix & Single Crossing-Strike Bound (`Rev 2 Fix!`):**
Separates the strict prefix `(a, p_* - 1]` (where BOTH `r_{p-1}, r_p ≥ θ * M`) from the single
crossing strike `p_*` (`r_{p_* - 1} ≥ θ * M` and `r_{p_*} < θ * M`), proving non-circular bounds
on both parts without assuming `r_N > 0`! -/
theorem quad_stopping_time_prefix_and_crossing_bound (P_acc : ℕ → Prop) [DecidablePred P_acc]
    {p_star : ℕ} {θ : ℚ} (hm : 0 < quadCount P_acc N b) (hθ : 0 < θ)
    (hpref : ∀ p ∈ quadPrimes P_acc a (p_star - 1),
      θ * (quadCount P_acc N b : ℚ) ≤ (quadCount P_acc N p : ℚ))
    (hbefore : θ * (quadCount P_acc N b : ℚ) ≤ (quadCount P_acc N (p_star - 1) : ℚ)) :
    quadBandEnergy P_acc N b a (p_star - 1) ≤
      quadFlatBandEnergy P_acc N b a (p_star - 1) / (θ + 1 / 16384) ^ 2 ∧
    (p_star : ℚ) * (quadGauge P_acc N (quadCount P_acc N b) p_star *
      ((quadFiber P_acc N p_star).card : ℚ) ^ 2) ≤
      (p_star : ℚ) * ((quadFiber P_acc N p_star).card : ℚ) ^ 2 /
        (((θ + 1 / 16384) * (1 / 16384)) * (quadCount P_acc N b : ℚ) ^ 2) := by
  set M := quadCount P_acc N b
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hm
  have hth_pos : (0 : ℚ) < θ + 1 / 16384 := by linarith
  have hlive_ge : ∀ r : ℕ, θ * (M : ℚ) ≤ (r : ℚ) →
      65536 * ((θ + 1 / 16384) * (M : ℚ)) ≤ (liveRung M r : ℚ) := by
    intro r hr; unfold liveRung; push_cast; linarith
  have hlive_zero : 65536 * ((1 / 16384 : ℚ) * (M : ℚ)) ≤
      (liveRung M (quadCount P_acc N p_star) : ℚ) := by
    unfold liveRung; push_cast
    linarith [Nat.cast_nonneg (α := ℚ) (quadCount P_acc N p_star)]
  constructor
  · unfold quadBandEnergy quadFlatBandEnergy
    rw [div_div, div_eq_mul_inv, mul_comm _ (((M : ℚ) ^ 2 * (θ + 1 / 16384) ^ 2)⁻¹), mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
    have htick := quad_rung_tick (N := N) P_acc hpr
    have hr_p : θ * (M : ℚ) ≤ (quadCount P_acc N p : ℚ) := hpref p hp
    have hr_pm1 : θ * (M : ℚ) ≤ (quadCount P_acc N (p - 1) : ℚ) := by
      have : (quadCount P_acc N p : ℚ) ≤ (quadCount P_acc N (p - 1) : ℚ) := by
        exact_mod_cast (by linarith : quadCount P_acc N p ≤ quadCount P_acc N (p - 1))
      linarith
    have hlw_le : quadGauge P_acc N M p ≤ ((M : ℚ) ^ 2 * (θ + 1 / 16384) ^ 2)⁻¹ := by
      unfold quadGauge liveWeight
      have h1 := hlive_ge _ hr_pm1
      have h2 := hlive_ge _ hr_p
      have hd_pos : (0 : ℚ) < 65536 * ((θ + 1 / 16384) * (M : ℚ)) := by positivity
      have hprod : (65536 * ((θ + 1 / 16384) * (M : ℚ))) *
          (65536 * ((θ + 1 / 16384) * (M : ℚ))) ≤
          (liveRung M (quadCount P_acc N (p - 1)) : ℚ) *
            (liveRung M (quadCount P_acc N p) : ℚ) :=
        mul_le_mul h1 h2 hd_pos.le (lt_of_lt_of_le hd_pos h1).le
      have hden_pos : (0 : ℚ) < (liveRung M (quadCount P_acc N (p - 1)) : ℚ) *
          (liveRung M (quadCount P_acc N p) : ℚ) :=
        mul_pos (live_rung_pos hm _) (live_rung_pos hm _)
      rw [← one_div, div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith
    have hfac_nn : (0 : ℚ) ≤ (p : ℚ) * ((quadFiber P_acc N p).card : ℚ) ^ 2 := by positivity
    calc (p : ℚ) * (quadGauge P_acc N M p * ((quadFiber P_acc N p).card : ℚ) ^ 2)
        = quadGauge P_acc N M p * ((p : ℚ) * ((quadFiber P_acc N p).card : ℚ) ^ 2) := by ring
      _ ≤ ((M : ℚ) ^ 2 * (θ + 1 / 16384) ^ 2)⁻¹ *
            ((p : ℚ) * ((quadFiber P_acc N p).card : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right hlw_le hfac_nn
  · have hlw_cross : quadGauge P_acc N M p_star ≤
        1 / (((θ + 1 / 16384) * (1 / 16384)) * (M : ℚ) ^ 2) := by
      unfold quadGauge liveWeight
      have h1 := hlive_ge _ hbefore
      have h2 := hlive_zero
      have hd1 : (0 : ℚ) < 65536 * ((θ + 1 / 16384) * (M : ℚ)) := by positivity
      have hd2 : (0 : ℚ) < 65536 * ((1 / 16384 : ℚ) * (M : ℚ)) := by positivity
      have hprod : (65536 * ((θ + 1 / 16384) * (M : ℚ))) *
          (65536 * ((1 / 16384 : ℚ) * (M : ℚ))) ≤
          (liveRung M (quadCount P_acc N (p_star - 1)) : ℚ) *
            (liveRung M (quadCount P_acc N p_star) : ℚ) :=
        mul_le_mul h1 h2 hd2.le (lt_of_lt_of_le hd1 h1).le
      have hden_pos : (0 : ℚ) < (liveRung M (quadCount P_acc N (p_star - 1)) : ℚ) *
          (liveRung M (quadCount P_acc N p_star) : ℚ) :=
        mul_pos (live_rung_pos hm _) (live_rung_pos hm _)
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      nlinarith
    have hfac_nn : (0 : ℚ) ≤ (p_star : ℚ) * ((quadFiber P_acc N p_star).card : ℚ) ^ 2 := by positivity
    calc (p_star : ℚ) * (quadGauge P_acc N M p_star * ((quadFiber P_acc N p_star).card : ℚ) ^ 2)
        = quadGauge P_acc N M p_star * ((p_star : ℚ) * ((quadFiber P_acc N p_star).card : ℚ) ^ 2) := by ring
      _ ≤ (1 / (((θ + 1 / 16384) * (1 / 16384)) * (M : ℚ) ^ 2)) *
            ((p_star : ℚ) * ((quadFiber P_acc N p_star).card : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right hlw_cross hfac_nn
      _ = (p_star : ℚ) * ((quadFiber P_acc N p_star).card : ℚ) ^ 2 /
            (((θ + 1 / 16384) * (1 / 16384)) * (M : ℚ) ^ 2) := by ring

-- ============================================================================
-- Section 2: Exact Species Power-of-Two Support Floor & Paley–Zygmund (`Rev 2`)
-- ============================================================================

private lemma two_mul_choose_two_eq_int (n : ℕ) :
    2 * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := by
  have heven : 2 ∣ n * (n - 1) := by
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j * (k + 1), by subst hj; ring⟩
      · exact ⟨(j + 1) * k, by subst hj; ring⟩
  have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
  have hcast : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by
    exact_mod_cast hmul
  rw [hcast]
  cases n with
  | zero => simp
  | succ k => simp; ring

/-- **HEADLINE 2A — Universal Open-Gap-Free Support Floor (Astra-Saito Rev 2 Gem #1!):**
For ANY finite set `S`, multiplicity `r : α → ℕ`, and `0 < a ≤ b` such that no positive value
of `r` lies strictly inside `(a, b)`, proves in pure `ℤ`:
`((a + b - 1) * C₁ - 2 * C₂) ≤ a * b * |S|`! -/
theorem support_floor_of_open_gap_free {α : Type*} (S : Finset α) (r : α → ℕ)
    {a b : ℕ} (hab : a ≤ b)
    (hgap : ∀ x ∈ S, r x = 0 ∨ r x ≤ a ∨ b ≤ r x) :
    ((a : ℤ) + (b : ℤ) - 1) * (∑ x ∈ S, (r x : ℤ)) -
      2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) ≤
      ((a : ℤ) * (b : ℤ)) * (S.card : ℤ) := by
  have hpt : ∀ x ∈ S,
      ((a : ℤ) + (b : ℤ) - 1) * (r x : ℤ) - 2 * ((r x * (r x - 1) / 2 : ℕ) : ℤ) ≤
        (a : ℤ) * (b : ℤ) := by
    intro x hx
    rw [two_mul_choose_two_eq_int (r x)]
    have habZ : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
    rcases hgap x hx with h0 | hle | hge
    · rw [h0]; simp; positivity
    · have h1 : (r x : ℤ) - (a : ℤ) ≤ 0 := by
        have : (r x : ℤ) ≤ (a : ℤ) := by exact_mod_cast hle
        linarith
      have h2 : (r x : ℤ) - (b : ℤ) ≤ 0 := by linarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
    · have h2 : 0 ≤ (r x : ℤ) - (b : ℤ) := by
        have : (b : ℤ) ≤ (r x : ℤ) := by exact_mod_cast hge
        linarith
      have h1 : 0 ≤ (r x : ℤ) - (a : ℤ) := by linarith
      nlinarith [mul_nonneg h1 h2]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ)] at hsum
  exact hsum

/-- Every power of two avoids the open dyadic interval `(2^j, 2^(j+1))`! -/
theorem pow_two_avoids_open_dyadic_gap (m j : ℕ) :
    2 ^ m ≤ 2 ^ j ∨ 2 ^ (j + 1) ≤ 2 ^ m := by
  rcases le_or_gt m j with hle | hgt
  · exact Or.inl (Nat.pow_le_pow_right (by norm_num) hle)
  · exact Or.inr (Nat.pow_le_pow_right (by norm_num) hgt)

/-- **HEADLINE 2B — Exact Species Power-of-Two Dyadic Support Floor on `quadCarrier`:**
Because `splitFullCount P_acc x = 2^(ω(x) - 1)` on `quadCarrier P_acc N b` (`1 ≤ N`),
for EVERY dyadic rung `j : ℕ` (`t = 2^j`, `a = t`, `b = 2t`):
`((3 * 2^j - 1) * C₁ - 2 * C₂) ≤ 2 * (2^j)^2 * quadCount P_acc N b`!
(Strictly dominates Paley–Zygmund on `100/100` landmark shells through `N = 2,000,000`
and hits `100.00%` exact `M` at `cbrt(U)` with `j = 0`, i.e., `C₁ - C₂ = M`!) -/
theorem exact_species_dyadic_support_floor (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hN : 1 ≤ N) (j : ℕ) :
    let S := quadCarrier P_acc N b
    let r := splitFullCount P_acc
    let t : ℤ := (2 : ℤ) ^ j
    (3 * t - 1) * (∑ x ∈ S, (r x : ℤ)) -
      2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) ≤
      (2 * t ^ 2) * (quadCount P_acc N b : ℤ) := by
  intro S r t
  have hmain := support_floor_of_open_gap_free S r (a := 2 ^ j) (b := 2 ^ (j + 1))
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    (fun x hx => by
      obtain ⟨_, _, hsf⟩ := splitFullCount_on_quadCarrier P_acc hN hx
      have hsf_r : r x = 2 ^ (x.primeFactors.card - 1) := hsf
      rcases pow_two_avoids_open_dyadic_gap (x.primeFactors.card - 1) j with h1 | h2
      · exact Or.inr (Or.inl (hsf_r ▸ h1))
      · exact Or.inr (Or.inr (hsf_r ▸ h2)))
  have hab1 : ((2 ^ j : ℕ) : ℤ) + ((2 ^ (j + 1) : ℕ) : ℤ) - 1 = 3 * t - 1 := by
    dsimp only [t]; push_cast; rw [pow_succ]; ring
  have hab2 : ((2 ^ j : ℕ) : ℤ) * ((2 ^ (j + 1) : ℕ) : ℤ) = 2 * t ^ 2 := by
    dsimp only [t]; push_cast; rw [pow_succ]; ring
  rw [hab1, hab2] at hmain
  exact hmain

/-- **HEADLINE 2C — Pure-`ℚ` Paley–Zygmund Distinct-Address Lower Bound:**
`C₁^2 ≤ |S| * (C₁ + 2 * C₂)` for ANY finite set `S` and `r : α → ℕ`! -/
theorem quadCount_ge_paley_zygmund {α : Type*} (S : Finset α) (r : α → ℕ) :
    (∑ x ∈ S, (r x : ℚ)) ^ 2 ≤
      (S.card : ℚ) * ((∑ x ∈ S, (r x : ℚ)) + 2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℚ))) := by
  have hsq : (∑ x ∈ S, (r x : ℚ)) + 2 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℚ)) =
      ∑ x ∈ S, (r x : ℚ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hZ := two_mul_choose_two_eq_int (r x)
    have hQ : (2 : ℚ) * ((r x * (r x - 1) / 2 : ℕ) : ℚ) = (r x : ℚ) ^ 2 - (r x : ℚ) := by
      have hc := congrArg (Int.cast (R := ℚ)) hZ
      push_cast at hc
      exact hc
    linarith
  rw [hsq]
  have hcs := weighted_cauchy_schwarz_rat S (fun _ => (1 : ℚ)) (fun x => (r x : ℚ))
    (fun _ _ => by norm_num)
  simp only [div_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hcs

-- ============================================================================
-- Section 3: Discrete Integer-Constrained Quadratic Energy (`null_cost` Optimality)
-- ============================================================================

/-- Marginal quadratic cost of the `(j+1)`-st strike on an owner of weight `w`: `(2j + 1) * w`. -/
def marginalSqCost (w : ℚ) (j : ℕ) : ℚ := (2 * (j : ℚ) + 1) * w

/-- Exact sum of the first `k` odd marginal costs equals `w * k^2`. -/
theorem sum_marginalSqCost_eq_mul_sq (w : ℚ) (k : ℕ) :
    ∑ j ∈ Finset.range k, marginalSqCost w j = w * (k : ℚ) ^ 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold marginalSqCost
    push_cast
    ring

private lemma sub_mul_sq_eq_sum_Ico (w : ℚ) {a b : ℕ} (hab : a ≤ b) :
    w * (b : ℚ) ^ 2 - w * (a : ℚ) ^ 2 = ∑ j ∈ Finset.Ico a b, marginalSqCost w j := by
  rw [← sum_marginalSqCost_eq_mul_sq w b, ← sum_marginalSqCost_eq_mul_sq w a]
  have hsplit := Finset.sum_range_add_sum_Ico (f := marginalSqCost w) hab
  linarith

/-- **HEADLINE 3A — Exact Global Optimality of Discrete Integer-Constrained Energy (`null_cost`!):**
For ANY finite owner set `I`, positive weights `w i > 0`, individual capacities `h : ι → ℕ`,
demand `m : ℕ`, and greedy allocation `g : ι → ℕ` (`g i ≤ h i`, `∑ g i = m`) separated by a
nonnegative marginal-cost cutoff `τ ≥ 0`:
- every chosen marginal strike `j < g i` satisfies `(2j + 1) w_i ≤ τ`,
- every unchosen available marginal strike `g i ≤ j < h i` satisfies `τ ≤ (2j + 1) w_i`,
then `g` GLOBALLY MINIMIZES `∑ w_i * k_i^2` over EVERY capacity-feasible integer vector
`k : ι → ℕ` with `∀ i ∈ I, k i ≤ h i` and `m ≤ ∑ i ∈ I, k i`! -/
theorem integer_energy_greedy_optimal_of_threshold {ι : Type*} (I : Finset ι)
    (w : ι → ℚ) (h g k : ι → ℕ) {m : ℕ} {τ : ℚ}
    (hτ : 0 ≤ τ)
    (hg_sum : ∑ i ∈ I, g i = m)
    (hk_cap : ∀ i ∈ I, k i ≤ h i)
    (hk_sum : m ≤ ∑ i ∈ I, k i)
    (hchosen : ∀ i ∈ I, ∀ j < g i, marginalSqCost (w i) j ≤ τ)
    (hunchosen : ∀ i ∈ I, ∀ j, g i ≤ j → j < h i → τ ≤ marginalSqCost (w i) j) :
    ∑ i ∈ I, w i * (g i : ℚ) ^ 2 ≤ ∑ i ∈ I, w i * (k i : ℚ) ^ 2 := by
  have hpt : ∀ i ∈ I,
      w i * (g i : ℚ) ^ 2 - τ * (g i : ℚ) ≤ w i * (k i : ℚ) ^ 2 - τ * (k i : ℚ) := by
    intro i hi
    rcases le_or_gt (g i) (k i) with hle | hlt
    · have hdiff := sub_mul_sq_eq_sum_Ico (w i) hle
      have hge : ∑ j ∈ Finset.Ico (g i) (k i), τ ≤
          ∑ j ∈ Finset.Ico (g i) (k i), marginalSqCost (w i) j :=
        Finset.sum_le_sum fun j hj =>
          hunchosen i hi j (Finset.mem_Ico.mp hj).1 (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (hk_cap i hi))
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hle] at hge
      linarith
    · have hle' : k i ≤ g i := hlt.le
      have hdiff := sub_mul_sq_eq_sum_Ico (w i) hle'
      have hle_sum : ∑ j ∈ Finset.Ico (k i) (g i), marginalSqCost (w i) j ≤
          ∑ j ∈ Finset.Ico (k i) (g i), τ :=
        Finset.sum_le_sum fun j hj => hchosen i hi j (Finset.mem_Ico.mp hj).2
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hle'] at hle_sum
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hm_eq : (∑ i ∈ I, (g i : ℚ)) = (m : ℚ) := by exact_mod_cast hg_sum
  have hm_le : (m : ℚ) ≤ ∑ i ∈ I, (k i : ℚ) := by exact_mod_cast hk_sum
  have hτ_le : τ * (∑ i ∈ I, (g i : ℚ)) ≤ τ * (∑ i ∈ I, (k i : ℚ)) :=
    mul_le_mul_of_nonneg_left (hm_eq ▸ hm_le) hτ
  linarith

/-- **HEADLINE 3B — Discrete Integer Energy Always Dominates Continuous Cauchy Relaxation:**
`(m : ℚ)^2 ≤ (∑ i ∈ I, 1 / w i) * (∑ i ∈ I, w i * (g i)^2)` for any `∑ i ∈ I, g i = m`! -/
theorem integer_energy_dominates_continuous_cauchy {ι : Type*} (I : Finset ι)
    (w : ι → ℚ) (g : ι → ℕ) {m : ℕ} (hw : ∀ i ∈ I, 0 < w i) (hg : ∑ i ∈ I, g i = m) :
    (m : ℚ) ^ 2 ≤ (∑ i ∈ I, (1 : ℚ) / w i) * (∑ i ∈ I, w i * (g i : ℚ) ^ 2) := by
  have hcs := weighted_cauchy_schwarz_rat I w (fun i => (g i : ℚ)) hw
  have hcast : (∑ i ∈ I, (g i : ℚ)) = (m : ℚ) := by exact_mod_cast hg
  rwa [hcast] at hcs

-- ============================================================================
-- Section 4: Signed 2-Adic Modular Annihilation Tower, Width-`210` Zero-Wrap & Tetrahedral `yTrim`
-- ============================================================================

/-- Signed degree-`d` Exact Species annihilation polynomial `F_d(r) = ∏_{j=1}^d (2^j - r)` in `ℤ`. -/
def annulusTowerPoly (d : ℕ) (r : ℤ) : ℤ :=
  ∏ j ∈ Finset.Icc 1 d, ((2 : ℤ) ^ j - r)

/-- Odd prime normalization `D_d = F_d(1) = ∏_{j=1}^d (2^j - 1)`. -/
def annulusTowerNorm (d : ℕ) : ℤ := annulusTowerPoly d 1

/-- Pure-integer prime-power guard indicator: `1` iff `ω(x) = 1` and `¬ Squarefree x`, else `0`. -/
def annulusTowerPowGuard (x : ℕ) : ℤ :=
  if x.primeFactors.card = 1 ∧ ¬ Squarefree x then 1 else 0

/-- Signed degree-`d` guarded annihilation score on integer `x`:
`F_d(2^(ω(x) - 1)) - D_d * Q_pow(x)` (ZERO head screening `b = 1`!). -/
def annulusTowerTerm (d x : ℕ) : ℤ :=
  annulusTowerPoly d ((2 : ℤ) ^ (x.primeFactors.card - 1)) -
    annulusTowerNorm d * annulusTowerPowGuard x

/-- Exact triangular sum `∑_{j=1}^d j = d * (d + 1) / 2`. -/
private lemma sum_Icc_one_eq_triangular (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, j = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    have heven : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 1), by subst hk; ring⟩
      · exact ⟨(k + 1) * n, by subst hk; ring⟩
    rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]

/-- Every intermediate composite depth `1 ≤ k ≤ d` is annihilated identically (`F_d(2^k) = 0`)! -/
theorem annulusTowerPoly_eq_zero_of_le {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    annulusTowerPoly d ((2 : ℤ) ^ k) = 0 := by
  unfold annulusTowerPoly
  refine Finset.prod_eq_zero (i := k) (Finset.mem_Icc.mpr ⟨hk1, hkd⟩) (sub_self _)

/-- **HEADLINE 4A — 2-Adic Triangular-Number Annihilation (`∀ k > d`):**
for EVERY composite depth `k > d`, `2 ^ (d * (d + 1) / 2)` divides `F_d(2^k)` in `ℤ`! -/
theorem annulusTowerPoly_dvd_two_pow_triangular {d k : ℕ} (hdk : d < k) :
    (2 : ℤ) ^ (d * (d + 1) / 2) ∣ annulusTowerPoly d ((2 : ℤ) ^ k) := by
  unfold annulusTowerPoly
  have hfact : ∀ j ∈ Finset.Icc 1 d,
      (2 : ℤ) ^ j - (2 : ℤ) ^ k = (2 : ℤ) ^ j * (1 - (2 : ℤ) ^ (k - j)) := by
    intro j hj
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hjk : j ≤ k := hjd.trans hdk.le
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hjk]
  rw [Finset.prod_congr rfl hfact, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_Icc_one_eq_triangular]
  exact dvd_mul_right _ _

private lemma int_modEq_sum {α : Type*} {S : Finset α} {f g : α → ℤ} {M : ℤ}
    (h : ∀ x ∈ S, f x ≡ g x [ZMOD M]) :
    (∑ x ∈ S, f x) ≡ (∑ x ∈ S, g x) [ZMOD M] := by
  induction S using Finset.cons_induction with
  | empty => exact Int.ModEq.refl 0
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun x hx => h x (Finset.mem_cons_of_mem hx))

/-- **HEADLINE 4B — Unconditional All-Depth 2-Adic Modular Annihilation Law (`ZERO` Screening `b = 1`!):**
for EVERY `d ≥ 1` and EVERY finite set `S` of integers `≥ 2`,
`∑ x ∈ S, annulusTowerTerm d x ≡ annulusTowerNorm d * π(S) [ZMOD 2^(d*(d+1)/2)]`! -/
theorem annulusTowerScore_modEq_two_pow_triangular (d : ℕ) (S : Finset ℕ)
    (hge2 : ∀ x ∈ S, 2 ≤ x) :
    (∑ x ∈ S, annulusTowerTerm d x) ≡
      annulusTowerNorm d * ((S.filter Nat.Prime).card : ℤ) [ZMOD (2 : ℤ) ^ (d * (d + 1) / 2)] := by
  have hrhs : annulusTowerNorm d * ((S.filter Nat.Prime).card : ℤ) =
      ∑ x ∈ S, (if x.Prime then annulusTowerNorm d else 0) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrhs]
  refine int_modEq_sum fun x hx => ?_
  have hx1 : 1 < x := hge2 x hx
  have hpos_pf : 1 ≤ x.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx1)
  by_cases hp : x.Prime
  · simp only [hp, ↓reduceIte, annulusTowerTerm, annulusTowerPowGuard]
    have hc1 : x.primeFactors.card = 1 := by rw [hp.primeFactors, Finset.card_singleton]
    rw [hc1, Nat.sub_self, pow_zero]
    simp only [hp.squarefree, not_true_eq_false, and_false, ↓reduceIte, mul_zero, sub_zero]
    exact Int.ModEq.refl _
  · simp only [hp, ↓reduceIte, annulusTowerTerm, annulusTowerPowGuard]
    rcases eq_or_lt_of_le hpos_pf with h1 | hge2_pf
    · have hnsqf : ¬ Squarefree x := fun hsqf =>
        hp ((prime_iff_card_primeFactors_one_and_squarefree hx1).mpr ⟨h1.symm, hsqf⟩)
      rw [← h1, Nat.sub_self, pow_zero]
      have hguard : (if (1 : ℕ) = 1 ∧ ¬ Squarefree x then (1 : ℤ) else 0) = 1 := by
        simp [hnsqf]
      rw [hguard, mul_one]
      change (annulusTowerNorm d - annulusTowerNorm d) ≡ 0 [ZMOD _]
      rw [sub_self]
    · have hne1 : x.primeFactors.card ≠ 1 := by linarith
      simp only [hne1, false_and, ↓reduceIte, mul_zero, sub_zero]
      set k := x.primeFactors.card - 1
      have hk1 : 1 ≤ k := Nat.le_sub_of_add_le (by linarith)
      rcases le_or_gt k d with hle | hgt
      · rw [annulusTowerPoly_eq_zero_of_le hk1 hle]
      · exact Int.modEq_zero_iff_dvd.mpr (annulusTowerPoly_dvd_two_pow_triangular hgt)

/-- Explicit 48-element unit-residue filter modulo `210 = 2 * 3 * 5 * 7`. -/
private def units210 : Finset ℕ :=
  (Finset.range 210).filter fun r => r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0

private def isUnit210Bool (r : ℕ) : Bool :=
  (r % 2 != 0) && (r % 3 != 0) && (r % 5 != 0) && (r % 7 != 0)

private lemma isUnit210Bool_eq_true (r : ℕ) :
    isUnit210Bool r = true ↔ r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0 ∧ r % 7 ≠ 0 := by
  unfold isUnit210Bool
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]

private lemma units210_card : units210.card = 48 := by
  have heq_f : units210 = (Finset.range 210).filter (fun r => isUnit210Bool r = true) := by
    unfold units210
    refine Finset.filter_congr fun r _ => (isUnit210Bool_eq_true r).symm
  have h1 : ∀ k : ℕ, ((Finset.range k).filter (fun r => isUnit210Bool r = true)).card =
      ((List.range k).filter isUnit210Bool).length := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.filter_append,
        List.length_append, List.filter_cons, List.filter_nil]
      cases hb : isUnit210Bool n
      · simp [ih]
      · simp only [↓reduceIte, List.length_singleton]
        rw [Finset.card_insert_of_notMem]
        · rw [ih]
        · intro hm
          exact Finset.notMem_range_self (Finset.mem_filter.mp hm).1
  rw [heq_f, h1 210]
  rfl

/-- Every set of integers inside a width-`210` window `[s, s + 210)` (`8 ≤ s`) has `< 64` primes
(in fact `≤ 48`)! -/
theorem width210_prime_card_le_48 {s : ℕ} (hs : 8 ≤ s) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Ico s (s + 210)) :
    (S.filter Nat.Prime).card ≤ 48 := by
  rw [← units210_card]
  refine Finset.card_le_card_of_injOn (· % 210) ?_ ?_
  · intro p hp
    obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hp
    have hplo : s ≤ p := (Finset.mem_Ico.mp (hsub hpS)).1
    have hp7 : 7 < p := by linarith
    have hnd : ∀ q : ℕ, q.Prime → q ≤ 7 → p % q ≠ 0 := fun q hq hq7 hmod => by
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hpr).mp (Nat.dvd_of_mod_eq_zero hmod)
      linarith
    have hmod_step : ∀ q : ℕ, q ∣ 210 → (p % 210) % q = p % q := fun q hd => Nat.mod_mod_of_dvd p hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p (by norm_num)), ?_, ?_, ?_, ?_⟩
    · rw [hmod_step 2 (by norm_num)]; exact hnd 2 Nat.prime_two (by norm_num)
    · rw [hmod_step 3 (by norm_num)]; exact hnd 3 (by norm_num) (by norm_num)
    · rw [hmod_step 5 (by norm_num)]; exact hnd 5 (by norm_num) (by norm_num)
    · rw [hmod_step 7 (by norm_num)]; exact hnd 7 (by norm_num) (by norm_num)
  · intro p₁ hp₁ p₂ hp₂ hmod
    have h1 := Finset.mem_Ico.mp (hsub (Finset.mem_filter.mp hp₁).1)
    have h2 := Finset.mem_Ico.mp (hsub (Finset.mem_filter.mp hp₂).1)
    have hdiv1 := Nat.div_add_mod p₁ 210
    have hdiv2 := Nat.div_add_mod p₂ 210
    have hq_eq : p₁ / 210 = p₂ / 210 := by
      rcases lt_trichotomy (p₁ / 210) (p₂ / 210) with hlt | heq | hgt
      · exfalso; linarith
      · exact heq
      · exfalso; linarith
    linarith

/-- **HEADLINE 4C — Exact Width-`210` Zero-Wrap Prime Formula with Signed Modular Reduction (`Rev 2 Fix!`):**
for EVERY `8 ≤ s` and EVERY `S ⊆ Ico s (s + 210)`, with **ZERO head screening (`b = 1`)**:
`(S.filter Nat.Prime).card = ((61 * ∑ x ∈ S, annulusTowerTerm 3 x) % 64).toNat`!
(Reducing signed `% 64` BEFORE `.toNat` fixes the negative-`Z₃` clamping bug seen on `1,076/1,080` real tiles!) -/
theorem width210_primeCount_eq_signed_61_mul_Z3_mod64 {s : ℕ} (hs : 8 ≤ s) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Ico s (s + 210)) :
    (S.filter Nat.Prime).card =
      ((61 * ∑ x ∈ S, annulusTowerTerm 3 x) % 64).toNat := by
  have hge2 : ∀ x ∈ S, 2 ≤ x := fun x hx =>
    le_trans (le_trans (by norm_num) hs) (Finset.mem_Ico.mp (hsub hx)).1
  have hmod := annulusTowerScore_modEq_two_pow_triangular 3 S hge2
  have hD3 : annulusTowerNorm 3 = 21 := by
    unfold annulusTowerNorm annulusTowerPoly
    have : Finset.Icc 1 3 = {1, 2, 3} := by rfl
    rw [this]; norm_num
  have h64 : (2 : ℤ) ^ (3 * (3 + 1) / 2) = 64 := by norm_num
  rw [hD3, h64] at hmod
  have hmul : 61 * (∑ x ∈ S, annulusTowerTerm 3 x) ≡
      61 * (21 * ((S.filter Nat.Prime).card : ℤ)) [ZMOD 64] := hmod.mul_left 61
  have hinv : 61 * (21 * ((S.filter Nat.Prime).card : ℤ)) ≡
      ((S.filter Nat.Prime).card : ℤ) [ZMOD 64] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-20 * ((S.filter Nat.Prime).card : ℤ), by ring⟩
  have hpi_mod : (61 * ∑ x ∈ S, annulusTowerTerm 3 x) % 64 =
      ((S.filter Nat.Prime).card : ℤ) % 64 := hmul.trans hinv
  have hlt64 : (S.filter Nat.Prime).card < 64 :=
    lt_of_le_of_lt (width210_prime_card_le_48 hs hsub) (by norm_num)
  have hpi_eq : ((S.filter Nat.Prime).card : ℤ) % 64 = ((S.filter Nat.Prime).card : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt64)
  rw [hpi_mod, hpi_eq, Int.toNat_natCast]

/-- **Astra-Saito `[2309, 2311)` Signed Clamping Regression Witness:**
`Z₃ = F₃(1) + F₃(16) = 21 - 1344 = -1323`; signed `((61 * Z₃) % 64).toNat = 1` recovers the prime `2309`,
whereas clamping first `(61 * Z₃).toNat % 64 = 0` loses it! -/
theorem witness_2309_2310_signed_mod64 :
    annulusTowerPoly 3 1 + annulusTowerPoly 3 16 = -1323 ∧
    ((61 * (-1323 : ℤ)) % 64).toNat = 1 ∧
    (61 * (-1323 : ℤ)).toNat % 64 = 0 := by
  have hpoly : ∀ r : ℤ, annulusTowerPoly 3 r = (2 - r) * (4 - r) * (8 - r) := fun r => by
    unfold annulusTowerPoly
    have : Finset.Icc 1 3 = {1, 2, 3} := by rfl
    rw [this]; norm_num; ring
  rw [hpoly 1, hpoly 16]
  norm_num

/-- **Tetrahedral Lift of `yTrim` (3-Simplex Ordered Separated Triples):**
connects the ordered separated-triple count `6 * (m - 2*t).choose 3` directly to
`OperationalPowerLadderTShell.tetraSum`! -/
theorem tetrahedral_yTrim_ordered_triples_eq (h : 2 * t + 2 ≤ m) :
    6 * (m - 2 * t).choose 3 = 6 * tetraSum (m - 2 * t - 2) := by
  have hsub : m - 2 * t - 2 + 2 = m - 2 * t := Nat.sub_add_cancel (Nat.le_sub_of_add_le' h)
  rw [(tetraSum_eq_choose_three_and_closed_form (m - 2 * t - 2)).1, hsub]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
