import LayeredBank
import Mathlib.Analysis.Complex.ExponentialBounds
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def bandMass (B : Finset ℕ) (r : ℕ) :=
  ∑ S ∈ powersetCard r B, (bandProduct S:ℝ)⁻¹

theorem band_mass_pos (B : Finset ℕ) (r : ℕ) : 0 ≤ bandMass B r :=
  sum_nonneg fun _ _ => by positivity

theorem tilted_mass (B : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    (∑ k ∈ range (r+1), x^k*bandMass B k) ≤ Real.exp (x * ∑ p ∈ B, (p:ℝ)⁻¹) := by
  let f := fun k : ℕ => x^k * bandMass B k
  have he : ∑ k ∈ range (B.card+1), f k =
      ∏ p ∈ B, (x*(p:ℝ)⁻¹ + 1) := by
    rw [prod_add_one,sum_powerset]
    refine sum_congr rfl fun k _ => ?_
    unfold f bandMass
    rw [mul_sum]
    refine sum_congr rfl fun S hs => ?_
    rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hs).2,bandProduct,
      Nat.cast_prod,prod_inv_distrib]
  have hf : (∑ k ∈ range (r+1), f k) ≤ ∑ k ∈ range (B.card+1), f k := by
    apply le_trans (b:=∑ k ∈ range (r+1) ∩ range (B.card+1), f k)
    · refine le_of_eq (sum_subset inter_subset_left ?_).symm
      intro k hk h
      have h' : B.card < k := lt_of_not_ge fun u =>
        h (mem_inter.mpr ⟨hk,mem_range.mpr (Nat.lt_succ_of_le u)⟩)
      simp [f,bandMass,powersetCard_eq_empty.mpr h']
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ =>
      mul_nonneg (pow_nonneg hx _) (band_mass_pos B i)
  apply hf.trans
  rw [he,mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by positivity) (fun i _ => Real.add_one_le_exp _)

theorem total_band_mass {B : Finset ℕ} (hm : (∑ p ∈ B, (p:ℝ)⁻¹) ≤ 4) (r : ℕ) :
    (∑ k ∈ range (r+1), bandMass B k) ≤ 81 := by
  have h := tilted_mass B (zero_le_one : (0:ℝ) ≤ 1) r
  simp only [one_pow,one_mul] at h
  refine h.trans ((Real.exp_le_exp.mpr hm).trans ?_)
  have hp : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have h4 := pow_le_pow_left₀ (Real.exp_pos _).le hp 4
  norm_num [←Real.exp_natCast_mul] at h4
  exact h4

theorem tilted_band_mass {B : Finset ℕ} (hm : (∑ p ∈ B, (p:ℝ)⁻¹) ≤ 4) (r : ℕ) :
    (∑ k ∈ range (r+1), (2:ℝ)^k*bandMass B k) ≤ 6561 := by
  have h := tilted_mass B (by norm_num : (0:ℝ) ≤ 2) r
  refine h.trans ((Real.exp_le_exp.mpr
    (by linarith only [hm] : (2:ℝ)*(∑ p ∈ B, (p:ℝ)⁻¹) ≤ 8)).trans ?_)
  have hp : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have h8 := pow_le_pow_left₀ (Real.exp_pos _).le hp 8
  norm_num [←Real.exp_natCast_mul] at h8
  exact h8

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
