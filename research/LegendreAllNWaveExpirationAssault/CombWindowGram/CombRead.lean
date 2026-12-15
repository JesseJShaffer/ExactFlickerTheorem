import JointCombWave
import UnitColumnPacking
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {ι : Type} {A B D : ℕ} {S : Finset ι} {u : ι → ℕ}

/-- Addresses and cofactor labels may be clipped differently.
The read can have either sign. -/
theorem joint_signed_read {f : ι → ℤ} (hab : A ≤ B) (hu : Set.InjOn u S)
    (hm : ∀ i ∈ S, u i ∈ Ioc A B)
    (hc : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ u i → D < p) :
    (earlyProduction D:ℤ)^2 * (∑ i ∈ S, f i)^2 ≤
      (((B:ℤ)-A)*D*earlyProduction D + 4*(D:ℤ)^4) * ∑ i ∈ S, f i^2 := by
  have he : ∑ i ∈ S, jointComb D (u i) ^ 2 ≤
      ((B:ℤ)-A)*D*earlyProduction D + 4*(D:ℤ)^4 := by
    rw [←sum_image (f:=fun x => jointComb D x ^ 2) hu]
    exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm)
      (fun _ _ _ => sq_nonneg _)).trans (joint_comb_energy hab D)
  have h := (sum_mul_sq_le_sq_mul_sq S (fun i => jointComb D (u i)) f).trans
    (mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ => sq_nonneg _))
  rw [←mul_pow,mul_sum]
  refine le_trans (le_of_eq (congrArg (fun x : ℤ => x^2) ?_)) h
  exact sum_congr rfl fun i hi => congrArg (· * f i) (joint_unit (hc i hi)).symm

theorem read_scale {J a L D X Y : ℤ} (hd : 0 < D) (ha : 0 < a)
    (hl : 0 ≤ L) (hy : 0 ≤ Y) (hr : a*D ≤ 2*J)
    (he : J^2*X ≤ (L*D*J+4*D^4)*Y) :
    a^2*X ≤ (2*a*L+16*D^2)*Y := by
  have hj : 0 < J := by linarith [mul_pos ha hd]
  have h1 := mul_le_mul_of_nonneg_right hr (show 0 ≤ a*L*J by positivity)
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2)
    (show 0 ≤ 4*D^2 by positivity)
  have hi : a^2*(L*D*J+4*D^4) ≤ J^2*(2*a*L+16*D^2) := by linarith only [h1,h2]
  apply le_of_mul_le_mul_left _ (show 0 < J^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right hi hy, mul_le_mul_of_nonneg_left he (sq_nonneg a)]

theorem octave_read {k : ℕ} {f : ι → ℤ} (hab : A ≤ B) (hu : Set.InjOn u S)
    (hm : ∀ i ∈ S, u i ∈ Ioc A B)
    (hc : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ u i → 2^k < p) :
    ((k:ℤ)+2)^2 * (∑ i ∈ S, f i)^2 ≤
      (2*((k:ℤ)+2)*((B:ℤ)-A)+16*(2^k:ℤ)^2) * ∑ i ∈ S, f i^2 := by
  have h := joint_signed_read (f:=f) hab hu hm hc
  push_cast at h
  apply read_scale (by positivity) (by positivity) (sub_nonneg.mpr (by exact_mod_cast hab))
    (sum_nonneg fun _ _ => sq_nonneg _) _ h
  exact_mod_cast early_lower k

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
