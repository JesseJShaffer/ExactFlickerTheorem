import AnalyticBankTower

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

noncomputable section

theorem log_tower_step {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : Real.log (↑(n+1:ℕ):ℝ) ≤ a) :
    (a-Real.log (↑(n+1:ℕ):ℝ))/↑(n+1:ℕ) ≤
    ((a-Real.log n)^2-(a-Real.log (↑(n+1:ℕ):ℝ))^2)/2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (↑(n+1:ℕ):ℝ)/n)
  rw [Real.log_div (by positivity) (by positivity),inv_div] at h
  have hv : 1 - (n:ℝ)/↑(n+1:ℕ) = 1 / (↑(n+1:ℕ):ℝ) := by
    push_cast
    field_simp
    ring
  rw [hv] at h
  have ht := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ha)
  rw [←mul_div_assoc,mul_one] at ht
  linarith only [ht,sq_nonneg (Real.log (↑(n+1:ℕ):ℝ)-Real.log n)]

theorem log_tower_sum {B : ℕ} (h : 0 < B) {a : ℝ} (ha : Real.log B ≤ a) :
    ∑ m ∈ Icc 1 B, (a-Real.log m) / (m:ℝ) ≤ a + (a^2-(a-Real.log B)^2)/2 := by
  induction B,h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh : Real.log n ≤ a := (Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ))).trans ha
    rw [sum_Icc_succ_top (Nat.succ_pos n)]
    linarith only [ih hh,log_tower_step hn ha]

theorem tower_width (B b : ℕ) (h : 0 < B) :
    towerMass B b (Real.log B) ≤ Real.log B + (Real.log B)^2/2 := by
  have h1 (m : ℕ) (hm : m ∈ Icc 1 B) : 0 ≤ Real.log B - Real.log m := by
    obtain ⟨hi,he⟩ := mem_Icc.mp hm
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast he))
  calc
    _ ≤ ∑ m ∈ Icc 1 B, max (Real.log B - Real.log m) 0 / (m:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun _ _ _ => div_nonneg (le_max_right ..) (by positivity))
    _ = ∑ m ∈ Icc 1 B, (Real.log B - Real.log m) / (m:ℝ) := by
      refine sum_congr rfl fun m hm => ?_
      rw [max_eq_left (h1 m hm)]
    _ ≤ _ := by simpa using log_tower_sum h (le_refl (Real.log B))

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
