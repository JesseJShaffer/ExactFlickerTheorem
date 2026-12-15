import Mathlib.Basic.Real.Basic
import PrimeTowerOctave
import LayeredBank
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem next_bank_disjoint {y z w : ℕ} (hy : y ≤ z) (hz : z ≤ w) :
    bankBetween y w = bankBetween y z ∪ bankBetween z w ∧
    Disjoint (bankBetween y z) (bankBetween z w) := by
  constructor
  · ext p
    rw [mem_union,mem_between,mem_between,mem_between]
    exact ⟨fun h => (le_or_gt p z).imp
      (fun g => ⟨h.1,g,h.2.2⟩) (fun g => ⟨g,h.2⟩),
      fun h => h.elim (fun g => ⟨g.1,g.2.1.trans hz,g.2.2⟩)
        (fun g => ⟨lt_of_le_of_lt hy g.1,g.2⟩)⟩
  exact disjoint_left.mpr fun _ hp hq =>
    (mem_between.mp hq).1.not_ge (mem_between.mp hp).2.1

theorem clock_step_band {b y : ℕ} (hy : 2^b ≤ y) :
    (b:ℝ) * (∑ p ∈ bankBetween y (2*y), (p:ℝ)⁻¹) ≤ 4 := by
  have hv : (0:ℝ)<y := by exact_mod_cast (lt_of_lt_of_le (by positivity) hy : 0<y)
  have he : bankBetween y (2*y) = nextOwnerBand y := by
    ext p
    simp only [mem_between,nextOwnerBand,mem_filter,mem_derivedGeneratorFinset_iff_prime,and_comm]
  have hw : (b:ℝ)*(bankBetween y (2*y)).card ≤ 4*y := by
    rw [he]
    exact_mod_cast nextOwnerBand_size hy
  have hb : (∑ p ∈ bankBetween y (2*y), (p:ℝ)⁻¹) ≤ (bankBetween y (2*y)).card * (y:ℝ)⁻¹ := by
    calc
      _ ≤ ∑ _p ∈ bankBetween y (2*y), (y:ℝ)⁻¹ := by
        refine sum_le_sum fun p hp => ?_
        rw [←one_div,←one_div]
        exact one_div_le_one_div_of_le hv (by exact_mod_cast (mem_between.mp hp).1.le)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans
  rwa [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ hv]

theorem clock_square_band {b : ℕ} (hb : 1 ≤ b) :
    (∑ p ∈ bankBetween (2^b) (2^(b+b)), (p:ℝ)⁻¹) ≤ 4 := by
  have h (r : ℕ) : (b:ℝ)*(∑ p ∈ bankBetween (2^b) (2^(b+r)), (p:ℝ)⁻¹) ≤ 4*r := by
    induction r with
    | zero =>
      have he (v : ℕ) : bankBetween v v = ∅ := sdiff_self ..
      simp [he]
    | succ r ih =>
      have hv := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_add_right b r)
      obtain ⟨he,hd⟩ := next_bank_disjoint hv
        (show 2^(b+r) ≤ 2*2^(b+r) from Nat.le_mul_of_pos_left _ (by norm_num))
      rw [←Nat.add_assoc,pow_succ',he,sum_union hd,mul_add,Nat.cast_add,Nat.cast_one]
      linarith only [ih,clock_step_band hv]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<b by exact_mod_cast hb)
  linarith only [h b]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
