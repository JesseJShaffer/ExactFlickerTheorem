import AnalyticWideArc
import AnalyticInternalCost
import AnalyticLogSlot
import AnalyticPivotRates
import AnalyticBankBaseline
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem near_slot_error {F N e D d H L : ℕ} (hf : 2 ≤ F)
    (hD : D ≤ F) (hD0 : 1 ≤ D)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (hh : H+L ≤ 2*N) :
    let S := (Ioc N (N*D)).filter Nat.Prime
    (F:ℝ)^2 * |∑ p ∈ S, slotCharge (N*N) H L d p*Real.log p| ≤
      304*(D:ℝ)^2*((Nat.log 2 N:ℝ)+2)^2*N^2 := by
  intro S
  have hu := Nat.le_mul_of_pos_right N hD0
  have ha := internal_source_error hf he hs hd hd' hh
  have hb := wide_source_error hf hD hD0 he hs hd hd' hh
  let f := fun p : ℕ => slotCharge (N*N) H L d p*Real.log p
  let U := (Ioc (N/F^3) N).filter Nat.Prime
  let V := (Ioc (N/F^3) (N*D)).filter Nat.Prime
  have heq : ∑ p ∈ S,f p = (∑ p ∈ V,f p) - ∑ p ∈ U,f p := by
    unfold V
    rw [←Ioc_union_Ioc_eq_Ioc (Nat.div_le_self ..) hu,filter_union,
      sum_union (Disjoint.mono (filter_subset ..) (filter_subset ..)
        (Ioc_disjoint_Ioc_of_le le_rfl)),add_sub_cancel_left]
  let B := (Nat.log 2 N:ℝ)+2
  have h1 : 76*B*N*sourceRate N ≤ 76*B*N*D*sourceRate (N*D) :=
    mul_le_mul (le_mul_of_one_le_right (by unfold B;positivity) (by exact_mod_cast hD0))
      (source_rate_mono hu) (source_rate_nonneg _) (by unfold B; positivity)
  have hn : 2 ≤ N := hf.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs)
  have hn0 : (0:ℝ)<N := by exact_mod_cast (by linarith : 0<N)
  have hd0 : (0:ℝ)<D := by exact_mod_cast hD0
  have hl : Real.log D ≤ Real.log N := Real.log_le_log hd0
    (by exact_mod_cast hD.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs))
  have hc : sourceRate (N*D) ≤ N*D*(2*B) := by
    rw [sourceRate,Nat.cast_mul,Real.log_mul hn0.ne' hd0.ne']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold B
    linarith only [hl, log_price_octave (le_trans (by norm_num) hn)]
  change (F:ℝ)^2 * |∑ p ∈ S, f p| ≤ 304*(D:ℝ)^2*B^2*N^2
  rw [heq]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub ..) (sq_nonneg _))
  rw [mul_add]
  refine (add_le_add hb (ha.trans h1)).trans ?_
  have ht := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 76*B*N*D by unfold B;positivity)
  change 76*B*N*D*sourceRate (N*D)+76*B*N*D*sourceRate (N*D) ≤ _
  linarith only [ht]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
