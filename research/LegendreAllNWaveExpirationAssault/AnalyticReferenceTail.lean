import AnalyticReferenceHead
import ReferenceSubrulers
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem reference_ruler_room {F N e d : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hd : 1 ≤ d) (hd' : d ≤ F) :
    let B := N/F^5
    F^2 ≤ B ∧ 16*(F^5)^33 ≤ N ∧ F*(d*B) ≤ N ∧ N ≤ F^5*(d*B+1) := by
  intro B
  have hf' : 0 < F := by linarith
  have hp : 0 < F^5 := pow_pos hf' _
  have step (a : ℕ) (h : a ≤ e) : F^a ≤ N := (Nat.pow_le_pow_right hf' h).trans hs
  refine ⟨(Nat.le_div_iff_mul_le hp).mpr ?_,?_,?_,?_⟩
  · rw [←pow_add]
    exact step _ (by linarith only [he])
  · apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf 4)).trans
    rw [←pow_mul,←pow_add]
    exact step _ (by linarith only [he])
  · rw [←mul_assoc]
    apply (Nat.mul_le_mul_right B (Nat.mul_le_mul_left F hd')).trans
    rw [←sq]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hf' (by norm_num : 2 ≤ 5))).trans
      (Nat.mul_div_le ..)
  rw [mul_comm]
  exact ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_left B hd) 1))

theorem reference_subruler {F N e d : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hd : 1 ≤ d) (hd' : d ≤ F) :
    (F:ℝ)^2 * |(referenceLine N N 1:ℝ)-d*referenceLine N N d - heldVolume N*Real.log d| ≤
      33*(N:ℝ)^2 := by
  let B := N/F^5
  obtain ⟨h1,h2,h3,h4⟩ := reference_ruler_room hf he hs hd hd'
  have hf0 : 0 < F := by linarith
  have hb : 1 ≤ B := (Nat.one_le_pow _ _ hf0).trans h1
  have hu : d*B ≤ N := (Nat.le_mul_of_pos_left _ hf0).trans h3
  have ht := reference_tail hd (hd'.trans (Nat.le_self_pow (by norm_num : 5≠0) F)) h2 hu h4
  let R := fun j => (referenceLine N j 1:ℝ)-d*referenceLine N j d
  have ht' : (F:ℝ)^5*|R N-R (d*B)| ≤ 30*d*(N:ℝ)^2 := by
    unfold R
    exact_mod_cast ht
  have hdF : (d:ℝ)*F^2 ≤ (F:ℝ)^5 := by
    exact_mod_cast (Nat.mul_le_mul_right (F^2) hd').trans
      (by rw [←pow_succ'];exact Nat.pow_le_pow_right hf0 (by norm_num : 2+1 ≤ 5))
  have hn : (F:ℝ)^2*|R N-R (d*B)| ≤ 30*(N:ℝ)^2 := by
    have h := (mul_le_mul_of_nonneg_right hdF (abs_nonneg _)).trans ht'
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by exact_mod_cast hd)
    linarith only [h]
  have hc : (F:ℝ)^2*(d*B:ℝ)^2 ≤ (N:ℝ)^2 := by
    rw [←mul_pow]
    exact_mod_cast Nat.pow_le_pow_left h3 2
  have hh : (F:ℝ)^2*((N:ℝ)^2/B) ≤ (N:ℝ)^2 := by
    rw [←mul_div_assoc,div_le_iff₀ (show (0:ℝ)<B by exact_mod_cast hb),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (sq_nonneg _)
  have hw := mul_le_mul_of_nonneg_left (reference_short_lift hd hb N) (sq_nonneg (F:ℝ))
  have hq (t : ℝ) : (F:ℝ)^2 * |t| = |(F:ℝ)^2*t| :=
    by rw [abs_mul,abs_of_nonneg (sq_nonneg (F:ℝ))]
  unfold R at hn
  rw [hq,abs_le] at hw hn ⊢
  constructor <;> linarith only [hw,hn,hc,hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
