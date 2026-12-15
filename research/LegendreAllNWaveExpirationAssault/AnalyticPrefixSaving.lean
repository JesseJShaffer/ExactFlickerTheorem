import AnalyticUnitAdjustment
import AnalyticOutsideCost
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem adjusted_read_promotion {F N H L W q d : ℕ} (hw : 1 ≤ W)
    (hd : 1 ≤ d) (hq : q.Prime) (hc : q.Coprime W) (hdq : q.Coprime d)
    (h1 : (F:ℝ)^2*W.totient*|adjustedRead N H L W d| ≤ (W:ℝ)^2*transferCost N)
    (h2 : (F:ℝ)^2*W.totient*|adjustedRead N H L W (q*d)| ≤ (W:ℝ)^2*transferCost N) :
    (F:ℝ)^2*(q*W).totient*|adjustedRead N H L (q*W) d| ≤ ((q*W:ℕ):ℝ)^2*transferCost N := by
  have hh : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hq.pos)
  rw [adjusted_read_step hw hd hq hc hdq,Nat.totient_mul hc,Nat.totient_prime hq,
    Nat.cast_mul,Nat.cast_sub hq.pos,Nat.cast_one,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub ..)
    (mul_nonneg (sq_nonneg _) (mul_nonneg hh (by positivity)))).trans ?_
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
  have hpos := mul_nonneg (sq_nonneg (W:ℝ)) (transfer_nonneg N)
  have hu := mul_le_mul_of_nonneg_left h1 (mul_nonneg hh (Nat.cast_nonneg (α:=ℝ) q))
  have hv := mul_le_mul_of_nonneg_left h2 hh
  linarith only [hu,hv,hpos]

/-- The vertical error grows at most like the reciprocal unit proportion after
normalizing the prefix by its length. All levels read the same addresses. -/
theorem adjusted_read_all {F N e W d H L : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N) (hh : H+L ≤ 2*N)
    (hw : Squarefree W) (hd : 1 ≤ d) (hc : W.Coprime d) (hu : W*d ≤ F) :
    (F:ℝ)^2*W.totient*|adjustedRead N H L W d| ≤ (W:ℝ)^2*transferCost N := by
  induction W using Nat.strong_induction_on generalizing d with
  | ind W ih =>
    by_cases h : W=1
    · subst W
      rw [one_mul] at hu
      simpa using adjusted_read_start hf he hs hd hu hh
    obtain ⟨q,hq,v,hv⟩ := Nat.exists_prime_and_dvd h
    subst W
    obtain ⟨h1,_,h2⟩ := Nat.squarefree_mul_iff.mp hw
    obtain ⟨h3,h4⟩ := Nat.coprime_mul_iff_left.mp hc
    have hp : 0 < v := Nat.pos_of_ne_zero h2.ne_zero
    have ht : v < q*v := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hp
    refine adjusted_read_promotion hp hd hq h1 h3 (ih v ht h2 hd h4 ?_)
      (ih v ht h2 (Nat.mul_pos hq.pos hd) (Nat.coprime_mul_iff_right.mpr ⟨h1.symm,h4⟩) ?_)
    · exact (Nat.mul_le_mul_right d ht.le).trans hu
    rw [←mul_assoc,mul_comm v]
    exact hu

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
