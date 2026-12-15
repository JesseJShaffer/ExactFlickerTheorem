import AnalyticStrikeDrop
import AnalyticSignedHead
import AnalyticBandReserve

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section

variable {N s y z b p : ℕ}

/-- A label is counted only if the previous signed balance is positive
    and the joint change exceeds one percent of its reciprocal share. -/
def heavyStrike (N y z p : ℕ) : Prop :=
  0 < positiveHead N (p-1) y z ∧
    2*N*(1/(p:ℝ))*(1/100) < signedChange N p (bandValue y z)

noncomputable instance heavyStrikeInst (N y z p : ℕ) : Decidable (heavyStrike N y z p) := by
  unfold heavyStrike
  infer_instance

def heavyLabels (N s b y z : ℕ) :=
  (priceBand s b).filter (heavyStrike N y z)

theorem positive_step_limit (hl : 4000000000 ≤ Nat.log 2 N)
    (hs : phaseHead N ≤ b) (hw : b+1 ≤ N.sqrt)
    (he : N < (y+1)*(z+1)) :
    positiveHead N b y z - positiveHead N (b+1) y z ≤
      (if (b+1).Prime then 2*N*(1/((b+1:ℕ):ℝ))*(1/100) else 0) +
      (if (b+1).Prime ∧ heavyStrike N y z (b+1) then
        2*N*(1/((b+1:ℕ):ℝ))*(425/100) else 0) := by
  have h := head_change_exact N b (bandValue y z)
  by_cases hp : (b+1).Prime
  · simp only [hp,ite_true,true_and] at h ⊢
    by_cases hh : heavyStrike N y z (b+1)
    · rw [ite_eq_left hh]
      linarith only [positive_drop_price hl hs hw he hp]
    rw [ite_eq_right hh,add_zero]
    by_cases hu : 0 < positiveHead N b y z
    · have hi : signedChange N (b+1) (bandValue y z) ≤ 2*N*(1/((b+1:ℕ):ℝ))*(1/100) :=
        le_of_not_gt fun ht => hh ⟨by simpa only [Nat.add_sub_cancel] using hu,ht⟩
      have hv : 0 < headGain b * screenSum N b (bandValue y z) :=
        (lt_max_iff.mp hu).resolve_right (lt_irrefl _)
      unfold positiveHead
      rw [max_eq_left hv.le]
      exact (sub_le_sub_left (le_max_left ..) _).trans (by linarith only [h,hi])
    exact (sub_nonpos.mpr ((le_of_not_gt hu).trans (le_max_right ..))).trans (by positivity)
  simp only [hp,ite_false,false_and,add_zero] at h ⊢
  rw [positiveHead,positiveHead,h,sub_self]

theorem positive_spread (hl : 4000000000 ≤ Nat.log 2 N)
    (hs : phaseHead N ≤ s) (hb : s ≤ b) (hw : b ≤ N.sqrt)
    (he : N < (y+1)*(z+1)) :
    positiveHead N s y z ≤ positiveHead N b y z +
      2*N*((∑ p ∈ priceBand s b, 1/(p:ℝ))*(1/100) +
        (∑ p ∈ heavyLabels N s b y z, 1/(p:ℝ))*(425/100)) := by
  induction b, hb using Nat.le_induction with
  | base => simp [heavyLabels,priceBand]
  | succ b hb ih =>
    have ht := positive_step_limit hl (hs.trans hb) hw he
    specialize ih ((Nat.le_succ b).trans hw)
    unfold heavyLabels priceBand at ih ⊢
    rw [filter_filter] at ih ⊢
    simp only [sum_filter] at ih ⊢
    rw [sum_Ioc_succ_top hb, sum_Ioc_succ_top hb]
    split_ifs at ht ⊢ <;> linarith only [ih,ht]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
