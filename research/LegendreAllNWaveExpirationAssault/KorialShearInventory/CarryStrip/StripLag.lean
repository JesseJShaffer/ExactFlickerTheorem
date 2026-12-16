import StripCore
import StripOrbit
import UpperLagInventory
import DistantLag
import QuotaColumns
import PairExposure
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b q M k : ℕ}

/-- The surviving labels above 2Mz can use only the central range of lags. -/
theorem lag_shell_clip (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N) (hm : 1 ≤ M)
    (hq : q ∈ stripKeys (gridRoot N) N M) (hk : M ≤ k)
    (hx : (upperLagStarts N b q k).Nonempty) :
    k ≤ b/M ∧ q ≤ N/M := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  have hl := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hu := (mem_Ioc.mp (mem_filter.mp h').1).2
  have ht : q*k < N := by linarith only [hl,hu]
  have hd := Nat.mul_le_mul_right k (strip_label hz hq)
  have hw : k*M < b+1 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (gridRoot N+1))
    rw [show k*M*(gridRoot N+1) = M*(gridRoot N+1)*k by ring]
    exact hd.trans_lt (ht.trans (paired_cube_cut hb))
  exact ⟨(Nat.le_div_iff_mul_le hm).mpr (Nat.le_of_lt_succ hw),
    (Nat.le_div_iff_mul_le hm).mpr ((Nat.mul_le_mul_left _ hk).trans ht.le)⟩

def stripLags (N b M : ℕ) :=
  ∑ k ∈ Icc M (b/M), ∑ q ∈ stripKeys (gridRoot N) (N/M) M,
    2*q*(upperLagStarts N b q k).card

theorem strip_lag_trim (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N) (hm : 1 ≤ M) :
    stripLags N b M =
      ∑ k ∈ Icc M b, ∑ q ∈ stripKeys (gridRoot N) N M, 2*q*(upperLagStarts N b q k).card := by
  have hs : stripKeys (gridRoot N) (N/M) M ⊆ stripKeys (gridRoot N) N M :=
    filter_subset_filter _ (Ioc_subset_Ioc le_rfl (Nat.div_le_self ..))
  calc
    _ = ∑ k ∈ Icc M (b/M), ∑ q ∈ stripKeys (gridRoot N) N M,
        2*q*(upperLagStarts N b q k).card := by
      apply sum_congr rfl
      intro k hk
      apply sum_subset hs
      intro q hq he
      by_cases h : (upperLagStarts N b q k).Nonempty
      · have h' := (lag_shell_clip hb hz hm hq (mem_Icc.mp hk).1 h).2
        exact (he (mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨(mem_Ioc.mp (mem_filter.mp hq).1).1,h'⟩,(mem_filter.mp hq).2⟩)).elim
      simp [not_nonempty_iff_eq_empty.mp h]
    _ = _ := by
      apply sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self ..))
      intro k hk he
      apply sum_eq_zero
      intro q hq
      by_cases h : (upperLagStarts N b q k).Nonempty
      · exact (he (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,
          (lag_shell_clip hb hz hm hq (mem_Icc.mp hk).1 h).1⟩)).elim
      simp [not_nonempty_iff_eq_empty.mp h]

theorem strip_upper_le (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (hM : 1 ≤ M) :
    clippedSquare (headRows N b) (stripKeys (gridRoot N) N M) (fun _ => 1) M ≤
      stripLags N b M := by
  rw [clippedSquare,strip_lag_trim hb ((le_trans (by norm_num) h2).trans hs) hM,sum_comm (s:=Icc M b)]
  apply sum_le_sum
  intro q hd
  have hq := strip_subset hM _ _ hd
  let T := strikeOn (headRows N b) q
  have e : netSlots (headRows N b) (fun _ => 1) q = T.card := by
    simp [T,netSlots,strikeMass]
  have ht : ∀ x ∈ T, ∀ y ∈ T, x < y → ∃ k : ℕ, y = x+2*q*k := by
    intro x hx y hy h
    obtain ⟨k,_,he,_⟩ := upper_lag_bounds hb h2 hs hq hx hy h
    exact ⟨k,he⟩
  have hD := distant_square hM ht
  rw [e,←mul_sum,←distant_upper_count hb h2 hs hq hM]
  have hw : (T.card-M)^2 ≤ 2*farCount T q M :=
    (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_succ _) :
      (T.card-M)^2 ≤ (T.card-M)*((T.card-M)+1)).trans hD
  exact (Nat.mul_le_mul_left q hw).trans_eq (by dsimp [T]; ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
