import WaveUnitPromotion
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
variable {j q y u W : ℕ}

theorem rung_increment (j : ℕ) : harmonicQ (j+1) = harmonicQ j + 1/((j:ℚ)+1) := by
  rw [harmonicQ,harmonicQ,sum_Icc_succ_top (Nat.succ_pos j),Nat.cast_succ]

theorem rung_one (hj : 1 ≤ j) : 1 ≤ harmonicQ j := by
  have h := single_le_sum (s := Icc 1 j) (f := fun i : ℕ => 1/(i:ℚ))
    (fun i _ => by positivity) (mem_Icc.mpr ⟨le_rfl,hj⟩)
  rw [Nat.cast_one,div_one] at h
  exact h

theorem rung_mean_step (hj : 1 ≤ j) (hq : j ≤ q) :
    harmonicQ q / q ≤ harmonicQ j / j := by
  induction q, hq using Nat.le_induction with
  | base => exact le_rfl
  | succ q hq ih =>
    refine le_trans ?_ ih
    have hp : 0 < (q:ℚ) := Nat.cast_pos.mpr (hj.trans hq)
    rw [rung_increment,Nat.cast_succ,div_le_div_iff₀ (by positivity) hp,add_mul]
    have hb : 1/((q:ℚ)+1)*q ≤ 1 := by
      rw [one_div,inv_mul_le_iff₀ (by positivity)]
      linarith
    linarith only [hb,rung_one (hj.trans hq)]

theorem rung_packet (hj : 1 ≤ j) (hu : 1 ≤ u) :
    ∑ i ∈ Ico (j*u) ((j+1)*u), (1:ℚ)/i ≤ 1/(j:ℚ) := by
  have hp : 0 < (j:ℚ) := Nat.cast_pos.mpr hj
  have hr : 0 < (u:ℚ) := Nat.cast_pos.mpr hu
  calc
    _ ≤ ∑ _i ∈ Ico (j*u) ((j+1)*u), 1/((j:ℚ)*u) := by
      refine sum_le_sum fun i hi => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (mem_Ico.mp hi).1
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left]
      field_simp

theorem rung_packets (u : ℕ) (hu : 1 ≤ u) (j : ℕ) :
    ∑ i ∈ Ico u ((j+1)*u), (1:ℚ)/i ≤ harmonicQ j := by
  induction j with
  | zero => simp [harmonicQ]
  | succ j ih =>
    have hl := Nat.le_mul_of_pos_left u (Nat.succ_pos j)
    have hh := Nat.mul_le_mul_right u (Nat.le_succ (j+1))
    rw [← sum_Ico_consecutive _ hl hh,rung_increment]
    exact add_le_add ih (by simpa using rung_packet (Nat.succ_pos j) hu)

/-- Shrinking any unit prefix by a factor q loses at most q-1 full harmonic rungs. -/
theorem rung_loss (W y : ℕ) (hq : 1 ≤ q) :
    waveH W y ≤ waveH W (y/q) + harmonicQ (q-1) := by
  let U := waveUnits W y
  let V := waveUnits W (y/q)
  have hs : V ⊆ U := filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
  have hf : U \ V ⊆ Ico (y/q+1) ((q-1+1)*(y/q+1)) := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_sdiff.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hi).1
    have hb : y/q < i := lt_of_not_ge fun h => hv
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,h⟩,(mem_filter.mp hi).2⟩)
    rw [Nat.sub_add_cancel hq,mul_comm]
    exact mem_Ico.mpr ⟨hb,hu.trans_lt ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _))⟩
  rw [waveH,waveH,← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  exact (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity)).trans
    (rung_packets _ (Nat.succ_pos _) _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
