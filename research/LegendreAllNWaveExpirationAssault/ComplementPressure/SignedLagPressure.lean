import ComplementLag
import LiftedColumns
import LiftedSupply
import FixedScreenColumns
import FixedColumnCompensation
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b x y : ℕ}

def jointRead (N x y : ℕ) : ℤ :=
  ∑ t ∈ sharedSteps N x y, (t:ℤ)*upperSign N x*upperSign N y

def forwardRead (N x y : ℕ) : ℤ :=
  if x < y then ∑ t ∈ (lagKeys N ((y-x)/2)).filter (fun t => t+1 ∣ x),
    (t:ℤ)*upperSign N x*upperSign N y else 0

def lagPressure (N b : ℕ) : ℤ :=
  (∑ x ∈ headRows N b, jointRead N x x) +
    2 * ∑ x ∈ headRows N b, ∑ y ∈ headRows N b, forwardRead N x y

theorem joint_swap (N x y : ℕ) : jointRead N x y = jointRead N y x := by
  have he : sharedSteps N x y = sharedSteps N y x := by
    ext t
    simp only [sharedSteps,mem_filter,and_comm (a:=t+1 ∣ x)]
  rw [jointRead,he,jointRead]
  exact sum_congr rfl fun _ _ => mul_right_comm .. 

theorem moment_pair_swap (N b : ℕ) :
    earlyMoment N b = ∑ x ∈ headRows N b, ∑ y ∈ headRows N b, jointRead N x y := by
  let A := headRows N b
  let g (t x : ℕ) : ℤ := if t+1 ∣ x then upperSign N x else 0
  have ht (t : ℕ) : (t:ℤ)*earlyCharge N b (t+1)^2 =
      ∑ x ∈ A, ∑ y ∈ A, if t+1 ∣ x ∧ t+1 ∣ y
        then (t:ℤ)*upperSign N x*upperSign N y else 0 := by
    have e : earlyCharge N b (t+1) = ∑ x ∈ A, g t x := sum_filter ..
    rw [e,sq,sum_mul_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hx : t+1 ∣ x <;> by_cases hy : t+1 ∣ y <;> simp [g,hx,hy,mul_assoc]
  rw [earlyMoment,sum_congr rfl (fun t _ => ht t),sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  exact (sum_filter ..).symm

theorem forward_joint (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ N.sqrt)
    (hx : x ∈ headRows N b) (hy : y ∈ headRows N b) (hlt : x < y) :
    forwardRead N x y = jointRead N x y := by
  rw [forwardRead,ite_eq_left hlt,jointRead]
  obtain ⟨d,_,_,rfl⟩ := short_half_distance h2 hx hy hlt
  rw [shared_by_lag hb h2 hs hx,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by norm_num)]

theorem lag_pressure_exact (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ N.sqrt) :
    earlyMoment N b = lagPressure N b := by
  let A := headRows N b
  have ht (x : ℕ) (hx : x ∈ A) :
      ∑ y ∈ A, jointRead N x y = jointRead N x x +
        (∑ y ∈ A, forwardRead N x y) + ∑ y ∈ A, forwardRead N y x := by
    have hf := sum_ite_eq_of_mem A x (fun _ => jointRead N x x) hx
    rw [←hf,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    rcases lt_trichotomy x y with h|rfl|h
    · rw [forward_joint hb h2 hs hx hy h,ite_eq_right h.ne,forwardRead,ite_eq_right h.not_gt]
      ring
    · simp [forwardRead]
    rw [forward_joint hb h2 hs hy hx h,joint_swap N x y,ite_eq_right h.ne',
      forwardRead,ite_eq_right h.not_gt]
    ring
  rw [moment_pair_swap, sum_congr rfl ht,sum_add_distrib,sum_add_distrib,
    sum_comm (f:=fun x y => forwardRead N y x)]
  unfold lagPressure
  dsimp only [A]
  ring

/-- Use the same addressing on the exact square-root carrier and on a lifted screen. -/
theorem fixed_lag_pressure (hn : 4 ≤ N) :
    fixedMoment N N.sqrt = lagPressure N N.sqrt := by
  have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr hn
  have h3 : N < (N.sqrt+1)^3 := by
    rw [pow_succ,sq]
    exact (Nat.lt_succ_sqrt N).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [←lag_pressure_exact h3 h2 le_rfl]
  apply sum_congr rfl
  intro t _
  have he : earlyCharge N N.sqrt (t+1) = fixedCharge N (t+1) :=
    sum_congr rfl (fun _ hx => upperSign_grid hn (mem_filter.mp hx).1)
  rw [he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
