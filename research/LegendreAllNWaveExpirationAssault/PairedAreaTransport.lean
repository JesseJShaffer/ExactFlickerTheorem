import ExactCarryArea
import ChargedColumns
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

theorem floor_transport {j u d x D : ℕ} (hj : 0 < j)
    (hh : x*u ≤ d*(j*(j+u)) + D*j ∧ d*(j*(j+u)) ≤ x*u + D*j) :
    x/j ≤ (x+D)/(j+u)+d ∧ x/(j+u)+d ≤ (x+D)/j := by
  have hp : 0 < j+u := hj.trans_le (Nat.le_add_right _ _)
  constructor
  · rw [←Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le hp]
    by_cases he : d ≤ x/j
    · apply Nat.le_of_mul_le_mul_left _ hj
      linarith only [hh.1,congrArg (fun a => j*(j+u)*a) (Nat.sub_add_cancel he),
        Nat.mul_le_mul_right (j+u) (Nat.div_mul_le_self x j)]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge he),zero_mul]
    exact Nat.zero_le _
  rw [Nat.le_div_iff_mul_le hj]
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [hh.2,Nat.mul_le_mul_left j (Nat.div_mul_le_self x (j+u)),
    Nat.zero_le (D*u)]

def quotientWindow (a m j : ℕ) := windowSum (fun x => x/j) a m

theorem area_by_windows {j : ℕ} (hj : 0 < j) (a m H : ℕ) :
    phaseArea a H m j + quotientWindow a m j = quotientWindow (a+H) m j := by
  rw [←marked_area hj,quotientWindow,quotientWindow,windowSum,windowSum,←sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [markedColumn,Nat.card_Ioc,Nat.sub_add_cancel (Nat.div_le_div_right
    (Nat.le_add_right (a+s) H)),add_right_comm a s H]

theorem quotient_window_shift {j : ℕ} (hj : 0 < j) (a m D : ℕ) :
    quotientWindow (a+D) m j ≤ quotientWindow a m j + D*(m/j+1) := by
  have he : quotientWindow a D j + quotientWindow (a+D) m j =
      quotientWindow a m j + quotientWindow (a+m) D j := by
    unfold quotientWindow
    rw [←windowSum_add,←windowSum_add,add_comm D m]
  have h : quotientWindow (a+m) D j ≤ quotientWindow a D j + D*(m/j+1) := by
    unfold quotientWindow windowSum
    rw [show D*(m/j+1) = ∑ _ ∈ range D, (m/j+1) by simp,←sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    change (a+m+s)/j ≤ (a+s)/j+(m/j+1)
    rw [add_right_comm a m s,Nat.add_div (a := a+s) (b := m) hj]
    split <;> linarith
  linarith only [h,he]

theorem paired_window {a j u m D d : ℕ} (hj : 0 < j)
    (hp : ∀ s < m, (a+s)*u ≤ d*(j*(j+u))+D*j ∧ d*(j*(j+u)) ≤ (a+s)*u+D*j) :
    quotientWindow a m j ≤ quotientWindow a m (j+u)+m*d+D*(m/j+1) ∧
    quotientWindow a m (j+u)+m*d ≤ quotientWindow a m j+D*(m/j+1) := by
  have hl : quotientWindow a m j ≤ quotientWindow (a+D) m (j+u)+m*d ∧
      quotientWindow a m (j+u)+m*d ≤ quotientWindow (a+D) m j := by
    unfold quotientWindow windowSum
    have he : m*d = ∑ _ ∈ range m, d := by simp
    rw [he,←sum_add_distrib,←sum_add_distrib]
    constructor
    · exact sum_le_sum fun s hs => by
        rw [add_right_comm a D s]
        exact (floor_transport hj (hp s (mem_range.mp hs))).1
    exact sum_le_sum fun s hs => by
      rw [add_right_comm a D s]
      exact (floor_transport hj (hp s (mem_range.mp hs))).2
  have hh := quotient_window_shift (hj.trans_le (Nat.le_add_right j u)) a m D
  have hb := Nat.mul_le_mul_left D
    (Nat.add_le_add_left (show m/(j+u) ≤ m/j from Nat.div_le_div_left (Nat.le_add_right j u) hj) 1)
  constructor <;> linarith [quotient_window_shift hj a m D]

theorem paired_area {a j u m H D d : ℕ} (hj : 0 < j)
    (hp : ∀ x, a ≤ x → x ≤ a+H+m →
      x*u ≤ d*(j*(j+u))+D*j ∧ d*(j*(j+u)) ≤ x*u+D*j) :
    |(phaseArea a H m j:ℤ)-phaseArea a H m (j+u)| ≤ 2*(D:ℤ)*(↑(m/j)+1) := by
  have ha := paired_window (m := m) (a := a) hj (fun s hs =>
    hp _ (by linarith) (by linarith))
  have hb := paired_window (m := m) (a := a+H) hj (fun s hs =>
    hp _ (by linarith) (by linarith))
  have he := area_by_windows hj a m H
  have hf := area_by_windows (hj.trans_le (Nat.le_add_right j u)) a m H
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  have hq : phaseArea a H m j ≤ 2*D*(m/j+1)+phaseArea a H m (j+u) ∧
      phaseArea a H m (j+u) ≤ 2*D*(m/j+1)+phaseArea a H m j := by
    constructor <;> linarith only [ha,hb,he,hf]
  exact_mod_cast hq

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
