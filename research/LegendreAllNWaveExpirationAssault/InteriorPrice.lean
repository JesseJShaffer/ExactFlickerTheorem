import InteriorPressure
import OwnerPrice
import OrderedPayments
import ExteriorGrid
import ExteriorFloor
import SignedCrest
import PowerChange
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def intervalMoves (N x y : ℕ) :=
  (oldExterior N).filter (fun p => firstMark y p ≠ firstMark x p)

theorem last_cell {N x y p : ℕ} (h : p ∈ intervalMoves N x y) (hx : N*N ≤ x)
    (he : x ≤ y) (hy : y ≤ shellTop N) :
    y/p-1 ∈ cofactorCells N p ∧ x < p*(y/p-1+1) ∧ p*(y/p-1+1) ≤ y := by
  obtain ⟨hp,hd⟩ := mem_filter.mp h
  have h0 := (exterior_source hp).2.2.pos
  have hl : x/p < y/p := by
    refine lt_of_le_of_ne (Nat.div_le_div_right he) ?_
    intro eq
    exact hd (by rw [firstMark,firstMark,eq])
  have hab : x < p*(y/p-1+1) ∧ p*(y/p-1+1) ≤ y := by
    rw [Nat.sub_add_cancel (show 1 ≤ y/p from (Nat.zero_le _).trans_lt hl),mul_comm p]
    exact ⟨(Nat.div_lt_iff_lt_mul h0).mp hl,Nat.div_mul_le_self _ _⟩
  exact ⟨(grid_cell_iff h0).mpr (mem_Ioc.mpr ⟨hx.trans_lt hab.1,hab.2.trans hy⟩),hab⟩

/-- Round only changing owners. Their last cells are distinct actual addresses. -/
theorem interval_move_count {N x y : ℕ} (hx : N*N ≤ x) (he : x ≤ y)
    (hy : y ≤ shellTop N) : (intervalMoves N x y).card ≤ y-x := by
  rw [← Nat.card_Ioc]
  apply card_le_card_of_injOn (fun p => p*(y/p-1+1))
    (fun _ h => mem_Ioc.mpr (last_cell h hx he hy).2)
  intro p hp q hq heq
  exact (exterior_unique_address (mem_filter.mp hp).1 (mem_filter.mp hq).1
    (last_cell hp hx he hy).1 (last_cell hq hx he hy).1 heq).1

theorem interior_charge {N x y : ℕ} (hx : N*N ≤ x) (he : x ≤ y) (hy : y ≤ shellTop N) :
    (exteriorPhase N y)^20 * 2^sumPrice N x ≤
    (exteriorPhase N x)^20 * 2^(sumPrice N y + (y-x)) := by
  have h := prod_le_prod (s := oldExterior N)
    (fun p hp => single_charge (exterior_source hp).2.2.pos x y)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_pow,
      prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,sum_add_distrib,sum_boole,Nat.cast_id] at h
  rw [prod_exterior,prod_exterior]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
    (Nat.add_le_add_left (interval_move_count hx he hy) _)))

theorem interior_price {N x y : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (hw : 25*x+49*N ≤ 25*y) :
    (N:ℤ) < (sumPrice N y : ℤ) - sumPrice N x + 19 := by
  have hs := interior_demand hn hd hx hy hw
  have ha := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hs (by norm_num : 20 ≠ 0))
    (pow_pos (by norm_num : 0 < 2) (sumPrice N x))
  have he := ha.trans_le (interior_charge hx (by linarith) hy)
  rw [mul_pow,mul_comm ((2^(3*N/20))^20),mul_assoc,← pow_mul,← pow_add] at he
  have hl := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_left he)
  have hr := Nat.div_add_mod (3*N) 20
  have hm : 3*N%20 ≤ 19 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  rw [shell_top_eval] at hy
  have hdiff : y-x ≤ 2*N := Nat.sub_le_iff_le_add.mpr (by linarith)
  linarith only [hr,hm,hl,hdiff]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
