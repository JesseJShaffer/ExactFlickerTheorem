import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import ChargedColumns
import ExactCarryArea
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

def movingSquareSet (N b : ℕ) :=
  ((Ioc b N).filter Nat.Prime).filter fun p =>
    N*N/(p^2) < (N*N+2*N)/(p^2)

theorem moving_square_support {N b : ℕ} (hc : N*N+2*N < (b+1)^3) :
    (movingSquareSet N b).card ≤ b := by
  let t := fun p : ℕ => (N*N+2*N)/(p^2)
  have hh (p : ℕ) (hp : p ∈ movingSquareSet N b) :
      t p ∈ Ioc 0 b ∧ N^2 < p^2*t p ∧ p^2*t p ≤ N^2 + 2*N := by
    obtain ⟨hu,h1⟩ := mem_filter.mp hp
    have h2 := (mem_Ioc.mp (mem_filter.mp hu).1).1
    have h0 : 0 < p^2 := pow_pos ((mem_filter.mp hu).2.pos) 2
    have ht : t p ≤ b := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).mpr
      (hc.trans_le (by rw [show (b+1)^3 = (b+1)*(b+1)^2 by ring]
                       exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2))))
    refine ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt h1,ht⟩,?_,?_⟩
    · rw [sq N,mul_comm (p^2)]
      exact (Nat.div_lt_iff_lt_mul h0).mp h1
    rw [sq N]
    exact Nat.mul_div_le ..
  trans (Ioc 0 b).card
  · apply card_le_card_of_injOn t (fun p hp => (hh p hp).1)
    intro p hp q hq ht
    exact shell_fixed_cofactor_square_unique (mem_Ioc.mp (hh p hp).1).1
      (hh p hp).2 (ht.symm ▸ (hh q hq).2)
  simp

theorem unchanged_square_slot {N b p d e H L : ℕ} (hp : p ∈ (Ioc b N).filter Nat.Prime)
    (hm : p ∉ movingSquareSet N b) (he : 2 ≤ e)
    (hd : 0 < d) (hl : H+L ≤ 2*N) : phaseArea (N*N) H L (d*p^e) = 0 := by
  have ht : (N*N+2*N)/p^2 ≤ N*N/p^2 :=
    le_of_not_gt fun h => hm (mem_filter.mpr ⟨hp,h⟩)
  have hh := dvd_trans (pow_dvd_pow p he) (dvd_mul_left (p^e) d)
  have hpos := Nat.mul_pos hd (pow_pos (mem_filter.mp hp).2.pos e)
  rw [←marked_area hpos]
  obtain ⟨u,hu⟩ := hh
  apply sum_eq_zero
  intro s hs
  have hx : N*N+s+H ≤ N*N+2*N := by linarith only [mem_range.mp hs,hl]
  rw [markedColumn,Nat.card_Ioc,Nat.sub_eq_zero_iff_le,hu,←Nat.div_div_eq_div_mul,
    ←Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (((Nat.div_le_div_right hx).trans ht).trans
    (Nat.div_le_div_right (Nat.le_add_right ..)))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
