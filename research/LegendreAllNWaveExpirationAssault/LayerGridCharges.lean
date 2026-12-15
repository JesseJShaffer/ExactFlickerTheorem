import LayeredBank
import RulerPulsePromotion
import ShiftedCrestBudget
import UnitColumnPacking
import PackedUnitBudget
import ChargedColumns
import StrikeQuotientRows
import ExactCarryArea
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import ExactSpecies.SignedRSC_CarrierBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open ExactSpecies.SignedRSC_CarrierBridge

theorem gate_rim_eq {d N y : ℕ} (hd : 1 ≤ d)
    (hc : d.Coprime (primorialUpTo y)) :
    ∑ i ∈ range N, waveGate y d (i+1) * rimArea N (i+1) =
      ∑ i ∈ unitColumns (primorialUpTo y) (N/d), rimArea N (d*(i+1)) := by
  let f := fun j : ℕ => if j.Coprime (primorialUpTo y) then rimArea N j else 0
  have he : (∑ i ∈ range N, waveGate y d (i+1)*rimArea N (i+1)) =
      ∑ j ∈ powerStrikeInterval 0 N d, f j := by
    rw [powerStrikeInterval,sum_filter]
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · exact fun i hi => mem_Ioc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
    · exact fun i _ _ _ h => Nat.add_right_cancel h
    · intro j hj
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (mem_Ioc.mp hj).1.ne'
      exact ⟨i,mem_range.mpr (mem_Ioc.mp hj).2,rfl⟩
    intro i _
    rw [waveGate,prefix_pulse_eq (Nat.succ_pos _) hd]
    by_cases h : d ∣ i+1 <;> simp [f,h,ite_mul]
  rw [he,strike_quotient_rows hd,Nat.zero_div,Nat.sub_zero,unitColumns,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [f,zero_add,add_comm 1 i,mul_comm (i+1) d,Nat.coprime_mul_iff_left]
  split_ifs with ht he he
  · rfl
  · exact False.elim (he ht.2)
  · exact False.elim (ht ⟨hc,he⟩)
  · rfl

theorem gate_rim_cost {d j N : ℕ} (hd : 1 ≤ d) (hj : 1 ≤ j) (h : d*j ≤ N) :
    (d:ℤ)*rimArea N (d*j) ≤ 3*(N:ℤ)*(markedColumn (N*N) (2*N) j).card := by
  have h1 : 2*N/j ≤ (markedColumn (N*N) (2*N) j).card := by
    rw [markedColumn,Nat.card_Ioc,Nat.add_div hj,add_assoc,Nat.add_sub_cancel_left]
    exact Nat.le_add_right ..
  have h2 : N ≤ j*(markedColumn (N*N) (2*N) j).card := by
    have ht : j ≤ N := (Nat.le_mul_of_pos_left j hd).trans h
    linarith only [Nat.lt_mul_div_succ (2*N) hj,ht,Nat.mul_le_mul_left j h1]
  have h3 : d*j*phaseArea (N*N) (2*N-N/3) (N/3) (d*j) ≤ 3*N*N := by
    rw [phaseArea]
    have he := extraCell_cap (2*N-N/3) (d*j) (N*N) (N/3)
    linarith only [Nat.mul_le_mul (Nat.div_le_self N 3)
      ((Nat.mul_div_le (2*N-N/3) (d*j)).trans (Nat.sub_le ..)),Nat.mul_le_mul h
        (he.trans (Nat.div_le_self N _))]
  unfold rimArea
  exact_mod_cast (show d*phaseArea (N*N) (2*N-N/3) (N/3) (d*j)
      ≤ 3*N*(markedColumn (N*N) (2*N) j).card from
    Nat.le_of_mul_le_mul_left (by linarith only [h3,Nat.mul_le_mul_left (3*N) h2]) hj)

theorem gate_unit_cost {d N y : ℕ} (hd : 1 ≤ d)
    (hc : d.Coprime (primorialUpTo y)) :
    (d:ℤ) * ∑ i ∈ range N, waveGate y d (i+1)*rimArea N (i+1) ≤
      3*(N:ℤ)*unitVisits N (primorialUpTo y) := by
  rw [gate_rim_eq hd hc,unitVisits,Nat.cast_sum,mul_sum,mul_sum]
  have hs : unitColumns (primorialUpTo y) (N/d) ⊆ unitColumns (primorialUpTo y) N :=
    filter_subset_filter _ (range_mono (Nat.div_le_self ..))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity))
  exact sum_le_sum fun i hi => gate_rim_cost hd (Nat.succ_pos i)
    (by rw [mul_comm];exact (Nat.le_div_iff_mul_le hd).mp (mem_range.mp (mem_filter.mp hi).1))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
