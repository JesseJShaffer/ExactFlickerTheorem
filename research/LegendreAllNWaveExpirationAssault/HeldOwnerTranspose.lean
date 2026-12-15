import EarlierLabelCells
import EarlierProjection
import ChargedColumns
import OwnerPairs
import ColumnSupport
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open FirstWave

theorem held_sum_transpose {N p : ℕ} (hp : N < p) (f : ℕ → ℤ) :
    ∑ s ∈ range (N/3), ∑ j ∈ markedColumn (N*N+s) (2*N-N/3) p, f j =
      ∑ i ∈ range N, (heldTime N p i:ℤ)*f (i+1) := by
  have hh (s : ℕ) (hs : s ∈ range (N/3)) :
      ∑ j ∈ markedColumn (N*N+s) (2*N-N/3) p, f j =
      ∑ i ∈ range N, if p ∈ markedColumn (N*N+s) (2*N-N/3) (i+1)
        then f (i+1) else 0 := by
    have h0 : 0 < p := (Nat.zero_le _).trans_lt hp
    rw [←sum_filter]
    symm
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      exact (cell_swap h0 (Nat.succ_pos i)).mp (mem_filter.mp hi).2
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
    intro j hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1).ne'
    have hd := (Nat.le_div_iff_mul_le h0).mp (mem_Ioc.mp hj).2
    have ht := (Nat.div_le_self N 3).trans (Nat.le_mul_of_pos_left N (by norm_num : 0 < 2))
    have hu : i+1 ≤ N := by
      by_contra! he
      linarith only [hd,Nat.mul_le_mul he hp,mem_range.mp hs,Nat.sub_add_cancel ht]
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hu,(cell_swap h0 (Nat.succ_pos _)).mpr hj⟩,rfl⟩
  rw [sum_congr rfl hh,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,heldTime]

def highBank (N : ℕ) := (Ioc N (N*N+2*N)).filter Nat.Prime

theorem owners_from_high_bank (N : ℕ) :
    ownerPairs N = ((highBank N) ×ˢ range N).filter
      (fun v => 0 < v.2 ∧ v.1 ∈ markedColumn (N*N) (2*N) (v.2+1)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hl,hp,hj,hu,_,hx⟩ := paid_pair_spec hv
    have hh := (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).2).2
    have hb := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (show v.1*(v.2+1) ≤ _ from hx)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hb⟩,hp⟩,
      mem_range.mpr hu⟩,hh⟩
  intro hv
  obtain ⟨hm,hi,hc⟩ := mem_filter.mp hv
  obtain ⟨hp,hk⟩ := mem_product.mp hm
  have he : v.1 ∈ columnLabels N := mem_biUnion.mpr ⟨v.2,hk,hc⟩
  have ht := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (mem_Ioc.mp hc).2
  have hr : v.1 ≤ (N*N+2*N)/2 := (Nat.le_div_iff_mul_le (by norm_num : 0<2)).mpr
    ((Nat.mul_le_mul_left _ (by linarith only [hi] : 2 ≤ v.2+1)).trans ht)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨he,hk⟩,mem_filter.mpr ⟨hk,hi,hc⟩⟩,
    mem_derivedGeneratorFinset_iff_prime.mpr ⟨hr,(mem_filter.mp hp).2⟩⟩

theorem held_proper_of_miss {N p i : ℕ} (hs : ¬ShellPrime N) (hp : p.Prime)
    (hh : heldTime N p i ≠ 0) :
    0 < i ∧ p ∈ markedColumn (N*N) (2*N) (i+1) := by
  refine ⟨?_,active_cell hh⟩
  by_contra! hi
  have ht := active_cell hh
  rw [Nat.eq_zero_of_le_zero hi,zero_add,markedColumn,Nat.div_one,Nat.div_one] at ht
  exact hs ⟨p,hp,(mem_Ioc.mp ht).1,by linarith only [(mem_Ioc.mp ht).2]⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
