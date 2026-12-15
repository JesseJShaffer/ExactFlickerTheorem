import CombRead
import TickPrism
import LabelTicks
import TickTent
import EvenLabelEnergy
import LiftedSupply
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N b H k l : ℕ} {i : Contact}

theorem tick_comb_carrier (hn : 64 ≤ N) (h2 : 2 ≤ b) (hh : H ≤ N.sqrt+1) (l : ℕ) :
    Set.InjOn tickCofactor ↑(tickRows N b H l) ∧
    ∃ A, ∀ i ∈ tickRows N b H l, tickCofactor i ∈ Ioc A (A+2*H) := by
  constructor
  · intro i hi j hj he
    apply contact_injection hn h2 (mem_filter.mp hi).1 (mem_filter.mp hj).1
    exact congrArg₂ (· + ·) (congrArg Nat.succ (tick_diameter hn h2 hh hi hj).1) he
  rcases (tickRows N b H l).eq_empty_or_nonempty with he|he
  · exact ⟨0,by simp [he]⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ tickCofactor he
  have h0 : 0 < tickCofactor i :=
    (contact_coordinates h2 (mem_filter.mp hi).1).2.2.2.1.pos
  refine ⟨tickCofactor i-1,fun j hj => mem_Ioc.mpr ⟨(Nat.sub_lt h0 Nat.one_pos).trans_le
    (hmin j hj),?_⟩⟩
  linarith only [(tick_diameter hn h2 hh hj hi).2,Nat.sub_add_cancel h0]

theorem tick_comb_screen (hi : i ∈ tickRows N b H l) (p : ℕ)
    (hp : p.Prime) (hd : p ∣ tickCofactor i) : b < p := by
  obtain ⟨hx,hd'⟩ := mem_filter.mp (mem_sigma.mp (mem_filter.mp hi).1).2
  exact above_bank_iff.mp (mem_filter.mp hx).2 p hp (hd.trans (Nat.div_dvd_of_dvd hd'))

theorem tick_comb_read (hn : 64 ≤ N) (h2 : 2 ≤ b) (hh : H ≤ N.sqrt+1)
    (hk : 2^k ≤ b) (l : ℕ) :
    ((k:ℤ)+2)^2 * tickSum N H (contacts N b) l ^ 2 ≤
      (4*((k:ℤ)+2)*H+16*(2^k:ℤ)^2)*tickDiagonal N (tickRows N b H l) := by
  obtain ⟨hi,A,ha⟩ := tick_comb_carrier hn h2 hh l
  have h := octave_read (f:=fun i => upperSign N i.2) (Nat.le_add_right ..) hi ha
    (fun _ h p hp hd => hk.trans_lt (tick_comb_screen h p hp hd))
  rw [tickSum,←sum_filter]
  unfold tickDiagonal
  push_cast at h
  rw [show 2*((k:ℤ)+2)*((A:ℤ)+2*H-A) = 4*((k:ℤ)+2)*H by ring] at h
  exact h

theorem tick_diagonal_sum (N b H : ℕ) :
    ∑ l ∈ occupiedTicks H (contacts N b), tickDiagonal N (tickRows N b H l) =
      H * tickDiagonal N (contacts N b) := by
  unfold tickDiagonal tickRows
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hs : labelTicks H i ⊆ occupiedTicks H (contacts N b) :=
    fun _ hl => mem_biUnion.mpr ⟨i,hi,hl⟩
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,
    labelTicks,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul]

/-- The full signed sum of local squares, with actual diagonal cost. -/
theorem tick_comb_energy (hn : 64 ≤ N) (h2 : 2 ≤ b) (hh : H ≤ N.sqrt+1)
    (hk : 2^k ≤ b) :
    ((k:ℤ)+2)^2 * tickEnergy N H (contacts N b) ≤
      (4*((k:ℤ)+2)*H+16*(2^k:ℤ)^2)*H*tickDiagonal N (contacts N b) := by
  rw [tickEnergy,mul_sum,mul_assoc,←tick_diagonal_sum,mul_sum]
  exact sum_le_sum fun l _ => tick_comb_read hn h2 hh hk l

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
