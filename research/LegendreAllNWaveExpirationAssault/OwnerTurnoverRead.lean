import WeightedTurnBand
import CofactorTurnSchedule
import PairedCofactorTurns
import PricedCrestTurns
import WeightedQuotientWindow
import PrefixColumns
import AddressTent
import CofactorPrefix
import ChargedColumns
import LabelEnergy
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def crestSign (i : ℕ) := 2*crest30 (i+29)-1

theorem crestSign_bound (i : ℕ) : |crestSign i| ≤ ((1:ℕ):ℤ) := by
  rcases crest_values (i+29) with he|he <;> norm_num [crestSign,he]

theorem crestSign_cycle (i : ℕ) : crestSign (i+30) = crestSign i := by
  rw [crestSign,crestSign,add_right_comm,crest_period]

theorem owner_price_band (N J L : ℕ) (hj : 5 ≤ J) :
    2*(cutExcess N (J+L)-cutExcess N J) =
      paidChunk crestSign (fun p => exteriorWeight N p-29) N (J+1) L := by
  unfold cutExcess paidChunk
  rw [sum_range_add,add_sub_cancel_left,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [levelMark,ite_eq_left (by linarith),markStep,crestSign,crestSign,
    show J+1+i+1+29 = J+i+1+30 by ring,show J+1+i+29 = J+i+30 by ring,
    crest_period,crest_period,show J+1+i = J+i+1 by ring,paidRim,paidArea]
  ring

theorem turnRead_center (c f : ℕ → ℤ) (a : ℤ) (N A B : ℕ) (S : Finset ℕ) (u d : ℕ → ℕ) :
    turnRead c (fun p => f p-a) N A B S u d = turnRead c f N A B S u d := by
  simp only [turnRead,turnRow,sub_sub_sub_cancel_right]

def ownerTurns (N J K T D : ℕ) (u d : ℕ → ℕ) :=
  turnRead crestSign (exteriorWeight N) N (J+1) (T^15)
    (clippedTurns N (J+1) ((K-J)/T^15) T 30 D) u d

theorem owner_band_transfer {N T J K D : ℕ} (hn0 : 2^128 ≤ N)
    (hd : 0 < D) (ht : D^2*30 ≤ T) (hn : 16*T^33 ≤ N)
    (hj : 5 ≤ J) (hl : J ≤ K) (hk : K ≤ N) (hh : N ≤ T*(J+1))
    {u d : ℕ → ℕ}
    (hr : ∀ i ∈ clippedTurns N (J+1) ((K-J)/T^15) T 30 D,
      rayTurn N T 30 D (J+1+T^15*i) (u i) (d i)) :
    (T:ℤ)*|2*(cutExcess N K-cutExcess N J)-ownerTurns N J K T D u d| ≤
      1680*((Nat.log 2 N:ℤ)+1)*N^2 := by
  have hf (p : ℕ) : |exteriorWeight N p-29| ≤ ((40*(Nat.log 2 N+1):ℕ):ℤ) := by
    push_cast
    exact centered_weight hn0 le_rfl (by linarith) p
  have ht' := weighted_turn_band (L := K-J) crestSign_cycle crestSign_bound hf
    (by norm_num) hd ht hn (Nat.succ_pos J) hh (by linarith [Nat.sub_add_cancel hl]) hr
  rw [←owner_price_band _ _ _ hj,Nat.add_sub_of_le hl,turnRead_center] at ht'
  unfold ownerTurns
  apply ht'.trans
  push_cast
  exact le_of_eq (by ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
