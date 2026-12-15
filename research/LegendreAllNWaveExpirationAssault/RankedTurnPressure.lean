import RankedPayments
import RankStrikeLift
import EarlierClipCharge
import OwnerPairs
import PrefixColumns
import RulerTransfer
import OwnerTurnoverRead
import BitmapTurnPressure
import BandTransferScale
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open FirstWave

def rankFront (N J r : ℕ) :=
  (∑ v ∈ ownerPairs N \ deepRows N 2 r, paidPair N (clipMark J) v) -
    pairGrid N (clipMark J)

def rankLimit (N : ℕ) := 17+2*Nat.log 2 (Nat.log 2 N+1)

theorem rank_parameter (N : ℕ) :
    30000*(Nat.log 2 N+1)^2 ≤ 2^rankLimit N := by
  have he := Nat.lt_pow_succ_log_self (by norm_num : 1<2) (Nat.log 2 N+1)
  have hh := Nat.mul_le_mul_left 30000 (Nat.pow_le_pow_left he.le 2)
  rw [rankLimit,pow_add,mul_comm 2 (Nat.log ..),pow_mul]
  rw [pow_succ 2 (Nat.log ..),mul_pow] at hh
  apply hh.trans
  linarith only [Nat.zero_le ((2^Nat.log 2 (Nat.log 2 N+1))^2)]

theorem rank_front_loss {N J r : ℕ} (hj : J ≤ N) :
    cutExcess N J - rankFront N J r ≤
      ∑ v ∈ deepRows N 7 r, |paidPair N (clipMark J) v| := by
  have hs : deepRows N 2 r ⊆ ownerPairs N := (filter_subset _ _).trans ranked_in_owner
  have h7 : deepRows N 7 r ⊆ deepRows N 2 r := by
    intro v hv
    obtain ⟨h,hv⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ranked_in_owner h,
      le_trans (by norm_num : 2 ≤ 7) (mem_filter.mp h).2⟩,hv⟩
  rw [clipped_earlier hj,owner_split,rankFront,sub_sub_sub_cancel_right,paidOwners,
    ←sum_sdiff hs,add_sub_cancel_left,←sum_sdiff h7]
  have h0 : ∑ v ∈ deepRows N 2 r \ deepRows N 7 r, paidPair N (clipMark J) v ≤ 0 := by
    apply sum_nonpos
    intro v hv
    obtain ⟨h,hv⟩ := mem_sdiff.mp hv
    exact outside_seven (hs h) fun he => hv (mem_filter.mpr ⟨he,(mem_filter.mp h).2⟩)
  exact (add_le_of_nonpos_left h0).trans (sum_le_sum fun _ _ => le_abs_self _)

theorem rank_front_consumption {N J : ℕ} (hn : 2 ≤ N) (hj : J ≤ N) :
    400*(cutExcess N J - rankFront N J (rankLimit N)) ≤ (N:ℤ)^2 := by
  have hl : 30000*((Nat.log 2 N:ℤ)+1)^2 ≤ (2:ℤ)^rankLimit N := by
    exact_mod_cast rank_parameter N
  have hp : 0 < ((Nat.log 2 N:ℤ)+1)^2 := by positivity
  have hh := depth_positive_cost (J:=J) hn (rankLimit N)
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (show (0:ℤ) ≤ 5 by norm_num)) (sum_nonneg (s:=deepRows N 7 (rankLimit N))
      fun v _ => abs_nonneg (paidPair N (clipMark J) v))
  have h3 : 3*(↑(N/3):ℤ) ≤ N := by exact_mod_cast Nat.mul_div_le N 3
  have hd := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (N:ℤ)*((Nat.log 2 N:ℤ)+1)^2 by positivity)
  apply (mul_le_mul_of_nonneg_left (rank_front_loss hj)
    (by norm_num : (0:ℤ) ≤ 400)).trans
  apply le_of_mul_le_mul_left _ hp
  linarith only [ha,hh,hd,mul_nonneg hp.le (sq_nonneg (N:ℤ))]

theorem ranked_turn_pressure {N D : ℕ} (hl : 1020 ≤ Nat.log 2 N)
    (hs : ¬ ShellPrime N) (hd : 0 < D) (ht : D^2*30 ≤ turnScale N)
    {u d : ℕ → ℕ} (hr : isReturn N (turnScale N) D u d) :
    let T := turnScale N
    2197*(N:ℤ)^2 < 300*(2*rankFront N (N/T) (rankLimit N) +
      ownerTurns N (N/T) N T D u d) := by
  intro T
  have hn := (block_floor hl).2.2
  have hp := full_pressure hn hs
  have hf := rank_front_consumption (le_trans (by norm_num : 2 ≤ 16*262144^33) hn)
    (Nat.div_le_self N T)
  have he := turn_consumption hl hd ht hr
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℤ) ≤ 200)).trans he
  linarith only [hp,hf,h4]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
