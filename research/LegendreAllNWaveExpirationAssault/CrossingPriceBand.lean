import LabelRankBalance
import OwnerCrossingLabel
import OwnerPrice
import ShortLabelCharge
import ChargedColumns
import LabelBandCuts
import CenteredColumns
import PowerChange
import PulseBandLinearity
import PricedCrestTurns
import PeriodicLabelBand
import PrefixColumns
import OwnerTurnoverRead
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def crossingPrice (B p : ℕ) :=
  (ownerPrice p:ℤ)*∑ a ∈ crossingLabels p B, labelSpin a

theorem priced_earlier_column {N p B j : ℕ} (hb : 0 < B) (hn : B^2 ≤ N)
    (hj : 6 ≤ j) (hj' : j ≤ N)
    (hx : N*N < p*j) (hy : p*j ≤ N*N+2*N) :
    exteriorWeight N p = shortPrice B p + crossingPrice B p := by
  have h0 : 0 < j := by linarith
  have h : p ∈ markedColumn (N*N) (2*N) j :=
    mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul h0).mpr hx,(Nat.le_div_iff_mul_le h0).mpr hy⟩
  have he := column_prime_test le_rfl (shell_top_eval N).ge hj hj' h
  rw [shortPrice,crossingPrice,←mul_add,short_crossing_balance hb (hn.trans_lt he.1)]
  simp only [exteriorWeight,he.2.2,mul_ite,mul_one,mul_zero]

theorem crossing_price_split {N J L B : ℕ} (hb : 0 < B) (hn : B^2 ≤ N)
    (ha : 5 ≤ J) (he : J+L ≤ N) :
    2*(cutExcess N (J+L)-cutExcess N J) =
      paidChunk crestSign (crossingPrice B) N (J+1) L +
      paidChunk crestSign (shortPrice B) N (J+1) L +
      (-29)*paidChunk crestSign (fun _ => 1) N (J+1) L := by
  rw [owner_price_band _ _ _ ha,←paid_scale,←paid_add,←paid_add]
  refine paid_rows_ext (Nat.succ_pos _) (by linarith) fun j p hj hl _ hx hy => ?_
  rw [priced_earlier_column hb hn (by linarith) (by linarith) hx hy]
  ring

theorem crossing_price_transfer {N T J B : ℕ} (hb : 0 < B) (ht : B^2*30 ≤ T)
    (hn : 16*T^33 ≤ N) (ha : 5 ≤ J) (hh : N ≤ T*(J+1)) (he : J ≤ N) :
    (T:ℤ)*|2*(cutExcess N N-cutExcess N J) -
      paidChunk crestSign (crossingPrice B) N (J+1) (N-J)| ≤
      (1720*B*((Nat.log 2 N:ℤ)+1)+1218)*N^2 := by
  have hT : T ≤ N := by linarith [Nat.le_self_pow (by norm_num : (33:ℕ)≠0) T]
  have h1 := crossing_price_split hb (by linarith : B^2 ≤ N) ha (Nat.add_sub_of_le he).le
  rw [Nat.add_sub_of_le he] at h1
  rw [h1,add_sub_right_comm,add_sub_cancel_left]
  have hi : J+1+(N-J) ≤ N+1 := by linarith [Nat.add_sub_of_le he]
  have hs := short_price_band ht hn (by linarith : 6 ≤ J+1) hh hi
  have hg := periodic_paid_band (f := fun _ => 1) hb ht hn (Nat.succ_pos J) hh hi
    (by norm_num) (by intros;rfl)
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Int.natCast_nonneg T)).trans
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℤ)<29)]
  linarith only [hs,hg]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
