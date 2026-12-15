import EarlierClipCharge
import BandTransferScale
import OwnerTurnoverRead
import CofactorTurnSchedule
import PairedCofactorTurns
import PrefixColumns
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open FirstWave

def turnDomain (N T D : ℕ) :=
  clippedTurns N (N/T+1) ((N-N/T)/T^15) T 30 D

def isReturn (N T D : ℕ) (u d : ℕ → ℕ) : Prop :=
  ∀ i ∈ turnDomain N T D, rayTurn N T 30 D (N/T+1+T^15*i) (u i) (d i)

theorem return_available {N D : ℕ} (hl : 1020 ≤ Nat.log 2 N)
    (hd : 0 < D) (ht : D^2*30 ≤ turnScale N) :
    ∃ u d, isReturn N (turnScale N) D u d := by
  let T := turnScale N
  have hb := Nat.div_le_self N T
  apply turn_schedule (by norm_num) hd ht (Nat.succ_pos _) (short_cut_edges hl).2
  linarith only [Nat.mul_div_le (N-N/T) (T^15),Nat.sub_add_cancel hb]

theorem turn_consumption {N D : ℕ} (hl : 1020 ≤ Nat.log 2 N)
    (hd : 0 < D) (ht : D^2*30 ≤ turnScale N) {u d : ℕ → ℕ}
    (hr : isReturn N (turnScale N) D u d) :
    let T := turnScale N
    200*|2*(cutExcess N N-cutExcess N (N/T))-ownerTurns N (N/T) N T D u d| ≤
      (N:ℤ)^2 := by
  intro T
  obtain ⟨hn,hb,hn0⟩ := block_floor hl
  obtain ⟨hj,hh⟩ := short_cut_edges hl
  have hz : 2^128 ≤ N := le_trans (by norm_num) hn0
  have h := owner_band_transfer hz hd ht hn hj (Nat.div_le_self _ _) le_rfl hh hr
  have ha : 336000*((Nat.log 2 N:ℤ)+1) ≤ T := by exact_mod_cast hb
  have hp : 0 < ((Nat.log 2 N:ℤ)+1) := by positivity
  apply le_of_mul_le_mul_left _ hp
  have hv := (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans h
  linarith only [hv]

theorem power_consumption {N z r J : ℕ} (hn : 2 ≤ N) (hj : J ≤ N)
    (hz : 0 < z) (hh : 16000*(Nat.log 2 N+1) ≤ r*z^r) :
    400*|cutExcess N J-pricedFront N J z r| ≤ (N:ℤ)^2 := by
  have hp : 0 < ((Nat.log 2 N:ℤ)+1) := by positivity
  have ha : 16000*((Nat.log 2 N:ℤ)+1) ≤ ((r*z^r:ℕ):ℤ) := by exact_mod_cast hh
  have h := clipped_reserve (r := r) hn hj hz
  have hv := (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans h
  have he : 3*(↑(N/3):ℤ) ≤ N := by exact_mod_cast Nat.mul_div_le N 3
  apply le_of_mul_le_mul_left _ hp
  linarith only [hv,mul_le_mul_of_nonneg_left he (show 0 ≤ ((Nat.log 2 N:ℤ)+1)*N by positivity)]

theorem bitmap_turn_pressure {N D z r : ℕ} (hl : 1020 ≤ Nat.log 2 N)
    (hs : ¬ ShellPrime N) (hd : 0 < D) (ht : D^2*30 ≤ turnScale N)
    (hz : 0 < z) (hh : 16000*(Nat.log 2 N+1) ≤ r*z^r)
    {u d : ℕ → ℕ} (hr : isReturn N (turnScale N) D u d) :
    let T := turnScale N
    2197*(N:ℤ)^2 < 300*(2*pricedFront N (N/T) z r + ownerTurns N (N/T) N T D u d) := by
  intro T
  have h1 := (block_floor hl).2.2
  have hp := full_pressure h1 hs
  have hn : 2 ≤ N := le_trans (by norm_num) h1
  have hf := power_consumption hn (Nat.div_le_self N T) hz hh
  have he := turn_consumption hl hd ht hr
  have h3 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℤ) ≤ 400)).trans hf
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℤ) ≤ 200)).trans he
  linarith only [hp,h3,h4]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
