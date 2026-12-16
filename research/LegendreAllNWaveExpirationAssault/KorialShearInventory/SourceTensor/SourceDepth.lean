import SignedPolarity
import WaveScanScale
import SurfaceSources
import DualRead
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t x c m : ℕ}
open Park01Legendre942 LegendreCubeLPFGeode PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx

theorem board_fifth_wall (hn : 3 ≤ n) : scanTop n 2 < (scanY n 2+1)^5 := by
  let z := scanCut n 2
  let s := scanY n 2+1
  have hs : 2 ≤ s := le_trans (genPrimeAt_prime _).two_le
    (le_trans (wave_next_head hn) (Nat.le_succ _))
  have hz : 1 ≤ z := le_trans (show 1 ≤ scanY n 2 by change 2 ≤ scanY n 2+1 at hs; linarith)
    (wave_head_le_cut n)
  have hi : scanTop n 2 < (z+1)*s^3 := (yCubeAll_spec _ _).2
  have hb : z < s^2 := by
    by_contra! h
    have he : z+1 ≤ z*s := by nlinarith
    apply ((wave_cut_bracket n).1.trans_lt hi).not_ge
    calc
      (z+1)*s^3 ≤ z*s*s^3 := Nat.mul_le_mul_right _ he
      _ = z*(s^2)^2 := by ring
      _ ≤ z*z^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = z^3 := by ring
  exact hi.trans_le ((Nat.mul_le_mul_right (s^3) hb).trans (by change s^2*s^3 ≤ s^5; exact le_of_eq (by ring)))

/-- Use the support product so repeated prime powers and the early mask
    do not affect the order of the proper sources above the head. -/
theorem post_bank_rank (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hx : x ∈ board (genPrimorial n) t 2) : (afterBank n x).card ≤ 4 := by
  have hx1 : 0 < x := lt_of_lt_of_le Nat.two_pos (lane_range hn ht hx).1
  have hu := (mem_Icc.mp (mem_filter.mp ht).1).2
  have ht' : x ≤ scanTop n 2 := (Nat.le_sub_one_of_lt (mem_Ico.mp (mem_filter.mp hx).1).2).trans
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 2)) 1)
  let R := ∏ p ∈ afterBank n x, p
  have hd : R ∣ x := by
    refine dvd_trans (prod_dvd_prod_of_subset _ _ id ?_) (Nat.prod_primeFactors_dvd x)
    intro p hp
    obtain ⟨pp,_,he,_⟩ := mem_after_bank.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,he,hx1.ne'⟩
  have h1 : 1 ≤ R := Nat.pos_of_dvd_of_pos hd hx1
  have hs : R.primeFactors = afterBank n x :=
    Nat.primeFactors_prod fun _ hp => (mem_after_bank.mp hp).1
  have he : smallOmega R = (afterBank n x).card := by
    rw [← hs,smallOmega]
    refine congrArg card (ext fun p => ?_)
    rw [mem_primeDivisorSupport_iff h1,Nat.mem_primeFactors]
    simp [show R ≠ 0 from Nat.ne_of_gt h1]
  rw [← he]
  have hw := (Nat.le_of_dvd hx1 hd).trans_lt (ht'.trans_lt (board_fifth_wall hn))
  apply Nat.le_of_lt_succ
  refine (clock_bounds h1).trans_lt (power_stretch_reverse_backfill_omega_lt h1
    (above_bank_iff.mpr ?_) hw)
  intro p pp hp
  exact (mem_after_bank.mp (hs ▸ (Nat.mem_primeFactors.mpr ⟨pp,hp,Nat.ne_of_gt h1⟩) :
    p ∈ afterBank n x)).2.1

theorem switched_digit_cap (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hx : x ∈ board (genPrimorial n) t 2) (active : Bool) :
    |switchedDigit n t x active| ≤ 3 := by
  refine (switch_contraction hn ht x active).trans ?_
  have hu : ((afterBank n x).card : ℤ) ≤ 4 := by exact_mod_cast post_bank_rank hn ht hx
  rw [sourceDigit,abs_le]
  constructor <;> linarith [Int.natCast_nonneg (afterBank n x).card]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
