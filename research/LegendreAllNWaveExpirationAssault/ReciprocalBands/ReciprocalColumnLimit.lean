import ReciprocalHarmonicGram
import ReciprocalTensorGram
import ReciprocalTensorClip
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar
open LegendreClosure.KorialFTDMFilterBank
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

variable {L U D b p u : ℕ}

theorem band_harmonic_pos (hd : 1 ≤ D) : 0 < harmonicQ D := by
  refine sum_pos (fun n hn => ?_) ⟨1,mem_Icc.mpr ⟨le_rfl,hd⟩⟩
  have h : 0 < n := (mem_Icc.mp hn).1
  positivity

theorem clear_signal_exact (hd : D ≤ b) (hu : isZRough b u) :
    headSignal D u = harmonicQ D := by
  refine sum_congr rfl fun d h => ?_
  have hm : supportSignal d.primeFactors u = 1 := by
    refine prod_eq_one fun r hr => ?_
    have hh : r ∈ pulseBank b :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr).two_le,
        (Nat.le_of_mem_primeFactors hr).trans ((mem_Icc.mp h).2.trans hd)⟩,
        Nat.prime_of_mem_primeFactors hr⟩
    rw [wOrthZ_eq_ite_dvd,ite_eq_right (hu r hh)]
    norm_num
  rw [hm,mul_one]

def clipBill (L U D : ℕ) : ℚ :=
  (((U:ℚ)-L)*harmonicQ D + 4*(D:ℚ)^2) / (harmonicQ D)^2

/-- Take the cofactor after fixing the physical prime column. Its own
    screen is tested on every harmonic support up to D. -/
theorem column_gram_limit (hl : L ≤ U) (hp : 0 < p) (hd : 1 ≤ D) (hb : D ≤ b) :
    (((Ioc L U).filter fun x => p ∣ x ∧ isZRough b x).card:ℚ) ≤
      clipBill (L/p) (U/p) D := by
  have hpos := band_harmonic_pos hd
  unfold clipBill
  apply (le_div_iff₀ (by positivity)).mpr
  rw [←filter_filter,card_filter,Nat.cast_sum,sum_mul]
  rw [shear_sum L U hp (fun x => ((if isZRough b x then 1 else 0 : ℕ):ℚ)*(harmonicQ D)^2)]
  refine (sum_le_sum fun v _ => ?_).trans (head_gram_cap (Nat.div_le_div_right hl) D)
  by_cases hv : isZRough b (p*v)
  · rw [ite_eq_left hv,clear_signal_exact hb (bilateral_read.mp hv).2]
    simp
  rw [ite_eq_right hv,Nat.cast_zero,zero_mul]
  exact sq_nonneg _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
