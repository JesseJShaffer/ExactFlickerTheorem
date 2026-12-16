import HarmonicWindow
import WaveUnitPromotion
import FlickerWaveform.PrefixCoset_Definition
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FlickerWaveform.PrefixCoset_Definition
variable {W q j : ℕ}

theorem rung_error_cost (hq : j+1 ≤ q) :
    harmonicQ (q-1) / q ≤ harmonicQ (j+1)^2 - harmonicQ j^2 := by
  have hg : harmonicQ (q-1) ≤ harmonicQ q :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le q 1))
      (fun _ _ _ => by positivity)
  refine le_trans (div_le_div_of_nonneg_right hg (Nat.cast_nonneg _))
    ((rung_mean_step (Nat.succ_pos j) hq).trans ?_)
  have hh : 0 ≤ harmonicQ j := sum_nonneg fun _ _ => by positivity
  rw [rung_increment,Nat.cast_succ,div_eq_mul_one_div]
  nlinarith only [mul_nonneg hh (by positivity : 0 ≤ 1/((j:ℚ)+1))]

theorem rung_error_step (hw : 1 ≤ W) (hq : q.Prime) (hf : ¬ q ∣ W)
    (hj : j+1 ≤ q) (y : ℕ)
    (ih : W*waveH W y ≤ (W.totient:ℚ)*harmonicQ y + W*harmonicQ j^2) :
    ((q*W:ℕ):ℚ)*waveH (q*W) y ≤
      ((q*W).totient:ℚ)*harmonicQ y + ((q*W:ℕ):ℚ)*harmonicQ (j+1)^2 := by
  have ht := waveH_promotion hq hf y
  have hr := rung_loss W y hq.one_le
  have he := card_prefixSurvivors_mul_prime hw hq hf
  rw [unitResidueFinset_card_eq_totient,unitResidueFinset_card_eq_totient] at he
  rw [he,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq.one_le,Nat.cast_one]
  have hp := (div_le_iff₀ (Nat.cast_pos.mpr hq.pos : 0 < (q:ℚ))).mp (rung_error_cost hj)
  have hb : 0 ≤ (q:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hq.one_le)
  have hm : (q:ℚ)*waveH (q*W) y ≤ ((q:ℚ)-1)*waveH W y +
      (q:ℚ)*harmonicQ (j+1)^2 - ((q:ℚ)-1)*harmonicQ j^2 := by
    linarith only [hp,hr,ht,sq_nonneg (harmonicQ j)]
  linarith only [mul_le_mul_of_nonneg_left ih hb,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg W)]

theorem rung_prefix_bound (n y : ℕ) :
    (genPrimorial n:ℚ)*waveH (genPrimorial n) y ≤
      ((genPrimorial n).totient:ℚ)*harmonicQ y + (genPrimorial n:ℚ)*harmonicQ (n+1)^2 := by
  induction n with
  | zero =>
    rw [genPrimorial_zero,show 2 = 2*1 from rfl]
    apply rung_error_step le_rfl Nat.prime_two Nat.prime_two.not_dvd_one (by norm_num)
    simp [waveH,waveUnits,harmonicQ]
  | succ n ih =>
    rw [genPrimorial_succ]
    have hp := genPrimeAt_prime (n+1)
    have hj : n+1+1 ≤ genPrimeAt (n+1) := by
      have he : 1 ≤ genPrimeAt 0 := (genPrimeAt_prime _).one_le
      have hs := genPrimeAt_strictMono.add_le_nat (n+1) 0
      rw [add_zero] at hs
      linarith only [he,hs]
    refine rung_error_step (by linarith [genPrimorial_two_le n]) hp ?_ hj y ih
    exact fun he => (genPrimeAt_strictMono (Nat.lt_succ_self n)).not_ge
      (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp).mp he)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
