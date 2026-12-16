import FlickerWaveform.PrefixCoset_Definition
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FlickerWaveform.PrefixCoset_Definition
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
variable {W q y : ℕ}

def waveUnits (W y : ℕ) := (Icc 1 y).filter fun j => j.Coprime W

def waveH (W y : ℕ) : ℚ := ∑ j ∈ waveUnits W y, 1/(j:ℚ)

theorem waveH_one (W : ℕ) (hy : 1 ≤ y) : 1 ≤ waveH W y := by
  have h : 1 ∈ waveUnits W y := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hy⟩,Nat.coprime_one_left _⟩
  have ht := single_le_sum
    (f := fun j : ℕ => 1/(j:ℚ)) (fun i _ => by positivity) h
  rw [Nat.cast_one,div_one] at ht
  exact ht

theorem waveH_old_multiples (hq : q.Prime) (hf : ¬q ∣ W) (y : ℕ) :
    ((waveUnits W y).filter fun j => q ∣ j) =
      (waveUnits W (y/q)).image (fun j => q*j) := by
  have hcop := hq.coprime_iff_not_dvd.mpr hf
  ext j
  simp only [waveUnits,mem_image,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,hc⟩,k,rfl⟩
    refine ⟨k,⟨⟨?_,(Nat.le_div_iff_mul_le hq.pos).mpr (by rwa [mul_comm])⟩,
      (Nat.coprime_mul_iff_left.mp hc).2⟩,rfl⟩
    exact Nat.pos_of_ne_zero (fun he => by simp [he] at h1)
  · rintro ⟨k,⟨⟨h1,h2⟩,hc⟩,rfl⟩
    exact ⟨⟨⟨Nat.mul_pos hq.pos h1,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq.pos).mp h2⟩,
      Nat.coprime_mul_iff_left.mpr ⟨hcop,hc⟩⟩,dvd_mul_right _ _⟩

/-- Exact harmonic counterpart of rotating a prefix through the new prime.
    The missed tail is retained at its own quotient length. -/
theorem waveH_promotion (hq : q.Prime) (hf : ¬q ∣ W) (y : ℕ) :
    (q:ℚ)*waveH (q*W) y + waveH W (y/q) = (q:ℚ)*waveH W y := by
  have h : waveUnits (q*W) y = ((waveUnits W y).filter fun j => ¬ q ∣ j) := by
    ext j
    rw [waveUnits,mem_filter,waveUnits,mem_filter,mem_filter,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (m := q) (n := j),hq.coprime_iff_not_dvd]
    tauto
  have he := sum_filter_add_sum_filter_not (waveUnits W y) (fun j => q ∣ j) (fun j => 1/(j:ℚ))
  rw [waveH,h,waveH,waveH,← he,mul_add,add_comm]
  apply congrArg (· + _)
  rw [waveH_old_multiples hq hf,sum_image,mul_sum]
  · refine sum_congr rfl fun i hi => ?_
    have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    rw [Nat.cast_mul,one_div,one_div,mul_inv,← mul_assoc,mul_inv_cancel₀ hq',one_mul]
  · exact fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hq.pos heq

theorem waveH_promoted_floor (hw : 1 ≤ W) (hq : q.Prime) (hf : ¬q ∣ W) (y : ℕ)
    (ih : (W.totient:ℚ)*harmonicQ y ≤ W*waveH W y) :
    ((q*W).totient:ℚ)*harmonicQ y ≤ ((q*W:ℕ):ℚ)*waveH (q*W) y := by
  have hb : waveH W (y/q) ≤ waveH W y := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
  have hh := waveH_promotion hq hf y
  have he := card_prefixSurvivors_mul_prime hw hq hf
  rw [unitResidueFinset_card_eq_totient,unitResidueFinset_card_eq_totient] at he
  rw [he,Nat.cast_mul,Nat.cast_sub hq.pos,Nat.cast_one,Nat.cast_mul,mul_assoc]
  have hq1 : 1 ≤ (q:ℚ) := by exact_mod_cast hq.one_le
  refine (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hq1)).trans ?_
  rw [mul_comm (q:ℚ),mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hb,hh]) (Nat.cast_nonneg W)

theorem waveH_generated_floor (n y : ℕ) :
    ((genPrimorial n).totient:ℚ)*harmonicQ y ≤ genPrimorial n*waveH (genPrimorial n) y := by
  induction n with
  | zero =>
    rw [genPrimorial_zero,show 2 = 2*1 from rfl]
    apply waveH_promoted_floor le_rfl Nat.prime_two Nat.prime_two.not_dvd_one
    simp [waveH,waveUnits,harmonicQ]
  | succ n ih =>
    rw [genPrimorial_succ]
    have hp := genPrimeAt_prime (n+1)
    apply waveH_promoted_floor (by linarith [genPrimorial_two_le n]) hp _ y ih
    exact fun he => (genPrimeAt_strictMono (Nat.lt_succ_self n)).not_ge
      (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hp).mp he)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
