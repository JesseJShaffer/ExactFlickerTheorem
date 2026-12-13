module

public import PrimePulseGenerator.PrimePulseGeneratorSource
public import ExactSpecies.PrimeEX.DehydratingPrimeEx
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHMabsFiberSawtooth

@[expose] public section
open Finset ArithmeticFunction
open PrimePulseGenerator.PrimePulseGeneratorSource
open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.PrimeEX.DehydratingPrimeEx
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

variable {p d x L U : ℕ}

def divPulseQ (p x : ℕ) : ℚ := if p ∣ x then 1 else 0
def sawQ (p x : ℕ) : ℚ := ((x % p : ℕ) : ℚ) / p

theorem divPulseQ_eq_bPulse (hp : 1 ≤ p) (hx : 1 ≤ x) :
    divPulseQ p x = (bPulse p x 0 : ℚ) := by
  have h : 1 ≤ x + 0 := hx
  by_cases hd : p ∣ x
  · rw [(bPulse_eq_one_iff_dvd hp h).mpr hd,divPulseQ,ite_eq_left hd,Nat.cast_one]
  · rw [(bPulse_eq_zero_iff_not_dvd hp h).mpr hd,divPulseQ,ite_eq_right hd,Nat.cast_zero]

/-- On primes the exact bit reads the support register of the physical address. -/
theorem divPulseQ_prime_support (hp : p.Prime) (hx : 1 ≤ x) :
    divPulseQ p x = 1 ↔ p ∈ (dehydrateNat x).support := by
  change divPulseQ p x = 1 ↔ p ∈ primeDivisorSupport x
  rw [mem_primeDivisorSupport_iff hx]
  simp [divPulseQ,hp]

/-- The quotient coordinate supplies the second digit of the lifted sawtooth. -/
theorem sawQ_quotient_lift (hd : 1 ≤ d) (hp : 1 ≤ p) (x : ℕ) :
    sawQ (p*d) x = sawQ d x / p + sawQ p (x/d) := by
  unfold sawQ
  rw [lifted_remainder_eq x d p hd hp,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  have hd' : (0:ℚ) < ↑d := Nat.cast_pos.mpr hd
  have hp' : (0:ℚ) < ↑p := Nat.cast_pos.mpr hp
  field_simp

theorem floor_add_sawQ (hp : 1 ≤ p) (x : ℕ) :
    ((x/p : ℕ) : ℚ) + sawQ p x = (x:ℚ) / p := by
  have he : (p:ℚ) * ((x/p : ℕ):ℚ) + ((x%p : ℕ):ℚ) = x := by
    exact_mod_cast Nat.div_add_mod x p
  have hi := congrArg (fun z : ℚ => z / p) he
  rwa [add_div,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hp).ne'] at hi

theorem flicker_sawtooth_eq_floor_diff (hp : 1 ≤ p) (h : L ≤ U) :
    ∑ x ∈ Ioc L U, divPulseQ p x = ((U/p - L/p : ℕ) : ℚ) := by
  rw [← Ico_add_one_add_one_eq_Ioc,← sum_Ico_add',Nat.cast_sub (Nat.div_le_div_right h)]
  refine Eq.trans ?_ (sum_Ico_sub (fun x => ((x/p : ℕ):ℚ)) h)
  refine sum_congr rfl fun x _ => ?_
  rw [divPulseQ_eq_bPulse hp (show 1 ≤ x+1 from Nat.succ_pos x),bPulse,Nat.add_zero,Nat.add_sub_cancel,
    Nat.cast_sub (Nat.div_le_div_right (Nat.le_succ x))]

theorem flicker_sawtooth_window_telescope (hp : 1 ≤ p) (h : L ≤ U) :
    ∑ x ∈ Ioc L U, divPulseQ p x =
      ((U-L : ℕ):ℚ) / p + (sawQ p L - sawQ p U) := by
  rw [flicker_sawtooth_eq_floor_diff hp h,Nat.cast_sub (Nat.div_le_div_right h),
    Nat.cast_sub h,sub_div,← floor_add_sawQ hp U,← floor_add_sawQ hp L]
  ring

theorem flicker_sawtooth_pulse_identity (hp : 1 ≤ p) (hx : 1 ≤ x) :
    divPulseQ p x = 1 / (p:ℚ) + (sawQ p (x-1) - sawQ p x) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
  simpa [Nat.Ioc_succ_singleton] using flicker_sawtooth_window_telescope hp (Nat.le_succ j)

theorem flicker_sawtooth_period_zero (hp : 1 ≤ p) (L k : ℕ) :
    sawQ p L - sawQ p (L+k*p) = 0 ∧
      ∑ x ∈ Ioc L (L+k*p), divPulseQ p x = (k:ℚ) := by
  have h : sawQ p L - sawQ p (L+k*p) = 0 := by
    rw [sawQ,sawQ,Nat.add_mul_mod_self_right,sub_self]
  refine ⟨h,?_⟩
  rw [flicker_sawtooth_window_telescope hp (Nat.le_add_right _ _),h,add_zero,
    Nat.add_sub_cancel_left,Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hp).ne']

theorem flicker_sawtooth_oscillation_bound (hp : 1 ≤ p) (L U : ℕ) :
    |sawQ p L - sawQ p U| ≤ ((p-1 : ℕ):ℚ)/p := by
  have b (j : ℕ) : 0 ≤ sawQ p j ∧ sawQ p j ≤ ((p-1 : ℕ):ℚ)/p :=
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_sub_one_of_lt (Nat.mod_lt j hp)))
        (Nat.cast_nonneg _)⟩
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (b U).1).trans (b L).2,
    (sub_le_self _ (b L).1).trans (b U).2⟩

theorem flicker_sawtooth_error_lt_one (hp : 1 ≤ p) (L U : ℕ) :
    |sawQ p L - sawQ p U| < 1 :=
  (flicker_sawtooth_oscillation_bound hp L U).trans_lt
    ((div_lt_one (Nat.cast_pos.mpr hp)).mpr (Nat.cast_lt.mpr (Nat.sub_lt hp (by norm_num))))

theorem sqFree_sawtooth_block_sum (D : ℕ) (w : ℕ → ℚ) (h : L ≤ U) :
    (∑ x ∈ Ioc L U, ∑ d ∈ Icc 1 D, ((moebius d ^ 2 : ℤ):ℚ) * w d * divPulseQ d x) =
      (∑ d ∈ Icc 1 D, ((moebius d ^ 2 : ℤ):ℚ) * w d * (((U-L : ℕ):ℚ)/d)) +
      ∑ d ∈ Icc 1 D, ((moebius d ^ 2 : ℤ):ℚ) * w d * (sawQ d L - sawQ d U) := by
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [← mul_sum,flicker_sawtooth_window_telescope (mem_Icc.mp hd).1 h,mul_add]

end
end ExactFlickerTheorem.Research.DirectRHMabsFiberSawtooth
