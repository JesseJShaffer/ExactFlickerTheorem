import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

variable {L U p : ℕ} {T : Finset ℕ}

/-- A common carrier for a product of channels and for its Gram entries. -/
def pulseTensor (T : Finset ℕ) (c : ℕ → ℚ) (u : ℕ) :=
  ∏ p ∈ T, (1 + if p ∣ u then c p else 0)

def tensorDC (T : Finset ℕ) (c : ℕ → ℚ) := ∏ p ∈ T, (1 + c p / p)
def tensorBill (T : Finset ℕ) (c : ℕ → ℚ) := ∏ p ∈ T, (1 + |c p|)

theorem shear_sum (L U : ℕ) (hp : 0 < p) (f : ℕ → ℚ) :
    ∑ u ∈ Ioc L U with p ∣ u, f u = ∑ a ∈ Ioc (L/p) (U/p), f (p*a) := by
  refine sum_bij' (fun u _ => u/p) (fun v _ => p*v) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,⟨a,rfl⟩⟩ := mem_filter.mp hx
    rw [Nat.mul_div_cancel_left _ hp]
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_comm]),
      (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])⟩
  · intro a ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    rw [Nat.div_lt_iff_lt_mul hp] at hl
    rw [Nat.le_div_iff_mul_le hp] at hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by rwa [mul_comm],by rwa [mul_comm]⟩, dvd_mul_right ..⟩
  · exact fun _ hx => Nat.mul_div_cancel' (mem_filter.mp hx).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ hp
  · exact fun _ hx => congrArg f (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm

theorem shear_tensor_step (L U : ℕ) (c : ℕ → ℚ) (hp : p.Prime)
    (hs : ∀ q ∈ T, q.Prime) (h : p ∉ T) :
    ∑ u ∈ Ioc L U, pulseTensor (insert p T) c u =
      (∑ u ∈ Ioc L U, pulseTensor T c u) +
        c p * ∑ v ∈ Ioc (L/p) (U/p), pulseTensor T c v := by
  have hq (v : ℕ) : pulseTensor T c (p*v) = pulseTensor T c v := by
    apply prod_congr rfl
    intro q hq
    have hd : ¬q ∣ p := fun hd => h (((Nat.prime_dvd_prime_iff_eq (hs _ hq) hp).mp hd) ▸ hq)
    simp only [(hs _ hq).dvd_mul,hd,false_or]
  have e := shear_sum L U hp.pos (pulseTensor T c)
  simp only [hq] at e
  rw [← e, mul_sum,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold pulseTensor
  rw [prod_insert h]
  split <;> ring

/-- Carry of one quotient digit. The fractional loss is at most 1-1/p. -/
theorem two_end_shear_error (L U : ℕ) (hp : 0 < p) :
    |((U/p:ℕ):ℚ) - ((L/p:ℕ):ℚ) - ((U:ℚ)-L)/p| ≤ 1 - 1/(p:ℚ) := by
  have e (X : ℕ) : (p:ℚ)*((X/p:ℕ):ℚ) + ((X%p:ℕ):ℚ) = X := by
    have h := (lifted_quotient_remainder_identity X 1 p (by norm_num) hp).1
    exact_mod_cast (show p*(X/p)+X%p=X by simpa [Nat.mod_one] using h)
  have hs (X : ℕ) : ((X%p:ℕ):ℚ)+1 ≤ p := by exact_mod_cast Nat.mod_lt X hp
  have h0 : 0 < (p:ℚ) := by positivity
  apply le_of_mul_le_mul_left _ h0
  rw [← abs_of_pos h0,← abs_mul,abs_of_pos h0]
  rw [mul_sub, mul_div_cancel₀ _ h0.ne',mul_sub (p:ℚ) 1,mul_div_cancel₀ _ h0.ne',abs_le]
  constructor <;> linarith only [hs U,hs L,e U,e L,Nat.cast_nonneg (α:=ℚ) (U%p),
    Nat.cast_nonneg (α:=ℚ) (L%p)]

theorem tensor_bill_step {a b d m t e : ℚ}
    (ha : |a| + |m| ≤ t) (hb : |b| + |m| ≤ t)
    (hd : |d| + |e| ≤ 1) (c : ℚ) :
    |a + c*(b+d*m)| + |(1+c*e)*m| ≤ (1+|c|)*t := by
  have h₁ := abs_add_le a (c*(b+d*m))
  have h₂ := abs_add_le b (d*m)
  have h₃ := abs_add_le (1:ℚ) (c*e)
  rw [abs_mul] at h₁ h₂
  rw [abs_mul,abs_one] at h₃
  rw [abs_mul (1+c*e)]
  linarith only [ha,h₁,mul_le_mul_of_nonneg_left hb (abs_nonneg c),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg c),
    mul_le_mul_of_nonneg_right h₃ (abs_nonneg m),
    mul_le_mul_of_nonneg_right hd (mul_nonneg (abs_nonneg c) (abs_nonneg m))]

/-- An endpoint bound uniform in the shift and in the number of prime
    coordinates. No full period needs to fit in the physical interval. -/
theorem tensor_clip_bound (hl : L ≤ U) (hs : ∀ p ∈ T, p.Prime) (c : ℕ → ℚ) :
    |(∑ x ∈ Ioc L U, pulseTensor T c x) - ((U:ℚ)-L)*tensorDC T c| +
      |tensorDC T c| ≤ tensorBill T c := by
  induction T using Finset.induction_on generalizing L U with
  | empty => simp [pulseTensor,tensorDC,tensorBill,Nat.card_Ioc,Nat.cast_sub hl]
  | @insert p T h ih =>
    have hp := hs p (mem_insert_self ..)
    have ht : ∀ q ∈ T, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have he := two_end_shear_error L U hp.pos
    have h₁ := ih hl ht
    have h₂ := ih (Nat.div_le_div_right (c := p) hl) ht
    have h₃ := tensor_bill_step (d := ((U/p:ℕ):ℚ) - ((L/p:ℕ):ℚ) - ((U:ℚ)-L)/p)
      (e := 1/(p:ℚ)) h₁ h₂ (by rw [abs_of_nonneg (by positivity : (0:ℚ) ≤ 1/p)];linarith) (c p)
    have hdc : tensorDC (insert p T) c = (1+c p*(1/(p:ℚ)))*tensorDC T c := by
      rw [tensorDC,prod_insert h,tensorDC,mul_one_div]
    rw [shear_tensor_step L U c hp ht h, hdc,tensorBill,prod_insert h]
    unfold tensorBill at h₃
    convert h₃ using 3
    ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
