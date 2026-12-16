import Goldbach.Research.LegendreNormExchange.NormPivot

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {p : ℕ} {k a b c d A B : ℤ}

def exchangeProduct (k a b c d : ℤ) := (a*c-k*b*d,b*c+a*d)

theorem exchange_comm (k a b c d : ℤ) :
    exchangeProduct k a b c d = exchangeProduct k c d a b := by
  unfold exchangeProduct
  apply Prod.ext <;> dsimp <;> ring

theorem exchange_norm (h : exchangeProduct k a b c d = (A,B)) :
    A^2+k*B^2=(a^2+k*b^2)*(c^2+k*d^2) := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  ring

theorem exchange_recover (h : exchangeProduct k a b c d = (A,B)) :
    a*A+k*b*B=(a^2+k*b^2)*c ∧ a*B-b*A=(a^2+k*b^2)*d := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  constructor <;> ring

theorem pivot_nonzero (hp : p.Prime) (h : normPivot p k a b) : a^2+k*b^2≠0 :=
  Int.natAbs_ne_zero.mp (show (a^2+k*b^2).natAbs≠0 by rw [h]; exact hp.ne_zero)

theorem pivot_dvd (h : normPivot p k a b) {v : ℤ} :
    (p:ℤ) ∣ v ↔ a^2+k*b^2 ∣ v := by
  unfold normPivot at h
  rw [←h,Int.natAbs_dvd]

theorem pivot_free (hp : p.Prime) (h : normPivot p k a b) : ¬(p:ℤ) ∣ b := by
  intro hb
  have hd := (pivot_dvd h).mpr (dvd_refl _)
  have ha := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow
    ((dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hb (by norm_num : 2≠0)) k)).mp hd)
  have h2 : (p:ℤ)^2 ∣ a^2+k*b^2 :=
    dvd_add (pow_dvd_pow_of_dvd ha _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hb _) _)
  rw [←Int.dvd_natAbs,h] at h2
  have h3 : p^2 ≤ p := Nat.le_of_dvd hp.pos (by exact_mod_cast h2)
  nlinarith [hp.two_le]

theorem exchange_division (hp : p.Prime) (h : normPivot p k a b)
    (hs : (p:ℤ) ∣ a*B-b*A) :
    ∃ c d, exchangeProduct k a b c d=(A,B) := by
  have ha : (p:ℤ) ∣ a*A+k*b*B := by
    apply ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
      (b:=a*A+k*b*B) (a:=b) ?_).resolve_left (pivot_free hp h)
    rw [show b*(a*A+k*b*B)=(a^2+k*b^2)*B-a*(a*B-b*A) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ((pivot_dvd h).mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_right hs _)
  obtain ⟨c,hc⟩ := (pivot_dvd h).mp ha
  obtain ⟨d,hd⟩ := (pivot_dvd h).mp hs
  refine ⟨c,d,Prod.ext ?_ ?_⟩ <;> apply mul_left_cancel₀ (pivot_nonzero hp h) <;>
    simp only [exchangeProduct]
  · linear_combination -a*hc + k*b*hd
  linear_combination -b*hc - a*hd

theorem pivot_choice (hp : p.Prime) (h : normPivot p k a b)
    (hf : (p:ℤ) ∣ A^2+k*B^2) :
    ∃ w ∈ ({b,-b} : Finset ℤ), ∃ c d, exchangeProduct k a w c d=(A,B) := by
  have he : (p:ℤ) ∣ (a*B-b*A)*(a*B+b*A) := by
    rw [show (a*B-b*A)*(a*B+b*A)=(a^2+k*b^2)*B^2-b^2*(A^2+k*B^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ((pivot_dvd h).mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_right hf _)
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd he with hu|hv
  · exact ⟨b,by simp,exchange_division hp h hu⟩
  exact ⟨-b,by simp,exchange_division hp (by simpa [normPivot] using h : normPivot p k a (-b))
    (by simpa only [neg_mul,sub_neg_eq_add])⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
