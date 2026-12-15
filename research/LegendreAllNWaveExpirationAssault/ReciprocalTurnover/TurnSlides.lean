import TurnPrefix
import TurnCompensation

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def prefixDigits (p M : ℕ) : ℤ := ∑ i ∈ range M, ((i/p:ℕ):ℤ)

def prefixSlides (M p : ℕ) : ℤ :=
  ∑ j ∈ range M, ((strikeOn (Ioc j (M+j)) p).card:ℤ)

theorem prefix_digits_residual (p M : ℕ) :
    2*(p:ℤ)*prefixDigits p M + (M:ℤ)*p =
      (M:ℤ)^2 + ((M%p:ℕ):ℤ)*(p-((M%p:ℕ):ℤ)) := by
  induction M with
  | zero => simp [prefixDigits]
  | succ m ih =>
    have ha : ((m%p:ℕ):ℤ) = (m:ℤ) - p*((m/p:ℕ):ℤ) := by
      rw [eq_sub_iff_add_eq,add_comm,←Nat.cast_mul,←Nat.cast_add,Nat.div_add_mod]
    have hb : (((m+1)%p:ℕ):ℤ) = ((m:ℤ)+1) - p*(((m+1)/p:ℕ):ℤ) := by
      rw [eq_sub_iff_add_eq,add_comm,←Nat.cast_mul,←Nat.cast_add,Nat.div_add_mod,Nat.cast_add,Nat.cast_one]
    have he : prefixDigits p (m+1) = prefixDigits p m + ((m/p:ℕ):ℤ) :=
      sum_range_succ _ _
    rw [ha] at ih
    rw [he,hb,Nat.succ_div]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,apply_ite Nat.cast]
    split
    · rename_i hd
      have hf : (p:ℤ)*(((m+1)/p:ℕ):ℤ) = (m:ℤ)+1 := by
        exact_mod_cast Nat.mul_div_cancel' hd
      rw [Nat.succ_div,ite_eq_left hd] at hf
      rw [Nat.cast_add,Nat.cast_one] at hf
      linear_combination ih + 2 * (p:ℤ) * hf
    · linarith only [ih]

theorem slide_read (p M j : ℕ) :
    ((strikeOn (Ioc j (M+j)) p).card:ℤ) =
      (((M+j)/p:ℕ):ℤ) - ((j/p:ℕ):ℤ) := by
  have he : strikeOn (Ioc j (M+j)) p =
      strikeOn (Ioc 0 (M+j)) p \ strikeOn (Ioc 0 j) p := by
    ext i
    simp only [strikeOn,mem_filter,mem_Ioc,mem_sdiff]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨⟨⟨Nat.zero_lt_of_lt a,b⟩,h⟩,fun t => a.not_ge t.1.2⟩
    rintro ⟨⟨⟨a,b⟩,h⟩,t⟩
    exact ⟨⟨lt_of_not_ge fun hi => t ⟨⟨a,hi⟩,h⟩,b⟩,h⟩
  have ht : strikeOn (Ioc 0 j) p ⊆ strikeOn (Ioc 0 (M+j)) p :=
    filter_subset_filter _ (Ioc_subset_Ioc le_rfl (Nat.le_add_left _ _))
  rw [he,card_sdiff_of_subset ht,prefix_strike_card,prefix_strike_card,
    Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_left _ _))]

/-- Two block endpoints suffice for all M physical offsets. -/
theorem slide_pincer {p : ℕ} (hp : 0 < p) (M : ℕ) :
    4*(M:ℤ)^2 ≤ (p:ℤ)*(4*prefixSlides M p + p) := by
  have he : prefixDigits p (M+M) = 2*prefixDigits p M + prefixSlides M p := by
    simp only [prefixDigits,prefixSlides,slide_read,sum_range_add,sum_sub_distrib]
    ring
  have ht := prefix_digits_residual p (M+M)
  have hm := prefix_digits_residual p M
  rw [he] at ht
  simp only [Nat.cast_add] at ht
  have h : (((M+M)%p:ℕ):ℤ) ≤ (p:ℤ) := by exact_mod_cast (Nat.mod_lt (M+M) hp).le
  have hr := mul_nonneg (Int.natCast_nonneg ((M+M)%p)) (sub_nonneg.mpr h)
  linarith only [hr,hm,ht,sq_nonneg ((p:ℤ) - 2*((M%p:ℕ):ℤ))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
