import Goldbach.Research.LegendreShortGrid.ShortRotorReflection
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreBilateralRead.GridTurnCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b x p q i j : ℕ}

theorem short_maps_to (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ keptShort N b x) :
    shortImage x (p,q) ∈ (digitSet N b x).erase x.minFac := by
  obtain ⟨hm,hfl⟩ := mem_filter.mp hc
  obtain ⟨hpq,hlt,_⟩ := mem_filter.mp hm
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨_,_,_,_,h⟩ := digit_read hp
  have h1 := h.trans_lt hlt
  change x.minFac < q at h1
  simp only [shortImage,mem_erase]
  split
  · exact ⟨h1.ne',hq⟩
  rename_i hn
  obtain ⟨he,hv,hu,_⟩ := nonowner_quotient hb hx hm hn
  have pp := (short_rotor_reflection hb hx hm hn).mp (hfl.resolve_left hn)
  exact ⟨(h1.trans hv).ne',mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨(digit_read hq).2.1.trans hv,hu⟩,pp⟩,
      dvd_trans (dvd_mul_left _ (x.minFac*(p*q))) (dvd_of_eq he)⟩⟩

theorem short_image_gate (hb : N < (b+1)^3) (hx : x ∈ headRows N b)
    (hc : (p,q) ∈ shortEdges N b x) :
    x.minFac * shortImage x (p,q) ≤ N ↔ p = x.minFac := by
  simp only [shortImage]
  split
  · rename_i h
    exact iff_of_true (by rw [←h]; exact (mem_filter.mp hc).2.2) h
  rename_i h
  exact iff_of_false (nonowner_quotient hb hx hc h).2.2.2.not_ge h

theorem short_sorted_unique (h : p*q = i*j) (hp : p.Prime)
    (hi : i.Prime) (hj : j.Prime) (hpq : p < q) (hij : i < j) :
    (p,q) = (i,j) := by
  have hd : p ∣ i*j := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with ha|ha
  · have he := (Nat.prime_dvd_prime_iff_eq hp hi).mp ha
    subst i
    exact Prod.ext rfl (Nat.mul_left_cancel hp.pos h)
  have he := (Nat.prime_dvd_prime_iff_eq hp hj).mp ha
  subst j
  rw [Nat.mul_comm i] at h
  have he' := Nat.mul_left_cancel hp.pos h
  exact (hij.not_ge (hpq.le.trans he'.le)).elim

/-- The image separates at the opposite edge of the least-prime column.
    Cancellation of the remaining product determines both ordered labels. -/
theorem short_image_injective (hb : N < (b+1)^3) (hx : x ∈ headRows N b) :
    Set.InjOn (shortImage x) (keptShort N b x : Set (ℕ × ℕ)) := by
  rintro ⟨p,q⟩ hc ⟨i,j⟩ hf he
  have hp := (mem_filter.mp hc).1
  have hi := (mem_filter.mp hf).1
  have h : p = x.minFac ↔ i = x.minFac := by
    rw [←short_image_gate hb hx hp,←short_image_gate hb hx hi,he]
  by_cases hm : p = x.minFac
  · have hn := h.mp hm
    exact Prod.ext (hm.trans hn.symm) (by simpa only [shortImage,hm,hn,ite_true] using he)
  have hn := mt h.mpr hm
  obtain ⟨he1,hv,_,_⟩ := nonowner_quotient hb hx hp hm
  have he2 := (nonowner_quotient hb hx hi hn).1
  simp only [shortImage,hm,hn,ite_false] at he
  rw [←he] at he2
  obtain ⟨hp',hq'⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hi',hj'⟩ := mem_product.mp (mem_filter.mp hi).1
  have ha := (digit_read (owner_digit hx hp')).1.pos
  have hv' := (digit_read hq').1.pos.trans hv
  exact short_sorted_unique (Nat.mul_left_cancel ha
    (Nat.mul_right_cancel hv' (he1.trans he2.symm)))
    (digit_read hp').1 (digit_read hi').1 (digit_read hj').1
    (mem_filter.mp hp).2.1 (mem_filter.mp hi).2.1

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
