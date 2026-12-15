import TurnReserve
import TurnSlides
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {s z M : ℕ} {S : Finset ℕ}

theorem pronic_endpoint_budget (hs : 4 ≤ s) (hz : s ≤ z) (hu : z^3 ≤ (s+1)^4)
    (hm : 2*M = s*(s+1)) (hS : S ⊆ range (z+1)) :
    (∑ p ∈ S, p)*z < 4*M^2 := by
  have h1 : (s+1)^3 < 2*s^3 := by
    have h := Nat.pow_le_pow_left (show 4*(s+1) ≤ 5*s by linarith) 3
    nlinarith only [h,pow_pos (show 0 < s by linarith) 3]
  have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun i => i) hS (fun _ _ _ => Nat.zero_le _)
  have h3 := sum_range_id_mul_two (z+1)
  rw [Nat.add_sub_cancel] at h3
  have h4 : (∑ p ∈ S, p)*2 ≤ (z+1)*z := by linarith
  have h5 : ((z+1)*z)*z*s ≤ z^3*(s+1) := by
    nlinarith only [Nat.mul_le_mul_left (z*z) hz]
  have h6 : (s+1)^4*(s+1) < 2*s^3*(s+1)^2 := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right h1 (show 0 < (s+1)^2 by positivity)]
  have ht := h5.trans_lt ((Nat.mul_le_mul_right (s+1) hu).trans_lt h6)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2*s))
  have hh : (2*M)^2*s*2 = (s*(s+1))^2*s*2 := by rw [hm]
  nlinarith only [Nat.mul_le_mul_right (z*s) h4, ht, hh]

/-- Prefix slides pay the entire shift from the reciprocal label to its predecessor. -/
theorem packed_middle_reciprocals (hs : 4 ≤ s) (hz : s ≤ z) (hu : z^3 ≤ (s+1)^4)
    (hS : S ⊆ gapPrimes s z) :
    (∑ p ∈ S, (1:ℚ)/p) + 1/s < 1 + 1/z := by
  obtain ⟨M,hM⟩ := Nat.even_mul_succ_self s
  have hm : 2*M = s*(s+1) := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hz1 : 0 < z := by linarith
  have hm1 : 0 < M := by nlinarith
  let T := insert s S
  have ht (p) (hp : p ∈ T) : 0 < p ∧ p ≤ z := by
    rcases mem_insert.mp hp with he|he
    · exact he.symm ▸ And.intro hs1 hz
    have hh := mem_Ioc.mp (mem_filter.mp (hS he)).1
    exact ⟨hs1.trans hh.1.le,hh.2⟩
  have ha := pronic_slide_pack (N:=z*z) (by rwa [Nat.sqrt_eq]) hs1 hm (S:=S)
  have hc := pronic_endpoint_budget hs hz hu hm
    (show T ⊆ range (z+1) from fun p h => mem_range.mpr (Nat.lt_succ_of_le (ht p h).2))
  have hd : (∑ p ∈ T, (p:ℚ)) < 4*(M:ℚ)^2/z := by
    rw [lt_div_iff₀ (by positivity : 0 < (z:ℚ)),← Nat.cast_sum]
    exact_mod_cast hc
  have he : (∑ p ∈ T, (prefixSlides M p:ℚ)) ≤ (M:ℚ)^2 := by exact_mod_cast ha
  have hf : 4*(M:ℚ)^2*(∑ p ∈ T, (1:ℚ)/p) ≤
      ∑ p ∈ T, (4*(prefixSlides M p:ℚ) + p) := by
    rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    have hp := (ht p h).1
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (p:ℚ)),mul_comm _ (p:ℚ)]
    exact_mod_cast slide_pincer hp M
  rw [sum_add_distrib,←mul_sum] at hf
  have h : (∑ p ∈ T, (1:ℚ)/p) < 1 + 1/z := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ 4*M^2)
    rw [mul_add, mul_one,← mul_div_assoc,mul_one]
    linarith only [hd,he,hf]
  have hi : s ∉ S := fun h => (mem_Ioc.mp (mem_filter.mp (hS h)).1).1.false
  simpa only [T,sum_insert hi,add_comm (1/(s:ℚ))] using h

theorem predecessor_mass_lt_one (hs : 4 ≤ s) (hz : s ≤ z) (hu : z^3 ≤ (s+1)^4)
    (hS : S ⊆ Ico s z) (hp : ∀ i ∈ S, (i+1).Prime) :
    (∑ i ∈ S, (1:ℚ)/i) < 1 := by
  let T := S.image (fun i => i+1)
  have ht : T ⊆ gapPrimes s z := by
    intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_Ico.mp (hS hi)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨a.trans_lt i.lt_succ_self,b⟩,hp i hi⟩
  have hh := packed_middle_reciprocals hs hz hu ht
  rw [show T = S.image (fun i => i+1) from rfl,
    sum_image (fun i _ j _ he => Nat.add_right_cancel he)] at hh
  have he := sum_le_sum_of_subset_of_nonneg
    (f := fun i : ℕ => (1:ℚ)/i - 1/((i+1:ℕ):ℚ)) hS (by
      intro i hi _
      have hi' : 0 < i := lt_of_lt_of_le (by linarith) (mem_Ico.mp hi).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast i.le_succ)))
  have hk := sum_Ico_sub (fun i => (1:ℚ)/i) hz
  rw [sum_sub_distrib,sum_sub_distrib] at he
  rw [sum_sub_distrib] at hk
  linarith only [hh,he,hk]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
