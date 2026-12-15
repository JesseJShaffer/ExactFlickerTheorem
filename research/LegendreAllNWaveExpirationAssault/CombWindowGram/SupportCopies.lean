import UnitDensityPacking
import Mathlib.Data.Nat.Squarefree
import SupportCombs

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

def supportWheel (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem support_wheel_load (n : ℕ) : (supportWheel n).totient = combLoad n.primeFactors := by
  have h : 0 < supportWheel n :=
    prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have he := Nat.totient_mul_prod_primeFactors (supportWheel n)
  rw [show (supportWheel n).primeFactors = n.primeFactors from
    Nat.primeFactors_prod_primeFactors n,mul_comm (supportWheel n)] at he
  exact Nat.eq_of_mul_eq_mul_right h he

variable {i j d x y : ℕ}

theorem same_support_unit (hs : i.primeFactors = d.primeFactors) (hi : 0 < i)
    (hx : x.Coprime (supportWheel d)) : i.Coprime x := by
  refine Nat.coprime_of_dvd' fun p hp hd hpx => ?_
  have hm : p ∈ d.primeFactors := hs ▸ Nat.mem_primeFactors.mpr ⟨hp,hd,hi.ne'⟩
  have he : p ∣ x.gcd (supportWheel d) := Nat.dvd_gcd hpx (dvd_prod_of_mem (fun p => p) hm)
  rwa [hx.gcd_eq_one] at he

theorem support_copy_unique (hi : (i+1).primeFactors = d.primeFactors)
    (hj : (j+1).primeFactors = d.primeFactors)
    (hx : x.Coprime (supportWheel d)) (hy : y.Coprime (supportWheel d))
    (he : (i+1)*x = (j+1)*y) : i = j := by
  have ha := same_support_unit hi (Nat.succ_pos _) hy
  have hb := same_support_unit hj (Nat.succ_pos _) hx
  apply Nat.succ.inj
  exact Nat.dvd_antisymm (ha.dvd_of_dvd_mul_right (he ▸ dvd_mul_right (i+1) x : i+1 ∣ (j+1)*y))
    (hb.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right (j+1) y : j+1 ∣ (i+1)*x))

/-- Repeated prime powers share a channel. Every possible exponent
profile is charged to its own disjoint cofactor placements on one wheel. -/
theorem common_load_bound (D d : ℕ) :
    (∑ i ∈ range D, D/(i+1)*jointLevel d.primeFactors (i+1).primeFactors) ≤ D := by
  let W := supportWheel d
  have hw : 1 ≤ W := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  let S := (range D).filter fun i => (i+1).primeFactors = d.primeFactors
  have hd : (↑S : Set ℕ).PairwiseDisjoint (multipleSlots W D) := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro z hz hv
    obtain ⟨x,hx,ex⟩ := mem_image.mp hz
    obtain ⟨y,hy,ey⟩ := mem_image.mp hv
    exact hne (support_copy_unique (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (ex.trans ey.symm))
  have ht : S.biUnion (multipleSlots W D) ⊆ (range D).image (W*·) := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hr := (mem_filter.mp hi).2
    have hw' : W ∣ i+1 := (Nat.prod_primeFactors_dvd_iff (Nat.succ_ne_zero i)).mpr hr.ge
    have hv := hw'.mul_right x
    have hb := Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hx).1) (Nat.succ_pos i)
    refine mem_image.mpr ⟨(i+1)*x/W,mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr ?_),
      Nat.mul_div_cancel' hv⟩
    apply hb.trans_le
    rw [mul_left_comm,mul_comm D]
    exact Nat.mul_le_mul_left W (Nat.mul_div_le _ _)
  have hu := (card_le_card ht).trans card_image_le
  rw [card_biUnion hd,card_range] at hu
  simp only [multipleSlots_count hw,W,support_wheel_load,S,sum_filter] at hu
  simpa only [jointLevel,eq_comm (a:=d.primeFactors),mul_ite,mul_zero] using hu

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
