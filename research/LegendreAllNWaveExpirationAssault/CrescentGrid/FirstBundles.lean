import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreShortGrid.ShortRotorInjection
import Goldbach.Research.LegendreShortGrid.ShortBankEdges

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b x p q : ℕ}

/-- Only the strictly earlier *other* sources disqualify this cofactor. -/
def firstBundles (N b x : ℕ) :=
  (bankEdges N b x).filter fun e =>
    (digitSet (e.2-1) b (x/(e.1*e.2))).erase e.1 = ∅

theorem first_bundle_read (hb : N < (b+1)^3) (he : (p,q) ∈ shortEdges N b x) :
    (p,q) ∈ firstBundles N b x ↔ ∀ r ∈ digitSet N b x, r < q → r = p := by
  obtain ⟨hm,hl,_⟩ := mem_filter.mp he
  change p < q at hl
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  obtain ⟨pp,_,_,dp,_⟩ := digit_read hp
  obtain ⟨pq,_,hn,dq,_⟩ := digit_read hq
  have hd : p*q ∣ x := ((Nat.coprime_primes pp pq).mpr hl.ne).mul_dvd_of_dvd_of_dvd dp dq
  have hid := Nat.mul_div_cancel' hd
  rw [firstBundles,bank_edges_exact hb,mem_filter,and_iff_right he,eq_empty_iff_forall_notMem]
  constructor
  · intro h r hr hrq
    by_contra hv
    obtain ⟨pr,hb',_,dr,_⟩ := digit_read hr
    have dd : r ∣ x/(p*q) := by
      rw [←hid] at dr
      rcases pr.dvd_mul.mp dr with h'|h'
      · rcases pr.dvd_mul.mp h' with h''|h''
        · exact (hv ((Nat.prime_dvd_prime_iff_eq pr pp).mp h'')).elim
        · exact (hrq.ne ((Nat.prime_dvd_prime_iff_eq pr pq).mp h'')).elim
      exact h'
    exact h r (mem_erase.mpr ⟨hv,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hb',Nat.le_sub_one_of_lt hrq⟩,pr⟩,dd⟩⟩)
  intro h r hr
  obtain ⟨hv,hm'⟩ := mem_erase.mp hr
  obtain ⟨pr,hb',hu,dr,_⟩ := digit_read hm'
  have hlt : r < q := Nat.lt_of_le_of_lt hu (Nat.sub_lt pq.pos (by norm_num))
  have hdx : r ∣ x := (dvd_mul_of_dvd_right dr (p*q)).trans (dvd_of_eq hid)
  exact hv (h r (mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hb',hlt.le.trans hn⟩,pr⟩,hdx⟩) hlt)

theorem first_bundle_min (hb : N < (b+1)^3) (he : (p,q) ∈ shortEdges N b x) :
    (p,q) ∈ firstBundles N b x ↔ ∀ e ∈ shortEdges N b x, p*q ≤ e.1*e.2 := by
  rw [first_bundle_read hb he]
  obtain ⟨hm,hl,hu⟩ := mem_filter.mp he
  change p < q at hl
  change p*q ≤ N at hu
  obtain ⟨hp,_⟩ := mem_product.mp hm
  constructor
  · rintro h ⟨i,j⟩ hij
    obtain ⟨hm',hlt,_⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hm'
    change i < j at hlt
    have hpi : p ≤ i := (lt_or_ge i q).elim
      (fun ho => (h i hi ho).ge) (fun ho => hl.le.trans ho)
    have hqj : q ≤ j := le_of_not_gt fun ho =>
      hlt.ne ((h i hi (hlt.trans ho)).trans (h j hj ho).symm)
    exact Nat.mul_le_mul hpi hqj
  intro h r hr hrq
  have hlt := Nat.mul_lt_mul_of_pos_left hrq (digit_read hp).1.pos
  rcases lt_trichotomy p r with h'|h'|h'
  · exact (hlt.not_ge (h (p,r) (mem_filter.mpr
      ⟨mem_product.mpr ⟨hp,hr⟩,h',hlt.le.trans hu⟩))).elim
  · exact h'.symm
  rw [Nat.mul_comm p r] at hlt
  exact (hlt.not_ge (h (r,p) (mem_filter.mpr
    ⟨mem_product.mpr ⟨hr,hp⟩,h',hlt.le.trans hu⟩))).elim

theorem first_bundles_card (hb : N < (b+1)^3) :
    (firstBundles N b x).card = if 0 < (shortEdges N b x).card then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨⟨p,q⟩,he,hm⟩ := exists_min_image (shortEdges N b x)
      (fun e => e.1*e.2) (card_pos.mp h)
    apply card_eq_one.mpr
    refine ⟨(p,q),eq_singleton_iff_unique_mem.mpr
      ⟨(first_bundle_min hb he).mpr hm,?_⟩⟩
    rintro ⟨i,j⟩ hij
    have hs := (mem_filter.mp hij).1
    rw [bank_edges_exact hb] at hs
    obtain ⟨hi,_⟩ := mem_product.mp (mem_filter.mp hs).1
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp he).1
    exact short_sorted_unique (le_antisymm ((first_bundle_min hb hs).mp hij _ he) (hm _ hs))
      (digit_read hi).1 (digit_read hp).1 (digit_read hq).1
      (mem_filter.mp hs).2.1 (mem_filter.mp he).2.1
  · rename_i h
    unfold firstBundles
    rw [bank_edges_exact hb,card_eq_zero.mp (Nat.eq_zero_of_not_pos h),filter_empty,card_empty]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
