import Goldbach.Research.LegendreConicPairs.ParentSigns
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreGammaCrossing.CrossoverFloor
import Goldbach.Research.LegendreGammaSigns.RailContent
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreGammaSigns.SlopeRead
import Goldbach.Research.LegendreConicPairs.FullInventory
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.PrimeModularSignatures
variable {N x p u d : ℕ}

theorem parent_sign_read (hx : x ∈ railRows N) :
    x ∈ fullRows N ↔ allAccepted x x := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  constructor
  · intro h t ht
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ht
    have hg := rail_prime_large hp ((rail_six_unit hr).of_dvd_left hd)
    exact (source_rail_iff hr hp hg).mp (slope_restrict (full_slope h) hd)
  exact fun h => (slope_read hx).mpr
    (parent_product hr (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1) (rail_six_unit hr) h).2

theorem full_copies (hx : x ∈ railRows N) :
    2*(fullCells N x).card = signedCopies x x := by
  by_cases h : allAccepted x x
  · rw [signedCopies,ite_eq_left h]
    exact full_inventory ((parent_sign_read hx).mpr h)
  have hz : (fullCells N x).card = 0 := by
    by_contra hh
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    exact h ((parent_sign_read hx).mp (mem_filter.mpr ⟨hx,v,mem_filter.mp hv⟩))
  rw [signedCopies,ite_eq_right h,hz,mul_zero]

/-- All factors use the shift determined by the physical product. -/
theorem coprime_conic_product (hx : x ∈ railRows N) (he : x=d*u) (hc : d.Coprime u) :
    2*(fullCells N x).card = signedCopies x d * signedCopies x u := by
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
  have ht : 0 < d*u := he ▸ hp
  have hq : x.primeFactors = d.primeFactors ∪ u.primeFactors :=
    (congrArg Nat.primeFactors he).trans
      (Nat.primeFactors_mul (Nat.pos_of_mul_pos_right ht).ne' (Nat.pos_of_mul_pos_left ht).ne')
  have hd : Disjoint d.primeFactors u.primeFactors := by
    apply disjoint_left.mpr
    intro p hg hh
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hg
    exact h1.coprime_iff_not_dvd.mp (hc.of_dvd_left h2) (Nat.mem_primeFactors.mp hh).2.1
  have ha : allAccepted x x ↔ allAccepted x d ∧ allAccepted x u := by
    unfold allAccepted
    rw [hq]
    simp only [mem_union]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp),fun p hp => h p (Or.inr hp)⟩,
      fun h p hp => hp.elim (h.1 p) (h.2 p)⟩
  rw [full_copies hx,signedCopies,signedCopies,signedCopies,
    hq,card_union_of_disjoint hd,pow_add]
  by_cases h : allAccepted x d <;> by_cases g : allAccepted x u <;> simp [ha,h,g]

/-- One prime step. Its sign is forced by the cofactor and the parent rail.
An already present prime has only one continuation. -/
theorem prime_conic_step (hx : x ∈ railRows N) (hp : p.Prime) (he : x=p*u) :
    2*(fullCells N x).card = (if p ∣ u then 1 else 2)*signedCopies x u := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hx
  have h0 := Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
  have hu := Nat.pos_of_mul_pos_left (he ▸ h0 : 0 < p*u)
  have hc := (rail_six_unit hr).of_dvd_left (show u ∣ x from ⟨_,he.trans (mul_comm ..)⟩)
  have ht : x.primeFactors = insert p u.primeFactors := by
    rw [he,Nat.primeFactors_mul hp.ne_zero hu.ne',hp.primeFactors,singleton_union]
  have ha := parent_acceptance hr hp hu hc he
  rw [full_copies hx,signedCopies,signedCopies,ht]
  have hm : p ∈ u.primeFactors ↔ p ∣ u := by simp [Nat.mem_primeFactors,hp,hu.ne']
  by_cases h : p ∣ u
  · simp only [insert_eq_of_mem (hm.mpr h),ha,ite_eq_left h,one_mul]
  rw [card_insert_of_notMem (mt hm.mp h),pow_succ',ite_eq_right h]
  by_cases g : allAccepted x u <;> simp [ha,g]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
