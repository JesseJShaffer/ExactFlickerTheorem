import ExactSpecies.RSC_canonicalDefinitions
import FlickerWaveform.EuclideanAnchorBridge
import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
import Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ExactSpecies.RSC_canonicalDefinitions
open PrimePulseGenerator.PrimePulseGeneratorSource FlickerWaveform.EuclideanAnchorBridge
open LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
open Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower

variable {D S : Finset ℕ} {p x j m : ℕ}

/-- The k contributors form a set. Their prime indices need not be consecutive. -/
def rayProduct (S : Finset ℕ) := ∏ p ∈ S, p

theorem ray_support (hp : ∀ p ∈ S, Nat.Prime p) :
    (rayProduct S).primeFactors = S := by
  have hv : 0 < rayProduct S := prod_pos fun p h => (hp p h).pos
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq,hd,_⟩
    obtain ⟨p,h,hdp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hp p h)).mp hdp]
  exact fun h => ⟨hp q h,dvd_prod_of_mem (fun a => a) h,hv.ne'⟩

theorem korial_ray_species (hs : S ∈ powersetCard j D)
    (hp : ∀ p ∈ D, Nat.Prime p ∧ nativePrimeAt m ≤ p) :
    IsPurePk j (rayProduct S) ∧ korialPrimeProdNat m j ≤ rayProduct S := by
  obtain ⟨hd,hj⟩ := mem_powersetCard.mp hs
  have h (p : ℕ) (h : p ∈ S) := hp p (hd h)
  have he := ray_support fun p h' => (h p h').1
  have hv : 0 < rayProduct S := prod_pos fun p h' => (h p h').1.pos
  have hf := Nat.squarefree_prod_primeFactors (rayProduct S)
  rw [he] at hf
  exact ⟨(isPurePk_iff_squarefree_and_card hv).mpr ⟨hf,(congrArg card he).trans hj⟩,
    korialPrimeProdNat_le_prod_primes m j S h hj⟩

theorem ray_dvd_iff (hp : ∀ p ∈ S, Nat.Prime p) :
    rayProduct S ∣ x ↔ ∀ p ∈ S, p ∣ x :=
  ⟨fun hx _ h => dvd_trans (dvd_prod_of_mem (fun n => n) h) hx,
    Finset.prod_primes_dvd x (fun p h => (hp p h).prime)⟩

/-- One replacement with the core held fixed. Recover the old and new
products and test the entering ray at the same quotient address. -/
theorem korial_replacement {q : ℕ} (hc : ∀ r ∈ D, Nat.Prime r)
    (hp : p ∉ D) (hq : q ∉ D) (hd : rayProduct D ∣ x) :
    q * rayProduct (insert p D) = p * rayProduct (insert q D) ∧
    (rayProduct (insert q D) ∣ x ↔ q ∣ x / rayProduct D) := by
  have hv : 0 < rayProduct D := prod_pos fun _ h => (hc _ h).pos
  have hs (t : ℕ) (h : t ∉ D) : rayProduct (insert t D) = t * rayProduct D :=
    prod_insert h
  rw [hs p hp,hs q hq]
  refine ⟨by ring,?_⟩
  conv_lhs => rhs; rw [← Nat.div_mul_cancel hd]
  exact Nat.mul_dvd_mul_iff_right hv

/-- Old rays persist. A fresh contributor extends every possible shorter ray. -/
theorem korial_fresh_union (ha : p ∉ D) (j : ℕ) :
    powersetCard (j+1) (insert p D) =
      powersetCard (j+1) D ∪ (powersetCard j D).image (insert p) ∧
    Disjoint (powersetCard (j+1) D) ((powersetCard j D).image (insert p)) := by
  refine ⟨powersetCard_succ_insert ha j,disjoint_left.mpr ?_⟩
  intro S hs h
  obtain ⟨s,_,rfl⟩ := mem_image.mp h
  exact ha ((mem_powersetCard.mp hs).1 (mem_insert_self ..))

def rayHits (D : Finset ℕ) (j x : ℕ) :=
  (powersetCard j D).filter fun S => rayProduct S ∣ x

theorem ray_hits_exact (hp : ∀ p ∈ D, Nat.Prime p) (j x : ℕ) :
    rayHits D j x = powersetCard j (D.filter (· ∣ x)) := by
  ext S
  rw [rayHits,mem_filter,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨hd,hj⟩,h⟩
    have he := (ray_dvd_iff fun p h' => hp p (hd h')).mp h
    exact ⟨fun p h' => mem_filter.mpr ⟨hd h',he p h'⟩,hj⟩
  rintro ⟨hf,hj⟩
  have hd := Subset.trans hf (filter_subset ..)
  exact ⟨⟨hd,hj⟩,(ray_dvd_iff fun p h => hp p (hd h)).mpr fun _ h => (mem_filter.mp (hf h)).2⟩

theorem korial_pulse_step (hp : ∀ p ∈ D, Nat.Prime p) (ha : p ∉ D)
    (hpr : p.Prime) (hx : 1 ≤ x) (j : ℕ) :
    (rayHits (insert p D) (j+1) x).card =
      (rayHits D (j+1) x).card + bPulse p 0 x * (rayHits D j x).card := by
  have hi (q : ℕ) (hq : q ∈ insert p D) : Nat.Prime q := by
    rcases mem_insert.mp hq with rfl|h
    · exact hpr
    exact hp q h
  rw [ray_hits_exact hi,ray_hits_exact hp,ray_hits_exact hp,
    card_powersetCard,card_powersetCard,card_powersetCard,filter_insert]
  by_cases hd : p ∣ x
  · rw [ite_eq_left hd,card_insert_of_notMem (fun h => ha (mem_filter.mp h).1),
      Nat.choose_succ_succ,(bPulse_eq_one_iff_dvd hpr.pos (by simpa using hx)).mpr
        (by simpa using hd),one_mul,add_comm]
  rw [ite_eq_right hd,(bPulse_eq_zero_iff_not_dvd hpr.pos (by simpa using hx)).mpr
    (by simpa using hd),zero_mul,add_zero]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
