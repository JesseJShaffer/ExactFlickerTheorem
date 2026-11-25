import MURClosure.ReciprocalWindow

/-!
# Placed semiprime products and the full donor budget

Reciprocal windows retain their physical product and reflected donor addresses.
Ordered prime factors make the owner rows disjoint, including the square once.
Prime-count caps refine only the semiprime part of the loss budget.  The residual
composite part remains present, so no cubic restriction is imposed on the full
carrier.  The final receiver is explicitly conditional on a strict cardinal
margin; it does not assert that margin for all targets.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators

/-- Physical products in one ordered prime-cofactor row. -/
def productRow (L U p : ℕ) : Finset ℕ :=
  (primeCofactors L U p).image (p * ·)

/-- The physical semiprime catalog on an arbitrary finite prime-owner set. -/
def semiprimeProducts (owners : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  owners.biUnion (productRow L U)

/-- The least factor of an ordered product identifies its owner. -/
theorem ordered_prime_product_minFac {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  have hne : p * q ≠ 1 := by nlinarith [hp.two_le, hq.two_le]
  have hm : (p * q).minFac.Prime := Nat.minFac_prime hne
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hm hp).mp h).symm
  · exact hpq.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hm hq).mp h).symm)

/-- Both ordered prime factors are recovered from their product. -/
theorem ordered_prime_product_injective {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p ≤ q) (hrs : r ≤ s) (heq : p * q = r * s) :
    p = r ∧ q = s := by
  have howner := congrArg Nat.minFac heq
  rw [ordered_prime_product_minFac hp hq hpq,
    ordered_prime_product_minFac hr hs hrs] at howner
  refine ⟨howner, ?_⟩
  subst r
  exact Nat.mul_left_cancel hp.pos heq

theorem mem_productRow {L U p n : ℕ} (hp : 0 < p) :
    n ∈ productRow L U p ↔
      ∃ q, q.Prime ∧ p ≤ q ∧ L ≤ p * q ∧ p * q ≤ U ∧ p * q = n := by
  simp only [productRow, Finset.mem_image, mem_primeCofactors hp]
  tauto

/-- Multiplication by a positive owner loses no cardinal information. -/
theorem card_productRow (L U p : ℕ) (hp : 0 < p) :
    (productRow L U p).card = (primeCofactors L U p).card := by
  apply Finset.card_image_of_injOn
  intro q _ r _ heq
  exact Nat.mul_left_cancel hp heq

theorem productRow_minFac {L U p n : ℕ} (hp : p.Prime)
    (hn : n ∈ productRow L U p) : n.minFac = p := by
  obtain ⟨q, hq, hpq, _, _, rfl⟩ := (mem_productRow hp.pos).mp hn
  exact ordered_prime_product_minFac hp hq hpq

/-- Different prime owners have disjoint physical product rows. -/
theorem productRows_pairwiseDisjoint (owners : Finset ℕ) (L U : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) :
    (owners : Set ℕ).PairwiseDisjoint (productRow L U) := by
  intro p hp r hr hne
  apply Finset.disjoint_left.mpr
  intro n hnp hnr
  apply hne
  exact (productRow_minFac (howners p hp) hnp).symm.trans
    (productRow_minFac (howners r hr) hnr)

/-- Exact physical count: prime squares occur in their one diagonal row. -/
theorem card_semiprimeProducts_eq_sum (owners : Finset ℕ) (L U : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) :
    (semiprimeProducts owners L U).card =
      ∑ p ∈ owners, (primeCofactors L U p).card := by
  rw [semiprimeProducts, Finset.card_biUnion
    (productRows_pairwiseDisjoint owners L U howners)]
  apply Finset.sum_congr rfl
  intro p hp
  exact card_productRow L U p (howners p hp).pos

/-- The exact reciprocal prime-count sum for the physical product catalog. -/
theorem card_semiprimeProducts_eq_primeCounting (owners : Finset ℕ) (L U : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) :
    (semiprimeProducts owners L U).card =
      ∑ p ∈ owners,
        (Nat.primeCounting (U / p) - Nat.primeCounting (lowerCofactor L p - 1)) := by
  rw [card_semiprimeProducts_eq_sum owners L U howners]
  apply Finset.sum_congr rfl
  intro p _
  exact card_primeCofactors L U p

/-- Physical clipping can be moved into every cofactor interval. -/
theorem semiprimeProducts_clip (owners : Finset ℕ) (L U l u : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) :
    (semiprimeProducts owners L U).filter (fun n => l ≤ n ∧ n ≤ u) =
      semiprimeProducts owners (max L l) (min U u) := by
  ext n
  simp only [semiprimeProducts, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨p, hp, hn⟩, hl, hu⟩
    obtain ⟨q, hq, hpq, hL, hU, rfl⟩ := (mem_productRow (howners p hp).pos).mp hn
    exact ⟨p, hp, (mem_productRow (howners p hp).pos).mpr
      ⟨q, hq, hpq, max_le hL hl, le_min hU hu, rfl⟩⟩
  · rintro ⟨p, hp, hn⟩
    obtain ⟨q, hq, hpq, hlow, hhigh, rfl⟩ := (mem_productRow (howners p hp).pos).mp hn
    exact ⟨⟨p, hp, (mem_productRow (howners p hp).pos).mpr
      ⟨q, hq, hpq, (le_max_left _ _).trans hlow,
        hhigh.trans (min_le_left _ _), rfl⟩⟩,
      (le_max_right _ _).trans hlow, hhigh.trans (min_le_right _ _)⟩

/-- Cofactors that actually face a selected donor, retaining natural-subtraction guards. -/
def alignedCofactors (E : ℕ) (D : Finset ℕ) (L U p : ℕ) : Finset ℕ :=
  (primeCofactors L U p).filter (fun q => p * q ≤ E ∧ E - p * q ∈ D)

def alignedProductRow (E : ℕ) (D : Finset ℕ) (L U p : ℕ) : Finset ℕ :=
  (alignedCofactors E D L U p).image (p * ·)

def alignedProducts (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  owners.biUnion (alignedProductRow E D L U)

theorem alignedProductRow_subset (E : ℕ) (D : Finset ℕ) (L U p : ℕ) :
    alignedProductRow E D L U p ⊆ productRow L U p := by
  exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem card_alignedCofactors_le (E : ℕ) (D : Finset ℕ) (L U p : ℕ) :
    (alignedCofactors E D L U p).card ≤ (primeCofactors L U p).card := by
  exact Finset.card_filter_le _ _

theorem card_alignedProducts_eq_sum (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) :
    (alignedProducts E D owners L U).card =
      ∑ p ∈ owners, (alignedCofactors E D L U p).card := by
  have hd : (owners : Set ℕ).PairwiseDisjoint (alignedProductRow E D L U) := by
    intro p hp r hr hne
    exact (productRows_pairwiseDisjoint owners L U howners hp hr hne).mono
      (alignedProductRow_subset E D L U p) (alignedProductRow_subset E D L U r)
  rw [alignedProducts, Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.card_image_of_injOn
  intro q _ r _ heq
  exact Nat.mul_left_cancel (howners p hp).pos heq

theorem alignedProducts_eq_filter (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) :
    alignedProducts E D owners L U =
      (semiprimeProducts owners L U).filter (fun n => n ≤ E ∧ E - n ∈ D) := by
  ext n
  simp only [alignedProducts, alignedProductRow, alignedCofactors,
    semiprimeProducts, productRow, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, q, ⟨hq, hbound, hD⟩, rfl⟩
    exact ⟨⟨p, hp, q, hq, rfl⟩, hbound, hD⟩
  · rintro ⟨⟨p, hp, q, hq, rfl⟩, hbound, hD⟩
    exact ⟨p, hp, q, ⟨hq, hbound, hD⟩, rfl⟩

/-- Reflected semiprime losses retain the selected donor addresses. -/
def semiprimeDonorLosses (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  D.filter (fun a => E - a ∈ semiprimeProducts owners L U)

theorem semiprimeDonorLosses_eq_image (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (hD : ∀ a ∈ D, a ≤ E) :
    semiprimeDonorLosses E D owners L U =
      (alignedProducts E D owners L U).image (fun n => E - n) := by
  rw [alignedProducts_eq_filter]
  ext a
  simp only [semiprimeDonorLosses, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨ha, hprod⟩
    exact ⟨E - a, ⟨hprod, Nat.sub_le _ _, by simpa [Nat.sub_sub_self (hD a ha)]⟩,
      Nat.sub_sub_self (hD a ha)⟩
  · rintro ⟨n, ⟨hn, hne, ha⟩, rfl⟩
    exact ⟨ha, by simpa [Nat.sub_sub_self hne] using hn⟩

/-- Exact aligned loss count; no label multiplicities are counted as extra addresses. -/
theorem card_semiprimeDonorLosses_eq_sum (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (hD : ∀ a ∈ D, a ≤ E) (howners : ∀ p ∈ owners, p.Prime) :
    (semiprimeDonorLosses E D owners L U).card =
      ∑ p ∈ owners, (alignedCofactors E D L U p).card := by
  rw [semiprimeDonorLosses_eq_image E D owners L U hD]
  have hinj : Set.InjOn (fun n => E - n) (alignedProducts E D owners L U) := by
    intro n hn m hm heq
    rw [alignedProducts_eq_filter] at hn hm
    have hne := (Finset.mem_filter.mp hn).2.1
    have hme := (Finset.mem_filter.mp hm).2.1
    change E - n = E - m at heq
    omega
  rw [Finset.card_image_of_injOn hinj]
  exact card_alignedProducts_eq_sum E D owners L U howners

/-- Any certified per-row caps may be retained, including stronger native caps. -/
theorem card_semiprimeDonorLosses_le_caps (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (cap : ℕ → ℕ) (hD : ∀ a ∈ D, a ≤ E)
    (howners : ∀ p ∈ owners, p.Prime)
    (hcaps : ∀ p ∈ owners, (alignedCofactors E D L U p).card ≤ cap p) :
    (semiprimeDonorLosses E D owners L U).card ≤ ∑ p ∈ owners, cap p := by
  rw [card_semiprimeDonorLosses_eq_sum E D owners L U hD howners]
  exact Finset.sum_le_sum hcaps

/-- Combine the reciprocal count with an existing cap on precisely the same row. -/
theorem aligned_cap_min (E : ℕ) (D : Finset ℕ) (L U p k : ℕ)
    (hk : (alignedCofactors E D L U p).card ≤ k) :
    (alignedCofactors E D L U p).card ≤
      min k (Nat.primeCounting (U / p) - Nat.primeCounting (lowerCofactor L p - 1)) := by
  apply le_min hk
  rw [← card_primeCofactors]
  exact card_alignedCofactors_le E D L U p

/-- The resonant row can only face the prime seed p itself. -/
theorem prime_reflection_of_owner_dvd_target {E p q : ℕ}
    (hp : p.Prime) (hE : p ∣ E) (ha : (E - p * q).Prime) :
    E - p * q = p := by
  have hd : p ∣ E - p * q := Nat.dvd_sub hE (dvd_mul_right p q)
  exact ((Nat.prime_dvd_prime_iff_eq hp ha).mp hd).symm

/-- A product in a prime-owner row is composite. -/
theorem productRow_not_prime {L U p n : ℕ} (hp : p.Prime)
    (hn : n ∈ productRow L U p) : ¬ n.Prime := by
  obtain ⟨q, hq, _, _, _, rfl⟩ := (mem_productRow hp.pos).mp hn
  intro hnprime
  have heq : p = p * q := (Nat.prime_dvd_prime_iff_eq hp hnprime).mp
    (dvd_mul_right p q)
  nlinarith [hp.two_le, hq.two_le]

theorem semiprimeProducts_not_prime {owners : Finset ℕ} {L U n : ℕ}
    (howners : ∀ p ∈ owners, p.Prime)
    (hn : n ∈ semiprimeProducts owners L U) : ¬ n.Prime := by
  obtain ⟨p, hp, hn⟩ := Finset.mem_biUnion.mp hn
  exact productRow_not_prime (howners p hp) hn

/-- All upper-composite losses outside the semiprime catalog remain explicitly counted. -/
def remainingCompositeLosses (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  D.filter (fun a => ¬ (E - a).Prime ∧ E - a ∉ semiprimeProducts owners L U)

/-- Exact full-carrier balance, without a cubic assumption or omitted species.
If the catalog does not include every semiprime, the omitted semiprimes also
remain in remainingCompositeLosses. -/
theorem full_donor_balance (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) :
    (D.filter (fun a => (E - a).Prime)).card +
      (semiprimeDonorLosses E D owners L U).card +
      (remainingCompositeLosses E D owners L U).card = D.card := by
  let bad := D.filter (fun a => ¬ (E - a).Prime)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := D) (fun a => (E - a).Prime)
  have hbad := Finset.card_filter_add_card_filter_not
    (s := bad) (fun a => E - a ∈ semiprimeProducts owners L U)
  have hsemi : bad.filter (fun a => E - a ∈ semiprimeProducts owners L U) =
      semiprimeDonorLosses E D owners L U := by
    ext a
    simp only [bad, semiprimeDonorLosses, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ha, _⟩, hn⟩
      exact ⟨ha, hn⟩
    · rintro ⟨ha, hn⟩
      exact ⟨⟨ha, semiprimeProducts_not_prime howners hn⟩, hn⟩
  have hrest : bad.filter (fun a => E - a ∉ semiprimeProducts owners L U) =
      remainingCompositeLosses E D owners L U := by
    ext a
    simp only [bad, remainingCompositeLosses, Finset.mem_filter, and_assoc]
  rw [hsemi, hrest] at hbad
  change (D.filter (fun a => (E - a).Prime)).card + bad.card = D.card at hsplit
  omega

/-- A strict, independently supplied loss margin produces a physical prime pair.
The margin is an explicit premise, not a claim of unconditional closure. -/
theorem prime_pair_of_reciprocal_margin (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (cap : ℕ → ℕ) (tailCap : ℕ)
    (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E)
    (howners : ∀ p ∈ owners, p.Prime)
    (hcaps : ∀ p ∈ owners, (alignedCofactors E D L U p).card ≤ cap p)
    (htail : (remainingCompositeLosses E D owners L U).card ≤ tailCap)
    (margin : (∑ p ∈ owners, cap p) + tailCap < D.card) :
    ∃ a ∈ D, a.Prime ∧ (E - a).Prime ∧ a + (E - a) = E := by
  have hsemi := card_semiprimeDonorLosses_le_caps E D owners L U cap
    (fun a ha => (hD a ha).2) howners hcaps
  have hbalance := full_donor_balance E D owners L U howners
  have hpos : 0 < (D.filter (fun a => (E - a).Prime)).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haD, hap⟩ := Finset.mem_filter.mp ha
  exact ⟨a, haD, (hD a haD).1, hap, Nat.add_sub_of_le (hD a haD).2⟩

end FiveUP.MUR.ReciprocalCofactor
