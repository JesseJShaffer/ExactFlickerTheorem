import MURClosure.PlacedProductBudget

/-!
# Exact LPF and GPF transposition of placed semiprimes

Both catalogs contain every ordered prime product in the physical interval.
The LPF domain ends at sqrt U and the GPF domain ends at U/2.  These domain
bounds are proved from primality and product placement, rather than supplied
as coverage hypotheses.  Prime squares belong to one row on either side.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators

/-- Smaller prime contributors for a fixed greatest prime factor q. -/
def gpfCofactors (L U q : ℕ) : Finset ℕ :=
  (Finset.Icc (ceilDiv L q) (min q (U / q))).filter Nat.Prime

/-- The reciprocal GPF interval enforces both physical endpoints and ordering. -/
theorem mem_gpfCofactors {L U p q : ℕ} (hq : 0 < q) :
    p ∈ gpfCofactors L U q ↔
      p.Prime ∧ p ≤ q ∧ L ≤ p * q ∧ p * q ≤ U := by
  simp only [gpfCofactors, Finset.mem_filter, Finset.mem_Icc, le_min_iff,
    ceilDiv_le_iff hq, le_floorDiv_iff hq, Nat.mul_comm q p]
  tauto

/-- Exact GPF row count; natural subtraction handles empty intervals. -/
theorem card_gpfCofactors (L U q : ℕ) :
    (gpfCofactors L U q).card =
      Nat.primeCounting (min q (U / q)) -
        Nat.primeCounting (ceilDiv L q - 1) := by
  exact prime_interval_card (ceilDiv L q) (min q (U / q))

def gpfProductRow (L U q : ℕ) : Finset ℕ :=
  (gpfCofactors L U q).image (· * q)

def gpfProducts (gpfs : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  gpfs.biUnion (gpfProductRow L U)

theorem mem_gpfProductRow {L U q n : ℕ} (hq : 0 < q) :
    n ∈ gpfProductRow L U q ↔
      ∃ p, p.Prime ∧ p ≤ q ∧ L ≤ p * q ∧ p * q ≤ U ∧ p * q = n := by
  simp only [gpfProductRow, Finset.mem_image, mem_gpfCofactors hq]
  tauto

theorem card_gpfProductRow (L U q : ℕ) (hq : 0 < q) :
    (gpfProductRow L U q).card = (gpfCofactors L U q).card := by
  apply Finset.card_image_of_injOn
  intro p _ r _ heq
  exact Nat.mul_right_cancel hq heq

/-- Two GPF rows cannot charge the same physical ordered prime product. -/
theorem gpfProductRows_pairwiseDisjoint (gpfs : Finset ℕ) (L U : ℕ)
    (hgpfs : ∀ q ∈ gpfs, q.Prime) :
    (gpfs : Set ℕ).PairwiseDisjoint (gpfProductRow L U) := by
  intro q hq s hs hne
  apply Finset.disjoint_left.mpr
  intro n hnq hns
  obtain ⟨p, hp, hpq, _, _, hpn⟩ :=
    (mem_gpfProductRow (hgpfs q hq).pos).mp hnq
  obtain ⟨r, hr, hrs, _, _, hrn⟩ :=
    (mem_gpfProductRow (hgpfs s hs).pos).mp hns
  exact hne (ordered_prime_product_injective hp (hgpfs q hq)
    hr (hgpfs s hs) hpq hrs (hpn.trans hrn.symm)).2

theorem card_gpfProducts_eq_sum (gpfs : Finset ℕ) (L U : ℕ)
    (hgpfs : ∀ q ∈ gpfs, q.Prime) :
    (gpfProducts gpfs L U).card =
      ∑ q ∈ gpfs, (gpfCofactors L U q).card := by
  rw [gpfProducts, Finset.card_biUnion
    (gpfProductRows_pairwiseDisjoint gpfs L U hgpfs)]
  apply Finset.sum_congr rfl
  intro q hq
  exact card_gpfProductRow L U q (hgpfs q hq).pos

theorem card_gpfProducts_eq_primeCounting (gpfs : Finset ℕ) (L U : ℕ)
    (hgpfs : ∀ q ∈ gpfs, q.Prime) :
    (gpfProducts gpfs L U).card =
      ∑ q ∈ gpfs, (Nat.primeCounting (min q (U / q)) -
        Nat.primeCounting (ceilDiv L q - 1)) := by
  rw [card_gpfProducts_eq_sum gpfs L U hgpfs]
  apply Finset.sum_congr rfl
  intro q _
  exact card_gpfCofactors L U q

/-- An ordered smaller factor of a product at most U lies at or below sqrt U. -/
theorem ordered_factor_le_sqrt {p q U : ℕ} (hpq : p ≤ q)
    (hU : p * q ≤ U) : p ≤ U.sqrt := by
  apply Nat.le_sqrt.mpr
  have hmul := Nat.mul_le_mul_left p hpq
  simpa only [pow_two] using hmul.trans hU

/-- A prime smaller factor is at least 2, so its cofactor is at most U/2. -/
theorem prime_cofactor_le_half {p q U : ℕ} (hp : p.Prime)
    (hU : p * q ≤ U) : q ≤ U / 2 := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
  have hmul := Nat.mul_le_mul_right q hp.two_le
  simpa only [Nat.mul_comm q 2] using hmul.trans hU

/-- Full LPF and GPF catalogs are the same physical set, with no omitted band. -/
theorem semiprime_lpf_gpf_catalog_eq (L U : ℕ) :
    semiprimeProducts (Nat.primesLE U.sqrt) L U =
      gpfProducts (Nat.primesLE (U / 2)) L U := by
  ext n
  simp only [semiprimeProducts, gpfProducts, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hn⟩
    have hpp := (Nat.mem_primesLE.mp hp).2
    obtain ⟨q, hq, hpq, hL, hU, hprod⟩ := (mem_productRow hpp.pos).mp hn
    exact ⟨q, Nat.mem_primesLE.mpr ⟨prime_cofactor_le_half hpp hU, hq⟩,
      (mem_gpfProductRow hq.pos).mpr ⟨p, hpp, hpq, hL, hU, hprod⟩⟩
  · rintro ⟨q, hq, hn⟩
    have hqp := (Nat.mem_primesLE.mp hq).2
    obtain ⟨p, hp, hpq, hL, hU, hprod⟩ := (mem_gpfProductRow hqp.pos).mp hn
    exact ⟨p, Nat.mem_primesLE.mpr ⟨ordered_factor_le_sqrt hpq hU, hp⟩,
      (mem_productRow hp.pos).mpr ⟨q, hqp, hpq, hL, hU, hprod⟩⟩

/-- Exact Fubini identity for reciprocal LPF rows and GPF columns. -/
theorem lpf_gpf_primeCounting_sum_eq (L U : ℕ) :
    (∑ p ∈ Nat.primesLE U.sqrt,
      (Nat.primeCounting (U / p) - Nat.primeCounting (lowerCofactor L p - 1))) =
    ∑ q ∈ Nat.primesLE (U / 2),
      (Nat.primeCounting (min q (U / q)) -
        Nat.primeCounting (ceilDiv L q - 1)) := by
  have hp : ∀ p ∈ Nat.primesLE U.sqrt, p.Prime :=
    fun p hp => (Nat.mem_primesLE.mp hp).2
  have hq : ∀ q ∈ Nat.primesLE (U / 2), q.Prime :=
    fun q hq => (Nat.mem_primesLE.mp hq).2
  rw [← card_semiprimeProducts_eq_primeCounting (Nat.primesLE U.sqrt) L U hp,
    semiprime_lpf_gpf_catalog_eq,
    card_gpfProducts_eq_primeCounting (Nat.primesLE (U / 2)) L U hq]

/-- The transposition preserves an arbitrary physical selection, including
odd-product, earlier-clear, wheel, and prime-donor alignment filters. -/
theorem filtered_lpf_gpf_catalog_eq (L U : ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] :
    (semiprimeProducts (Nat.primesLE U.sqrt) L U).filter keep =
      (gpfProducts (Nat.primesLE (U / 2)) L U).filter keep := by
  rw [semiprime_lpf_gpf_catalog_eq]

/-- Retain a proved lower bound z on the smaller prime contributor. -/
def gpfCofactorsFrom (z L U q : ℕ) : Finset ℕ :=
  (gpfCofactors L U q).filter (fun p => z ≤ p)

theorem mem_gpfCofactorsFrom {z L U p q : ℕ} (hq : 0 < q) :
    p ∈ gpfCofactorsFrom z L U q ↔
      p.Prime ∧ z ≤ p ∧ p ≤ q ∧ L ≤ p * q ∧ p * q ≤ U := by
  simp only [gpfCofactorsFrom, Finset.mem_filter, mem_gpfCofactors hq]
  tauto

theorem card_gpfCofactorsFrom (z L U q : ℕ) :
    (gpfCofactorsFrom z L U q).card =
      Nat.primeCounting (min q (U / q)) -
        Nat.primeCounting (max z (ceilDiv L q) - 1) := by
  have hs : gpfCofactorsFrom z L U q =
      (Finset.Icc (max z (ceilDiv L q)) (min q (U / q))).filter Nat.Prime := by
    ext p
    simp only [gpfCofactorsFrom, gpfCofactors, Finset.mem_filter,
      Finset.mem_Icc, max_le_iff]
    tauto
  rw [hs]
  exact prime_interval_card (max z (ceilDiv L q)) (min q (U / q))

def gpfProductRowFrom (z L U q : ℕ) : Finset ℕ :=
  (gpfCofactorsFrom z L U q).image (· * q)

def gpfProductsFrom (z : ℕ) (gpfs : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  gpfs.biUnion (gpfProductRowFrom z L U)

theorem mem_gpfProductRowFrom {z L U q n : ℕ} (hq : 0 < q) :
    n ∈ gpfProductRowFrom z L U q ↔
      ∃ p, p.Prime ∧ z ≤ p ∧ p ≤ q ∧ L ≤ p * q ∧ p * q ≤ U ∧ p * q = n := by
  simp only [gpfProductRowFrom, Finset.mem_image, mem_gpfCofactorsFrom hq]
  tauto

theorem gpfProductRowFrom_subset (z L U q : ℕ) :
    gpfProductRowFrom z L U q ⊆ gpfProductRow L U q := by
  exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem card_gpfProductsFrom_eq_primeCounting (z : ℕ) (gpfs : Finset ℕ)
    (L U : ℕ) (hgpfs : ∀ q ∈ gpfs, q.Prime) :
    (gpfProductsFrom z gpfs L U).card =
      ∑ q ∈ gpfs, (Nat.primeCounting (min q (U / q)) -
        Nat.primeCounting (max z (ceilDiv L q) - 1)) := by
  have hd : (gpfs : Set ℕ).PairwiseDisjoint (gpfProductRowFrom z L U) := by
    intro q hq s hs hne
    exact (gpfProductRows_pairwiseDisjoint gpfs L U hgpfs hq hs hne).mono
      (gpfProductRowFrom_subset z L U q) (gpfProductRowFrom_subset z L U s)
  rw [gpfProductsFrom, Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro q hq
  rw [gpfProductRowFrom, Finset.card_image_of_injOn]
  · exact card_gpfCofactorsFrom z L U q
  · intro p _ r _ heq
    exact Nat.mul_right_cancel (hgpfs q hq).pos heq

/-- The stronger cutoff z gives the smaller GPF horizon U/z.
All smaller-factor rows at or above z are preserved exactly. -/
theorem semiprime_lpf_gpf_catalog_eq_from {z : ℕ} (hz : 0 < z) (L U : ℕ) :
    semiprimeProducts ((Nat.primesLE U.sqrt).filter (fun p => z ≤ p)) L U =
      gpfProductsFrom z (Nat.primesLE (U / z)) L U := by
  ext n
  simp only [semiprimeProducts, gpfProductsFrom, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hn⟩
    obtain ⟨hp, hzp⟩ := Finset.mem_filter.mp hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    obtain ⟨q, hq, hpq, hL, hU, hprod⟩ := (mem_productRow hpp.pos).mp hn
    have hqU : q ≤ U / z := by
      apply (Nat.le_div_iff_mul_le hz).mpr
      have hmul := Nat.mul_le_mul_right q hzp
      simpa only [Nat.mul_comm q z] using hmul.trans hU
    exact ⟨q, Nat.mem_primesLE.mpr ⟨hqU, hq⟩,
      (mem_gpfProductRowFrom hq.pos).mpr ⟨p, hpp, hzp, hpq, hL, hU, hprod⟩⟩
  · rintro ⟨q, hq, hn⟩
    have hqp := (Nat.mem_primesLE.mp hq).2
    obtain ⟨p, hp, hzp, hpq, hL, hU, hprod⟩ :=
      (mem_gpfProductRowFrom hqp.pos).mp hn
    exact ⟨p, Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨ordered_factor_le_sqrt hpq hU, hp⟩, hzp⟩,
      (mem_productRow hp.pos).mpr ⟨q, hqp, hpq, hL, hU, hprod⟩⟩

/-- Cutoff-preserving exact LPF/GPF prime-count identity; z=3 gives odd factors. -/
theorem lpf_gpf_primeCounting_sum_eq_from {z : ℕ} (hz : 0 < z) (L U : ℕ) :
    (∑ p ∈ (Nat.primesLE U.sqrt).filter (fun p => z ≤ p),
      (Nat.primeCounting (U / p) - Nat.primeCounting (lowerCofactor L p - 1))) =
    ∑ q ∈ Nat.primesLE (U / z),
      (Nat.primeCounting (min q (U / q)) -
        Nat.primeCounting (max z (ceilDiv L q) - 1)) := by
  have hp : ∀ p ∈ (Nat.primesLE U.sqrt).filter (fun p => z ≤ p), p.Prime :=
    fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hq : ∀ q ∈ Nat.primesLE (U / z), q.Prime :=
    fun q hq => (Nat.mem_primesLE.mp hq).2
  rw [← card_semiprimeProducts_eq_primeCounting
      ((Nat.primesLE U.sqrt).filter (fun p => z ≤ p)) L U hp,
    semiprime_lpf_gpf_catalog_eq_from hz,
    card_gpfProductsFrom_eq_primeCounting z (Nat.primesLE (U / z)) L U hq]

end FiveUP.MUR.ReciprocalCofactor
