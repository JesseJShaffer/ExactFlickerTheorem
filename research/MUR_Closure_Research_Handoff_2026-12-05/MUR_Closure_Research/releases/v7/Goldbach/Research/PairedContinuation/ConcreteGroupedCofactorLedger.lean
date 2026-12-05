module

public import Goldbach.Research.PairedContinuation.NativeGroupedCarrierBridge
public import Goldbach.Research.PairedContinuation.PureDiscreteFrameRatchetAndRatEnergy
public import ExactSpecies.FourRailPrimeSpecies

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open Topologies.PrimeModularSignatures (mod12UnitRailsFinset prime_mod_twelve_mem_unitRails)
open ExactSpecies.FourRailPrimeSpecies (rough_purePk_mod12_rail_determined_by_factors)

noncomputable section

/-- Compatible native unit rails at the actual target residue. -/
def concreteCollisionResidues (E p : ℕ) : Finset ℕ :=
  mod12UnitRailsFinset.filter fun r =>
    ∃ s ∈ mod12UnitRailsFinset, (s + (p % 12) * r) % 12 = E % 12

/-- Every cofactor rank is retained inside the reciprocal physical window. -/
def concreteOwnedCofactors (M p : ℕ) : Finset ℕ :=
  groupedOwnedCofactorWindow 3 (M - 1) p (Finset.range 12)

def concreteCollisionSlots (M p : ℕ) : Finset ℕ :=
  (Finset.Icc (groupedCofactorLower 3 p) ((M - 1) / p)).filter
    (fun k => k % 12 ∈ concreteCollisionResidues (2 * M) p)

/-- Low owners retain their whole row; high owners use the exact joint phase. -/
def concreteJointCofactors (M p : ℕ) : Finset ℕ :=
  if p < 5 then concreteOwnedCofactors M p else
    groupedOwnedCofactorWindow 3 (M - 1) p (concreteCollisionResidues (2 * M) p)

def concreteAlignedCofactors (M p : ℕ) : Finset ℕ :=
  (concreteOwnedCofactors M p).filter (fun k => (2 * M - p * k).Prime)

/-- The inherited low-source exact count and both high-source caps. -/
def concreteInheritedRowCap (M p : ℕ) : ℕ :=
  if p < 5 then (concreteAlignedCofactors M p).card else
    min (concreteOwnedCofactors M p).card (concreteCollisionSlots M p).card

def concreteProperCredit (M p r : ℕ) : Finset ℕ :=
  physicalProperCredit (concreteJointCofactors M p) (2 * M) p r

def concreteGroupedRowCap (M p : ℕ) (Q : Finset ℕ) : ℕ :=
  admittedCreditCap (concreteJointCofactors M p) (concreteProperCredit M p)
    (concreteInheritedRowCap M p) Q

def concreteEarlierOwners (M q : ℕ) : Finset ℕ :=
  (Nat.primesLE (M - 1).sqrt).filter (fun p => p < q ∧ ¬ p ∣ 2 * M)

def concreteEarlierGroupedCap (M q : ℕ) (Q : Finset ℕ) : ℕ :=
  ∑ p ∈ concreteEarlierOwners M q, concreteGroupedRowCap M p Q

def concreteGroupedPathGain (M q : ℕ) (Q : Finset ℕ)
    (path : List (ℕ × Finset ℕ)) : ℕ :=
  ∑ p ∈ concreteEarlierOwners M q,
    groupedPathGain (concreteJointCofactors M p) (concreteProperCredit M p)
      (concreteInheritedRowCap M p) Q path

/-- Actual upper prime addresses lost to one full-rank lower owner. -/
def concreteOwnerDonorLosses (M p : ℕ) : Finset ℕ :=
  (purePrimeWindow M (2 * M - 3)).filter
    (fun g => ¬ (2 * M - g).Prime ∧ (2 * M - g).minFac = p)

def concreteEarlierLosses (M q : ℕ) : Finset ℕ :=
  (concreteEarlierOwners M q).biUnion (concreteOwnerDonorLosses M)

def concretePromotionDonors (M q : ℕ) : Finset ℕ :=
  purePrimeWindow M (2 * M - 3) \ concreteEarlierLosses M q

theorem mem_concreteOwnedCofactors {M p k : ℕ} (hp : 0 < p) :
    k ∈ concreteOwnedCofactors M p ↔
      p ≤ k ∧ 3 ≤ p * k ∧ p * k ≤ M - 1 ∧ (p * k).minFac = p := by
  rw [concreteOwnedCofactors, grouped_owned_window_membership (Finset.range 12) hp]
  simp only [Finset.mem_range, Nat.mod_lt _ (by norm_num : 0 < 12), true_and]

theorem concrete_joint_subset_owned (M p : ℕ) :
    concreteJointCofactors M p ⊆ concreteOwnedCofactors M p := by
  intro k hk
  unfold concreteJointCofactors at hk
  split_ifs at hk with hsmall
  · exact hk
  · obtain ⟨hI, _, hmin⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr
      ⟨hI, Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), hmin⟩

theorem concrete_joint_eq_inter {M p : ℕ} (hp : 5 ≤ p) :
    concreteJointCofactors M p =
      concreteOwnedCofactors M p ∩ concreteCollisionSlots M p := by
  ext k
  simp only [concreteJointCofactors, ite_eq_right (not_lt.mpr hp), concreteOwnedCofactors,
    concreteCollisionSlots, groupedOwnedCofactorWindow, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt _ (by norm_num : 0 < 12), true_and]
  tauto

theorem concrete_owned_reflection_bounds {M p k : ℕ} (hM : 3 ≤ M)
    (hp : 0 < p) (hk : k ∈ concreteOwnedCofactors M p) :
    p * k ≤ 2 * M ∧ M < 2 * M - p * k ∧ 2 * M - p * k ≤ 2 * M - 3 := by
  obtain ⟨_, hlo, hhi, _⟩ := (mem_concreteOwnedCofactors hp).mp hk
  have hM1 := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  have hE3 := Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)
  have hphys : p * k ≤ 2 * M := by linarith
  have hsum := Nat.sub_add_cancel hphys
  exact ⟨hphys, by linarith, by linarith⟩

theorem concrete_upper_reflection_bounds {M g : ℕ} (hM : 3 ≤ M)
    (hg : g ∈ purePrimeWindow M (2 * M - 3)) :
    g.Prime ∧ g ≤ 2 * M ∧ 3 ≤ 2 * M - g ∧ 2 * M - g ≤ M - 1 := by
  obtain ⟨hMg, hghi, hprime⟩ := mem_purePrimeWindow.mp hg
  have hE3 := Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)
  have hM1 := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  have hgE : g ≤ 2 * M := by linarith
  have hsum := Nat.sub_add_cancel hgE
  exact ⟨hprime, hgE, by linarith, by linarith⟩

private theorem concrete_owned_coprime_six {M p k : ℕ} (hp : 5 ≤ p)
    (hk : k ∈ concreteOwnedCofactors M p) : k.Coprime 6 := by
  have hmin := (mem_concreteOwnedCofactors (show 0 < p by linarith)).mp hk
  have h2 : (p * k).Coprime 2 :=
    Nat.coprime_of_lt_minFac (by norm_num) (by rw [hmin.2.2.2]; linarith)
  have h3 : (p * k).Coprime 3 :=
    Nat.coprime_of_lt_minFac (by norm_num) (by rw [hmin.2.2.2]; linarith)
  exact (h2.mul_right h3).coprime_dvd_left (dvd_mul_left k p)

theorem concrete_aligned_subset_joint {M p : ℕ} (hM : 6 ≤ M) (hp : p.Prime) :
    concreteAlignedCofactors M p ⊆ concreteJointCofactors M p := by
  intro k hk
  obtain ⟨hko, hgprime⟩ := Finset.mem_filter.mp hk
  unfold concreteJointCofactors
  split_ifs with hsmall
  · exact hko
  · have hp5 : 5 ≤ p := le_of_not_gt hsmall
    have hbounds := concrete_owned_reflection_bounds (by linarith : 3 ≤ M) hp.pos hko
    have hkrail := rough_purePk_mod12_rail_determined_by_factors
      (concrete_owned_coprime_six hp5 hko)
    have hgrail := prime_mod_twelve_mem_unitRails hgprime (by linarith : 5 ≤ 2 * M - p * k)
    have hres : k % 12 ∈ concreteCollisionResidues (2 * M) p := by
      refine Finset.mem_filter.mpr ⟨hkrail, (2 * M - p * k) % 12, hgrail, ?_⟩
      calc
        ((2 * M - p * k) % 12 + (p % 12) * (k % 12)) % 12 =
            (2 * M - p * k + p * k) % 12 := by
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        _ = (2 * M) % 12 := congrArg (· % 12) (Nat.sub_add_cancel hbounds.1)
    obtain ⟨hI, _, hmin⟩ := Finset.mem_filter.mp hko
    exact Finset.mem_filter.mpr ⟨hI, hres, hmin⟩

theorem concrete_aligned_eq_joint_prime_filter {M p : ℕ} (hM : 6 ≤ M) (hp : p.Prime) :
    concreteAlignedCofactors M p =
      (concreteJointCofactors M p).filter (fun k => (2 * M - p * k).Prime) := by
  ext k
  constructor
  · intro hk
    exact Finset.mem_filter.mpr
      ⟨concrete_aligned_subset_joint hM hp hk, (Finset.mem_filter.mp hk).2⟩
  · rintro hk
    obtain ⟨hkJ, hprime⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨concrete_joint_subset_owned M p hkJ, hprime⟩

theorem concrete_aligned_card_le_inherited {M p : ℕ} (hM : 6 ≤ M) (hp : p.Prime) :
    (concreteAlignedCofactors M p).card ≤ concreteInheritedRowCap M p := by
  unfold concreteInheritedRowCap
  split_ifs with hsmall
  · exact le_rfl
  · apply le_min (Finset.card_le_card (Finset.filter_subset _ _))
    apply Finset.card_le_card
    intro k hk
    have hJ := concrete_aligned_subset_joint hM hp hk
    rw [concrete_joint_eq_inter (le_of_not_gt hsmall)] at hJ
    exact (Finset.mem_inter.mp hJ).2

theorem concrete_source_three_cap (M : ℕ) :
    concreteInheritedRowCap M 3 = (concreteAlignedCofactors M 3).card := by
  norm_num [concreteInheritedRowCap]

/-- The exact joint intersection already improves both inherited high-owner bounds. -/
theorem concrete_high_joint_card_le_inherited {M p : ℕ} (hp : 5 ≤ p) :
    (concreteJointCofactors M p).card ≤ concreteInheritedRowCap M p := by
  rw [concreteInheritedRowCap, ite_eq_right (not_lt.mpr hp), concrete_joint_eq_inter hp]
  exact le_min (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right)

theorem concrete_high_residual_le_inherited {M p : ℕ} (hp : 5 ≤ p) (Q : Finset ℕ) :
    (admittedCreditResidual (concreteJointCofactors M p) (concreteProperCredit M p) Q).card ≤
      concreteInheritedRowCap M p :=
  (Finset.card_le_card Finset.sdiff_subset).trans (concrete_high_joint_card_le_inherited hp)

/-- High-owner rows have no initial cap slack after their exact joint intersection. -/
theorem concrete_high_cap_eq_residual {M p : ℕ} (hp : 5 ≤ p) (Q : Finset ℕ) :
    concreteGroupedRowCap M p Q =
      (admittedCreditResidual (concreteJointCofactors M p) (concreteProperCredit M p) Q).card :=
  min_eq_right (concrete_high_residual_le_inherited hp Q)

theorem concrete_high_gain_eq_floor {M p : ℕ} (hp : 5 ≤ p)
    (Q : Finset ℕ) (r : ℕ) (B : Finset ℕ) :
    admittedGroupedGain (concreteJointCofactors M p) (concreteProperCredit M p)
      (concreteInheritedRowCap M p) Q r B =
        groupedAdmissionFloor (concreteProperCredit M p r) Q B
          (fun t k => k ∈ concreteProperCredit M p t) := by
  rw [admittedGroupedGain, Nat.sub_eq_zero_of_le (concrete_high_residual_le_inherited hp Q),
    Nat.sub_zero]

theorem concrete_aligned_subset_residual {M p : ℕ} (hM : 6 ≤ M) (hp : p.Prime)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    concreteAlignedCofactors M p ⊆
      admittedCreditResidual (concreteJointCofactors M p) (concreteProperCredit M p) Q := by
  intro k hk
  refine Finset.mem_sdiff.mpr ⟨concrete_aligned_subset_joint hM hp hk, ?_⟩
  intro hc
  obtain ⟨r, hrQ, hrk⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨_, hsq, hdiv⟩ := Finset.mem_filter.mp hrk
  have hprime := (Finset.mem_filter.mp hk).2
  have hr := hQ r hrQ
  have heq := (Nat.prime_dvd_prime_iff_eq hr hprime).mp hdiv
  rw [← heq] at hsq
  nlinarith [hr.two_le]

theorem concrete_aligned_card_le_grouped_cap {M p : ℕ} (hM : 6 ≤ M) (hp : p.Prime)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    (concreteAlignedCofactors M p).card ≤ concreteGroupedRowCap M p Q := by
  exact le_min (concrete_aligned_card_le_inherited hM hp)
    (Finset.card_le_card (concrete_aligned_subset_residual hM hp Q hQ))

/-- A low owner's exact inherited count stays fixed under every certified source bank. -/
theorem concrete_low_cap_eq_aligned {M p : ℕ} (hM : 6 ≤ M) (hp : p.Prime)
    (hsmall : p < 5) (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    concreteGroupedRowCap M p Q = (concreteAlignedCofactors M p).card := by
  unfold concreteGroupedRowCap admittedCreditCap
  rw [concreteInheritedRowCap, ite_eq_left hsmall]
  exact min_eq_left (Finset.card_le_card (concrete_aligned_subset_residual hM hp Q hQ))

theorem concrete_grouped_cap_le_inherited (M p : ℕ) (Q : Finset ℕ) :
    concreteGroupedRowCap M p Q ≤ concreteInheritedRowCap M p := min_le_left _ _

theorem concrete_grouped_path_telescope (M q : ℕ) (Q : Finset ℕ)
    (path : List (ℕ × Finset ℕ)) :
    concreteEarlierGroupedCap M q (groupedPathBank Q path) +
      concreteGroupedPathGain M q Q path ≤ concreteEarlierGroupedCap M q Q := by
  apply grouped_path_owner_sum_telescope
  intro p _ r
  exact Finset.filter_subset _ _

theorem concrete_grouped_path_bank_primes (Q : Finset ℕ)
    (path : List (ℕ × Finset ℕ)) (hQ : ∀ r ∈ Q, r.Prime)
    (hpath : ∀ z ∈ path, z.1.Prime) : ∀ r ∈ groupedPathBank Q path, r.Prime := by
  induction path generalizing Q with
  | nil => exact hQ
  | cons z zs ih =>
    apply ih (insert z.1 Q)
    · intro r hr
      rcases Finset.mem_insert.mp hr with hr | hr
      · exact hr ▸ hpath z (by simp)
      · exact hQ r hr
    · intro y hy
      exact hpath y (List.mem_cons_of_mem z hy)

/-- Every lost donor is represented by its unique reciprocal cofactor. -/
theorem concrete_owner_loss_eq_image {M p : ℕ} (hM : 3 ≤ M) (hp : p.Prime) :
    concreteOwnerDonorLosses M p =
      (concreteAlignedCofactors M p).image (fun k => 2 * M - p * k) := by
  ext g
  constructor
  · intro hg
    obtain ⟨hgD, hnon, hmin⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgprime, hgE, hn3, hnhi⟩ := concrete_upper_reflection_bounds hM hgD
    have hdiv : p ∣ 2 * M - g := hmin ▸ Nat.minFac_dvd (2 * M - g)
    have hprod : p * ((2 * M - g) / p) = 2 * M - g := Nat.mul_div_cancel' hdiv
    have hsq : p * p ≤ 2 * M - g := by
      simpa only [pow_two, hmin] using
        Nat.minFac_sq_le_self (show 0 < 2 * M - g by linarith) hnon
    have hpk : p ≤ (2 * M - g) / p :=
      Nat.le_of_mul_le_mul_left (by simpa only [hprod] using hsq) hp.pos
    have hk : (2 * M - g) / p ∈ concreteOwnedCofactors M p :=
      (mem_concreteOwnedCofactors hp.pos).mpr
        ⟨hpk, by simpa only [hprod] using hn3, by simpa only [hprod] using hnhi,
          by simpa only [hprod] using hmin⟩
    have href : 2 * M - p * ((2 * M - g) / p) = g := by
      rw [hprod, Nat.sub_sub_self hgE]
    exact Finset.mem_image.mpr ⟨(2 * M - g) / p,
      Finset.mem_filter.mpr ⟨hk, by simpa only [href] using hgprime⟩, href⟩
  · intro hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hko, hprime⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkp, _, _, hmin⟩ := (mem_concreteOwnedCofactors hp.pos).mp hko
    have hb := concrete_owned_reflection_bounds hM hp.pos hko
    refine Finset.mem_filter.mpr
      ⟨mem_purePrimeWindow.mpr ⟨hb.2.1, hb.2.2, hprime⟩, ?_, ?_⟩
    · rw [Nat.sub_sub_self hb.1]
      exact Nat.not_prime_mul hp.ne_one (ne_of_gt (hp.one_lt.trans_le hkp))
    · simpa only [Nat.sub_sub_self hb.1] using hmin

theorem concrete_owner_loss_card {M p : ℕ} (hM : 3 ≤ M) (hp : p.Prime) :
    (concreteOwnerDonorLosses M p).card = (concreteAlignedCofactors M p).card := by
  rw [concrete_owner_loss_eq_image hM hp]
  apply Finset.card_image_of_injOn
  intro k hk j hj heq
  have hkE := (concrete_owned_reflection_bounds hM hp.pos (Finset.mem_filter.mp hk).1).1
  have hjE := (concrete_owned_reflection_bounds hM hp.pos (Finset.mem_filter.mp hj).1).1
  have hmul : p * k = p * j := by
    have hkbal := Nat.sub_add_cancel hkE
    have hjbal := Nat.sub_add_cancel hjE
    linarith
  exact Nat.mul_left_cancel hp.pos hmul

theorem concrete_owner_losses_disjoint (M : ℕ) {p r : ℕ} (hne : p ≠ r) :
    Disjoint (concreteOwnerDonorLosses M p) (concreteOwnerDonorLosses M r) := by
  apply Finset.disjoint_left.mpr
  intro g hp hr
  exact hne ((Finset.mem_filter.mp hp).2.2.symm.trans (Finset.mem_filter.mp hr).2.2)

/-- Unique lower ownership makes the full earlier-loss sum exact. -/
theorem concrete_earlier_loss_card_eq_sum (M q : ℕ) :
    (concreteEarlierLosses M q).card =
      ∑ p ∈ concreteEarlierOwners M q, (concreteOwnerDonorLosses M p).card := by
  apply Finset.card_biUnion
  intro p _ r _ hne
  exact concrete_owner_losses_disjoint M hne

theorem concrete_two_not_earlier_owner (M q : ℕ) : 2 ∉ concreteEarlierOwners M q := by
  intro h
  exact (Finset.mem_filter.mp h).2.2 (dvd_mul_right 2 M)

theorem concrete_earlier_loss_card_le_grouped_cap {M q : ℕ} (hM : 6 ≤ M)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    (concreteEarlierLosses M q).card ≤ concreteEarlierGroupedCap M q Q := by
  rw [concrete_earlier_loss_card_eq_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpprime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  rw [concrete_owner_loss_card (by linarith : 3 ≤ M) hpprime]
  exact concrete_aligned_card_le_grouped_cap hM hpprime Q hQ

theorem concrete_promotion_balance (M q : ℕ) :
    (concretePromotionDonors M q).card + (concreteEarlierLosses M q).card =
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M := by
  have hsub : concreteEarlierLosses M q ⊆ purePrimeWindow M (2 * M - 3) := by
    intro g hg
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hg
    exact (Finset.mem_filter.mp hp).1
  rw [concretePromotionDonors, Finset.card_sdiff_of_subset hsub,
    Nat.sub_add_cancel (Finset.card_le_card hsub), card_purePrimeWindow]

theorem concrete_promotion_supply_floor {M q : ℕ} (hM : 6 ≤ M)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting M ≤
      (concretePromotionDonors M q).card + concreteEarlierGroupedCap M q Q := by
  rw [← concrete_promotion_balance M q]
  exact Nat.add_le_add_left (concrete_earlier_loss_card_le_grouped_cap hM Q hQ) _

/-- The donor bank itself supplies every earlier-source clearance premise. -/
theorem concrete_promotion_proper_clear {M q g : ℕ} (hM : 3 ≤ M)
    (hg : g ∈ concretePromotionDonors M q) :
    ∀ p < q, p.Prime → p ∣ (2 * M - g) → p = 2 * M - g := by
  obtain ⟨hgD, hnot⟩ := Finset.mem_sdiff.mp hg
  obtain ⟨hgprime, hgE, hn3, hnhi⟩ := concrete_upper_reflection_bounds hM hgD
  intro p hpq hp hpd
  by_cases hnprime : (2 * M - g).Prime
  · exact (Nat.prime_dvd_prime_iff_eq hp hnprime).mp hpd
  · have hlprime : (2 * M - g).minFac.Prime := Nat.minFac_prime (by linarith)
    have hlt : (2 * M - g).minFac < q :=
      (Nat.minFac_le_of_dvd hp.two_le hpd).trans_lt hpq
    have hsq : (2 * M - g).minFac ^ 2 ≤ M - 1 :=
      (Nat.minFac_sq_le_self (show 0 < 2 * M - g by linarith) hnprime).trans hnhi
    have hroot : (2 * M - g).minFac ≤ (M - 1).sqrt := Nat.le_sqrt'.mpr hsq
    have hnonres : ¬ (2 * M - g).minFac ∣ 2 * M := by
      intro hd
      have hdiv := Nat.minFac_dvd (2 * M - g)
      have hs := Nat.sub_add_cancel hgE
      have hgd : (2 * M - g).minFac ∣ g := by
        apply (Nat.dvd_add_right hdiv).mp
        rwa [hs]
      have heq := (Nat.prime_dvd_prime_iff_eq hlprime hgprime).mp hgd
      have hminle := Nat.minFac_le (show 0 < 2 * M - g by linarith)
      have hMg := (mem_purePrimeWindow.mp hgD).1
      rw [heq] at hminle
      linarith
    have hpOwn : (2 * M - g).minFac ∈ concreteEarlierOwners M q :=
      Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hroot, hlprime⟩, hlt, hnonres⟩
    exact False.elim (hnot (Finset.mem_biUnion.mpr
      ⟨(2 * M - g).minFac, hpOwn, Finset.mem_filter.mpr ⟨hgD, hnprime, rfl⟩⟩))

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
