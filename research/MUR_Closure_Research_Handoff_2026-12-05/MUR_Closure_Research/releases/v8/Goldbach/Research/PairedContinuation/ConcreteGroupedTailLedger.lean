module

public import Goldbach.Research.PairedContinuation.GroupedSquareHorizonReceiver

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open ExactSpecies.FourRailPrimeSpecies (rough_purePk_mod12_rail_determined_by_factors)
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution (PnPlusOneEvolutionStep)
open LimitsAndBounds.GPFownershipRules (minFac_and_gpfOf_semiprime)

noncomputable section

/-- The nonprime reflections still present after a finite credit bank. -/
def concreteUncreditedRejectedRow (M p : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (concreteJointCofactors M p \ Q.biUnion (concreteProperCredit M p)).filter
    (fun k => ¬ (2 * M - p * k).Prime)

/-- Low owners already have exact caps, so they contribute no cap excess. -/
def concreteCreditTailImage (M p : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  if p < 5 then ∅ else
    (concreteUncreditedRejectedRow M p Q).image (fun k => 2 * M - p * k)

/-- The physical double-composite addresses responsible for the grouped cap excess. -/
def concreteSelectedCreditTail (M q : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (concreteEarlierOwners M q).biUnion (fun p => concreteCreditTailImage M p Q)

private theorem concrete_uncredited_owned {M p k : ℕ} {Q : Finset ℕ}
    (hk : k ∈ concreteUncreditedRejectedRow M p Q) :
    k ∈ concreteOwnedCofactors M p :=
  concrete_joint_subset_owned M p (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).1

theorem concrete_residual_prime_filter_eq_aligned {M p : ℕ} (hM : 6 ≤ M)
    (hp : p.Prime) (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    (concreteJointCofactors M p \ Q.biUnion (concreteProperCredit M p)).filter
      (fun k => (2 * M - p * k).Prime) = concreteAlignedCofactors M p := by
  ext k
  constructor
  · intro hk
    obtain ⟨hkR, hprime⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr
      ⟨concrete_joint_subset_owned M p (Finset.mem_sdiff.mp hkR).1, hprime⟩
  · intro hk
    exact Finset.mem_filter.mpr
      ⟨concrete_aligned_subset_residual hM hp Q hQ hk, (Finset.mem_filter.mp hk).2⟩

theorem concrete_high_tail_image_card {M p : ℕ} (hM : 3 ≤ M) (hp : p.Prime)
    (hp5 : 5 ≤ p) (Q : Finset ℕ) :
    (concreteCreditTailImage M p Q).card = (concreteUncreditedRejectedRow M p Q).card := by
  rw [concreteCreditTailImage, ite_eq_right (not_lt.mpr hp5)]
  apply Finset.card_image_of_injOn
  intro k hk j hj heq
  have hkE := (concrete_owned_reflection_bounds hM hp.pos (concrete_uncredited_owned hk)).1
  have hjE := (concrete_owned_reflection_bounds hM hp.pos (concrete_uncredited_owned hj)).1
  have hkbal := Nat.sub_add_cancel hkE
  have hjbal := Nat.sub_add_cancel hjE
  exact Nat.mul_left_cancel hp.pos (by linarith : p * k = p * j)

/-- Every concrete row cap is its actual loss count plus its exact uncredited excess. -/
theorem concrete_grouped_row_cap_exact_excess {M p : ℕ} (hM : 6 ≤ M) (hp : p.Prime)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    concreteGroupedRowCap M p Q =
      (concreteAlignedCofactors M p).card + (concreteCreditTailImage M p Q).card := by
  by_cases hp5 : p < 5
  · rw [concrete_low_cap_eq_aligned hM hp hp5 Q hQ,
      concreteCreditTailImage, ite_eq_left hp5, Finset.card_empty, Nat.add_zero]
  · have hhigh : 5 ≤ p := le_of_not_gt hp5
    rw [concrete_high_cap_eq_residual hhigh Q,
      concrete_high_tail_image_card (by linarith : 3 ≤ M) hp hhigh Q]
    have h := Finset.card_filter_add_card_filter_not
      (s := concreteJointCofactors M p \ Q.biUnion (concreteProperCredit M p))
      (fun k => (2 * M - p * k).Prime)
    rw [concrete_residual_prime_filter_eq_aligned hM hp Q hQ] at h
    exact h.symm

/-- First ownership prevents one reflected tail address being charged twice. -/
theorem concrete_tail_images_disjoint {M p t : ℕ} (hM : 3 ≤ M)
    (hp : p.Prime) (ht : t.Prime) (hne : p ≠ t) (Q : Finset ℕ) :
    Disjoint (concreteCreditTailImage M p Q) (concreteCreditTailImage M t Q) := by
  by_cases hp5 : p < 5
  · simp only [concreteCreditTailImage, ite_eq_left hp5, Finset.disjoint_empty_left]
  by_cases ht5 : t < 5
  · simp only [concreteCreditTailImage, ite_eq_left ht5, Finset.disjoint_empty_right]
  rw [concreteCreditTailImage, ite_eq_right hp5, concreteCreditTailImage, ite_eq_right ht5]
  apply Finset.disjoint_left.mpr
  intro g hgp hgt
  obtain ⟨k, hk, hkg⟩ := Finset.mem_image.mp hgp
  obtain ⟨j, hj, hjg⟩ := Finset.mem_image.mp hgt
  have hko := concrete_uncredited_owned hk
  have hjo := concrete_uncredited_owned hj
  have hkE := (concrete_owned_reflection_bounds hM hp.pos hko).1
  have hjE := (concrete_owned_reflection_bounds hM ht.pos hjo).1
  have hkbal := Nat.sub_add_cancel hkE
  have hjbal := Nat.sub_add_cancel hjE
  have hprod : p * k = t * j := by linarith
  have hkmin := (mem_concreteOwnedCofactors hp.pos).mp hko
  have hjmin := (mem_concreteOwnedCofactors ht.pos).mp hjo
  have hmins := congrArg Nat.minFac hprod
  exact hne (hkmin.2.2.2.symm.trans (hmins.trans hjmin.2.2.2))

theorem concrete_selected_tail_card_eq_sum {M q : ℕ} (hM : 3 ≤ M) (Q : Finset ℕ) :
    (concreteSelectedCreditTail M q Q).card =
      ∑ p ∈ concreteEarlierOwners M q, (concreteCreditTailImage M p Q).card := by
  apply Finset.card_biUnion
  intro p hp t ht hne
  exact concrete_tail_images_disjoint hM
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    (Nat.mem_primesLE.mp (Finset.mem_filter.mp ht).1).2 hne Q

/-- The complete grouped cap is actual earlier loss plus one selected physical tail. -/
theorem concrete_grouped_cap_eq_loss_add_tail {M q : ℕ} (hM : 6 ≤ M)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    concreteEarlierGroupedCap M q Q =
      (concreteEarlierLosses M q).card + (concreteSelectedCreditTail M q Q).card := by
  rw [concrete_earlier_loss_card_eq_sum,
    concrete_selected_tail_card_eq_sum (by linarith : 3 ≤ M) Q, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  rw [concrete_owner_loss_card (by linarith : 3 ≤ M) hprime]
  exact concrete_grouped_row_cap_exact_excess hM hprime Q hQ

/-- A contiguous proper-source bank misses a composite exactly above its LPF cutoff. -/
theorem concrete_contiguous_credit_clear_iff {g q : ℕ} (hg : 2 ≤ g) (hc : ¬ g.Prime) :
    (∀ t ∈ derivedGeneratorFinset q, ¬ (t * t ≤ g ∧ t ∣ g)) ↔ q < g.minFac := by
  constructor
  · intro h
    by_contra hn
    have hp := Nat.minFac_prime (show g ≠ 1 by linarith)
    have hs : g.minFac * g.minFac ≤ g := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < g by linarith) hc
    exact h g.minFac (mem_derivedGeneratorFinset_iff_prime.mpr ⟨le_of_not_gt hn, hp⟩)
      ⟨hs, Nat.minFac_dvd g⟩
  · intro h t ht hs
    exact h.not_ge ((Nat.minFac_le_of_dvd
      (mem_derivedGeneratorFinset_iff_prime.mp ht).2.two_le hs.2).trans
        (mem_derivedGeneratorFinset_iff_prime.mp ht).1)

private theorem concrete_high_minFac_coprime_six {n : ℕ} (hn : 5 ≤ n.minFac) :
    n.Coprime 6 := by
  have h2 : n.Coprime 2 := Nat.coprime_of_lt_minFac (by norm_num) (by linarith)
  have h3 : n.Coprime 3 := Nat.coprime_of_lt_minFac (by norm_num) (by linarith)
  exact h2.mul_right h3

/-- Unit reflection suffices for the same concrete joint-phase gate as a prime donor. -/
theorem concrete_joint_of_owned_unit_reflection {M p k : ℕ} (hM : 3 ≤ M)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hk : k ∈ concreteOwnedCofactors M p)
    (hg : (2 * M - p * k).Coprime 6) : k ∈ concreteJointCofactors M p := by
  have hkmin := (mem_concreteOwnedCofactors hp.pos).mp hk
  have hcop : k.Coprime 6 :=
    (concrete_high_minFac_coprime_six (by rw [hkmin.2.2.2]; exact hp5)).coprime_dvd_left
      (dvd_mul_left k p)
  have hkr := rough_purePk_mod12_rail_determined_by_factors hcop
  have hgr := rough_purePk_mod12_rail_determined_by_factors hg
  have hphys := (concrete_owned_reflection_bounds hM hp.pos hk).1
  have hres : k % 12 ∈ concreteCollisionResidues (2 * M) p := by
    refine Finset.mem_filter.mpr ⟨hkr, (2 * M - p * k) % 12, hgr, ?_⟩
    calc
      ((2 * M - p * k) % 12 + (p % 12) * (k % 12)) % 12 =
          (2 * M - p * k + p * k) % 12 := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      _ = (2 * M) % 12 := congrArg (· % 12) (Nat.sub_add_cancel hphys)
  rw [concreteJointCofactors, ite_eq_right (not_lt.mpr hp5)]
  obtain ⟨hI, _, hmin⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hI, hres, hmin⟩

/-- Separate lower-owner and reflected-bank cutoffs retain both physical LPF constraints. -/
theorem concrete_selected_tail_at_bank_cutoff {M q u g : ℕ} (hM : 6 ≤ M)
    (hqu : q ≤ u) :
    g ∈ concreteSelectedCreditTail M q (derivedGeneratorFinset u) ↔
      M < g ∧ g ≤ 2 * M - 3 ∧ ¬ g.Prime ∧ u < g.minFac ∧
        ¬ (2 * M - g).Prime ∧ 5 ≤ (2 * M - g).minFac ∧ (2 * M - g).minFac < q := by
  constructor
  · intro hg
    obtain ⟨p, hpO, hgp⟩ := Finset.mem_biUnion.mp hg
    have hp := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hpO).1).2
    have hpq := (Finset.mem_filter.mp hpO).2.1
    unfold concreteCreditTailImage at hgp
    split_ifs at hgp with hp5
    · exact False.elim (Finset.notMem_empty g hgp)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hgp
      obtain ⟨hkR, hc⟩ := Finset.mem_filter.mp hk
      have hko := concrete_uncredited_owned hk
      obtain ⟨hkp, hn3, hnhi, hmin⟩ := (mem_concreteOwnedCofactors hp.pos).mp hko
      obtain ⟨hpkE, hMg, hghi⟩ := concrete_owned_reflection_bounds (by linarith : 3 ≤ M) hp.pos hko
      have hclear : u < (2 * M - p * k).minFac := by
        apply (concrete_contiguous_credit_clear_iff (by linarith : 2 ≤ 2 * M - p * k) hc).mp
        intro t ht hs
        exact (Finset.mem_sdiff.mp hkR).2 (Finset.mem_biUnion.mpr
          ⟨t, ht, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hkR).1, hs⟩⟩)
      refine ⟨hMg, hghi, hc, hclear, ?_, ?_, ?_⟩
      · rw [Nat.sub_sub_self hpkE]
        exact Nat.not_prime_mul hp.ne_one (ne_of_gt (hp.one_lt.trans_le hkp))
      · simpa only [Nat.sub_sub_self hpkE, hmin] using le_of_not_gt hp5
      · simpa only [Nat.sub_sub_self hpkE, hmin] using hpq
  · rintro ⟨hMg, hghi, hgc, hgmin, hnc, hp5, hpq⟩
    have hE3 := Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)
    have hgE : g ≤ 2 * M := by linarith
    have hsum := Nat.sub_add_cancel hgE
    have hM1 := Nat.sub_add_cancel (show 1 ≤ M by linarith)
    have hn3 : 3 ≤ 2 * M - g := by linarith
    have hnhi : 2 * M - g ≤ M - 1 := by linarith
    let p := (2 * M - g).minFac
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have hpd : p ∣ 2 * M - g := Nat.minFac_dvd _
    have hprod : p * ((2 * M - g) / p) = 2 * M - g := Nat.mul_div_cancel' hpd
    have hsq : p * p ≤ 2 * M - g := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < 2 * M - g by linarith) hnc
    have hpRoot : p ≤ (M - 1).sqrt := Nat.le_sqrt.mpr (hsq.trans hnhi)
    have hpnon : ¬ p ∣ 2 * M := by
      intro hd
      have hgd : p ∣ g := (Nat.dvd_add_right hpd).mp (by rwa [hsum])
      have hle := Nat.minFac_le_of_dvd hp.two_le hgd
      change p < q at hpq
      linarith
    have hpO : p ∈ concreteEarlierOwners M q :=
      Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpRoot, hp⟩, hpq, hpnon⟩
    have hko : (2 * M - g) / p ∈ concreteOwnedCofactors M p := by
      apply (mem_concreteOwnedCofactors hp.pos).mpr
      refine ⟨Nat.le_of_mul_le_mul_left (by simpa only [hprod] using hsq) hp.pos, ?_, ?_, ?_⟩
      · simpa only [hprod] using hn3
      · simpa only [hprod] using hnhi
      · rw [hprod]
    have href : 2 * M - p * ((2 * M - g) / p) = g := by
      rw [hprod, Nat.sub_sub_self hgE]
    have hkJ : (2 * M - g) / p ∈ concreteJointCofactors M p :=
      concrete_joint_of_owned_unit_reflection (by linarith) hp hp5 hko
        (by rw [href]; exact concrete_high_minFac_coprime_six (by linarith))
    have hkR : (2 * M - g) / p ∈
        concreteJointCofactors M p \ (derivedGeneratorFinset u).biUnion
          (concreteProperCredit M p) := by
      refine Finset.mem_sdiff.mpr ⟨hkJ, ?_⟩
      intro hx
      obtain ⟨t, ht, hk⟩ := Finset.mem_biUnion.mp hx
      have hs := (Finset.mem_filter.mp hk).2
      rw [href] at hs
      exact (concrete_contiguous_credit_clear_iff (by linarith : 2 ≤ g) hgc).mpr hgmin t ht hs
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hpO, ?_⟩
    rw [concreteCreditTailImage, ite_eq_right (not_lt.mpr hp5)]
    exact Finset.mem_image.mpr ⟨(2 * M - g) / p,
      Finset.mem_filter.mpr ⟨hkR, by simpa only [href] using hgc⟩, href⟩

/-- The lower square cutoff is the first complete-bank specialization. -/
theorem concrete_selected_tail_at_cutoff {M q g : ℕ} (hM : 6 ≤ M) :
    g ∈ concreteSelectedCreditTail M q (derivedGeneratorFinset q) ↔
      M < g ∧ g ≤ 2 * M - 3 ∧ ¬ g.Prime ∧ q < g.minFac ∧
        ¬ (2 * M - g).Prime ∧ 5 ≤ (2 * M - g).minFac ∧ (2 * M - g).minFac < q :=
  concrete_selected_tail_at_bank_cutoff hM le_rfl

/-- Bank growth removes exactly the selected upper LPF slices through the new cutoff. -/
theorem concrete_selected_tail_credit_filter {M q u : ℕ} (hM : 6 ≤ M)
    (hqu : q ≤ u) :
    concreteSelectedCreditTail M q (derivedGeneratorFinset u) =
      (concreteSelectedCreditTail M q (derivedGeneratorFinset q)).filter
        (fun g => u < g.minFac) := by
  ext g
  rw [Finset.mem_filter, concrete_selected_tail_at_bank_cutoff hM hqu,
    concrete_selected_tail_at_cutoff hM]
  constructor
  · rintro ⟨hlo, hhi, hc, hu, hn⟩
    exact ⟨⟨hlo, hhi, hc, lt_of_le_of_lt hqu hu, hn⟩, hu⟩
  · rintro ⟨⟨hlo, hhi, hc, _, hn⟩, hu⟩
    exact ⟨hlo, hhi, hc, hu, hn⟩

/-- Completing the reflected square horizon removes every selected composite excess. -/
theorem concrete_selected_tail_empty_at_upper_horizon {M q u : ℕ} (hM : 6 ≤ M)
    (hqu : q ≤ u) (hu : (2 * M - 3).sqrt ≤ u) :
    concreteSelectedCreditTail M q (derivedGeneratorFinset u) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  obtain ⟨hMg, hghi, hgc, hgu, _⟩ :=
    (concrete_selected_tail_at_bank_cutoff hM hqu).mp hg
  have hsq : g.minFac * g.minFac ≤ g := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < g by linarith) hgc
  exact hgu.not_ge ((Nat.le_sqrt.mpr (hsq.trans hghi)).trans hu)

/-- A fully grown reflected source bank makes the concrete grouped cap exact. -/
theorem concrete_grouped_cap_exact_at_upper_horizon {M q u : ℕ} (hM : 6 ≤ M)
    (hqu : q ≤ u) (hu : (2 * M - 3).sqrt ≤ u) :
    concreteEarlierGroupedCap M q (derivedGeneratorFinset u) =
      (concreteEarlierLosses M q).card := by
  rw [concrete_grouped_cap_eq_loss_add_tail hM _
    (fun r hr => (mem_derivedGeneratorFinset_iff_prime.mp hr).2),
    concrete_selected_tail_empty_at_upper_horizon hM hqu hu,
    Finset.card_empty, Nat.add_zero]

/-- Candidate upper LPF owners above the complete reflected credit cutoff. -/
def concreteUpperTailOwners (M q : ℕ) : Finset ℕ :=
  (Nat.primesLE (2 * M - 3).sqrt).filter (fun ell => q < ell)

/-- Both reciprocal clips, the upper square, and the actual reflected lower owner. -/
def concreteSelectedTailCofactors (M q ell : ℕ) : Finset ℕ :=
  (purePrimeWindow (max ell (M / ell + 1) - 1) ((2 * M - 3) / ell)).filter
    (fun k => ¬ (2 * M - ell * k).Prime ∧
      5 ≤ (2 * M - ell * k).minFac ∧ (2 * M - ell * k).minFac < q)

def concreteSelectedSemiprimeRow (M q ell : ℕ) : Finset ℕ :=
  (concreteSelectedTailCofactors M q ell).image (ell * ·)

/-- A physical two-owner catalog: upper semiprimes with an eligible composite reflection. -/
def concreteSelectedSemiprimeCatalog (M q : ℕ) : Finset ℕ :=
  (concreteUpperTailOwners M q).biUnion (concreteSelectedSemiprimeRow M q)

theorem mem_concreteSelectedTailCofactors {M q ell k : ℕ} (hell : 0 < ell) :
    k ∈ concreteSelectedTailCofactors M q ell ↔
      k.Prime ∧ ell ≤ k ∧ M < ell * k ∧ ell * k ≤ 2 * M - 3 ∧
        ¬ (2 * M - ell * k).Prime ∧ 5 ≤ (2 * M - ell * k).minFac ∧
          (2 * M - ell * k).minFac < q := by
  have hL : 1 ≤ max ell (M / ell + 1) := le_trans hell (le_max_left _ _)
  have hLbal := Nat.sub_add_cancel hL
  rw [concreteSelectedTailCofactors, Finset.mem_filter, mem_purePrimeWindow]
  constructor
  · rintro ⟨⟨hlo, hhi, hk⟩, hn⟩
    have hmax : max ell (M / ell + 1) ≤ k := by linarith
    have hdiv : M / ell < k := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans hmax)
    refine ⟨hk, (le_max_left _ _).trans hmax, ?_, ?_, hn⟩
    · simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hell).mp hdiv
    · simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hell).mp hhi
  · rintro ⟨hk, horder, hlo, hhi, hn⟩
    have hdiv : M / ell < k := (Nat.div_lt_iff_lt_mul hell).mpr
      (by simpa only [Nat.mul_comm] using hlo)
    have hmax : max ell (M / ell + 1) ≤ k := max_le horder (by linarith)
    refine ⟨⟨by linarith, ?_, hk⟩, hn⟩
    exact (Nat.le_div_iff_mul_le hell).mpr (by simpa only [Nat.mul_comm] using hhi)

/-- The next native prime cube lies beyond the whole reflected physical window. -/
theorem concrete_upper_horizon_lt_native_cube (s : PnPlusOneEvolutionStep)
    {M : ℕ} (hM : 3 ≤ M) (hstop : M - 1 < s.p_after ^ 2) :
    2 * M - 3 < s.p_after ^ 3 := by
  have hMpred := Nat.sub_add_cancel (show 1 ≤ M by linarith)
  have hU := Nat.sub_add_cancel (show 3 ≤ 2 * M by linarith)
  have hmul := Nat.mul_le_mul_right (s.p_after ^ 2) s.hp_after.two_le
  have hcube : 2 * s.p_after ^ 2 ≤ s.p_after ^ 3 := by
    simpa only [pow_succ, mul_comm] using hmul
  exact (show 2 * M - 3 < 2 * s.p_after ^ 2 by linarith).trans_le hcube

/-- Upper rank two follows from the native next-source cube; lower ranks remain unrestricted. -/
theorem concrete_selected_tail_native_factors (s : PnPlusOneEvolutionStep)
    {M g : ℕ} (hM : 6 ≤ M)
    (hstop : M - 1 < s.p_after ^ 2)
    (hg : g ∈ concreteSelectedCreditTail M s.p_next (derivedGeneratorFinset s.p_next)) :
    ∃ ell k : ℕ, ell.Prime ∧ k.Prime ∧ s.p_after ≤ ell ∧ ell ≤ k ∧ g = ell * k := by
  obtain ⟨hMg, hghi, hc, hmin, _⟩ := (concrete_selected_tail_at_cutoff hM).mp hg
  have hg2 : 2 ≤ g := by linarith
  have hrough : s.p_after ≤ g.minFac := by
    by_contra h
    exact s.h_adj g.minFac hmin (lt_of_not_ge h) (Nat.minFac_prime (by linarith))
  have hcube := hghi.trans_lt
    (concrete_upper_horizon_lt_native_cube s (by linarith : 3 ≤ M) hstop)
  let ell := g.minFac
  let k := g / ell
  have hell : ell.Prime := Nat.minFac_prime (by linarith)
  have hprod : ell * k = g := Nat.mul_div_cancel' (Nat.minFac_dvd g)
  have hsquare : ell * ell ≤ g := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < g by linarith) hc
  have horder : ell ≤ k := Nat.le_of_mul_le_mul_left
    (by simpa only [hprod] using hsquare) hell.pos
  have hkprime : k.Prime := by
    by_contra hkc
    have hk2 : 2 ≤ k := hell.two_le.trans horder
    have hkp := Nat.minFac_prime (show k ≠ 1 by linarith)
    have hkg : k ∣ g := by
      rw [← hprod]
      exact dvd_mul_left k ell
    have hlarge : ell ≤ k.minFac :=
      Nat.minFac_le_of_dvd hkp.two_le ((Nat.minFac_dvd k).trans hkg)
    have hksquare : k.minFac * k.minFac ≤ k := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < k by linarith) hkc
    have hthird : ell ^ 3 ≤ g := calc
      ell ^ 3 = ell * (ell * ell) := by ring
      _ ≤ ell * (k.minFac * k.minFac) :=
        Nat.mul_le_mul_left ell (Nat.mul_le_mul hlarge hlarge)
      _ ≤ ell * k := Nat.mul_le_mul_left ell hksquare
      _ = g := hprod
    exact hcube.not_ge ((Nat.pow_le_pow_left hrough 3).trans hthird)
  exact ⟨ell, k, hell, hkprime, hrough, horder, hprod.symm⟩

/-- Exact selected catalog, retaining both upper and lower physical LPF conditions. -/
theorem concrete_selected_tail_eq_native_catalog (s : PnPlusOneEvolutionStep)
    {M : ℕ} (hM : 6 ≤ M) (hstop : M - 1 < s.p_after ^ 2) :
    concreteSelectedCreditTail M s.p_next (derivedGeneratorFinset s.p_next) =
      concreteSelectedSemiprimeCatalog M s.p_next := by
  ext g
  constructor
  · intro hg
    obtain ⟨ell, k, hell, hk, hr, horder, rfl⟩ :=
      concrete_selected_tail_native_factors s hM hstop hg
    obtain ⟨hlo, hhi, _, _, hn⟩ := (concrete_selected_tail_at_cutoff hM).mp hg
    have hsquare : ell * ell ≤ 2 * M - 3 := (Nat.mul_le_mul_left ell horder).trans hhi
    refine Finset.mem_biUnion.mpr ⟨ell, Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr hsquare, hell⟩, s.h_lt.trans_le hr⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨k, (mem_concreteSelectedTailCofactors hell.pos).mpr
      ⟨hk, horder, hlo, hhi, hn⟩, rfl⟩
  · intro hg
    obtain ⟨ell, hellO, hgell⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨hellP, hellq⟩ := Finset.mem_filter.mp hellO
    have hell := (Nat.mem_primesLE.mp hellP).2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hgell
    obtain ⟨hkprime, horder, hlo, hhi, hn⟩ := (mem_concreteSelectedTailCofactors hell.pos).mp hk
    apply (concrete_selected_tail_at_cutoff hM).mpr
    exact ⟨hlo, hhi, Nat.not_prime_mul hell.ne_one hkprime.ne_one,
      by simpa only [(minFac_and_gpfOf_semiprime hell hkprime horder).1] using hellq, hn⟩

theorem concrete_selected_semiprime_rows_disjoint (M q : ℕ) {ell t : ℕ}
    (hell : ell.Prime) (ht : t.Prime) (hne : ell ≠ t) :
    Disjoint (concreteSelectedSemiprimeRow M q ell) (concreteSelectedSemiprimeRow M q t) := by
  apply Finset.disjoint_left.mpr
  intro g hge hgt
  obtain ⟨k, hk, hkg⟩ := Finset.mem_image.mp hge
  obtain ⟨j, hj, hjg⟩ := Finset.mem_image.mp hgt
  have hkdata := (mem_concreteSelectedTailCofactors hell.pos).mp hk
  have hjdata := (mem_concreteSelectedTailCofactors ht.pos).mp hj
  have he : g.minFac = ell := by
    rw [← hkg]
    exact (minFac_and_gpfOf_semiprime hell hkdata.1 hkdata.2.1).1
  have ht' : g.minFac = t := by
    rw [← hjg]
    exact (minFac_and_gpfOf_semiprime ht hjdata.1 hjdata.2.1).1
  exact hne (he.symm.trans ht')

/-- A selected row contains precisely its lower-owner-filtered reciprocal prime count. -/
theorem concrete_selected_semiprime_row_card (M q ell : ℕ) (hell : 0 < ell) :
    (concreteSelectedSemiprimeRow M q ell).card =
      (concreteSelectedTailCofactors M q ell).card := by
  apply Finset.card_image_of_injOn
  intro k _ j _ heq
  exact Nat.mul_left_cancel hell heq

theorem concrete_selected_semiprime_catalog_card (M q : ℕ) :
    (concreteSelectedSemiprimeCatalog M q).card =
      ∑ ell ∈ concreteUpperTailOwners M q, (concreteSelectedTailCofactors M q ell).card := by
  unfold concreteSelectedSemiprimeCatalog
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro ell hell
    exact concrete_selected_semiprime_row_card M q ell
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hell).1).2.pos
  · intro ell hell t ht hne
    exact concrete_selected_semiprime_rows_disjoint M q
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hell).1).2
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp ht).1).2 hne

/-- Removing the lower-owner filter is a proved fallback bound, not a density replacement. -/
theorem concrete_selected_catalog_le_reciprocal_pi_sum (M q : ℕ) :
    (concreteSelectedSemiprimeCatalog M q).card ≤
      ∑ ell ∈ concreteUpperTailOwners M q,
        (Nat.primeCounting ((2 * M - 3) / ell) -
          Nat.primeCounting (max ell (M / ell + 1) - 1)) := by
  rw [concrete_selected_semiprime_catalog_card]
  apply Finset.sum_le_sum
  intro ell _
  exact (Finset.card_filter_le _ _).trans_eq (card_purePrimeWindow _ _)

/-- Every canonical square horizon has this exact selected upper catalog. -/
theorem concrete_canonical_selected_tail_eq_catalog (M : ℕ) (hM : 26 ≤ M) :
    concreteSelectedCreditTail M (canonicalSquareHorizonPrime M)
        (derivedGeneratorFinset (canonicalSquareHorizonPrime M)) =
      concreteSelectedSemiprimeCatalog M (canonicalSquareHorizonPrime M) := by
  obtain ⟨s, hq, _, _, _, _, _, hstop⟩ := exists_canonicalSquareHorizonStage M hM
  rw [← hq]
  exact concrete_selected_tail_eq_native_catalog s (by linarith) hstop

/-- Canonical grouped cap: exact actual earlier loss plus the selected two-owner sum. -/
theorem concrete_canonical_cap_eq_loss_add_selected_sum (M : ℕ) (hM : 26 ≤ M) :
    let q := canonicalSquareHorizonPrime M
    concreteEarlierGroupedCap M q (derivedGeneratorFinset q) =
      (concreteEarlierLosses M q).card +
        ∑ ell ∈ concreteUpperTailOwners M q, (concreteSelectedTailCofactors M q ell).card := by
  dsimp only
  rw [concrete_grouped_cap_eq_loss_add_tail (by linarith : 6 ≤ M)
    _ (fun r hr => (mem_derivedGeneratorFinset_iff_prime.mp hr).2),
    concrete_canonical_selected_tail_eq_catalog M hM,
    concrete_selected_semiprime_catalog_card]

/-- The terminal criterion pays for exactly the selected tail and unused last-source capacity. -/
theorem concrete_margin_iff_tail_and_capacity_slack (M : ℕ) (hM : 26 ≤ M)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) :
    let q := canonicalSquareHorizonPrime M
    let D := concretePromotionDonors M q
    let K := guardedLastSourcePrimeCapacity M q
    concreteEarlierGroupedCap M q Q + K <
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M ↔
        (concreteSelectedCreditTail M q Q).card +
          (K - (squareHorizonFailureSet M D).card) <
            (D.filter (fun g => (2 * M - g).Prime)).card := by
  dsimp only
  let q := canonicalSquareHorizonPrime M
  let D := concretePromotionDonors M q
  have hbound := canonicalSquareHorizon_failure_card_le_guarded M D hM
    (show D ⊆ purePrimeWindow M (2 * M - 3) from Finset.sdiff_subset)
    (fun g hg => concrete_promotion_proper_clear (by linarith : 3 ≤ M) hg)
  have hK := Nat.sub_add_cancel hbound
  have hcap := concrete_grouped_cap_eq_loss_add_tail (q := q) (by linarith : 6 ≤ M) Q hQ
  have hsup := concrete_promotion_balance M q
  have hsplit := Finset.card_filter_add_card_filter_not (s := D)
    (fun g => (2 * M - g).Prime)
  change (D.filter (fun g => (2 * M - g).Prime)).card +
    (squareHorizonFailureSet M D).card = D.card at hsplit
  change (concretePromotionDonors M q).card + _ = _ at hsup
  change _ + _ = guardedLastSourcePrimeCapacity M q at hK
  change concreteEarlierGroupedCap M q Q + guardedLastSourcePrimeCapacity M q < _ ↔ _
  constructor <;> intro h <;> dsimp only [D] at * <;> linarith

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
