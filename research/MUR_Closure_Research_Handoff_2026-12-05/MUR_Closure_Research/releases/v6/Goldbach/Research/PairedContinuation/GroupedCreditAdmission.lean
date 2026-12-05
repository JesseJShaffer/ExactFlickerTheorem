module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

@[expose] public section

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators

noncomputable section

def groupedVetoRow (C : Finset ℕ) (hit : ℕ → ℕ → Prop) (t : ℕ) : Finset ℕ := by
  classical
  exact C.filter (hit t)

def groupedSurvivors (C T B : Finset ℕ) (hit : ℕ → ℕ → Prop) : Finset ℕ := by
  classical
  exact C.filter (fun k => ∀ t ∈ T ∩ B, ¬ hit t k)

def groupedAdmissionFloor (C T B : Finset ℕ) (hit : ℕ → ℕ → Prop) : ℕ :=
  (groupedSurvivors C T B hit).card -
    ∑ t ∈ T \ B, (groupedVetoRow (groupedSurvivors C T B hit) hit t).card

def groupedCleanCredit (C T : Finset ℕ) (hit : ℕ → ℕ → Prop) : Finset ℕ :=
  groupedSurvivors C T T hit

theorem groupedSurvivors_eq_sdiff (C T B : Finset ℕ) (hit : ℕ → ℕ → Prop) :
    groupedSurvivors C T B hit = C \ (T ∩ B).biUnion (groupedVetoRow C hit) := by
  classical
  ext k
  simp only [groupedSurvivors, groupedVetoRow, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    rintro ⟨t, ht, _, hh⟩
    exact h t ht hh
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun t ht hh => h ⟨t, ht, hk, hh⟩⟩

theorem groupedClean_eq_remaining_sdiff (C T B : Finset ℕ)
    (hit : ℕ → ℕ → Prop) :
    groupedCleanCredit C T hit = groupedSurvivors C T B hit \
      (T \ B).biUnion (groupedVetoRow (groupedSurvivors C T B hit) hit) := by
  classical
  ext k
  simp only [groupedCleanCredit, groupedSurvivors, groupedVetoRow,
    Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter,
    and_self]
  constructor
  · rintro ⟨hk, hc⟩
    refine ⟨⟨hk, fun t ht => hc t ht.1⟩, ?_⟩
    rintro ⟨t, ht, _, hh⟩
    exact hc t ht.1 hh
  · rintro ⟨⟨hk, hb⟩, hn⟩
    refine ⟨hk, ?_⟩
    intro t ht hh
    by_cases htb : t ∈ B
    · exact hb t ⟨ht, htb⟩ hh
    · exact hn ⟨t, ⟨ht, htb⟩, ⟨hk, hb⟩, hh⟩

theorem groupedAdmissionFloor_le_clean (C T B : Finset ℕ)
    (hit : ℕ → ℕ → Prop) :
    groupedAdmissionFloor C T B hit ≤ (groupedCleanCredit C T hit).card := by
  classical
  have hs : (T \ B).biUnion (groupedVetoRow (groupedSurvivors C T B hit) hit) ⊆
      groupedSurvivors C T B hit := by
    intro k hk
    obtain ⟨t, _, hh⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp hh).1
  rw [groupedClean_eq_remaining_sdiff C T B hit, Finset.card_sdiff_of_subset hs]
  exact Nat.sub_le_sub_left Finset.card_biUnion_le _

theorem groupedAdmissionFloor_empty (C T : Finset ℕ) (hit : ℕ → ℕ → Prop) :
    groupedAdmissionFloor C T ∅ hit = C.card - ∑ t ∈ T, (groupedVetoRow C hit t).card := by
  classical
  simp [groupedAdmissionFloor, groupedSurvivors]

theorem groupedAdmissionFloor_full (C T : Finset ℕ) (hit : ℕ → ℕ → Prop) :
    groupedAdmissionFloor C T T hit = (groupedCleanCredit C T hit).card := by
  classical
  simp only [groupedAdmissionFloor, Finset.sdiff_self, Finset.sum_empty, Nat.sub_zero,
    groupedCleanCredit]

theorem groupedAdmissionFloor_nonregression (C T B : Finset ℕ)
    (hit : ℕ → ℕ → Prop) :
    C.card - ∑ t ∈ T, (groupedVetoRow C hit t).card ≤ groupedAdmissionFloor C T B hit := by
  classical
  let V := (T ∩ B).biUnion (groupedVetoRow C hit)
  have hs : V ⊆ C := by
    intro k hk
    obtain ⟨t, _, hh⟩ := Finset.mem_biUnion.mp hk
    exact (Finset.mem_filter.mp hh).1
  have hc : (groupedSurvivors C T B hit).card = C.card - V.card := by
    rw [groupedSurvivors_eq_sdiff, Finset.card_sdiff_of_subset hs]
  have hr : (∑ t ∈ T \ B, (groupedVetoRow (groupedSurvivors C T B hit) hit t).card) ≤
      ∑ t ∈ T \ B, (groupedVetoRow C hit t).card := by
    apply Finset.sum_le_sum
    intro t _
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hkG, hh⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hkG).1, hh⟩
  have hv : V.card ≤ ∑ t ∈ T ∩ B, (groupedVetoRow C hit t).card := Finset.card_biUnion_le
  have hsplit := Finset.sum_inter_add_sum_sdiff T B (fun t => (groupedVetoRow C hit t).card)
  have ht : V.card + (∑ t ∈ T \ B,
      (groupedVetoRow (groupedSurvivors C T B hit) hit t).card) ≤
      ∑ t ∈ T, (groupedVetoRow C hit t).card := by linarith
  unfold groupedAdmissionFloor
  rw [hc, Nat.sub_sub]
  exact Nat.sub_le_sub_left ht _

theorem groupedSurvivors_twice (C T B D : Finset ℕ) (hit : ℕ → ℕ → Prop) :
    groupedSurvivors (groupedSurvivors C T B hit) (T \ B) D hit =
      groupedSurvivors C T (B ∪ D) hit := by
  classical
  ext k
  simp only [groupedSurvivors, Finset.mem_filter, Finset.mem_inter,
    Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨⟨hk, hb⟩, hd⟩
    refine ⟨hk, ?_⟩
    rintro t ⟨ht, hB | hD⟩
    · exact hb t ⟨ht, hB⟩
    · by_cases htb : t ∈ B
      · exact hb t ⟨ht, htb⟩
      · exact hd t ⟨⟨ht, htb⟩, hD⟩
  · rintro ⟨hk, h⟩
    exact ⟨⟨hk, fun t ht => h t ⟨ht.1, Or.inl ht.2⟩⟩,
      fun t ht => h t ⟨ht.1.1, Or.inr ht.2⟩⟩

theorem groupedAdmissionFloor_union (C T B D : Finset ℕ) (hit : ℕ → ℕ → Prop) :
    groupedAdmissionFloor (groupedSurvivors C T B hit) (T \ B) D hit =
      groupedAdmissionFloor C T (B ∪ D) hit := by
  classical
  have hs : (T \ B) \ D = T \ (B ∪ D) := by ext t; simp; tauto
  simp only [groupedAdmissionFloor, groupedSurvivors_twice, hs]

theorem groupedAdmissionFloor_mono (C T B D : Finset ℕ) (hit : ℕ → ℕ → Prop)
    (hBD : B ⊆ D) : groupedAdmissionFloor C T B hit ≤ groupedAdmissionFloor C T D hit := by
  have h := groupedAdmissionFloor_nonregression (groupedSurvivors C T B hit) (T \ B) D hit
  rw [groupedAdmissionFloor_union, Finset.union_eq_right.mpr hBD] at h
  exact h

def physicalProperCredit (J : Finset ℕ) (E p r : ℕ) : Finset ℕ :=
  J.filter (fun k => r * r ≤ E - p * k ∧ r ∣ E - p * k)

def earlierPrimeSources (r : ℕ) : Finset ℕ := (Finset.range r).filter Nat.Prime

theorem physical_clean_reflected_lpf (J : Finset ℕ) (E p r : ℕ) (hr : r.Prime) :
    groupedCleanCredit (physicalProperCredit J E p r) (earlierPrimeSources r)
      (fun t k => t ∣ E - p * k) =
        (physicalProperCredit J E p r).filter (fun k => (E - p * k).minFac = r) := by
  classical
  ext k
  simp only [groupedCleanCredit, groupedSurvivors, Finset.inter_self, Finset.mem_filter]
  constructor
  · rintro ⟨hk, hclear⟩
    obtain ⟨_, hsq, hd⟩ := Finset.mem_filter.mp hk
    have hr2 := hr.two_le
    have hn2 : 2 ≤ E - p * k := by nlinarith
    have hm := Nat.minFac_le_of_dvd hr.two_le hd
    have hmp := Nat.minFac_prime (show E - p * k ≠ 1 by linarith)
    have heq : (E - p * k).minFac = r := by
      apply le_antisymm hm
      by_contra h
      have hlt := lt_of_not_ge h
      exact hclear _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmp⟩)
        (Nat.minFac_dvd _)
    exact ⟨hk, heq⟩
  · rintro ⟨hk, hmin⟩
    refine ⟨hk, ?_⟩
    intro t ht hd
    obtain ⟨htlt, htp⟩ := Finset.mem_filter.mp ht
    have hle := Nat.minFac_le_of_dvd htp.two_le hd
    rw [hmin] at hle
    exact (Finset.mem_range.mp htlt).not_ge hle

theorem physical_clean_eq_novel (J : Finset ℕ) (E p r : ℕ) :
    groupedCleanCredit (physicalProperCredit J E p r) (earlierPrimeSources r)
      (fun t k => t ∣ E - p * k) =
      physicalProperCredit J E p r \
        (earlierPrimeSources r).biUnion (physicalProperCredit J E p) := by
  classical
  ext k
  simp only [groupedCleanCredit, groupedSurvivors, Finset.inter_self,
    Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hk, hc⟩
    refine ⟨hk, ?_⟩
    rintro ⟨t, ht, hkt⟩
    exact hc t ht (Finset.mem_filter.mp hkt).2.2
  · rintro ⟨hk, hn⟩
    refine ⟨hk, ?_⟩
    intro t ht hd
    have htr : t ≤ r := Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
    obtain ⟨hkJ, hsq, _⟩ := Finset.mem_filter.mp hk
    have hts : t * t ≤ E - p * k := (Nat.mul_le_mul htr htr).trans hsq
    exact hn ⟨t, ht, Finset.mem_filter.mpr ⟨hkJ, hts, hd⟩⟩

def admittedCreditUnion (R : ℕ → Finset ℕ) (Q : Finset ℕ) : Finset ℕ := Q.biUnion R
def admittedCreditNovelty (R : ℕ → Finset ℕ) (Q : Finset ℕ) (r : ℕ) : Finset ℕ :=
  R r \ admittedCreditUnion R Q
def admittedCreditResidual (J : Finset ℕ) (R : ℕ → Finset ℕ) (Q : Finset ℕ) : Finset ℕ :=
  J \ admittedCreditUnion R Q
def admittedCreditCap (J : Finset ℕ) (R : ℕ → Finset ℕ) (b : ℕ) (Q : Finset ℕ) : ℕ :=
  min b (admittedCreditResidual J R Q).card
def admittedGroupedGain (J : Finset ℕ) (R : ℕ → Finset ℕ) (b : ℕ)
    (Q : Finset ℕ) (r : ℕ) (B : Finset ℕ) : ℕ :=
  groupedAdmissionFloor (R r) Q B (fun t k => k ∈ R t) -
    ((admittedCreditResidual J R Q).card - b)

theorem admitted_clean_eq_novel (R : ℕ → Finset ℕ) (Q : Finset ℕ) (r : ℕ) :
    groupedCleanCredit (R r) Q (fun t k => k ∈ R t) = admittedCreditNovelty R Q r := by
  classical
  ext k
  simp only [groupedCleanCredit, groupedSurvivors, Finset.inter_self,
    admittedCreditNovelty, admittedCreditUnion, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun ⟨t, ht, hkt⟩ => h t ht hkt⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun t ht hkt => h ⟨t, ht, hkt⟩⟩

theorem admitted_novelty_subset_residual (J : Finset ℕ) (R : ℕ → Finset ℕ)
    (Q : Finset ℕ) (r : ℕ) (hR : R r ⊆ J) :
    admittedCreditNovelty R Q r ⊆ admittedCreditResidual J R Q := by
  intro k hk
  obtain ⟨hkr, hn⟩ := Finset.mem_sdiff.mp hk
  exact Finset.mem_sdiff.mpr ⟨hR hkr, hn⟩

theorem admitted_residual_insert (J : Finset ℕ) (R : ℕ → Finset ℕ)
    (Q : Finset ℕ) (r : ℕ) :
    admittedCreditResidual J R (insert r Q) =
      admittedCreditResidual J R Q \ admittedCreditNovelty R Q r := by
  classical
  ext k
  simp only [admittedCreditResidual, admittedCreditNovelty, admittedCreditUnion,
    Finset.biUnion_insert, Finset.mem_sdiff, Finset.mem_union]
  tauto

private theorem grouped_min_sub_balance (b n d : ℕ) (hd : d ≤ n) :
    min b (n - d) + (d - (n - b)) = min b n := by
  by_cases hnb : n ≤ b
  · have hn : n - d ≤ b := (Nat.sub_le n d).trans hnb
    rw [min_eq_right hn, min_eq_right hnb, Nat.sub_eq_zero_of_le hnb,
      Nat.sub_zero, Nat.sub_add_cancel hd]
  · have hbn : b ≤ n := le_of_lt (lt_of_not_ge hnb)
    have hn := Nat.sub_add_cancel hbn
    have hdn := Nat.sub_add_cancel hd
    by_cases hh : d ≤ n - b
    · have hb : b ≤ n - d := by linarith
      rw [min_eq_left hb, min_eq_left hbn, Nat.sub_eq_zero_of_le hh, Nat.add_zero]
    · have hh' : n - b ≤ d := le_of_lt (lt_of_not_ge hh)
      have hg := Nat.sub_add_cancel hh'
      have hb : n - d ≤ b := by linarith
      rw [min_eq_right hb, min_eq_left hbn]
      linarith

theorem admitted_grouped_cap_step (J : Finset ℕ) (R : ℕ → Finset ℕ)
    (b : ℕ) (Q : Finset ℕ) (r : ℕ) (B : Finset ℕ) (hR : R r ⊆ J) :
    admittedCreditCap J R b (insert r Q) + admittedGroupedGain J R b Q r B ≤
      admittedCreditCap J R b Q := by
  have hs := admitted_novelty_subset_residual J R Q r hR
  have hc := Finset.card_le_card hs
  have hbal := grouped_min_sub_balance b (admittedCreditResidual J R Q).card
    (admittedCreditNovelty R Q r).card hc
  have hf := groupedAdmissionFloor_le_clean (R r) Q B (fun t k => k ∈ R t)
  rw [admitted_clean_eq_novel] at hf
  have hgain := Nat.sub_le_sub_right hf ((admittedCreditResidual J R Q).card - b)
  unfold admittedCreditCap admittedGroupedGain
  rw [admitted_residual_insert, Finset.card_sdiff_of_subset hs]
  linarith

def groupedPathBank : Finset ℕ → List (ℕ × Finset ℕ) → Finset ℕ
  | Q, [] => Q
  | Q, (r, _) :: xs => groupedPathBank (insert r Q) xs

def groupedPathGain (J : Finset ℕ) (R : ℕ → Finset ℕ) (b : ℕ) :
    Finset ℕ → List (ℕ × Finset ℕ) → ℕ
  | _, [] => 0
  | Q, (r, B) :: xs => admittedGroupedGain J R b Q r B + groupedPathGain J R b (insert r Q) xs

theorem grouped_path_cap_telescope (J : Finset ℕ) (R : ℕ → Finset ℕ)
    (b : ℕ) (Q : Finset ℕ) (path : List (ℕ × Finset ℕ)) (hR : ∀ r, R r ⊆ J) :
    admittedCreditCap J R b (groupedPathBank Q path) + groupedPathGain J R b Q path ≤
      admittedCreditCap J R b Q := by
  induction path generalizing Q with
  | nil => simp [groupedPathBank, groupedPathGain]
  | cons z xs ih =>
      obtain ⟨r, B⟩ := z
      have hs := admitted_grouped_cap_step J R b Q r B (hR r)
      have ht := ih (insert r Q)
      dsimp only [groupedPathBank, groupedPathGain]
      linarith

theorem grouped_path_owner_sum_telescope (P : Finset ℕ) (J : ℕ → Finset ℕ)
    (R : ℕ → ℕ → Finset ℕ) (b : ℕ → ℕ) (Q : Finset ℕ)
    (path : List (ℕ × Finset ℕ)) (hR : ∀ p ∈ P, ∀ r, R p r ⊆ J p) :
    (∑ p ∈ P, admittedCreditCap (J p) (R p) (b p) (groupedPathBank Q path)) +
      (∑ p ∈ P, groupedPathGain (J p) (R p) (b p) Q path) ≤
        ∑ p ∈ P, admittedCreditCap (J p) (R p) (b p) Q := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p hp => grouped_path_cap_telescope (J p) (R p) (b p) Q path (hR p hp)

def groupedCofactorLower (L p : ℕ) : ℕ := max p ((L + p - 1) / p)
def groupedCofactorUpper (E U p r : ℕ) : ℕ := min (U / p) ((E - r * r) / p)

theorem grouped_reciprocal_square_clip {E L U p r k : ℕ}
    (hp : 0 < p) (hE : r * r ≤ E) :
    groupedCofactorLower L p ≤ k ∧ k ≤ groupedCofactorUpper E U p r ↔
      p ≤ k ∧ L ≤ p * k ∧ p * k ≤ U ∧ p * k + r * r ≤ E := by
  have hlo : (L + p - 1) / p ≤ k ↔ L ≤ p * k :=
    (Nat.le_mul_iff_le_right hp).symm
  have hhi : k ≤ (E - r * r) / p ↔ p * k + r * r ≤ E := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm, Nat.le_sub_iff_add_le hE]
  simp only [groupedCofactorLower, groupedCofactorUpper, max_le_iff, le_min_iff,
    hlo, hhi, Nat.le_div_iff_mul_le hp, Nat.mul_comm k p]
  tauto

def groupedPhaseMask (E p r : ℕ) (S L B : Finset ℕ) (k : ℕ) : Prop :=
  k % 12 ∈ S ∧ (∀ t ∈ L, (p * k) % t ≠ 0) ∧
    (p * k) % r = E % r ∧ ∀ t ∈ B, (p * k) % t ≠ E % t

instance groupedPhaseMaskDecidable (E p r : ℕ) (S L B : Finset ℕ) (k : ℕ) :
    Decidable (groupedPhaseMask E p r S L B k) := Classical.propDecidable _

private theorem grouped_mul_mod_shift {P t : ℕ} (p k : ℕ) (ht : t ∣ P) :
    (p * (k + P)) % t = (p * k) % t := by
  simp only [Nat.mul_add, Nat.add_mod, Nat.mul_mod p P t, Nat.mod_eq_zero_of_dvd ht,
    Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]

theorem groupedPhaseMask_periodic (E p r P : ℕ) (S L B : Finset ℕ)
    (h12 : 12 ∣ P) (hr : r ∣ P) (hL : ∀ t ∈ L, t ∣ P) (hB : ∀ t ∈ B, t ∣ P) :
    Function.Periodic (groupedPhaseMask E p r S L B) P := by
  intro k
  apply propext
  have hsmall : (k + P) % 12 = k % 12 := by
    simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd h12, Nat.add_zero, Nat.mod_mod]
  simp only [groupedPhaseMask, hsmall, grouped_mul_mod_shift p k hr]
  constructor
  · rintro ⟨hs, hl, he, hb⟩
    refine ⟨hs, ?_, he, ?_⟩
    · intro t ht
      simpa only [grouped_mul_mod_shift p k (hL t ht)] using hl t ht
    · intro t ht
      simpa only [grouped_mul_mod_shift p k (hB t ht)] using hb t ht
  · rintro ⟨hs, hl, he, hb⟩
    refine ⟨hs, ?_, he, ?_⟩
    · intro t ht
      simpa only [grouped_mul_mod_shift p k (hL t ht)] using hl t ht
    · intro t ht
      simpa only [grouped_mul_mod_shift p k (hB t ht)] using hb t ht

theorem groupedPhaseMask_veto_periodic (E p r P t : ℕ) (S L B : Finset ℕ)
    (h12 : 12 ∣ P) (hr : r ∣ P) (hL : ∀ u ∈ L, u ∣ P)
    (hB : ∀ u ∈ B, u ∣ P) (ht : t ∣ P) :
    Function.Periodic (fun k => groupedPhaseMask E p r S L B k ∧ (p * k) % t = E % t) P := by
  intro k
  change (groupedPhaseMask E p r S L B (k + P) ∧ (p * (k + P)) % t = E % t) = _
  rw [groupedPhaseMask_periodic E p r P S L B h12 hr hL hB k,
    grouped_mul_mod_shift p k ht]

private theorem grouped_periodic_count_mul (f : ℕ → Prop) [DecidablePred f]
    (P : ℕ) (hf : Function.Periodic f P) (n : ℕ) :
    Nat.count f (n * P) = n * Nat.count f P := by
  induction n with
  | zero => simp
  | succ n ih =>
      have he : (fun k => f (n * P + k)) = f := by
        funext k
        simpa only [Nat.cast_id, add_comm] using hf.nat_mul n k
      rw [Nat.succ_mul, Nat.count_add]
      simp only [he, ih, Nat.succ_mul]

theorem grouped_periodic_count_quotient_remainder (f : ℕ → Prop) [DecidablePred f]
    (P n : ℕ) (hf : Function.Periodic f P) :
    Nat.count f n = (n / P) * Nat.count f P + Nat.count f (n % P) := by
  have hn : n = (n / P) * P + n % P := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod n P).symm
  have he : (fun k => f ((n / P) * P + k)) = f := by
    funext k
    simpa only [Nat.cast_id, add_comm] using hf.nat_mul (n / P) k
  calc
    Nat.count f n = Nat.count f ((n / P) * P + n % P) := congrArg (Nat.count f) hn
    _ = Nat.count f ((n / P) * P) + Nat.count f (n % P) := by simp only [Nat.count_add, he]
    _ = _ := by rw [grouped_periodic_count_mul f P hf]

theorem grouped_periodic_original_phase_count (f : ℕ → Prop) [DecidablePred f]
    (P a n : ℕ) (hf : Function.Periodic f P) :
    ((Finset.range n).filter (fun i => f (a + i))).card =
      (n / P) * ((Finset.range P).filter (fun i => f (a + i))).card +
        ((Finset.range (n % P)).filter (fun i => f (a + i))).card := by
  have hshift : Function.Periodic (fun i => f (a + i)) P := by
    intro i
    simpa only [Nat.add_assoc] using hf (a + i)
  simpa only [Nat.count_eq_card_filter_range] using
    grouped_periodic_count_quotient_remainder (fun i => f (a + i)) P n hshift

theorem grouped_window_card_eq_offsets (f : ℕ → Prop) [DecidablePred f] (a n : ℕ) :
    ((Finset.Ico a (a + n)).filter f).card =
      ((Finset.range n).filter (fun i => f (a + i))).card := by
  classical
  apply Finset.card_bij (fun k _ => k - a)
  · intro k hk
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    have hbal := Nat.sub_add_cancel hlo
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), by
      simpa only [Nat.add_sub_of_le hlo] using hf⟩
  · intro k hk j hj he
    have hklo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
    have hjlo := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
    have hkbal := Nat.sub_add_cancel hklo
    have hjbal := Nat.sub_add_cancel hjlo
    linarith
  · intro i hi
    obtain ⟨hin, hf⟩ := Finset.mem_filter.mp hi
    refine ⟨a + i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith, ?_⟩, hf⟩, ?_⟩
    · exact Nat.add_lt_add_left (Finset.mem_range.mp hin) a
    · exact Nat.add_sub_cancel_left a i

theorem grouped_phase_window_exact (E p r P a n : ℕ) (S L B : Finset ℕ)
    (h12 : 12 ∣ P) (hr : r ∣ P) (hL : ∀ t ∈ L, t ∣ P) (hB : ∀ t ∈ B, t ∣ P) :
    ((Finset.Ico a (a + n)).filter (groupedPhaseMask E p r S L B)).card =
      (n / P) * ((Finset.range P).filter (fun i => groupedPhaseMask E p r S L B (a + i))).card +
        ((Finset.range (n % P)).filter (fun i => groupedPhaseMask E p r S L B (a + i))).card := by
  classical
  rw [grouped_window_card_eq_offsets]
  exact grouped_periodic_original_phase_count _ P a n
    (groupedPhaseMask_periodic E p r P S L B h12 hr hL hB)

theorem grouped_veto_window_exact (E p r P t a n : ℕ) (S L B : Finset ℕ)
    (h12 : 12 ∣ P) (hr : r ∣ P) (hL : ∀ u ∈ L, u ∣ P)
    (hB : ∀ u ∈ B, u ∣ P) (ht : t ∣ P) :
    ((Finset.Ico a (a + n)).filter
      (fun k => groupedPhaseMask E p r S L B k ∧ (p * k) % t = E % t)).card =
      (n / P) * ((Finset.range P).filter
        (fun i => groupedPhaseMask E p r S L B (a + i) ∧ (p * (a + i)) % t = E % t)).card +
      ((Finset.range (n % P)).filter
        (fun i => groupedPhaseMask E p r S L B (a + i) ∧ (p * (a + i)) % t = E % t)).card := by
  classical
  rw [grouped_window_card_eq_offsets]
  exact grouped_periodic_original_phase_count _ P a n
    (groupedPhaseMask_veto_periodic E p r P t S L B h12 hr hL hB ht)

def groupedPrimeWheel (T : Finset ℕ) : ℕ := ∏ t ∈ T, t
def groupedCompletePeriod (p r : ℕ) (L B : Finset ℕ) : ℕ :=
  Nat.lcm (Nat.lcm 12 p) (Nat.lcm r (Nat.lcm (groupedPrimeWheel L) (groupedPrimeWheel B)))

theorem groupedCompletePeriod_divisors (p r : ℕ) (L B : Finset ℕ) :
    12 ∣ groupedCompletePeriod p r L B ∧ p ∣ groupedCompletePeriod p r L B ∧
    r ∣ groupedCompletePeriod p r L B ∧
    (∀ t ∈ L, t ∣ groupedCompletePeriod p r L B) ∧
    (∀ t ∈ B, t ∣ groupedCompletePeriod p r L B) := by
  unfold groupedCompletePeriod
  have hl := Nat.dvd_lcm_left (Nat.lcm 12 p) (Nat.lcm r (Nat.lcm (groupedPrimeWheel L) (groupedPrimeWheel B)))
  have hr := Nat.dvd_lcm_right (Nat.lcm 12 p) (Nat.lcm r (Nat.lcm (groupedPrimeWheel L) (groupedPrimeWheel B)))
  have hw := (Nat.dvd_lcm_right r (Nat.lcm (groupedPrimeWheel L) (groupedPrimeWheel B))).trans hr
  refine ⟨(Nat.dvd_lcm_left 12 p).trans hl, (Nat.dvd_lcm_right 12 p).trans hl,
    (Nat.dvd_lcm_left r _).trans hr, ?_, ?_⟩
  · intro t ht
    have hd : t ∣ groupedPrimeWheel L := Finset.dvd_prod_of_mem (fun t : ℕ => t) ht
    exact (hd.trans (Nat.dvd_lcm_left _ _)).trans hw
  · intro t ht
    have hd : t ∣ groupedPrimeWheel B := Finset.dvd_prod_of_mem (fun t : ℕ => t) ht
    exact (hd.trans (Nat.dvd_lcm_right _ _)).trans hw

theorem grouped_avoids_iff_wheel_coprime (T : Finset ℕ)
    (hT : ∀ t ∈ T, t.Prime) (n : ℕ) :
    (∀ t ∈ T, ¬ t ∣ n) ↔ n.Coprime (groupedPrimeWheel T) := by
  unfold groupedPrimeWheel
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h t ht
    exact ((hT t ht).coprime_iff_not_dvd.mpr (h t ht)).symm
  · intro h t ht
    exact (hT t ht).coprime_iff_not_dvd.mp (h t ht).symm

theorem grouped_phase_mask_coprime (E p r k : ℕ) (S L B : Finset ℕ)
    (hL : ∀ t ∈ L, t.Prime) (hB : ∀ t ∈ B, t.Prime) (hphys : p * k ≤ E) :
    groupedPhaseMask E p r S L B k ↔
      k % 12 ∈ S ∧ (p * k).Coprime (groupedPrimeWheel L) ∧
        r ∣ E - p * k ∧ (E - p * k).Coprime (groupedPrimeWheel B) := by
  rw [← grouped_avoids_iff_wheel_coprime L hL, ← grouped_avoids_iff_wheel_coprime B hB]
  have hd (t : ℕ) : t ∣ E - p * k ↔ (p * k) % t = E % t :=
    (Nat.modEq_iff_dvd' hphys).symm
  simp only [groupedPhaseMask, hd, Nat.dvd_iff_mod_eq_zero]

theorem grouped_minFac_eq_iff (n p : ℕ) (hp : p.Prime) (hn : 2 ≤ n) (hd : p ∣ n) :
    n.minFac = p ↔ ∀ t ∈ earlierPrimeSources p, ¬ t ∣ n := by
  constructor
  · intro heq t ht htn
    obtain ⟨htp, htprime⟩ := Finset.mem_filter.mp ht
    have hm := Nat.minFac_le_of_dvd htprime.two_le htn
    rw [heq] at hm
    exact (Finset.mem_range.mp htp).not_ge hm
  · intro h
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
    by_contra hh
    have hlt := lt_of_not_ge hh
    have hprime := Nat.minFac_prime (show n ≠ 1 by linarith)
    exact h n.minFac (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hprime⟩)
      (Nat.minFac_dvd n)

def groupedOwnedCofactorWindow (L U p : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Icc (groupedCofactorLower L p) (U / p)).filter
    (fun k => k % 12 ∈ S ∧ (p * k).minFac = p)

theorem grouped_physical_window_eq (E L U p r : ℕ) (S B : Finset ℕ)
    (hp : p.Prime) (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r) :
    groupedSurvivors (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) =
      (Finset.Icc (groupedCofactorLower L p) (groupedCofactorUpper E U p r)).filter
        (groupedPhaseMask E p r S (earlierPrimeSources p) B) := by
  classical
  ext k
  constructor
  · intro hk
    simp only [groupedSurvivors, Finset.mem_filter] at hk
    obtain ⟨hkC, hclear⟩ := hk
    obtain ⟨hkJ, hsq, hrd⟩ := Finset.mem_filter.mp hkC
    obtain ⟨hI, hS, hmin⟩ := Finset.mem_filter.mp hkJ
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    have hU : p * k ≤ U := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hhi
    have hphys := hU.trans hUE
    have hbal := Nat.sub_add_cancel hphys
    have hklo : p ≤ k := (le_max_left _ _).trans hlo
    have hn2 : 2 ≤ p * k := by nlinarith [hp.two_le]
    have hpk := (grouped_minFac_eq_iff (p * k) p hp hn2 (dvd_mul_right p k)).mp hmin
    have hl : L ≤ p * k := (Nat.le_mul_iff_le_right hp.pos).mpr ((le_max_right _ _).trans hlo)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ((grouped_reciprocal_square_clip hp.pos hE).mpr ⟨hklo, hl, hU, by linarith⟩), hS,
      ?_, (Nat.modEq_iff_dvd' hphys).mpr hrd, ?_⟩
    · intro t ht hh
      exact hpk t ht (Nat.dvd_of_mod_eq_zero hh)
    · intro t ht hh
      exact hclear t (Finset.mem_inter.mpr ⟨hB ht, ht⟩) ((Nat.modEq_iff_dvd' hphys).mp hh)
  · intro hk
    obtain ⟨hI, hS, hL, hrm, hBclear⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
    obtain ⟨hkp, _, hU, hsqsum⟩ := (grouped_reciprocal_square_clip hp.pos hE).mp ⟨hlo, hhi⟩
    have hphys := hU.trans hUE
    have hbal := Nat.sub_add_cancel hphys
    have hn2 : 2 ≤ p * k := by nlinarith [hp.two_le]
    have hmin := (grouped_minFac_eq_iff (p * k) p hp hn2 (dvd_mul_right p k)).mpr
      (fun t ht hd => hL t ht (Nat.mod_eq_zero_of_dvd hd))
    have hkJ : k ∈ groupedOwnedCofactorWindow L U p S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.trans (min_le_left _ _)⟩, hS, hmin⟩
    simp only [groupedSurvivors, Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr
      ⟨hkJ, by linarith, (Nat.modEq_iff_dvd' hphys).mp hrm⟩, ?_⟩
    intro t ht hd
    exact hBclear t (Finset.mem_inter.mp ht).2 ((Nat.modEq_iff_dvd' hphys).mpr hd)

theorem grouped_Icc_eq_length_window (a b : ℕ) :
    Finset.Icc a b = Finset.Ico a (a + (b + 1 - a)) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  by_cases h : a ≤ b + 1
  · have hbal := Nat.sub_add_cancel h
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have hba : b + 1 ≤ a := le_of_lt (lt_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le hba, Nat.add_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem grouped_physical_window_card (E L U p r : ℕ) (S B : Finset ℕ)
    (hp : p.Prime) (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    let P := groupedCompletePeriod p r (earlierPrimeSources p) B
    (groupedSurvivors (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) B (fun t k => t ∣ E - p * k)).card =
      (n / P) * ((Finset.range P).filter
        (fun i => groupedPhaseMask E p r S (earlierPrimeSources p) B (a + i))).card +
      ((Finset.range (n % P)).filter
        (fun i => groupedPhaseMask E p r S (earlierPrimeSources p) B (a + i))).card := by
  classical
  dsimp only
  rw [grouped_physical_window_eq E L U p r S B hp hE hUE hB, grouped_Icc_eq_length_window]
  obtain ⟨h12, _, hr, hl, hb⟩ := groupedCompletePeriod_divisors p r (earlierPrimeSources p) B
  exact grouped_phase_window_exact E p r _ _ _ S (earlierPrimeSources p) B h12 hr hl hb

theorem grouped_period_lower_owner_counterexample :
    Nat.lcm (Nat.lcm 12 7) 11 = 924 ∧ 935 = 11 + 924 ∧
      7 * 11 ≤ 6566 ∧ 7 * 935 ≤ 6566 ∧
      121 ≤ 13134 - 7 * 11 ∧ 121 ≤ 13134 - 7 * 935 ∧
      11 ∣ 13134 - 7 * 11 ∧ 11 ∣ 13134 - 7 * 935 ∧
      13134 % 12 = 6 ∧ 11 % 12 = 11 ∧ 935 % 12 = 11 ∧
      (13134 - 7 * 11) % 12 = 1 ∧ (13134 - 7 * 935) % 12 = 1 ∧
      (7 * 11).minFac = 7 ∧ (7 * 935).minFac = 5 := by
  norm_num [Nat.lcm, Nat.minFac, Nat.minFacAux]

theorem grouped_physical_veto_window_eq (E L U p r t : ℕ) (S B : Finset ℕ)
    (hp : p.Prime) (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r) :
    groupedVetoRow
      (groupedSurvivors (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
        (earlierPrimeSources r) B (fun u k => u ∣ E - p * k))
      (fun u k => u ∣ E - p * k) t =
      (Finset.Icc (groupedCofactorLower L p) (groupedCofactorUpper E U p r)).filter
        (fun k => groupedPhaseMask E p r S (earlierPrimeSources p) B k ∧ (p * k) % t = E % t) := by
  classical
  rw [grouped_physical_window_eq E L U p r S B hp hE hUE hB]
  simp only [groupedVetoRow, Finset.filter_filter]
  apply Finset.filter_congr
  intro k hk
  have hhi := (Finset.mem_Icc.mp hk).2.trans (min_le_left _ _)
  have hU : p * k ≤ U := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hhi
  exact and_congr_right fun _ => (Nat.modEq_iff_dvd' (hU.trans hUE)).symm

theorem grouped_physical_veto_window_card (E L U p r t : ℕ) (S B : Finset ℕ)
    (hp : p.Prime) (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    let P := Nat.lcm (groupedCompletePeriod p r (earlierPrimeSources p) B) t
    (groupedVetoRow
      (groupedSurvivors (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
        (earlierPrimeSources r) B (fun u k => u ∣ E - p * k))
      (fun u k => u ∣ E - p * k) t).card =
      (n / P) * ((Finset.range P).filter
        (fun i => groupedPhaseMask E p r S (earlierPrimeSources p) B (a + i) ∧
          (p * (a + i)) % t = E % t)).card +
      ((Finset.range (n % P)).filter
        (fun i => groupedPhaseMask E p r S (earlierPrimeSources p) B (a + i) ∧
          (p * (a + i)) % t = E % t)).card := by
  classical
  dsimp only
  rw [grouped_physical_veto_window_eq E L U p r t S B hp hE hUE hB, grouped_Icc_eq_length_window]
  obtain ⟨h12, _, hr, hl, hb⟩ := groupedCompletePeriod_divisors p r (earlierPrimeSources p) B
  have hbase := Nat.dvd_lcm_left (groupedCompletePeriod p r (earlierPrimeSources p) B) t
  exact grouped_veto_window_exact E p r _ t _ _ S (earlierPrimeSources p) B
    (h12.trans hbase) (hr.trans hbase) (fun u hu => (hl u hu).trans hbase)
    (fun u hu => (hb u hu).trans hbase) (Nat.dvd_lcm_right _ _)

theorem grouped_floor_congr (C T B : Finset ℕ) (hit hit' : ℕ → ℕ → Prop)
    (h : ∀ t ∈ T, ∀ k ∈ C, hit t k ↔ hit' t k) :
    groupedAdmissionFloor C T B hit = groupedAdmissionFloor C T B hit' := by
  classical
  have hg : groupedSurvivors C T B hit = groupedSurvivors C T B hit' := by
    ext k
    simp only [groupedSurvivors, Finset.mem_filter]
    constructor
    · rintro ⟨hk, hc⟩
      exact ⟨hk, fun t ht hh => hc t ht ((h t (Finset.mem_inter.mp ht).1 k hk).mpr hh)⟩
    · rintro ⟨hk, hc⟩
      exact ⟨hk, fun t ht hh => hc t ht ((h t (Finset.mem_inter.mp ht).1 k hk).mp hh)⟩
  unfold groupedAdmissionFloor
  rw [hg]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  ext k
  simp only [groupedVetoRow, Finset.mem_filter]
  exact and_congr_right fun hk => h t (Finset.mem_sdiff.mp ht).1 k (Finset.mem_filter.mp hk).1

theorem physical_grouped_floor_eq_source_floor (J : Finset ℕ) (E p r : ℕ) (B : Finset ℕ) :
    groupedAdmissionFloor (physicalProperCredit J E p r) (earlierPrimeSources r) B
      (fun t k => t ∣ E - p * k) =
    groupedAdmissionFloor (physicalProperCredit J E p r) (earlierPrimeSources r) B
      (fun t k => k ∈ physicalProperCredit J E p t) := by
  apply grouped_floor_congr
  intro t ht k hk
  obtain ⟨hkJ, hsq, _⟩ := Finset.mem_filter.mp hk
  have htr : t ≤ r := Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
  have hts : t * t ≤ E - p * k := (Nat.mul_le_mul htr htr).trans hsq
  constructor
  · intro hd
    exact Finset.mem_filter.mpr ⟨hkJ, hts, hd⟩
  · intro hh
    exact (Finset.mem_filter.mp hh).2.2

def groupedPrimeSourcesThrough (q : ℕ) : Finset ℕ := (Finset.range (q + 1)).filter Nat.Prime

theorem grouped_sources_consecutive {q r : ℕ} (hqr : q < r)
    (hgap : ∀ t, q < t → t < r → ¬ t.Prime) :
    earlierPrimeSources r = groupedPrimeSourcesThrough q := by
  ext t
  simp only [earlierPrimeSources, groupedPrimeSourcesThrough, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨htr, hp⟩
    have htq : t ≤ q := by
      by_contra hh
      exact hgap t (lt_of_not_ge hh) htr hp
    exact ⟨by linarith, hp⟩
  · rintro ⟨htq, hp⟩
    exact ⟨by linarith, hp⟩

theorem physical_grouped_cap_step (J : Finset ℕ) (E p b q r : ℕ) (B : Finset ℕ)
    (hqr : q < r) (hgap : ∀ t, q < t → t < r → ¬ t.Prime) :
    admittedCreditCap J (physicalProperCredit J E p) b (insert r (groupedPrimeSourcesThrough q)) +
      (groupedAdmissionFloor (physicalProperCredit J E p r) (earlierPrimeSources r) B
        (fun t k => t ∣ E - p * k) -
        ((admittedCreditResidual J (physicalProperCredit J E p) (groupedPrimeSourcesThrough q)).card - b)) ≤
      admittedCreditCap J (physicalProperCredit J E p) b (groupedPrimeSourcesThrough q) := by
  rw [physical_grouped_floor_eq_source_floor, grouped_sources_consecutive hqr hgap]
  exact admitted_grouped_cap_step J (physicalProperCredit J E p) b (groupedPrimeSourcesThrough q) r B
    (by intro k hk; exact (Finset.mem_filter.mp hk).1)

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
