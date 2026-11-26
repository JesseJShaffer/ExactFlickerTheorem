import Goldbach.Research.PairedContinuation.OverlapCredit

/-! A source may take a second row only through a disjoint, differently
labelled collection of placed two-row incidences in this same tile. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- Each label in K uses two different rows, with every chosen row used once. -/
def AdmitsMatching (K : Finset ℕ) (edge : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ f g : K → ℕ, (∀ q : K, edge q (f q) (g q)) ∧ Function.Injective f ∧
    Function.Injective g ∧ ∀ p q, f p ≠ g q

/-- Spend one place per source and a second only for a placed matching.
The edge predicate can use the exact smaller-pair reader, or any superset
of its legal incidences. Separating the residues bounds each side by one. -/
theorem frame_bound_of_matching {A E ν : ℕ} (hA : 0 < A) (C Q : Finset ℕ)
    (hwin : C ⊆ Finset.Icc 2 (E / 2))
    (cover : ∀ a ∈ C, ∀ q, ProperOwner q a ∨ ProperOwner q (E - a) → q ∈ Q)
    (sep : ∀ q ∈ Q, Set.InjOn (fun a : ℕ => a % q) (C : Set ℕ))
    (edge : ℕ → ℕ → ℕ → Prop)
    (allowed : ∀ q, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ProperOwner q a → ProperOwner q (E - b) → edge q a b)
    (cap : ∀ K ⊆ Q, AdmitsMatching K edge → K.card ≤ ν) :
    C.card ≤ (C ∩ frameWinners A E).card + Q.card + ν := by
  classical
  let L := lowerCharges C
  let U := upperCharges E C \ L
  let P := L.image Nat.minFac
  let R := U.image (fun a => (E - a).minFac)
  have leftInfo {a : ℕ} (h : a ∈ L) : a ∈ C ∧ ¬ a.Prime := Finset.mem_filter.mp h
  have rightInfo {b : ℕ} (h : b ∈ U) : b ∈ C ∧ b.Prime ∧ ¬ (E - b).Prime := by
    obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hC, hg⟩ := Finset.mem_filter.mp hu
    exact ⟨hC, by_contra (fun hnp => hn (Finset.mem_filter.mpr ⟨hC, hnp⟩)), hg⟩
  have hP : P ⊆ Q := by
    intro q h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact cover a (leftInfo ha).1 _ (Or.inl ⟨rfl, (leftInfo ha).2⟩)
  have hR : R ⊆ Q := by
    intro q h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    exact cover b (rightInfo hb).1 _ (Or.inr ⟨rfl, (rightInfo hb).2.2⟩)
  have hleft : P.card = L.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have hq := hP (Finset.mem_image_of_mem Nat.minFac ha)
    apply sep a.minFac hq (leftInfo ha).1 (leftInfo hb).1
    exact (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd a)).trans
      (Nat.mod_eq_zero_of_dvd (he ▸ Nat.minFac_dvd b : a.minFac ∣ b)).symm
  have hright : R.card = U.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have hq := hR (Finset.mem_image_of_mem (fun n => (E - n).minFac) ha)
    apply sep (E - a).minFac hq (rightInfo ha).1 (rightInfo hb).1
    change (E - a).minFac = (E - b).minFac at he
    have below {n : ℕ} (hn : n ∈ C) : n ≤ E :=
      (Finset.mem_Icc.mp (hwin hn)).2.trans (Nat.div_le_self ..)
    have h₁ := (Nat.modEq_iff_dvd' (below (rightInfo ha).1)).mpr (Nat.minFac_dvd (E - a))
    have h₂ := (Nat.modEq_iff_dvd' (below (rightInfo hb).1)).mpr
      (he ▸ Nat.minFac_dvd (E - b) : (E - a).minFac ∣ E - b)
    exact h₁.trans h₂.symm
  let K := P ∩ R
  have paired : AdmitsMatching K edge := by
    have exL (q : K) : ∃ a ∈ L, a.minFac = q :=
      Finset.mem_image.mp (Finset.mem_inter.mp q.2).1
    have exU (q : K) : ∃ b ∈ U, (E - b).minFac = q :=
      Finset.mem_image.mp (Finset.mem_inter.mp q.2).2
    choose f hf qf using exL
    choose g hg qg using exU
    have apart (p q : K) : f p ≠ g q :=
      fun he => (leftInfo (hf p)).2 (he ▸ (rightInfo (hg q)).2.1)
    refine ⟨f, g, ?_, ?_, ?_, apart⟩
    · intro q
      exact allowed q _ (leftInfo (hf q)).1 _ (rightInfo (hg q)).1 (apart q q)
        ⟨qf q, (leftInfo (hf q)).2⟩ ⟨qg q, (rightInfo (hg q)).2.2⟩
    · intro p q he
      exact Subtype.ext ((qf p).symm.trans ((congrArg Nat.minFac he).trans (qf q)))
    · intro p q he
      exact Subtype.ext ((qg p).symm.trans ((congrArg (fun b => (E - b).minFac) he).trans (qg q)))
  have hdouble := cap K (Finset.inter_subset_left.trans hP) paired
  have hsingle := Finset.card_le_card (Finset.union_subset hP hR)
  have hsrc := Finset.card_union_add_card_inter P R
  have hsplit := Finset.card_sdiff_add_card_inter (upperCharges E C) L
  rw [Finset.inter_comm] at hsplit
  have hbal := tile_balance hA C hwin
  change U.card + (L ∩ upperCharges E C).card = _ at hsplit
  change _ + L.card + _ = _ at hbal
  change _ + K.card = _ at hsrc
  lia

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
