module

public import ExactSpecies.PvenDefinitions
public import Goldbach.Research.PairedContinuation.GroupedCreditAdmission

@[expose] public section

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open ExactFlickerTheorem.ExactSpecies.PvenDefinitions
open ExactFlickerTheorem.Topologies.Domains.PvenDomains

noncomputable section

/-- Reciprocal clipping expressed at the physical product, with its original cofactor rail. -/
theorem grouped_owned_window_membership {L U p k : ℕ} (S : Finset ℕ) (hp : 0 < p) :
    k ∈ groupedOwnedCofactorWindow L U p S ↔
      p ≤ k ∧ L ≤ p * k ∧ p * k ≤ U ∧ k % 12 ∈ S ∧ (p * k).minFac = p := by
  have hlo : (L + p - 1) / p ≤ k ↔ L ≤ p * k :=
    (Nat.le_mul_iff_le_right hp).symm
  have hhi : k ≤ U / p ↔ p * k ≤ U := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm]
  simp only [groupedOwnedCofactorWindow, Finset.mem_filter, Finset.mem_Icc,
    groupedCofactorLower, max_le_iff, hlo, hhi]
  tauto

/-- The native owner coordinate is the least prime factor on every composite interval. -/
theorem native_owned_interval_membership (L U p n : ℕ) :
    n ∈ (disjointOwnedCompositePven U p).filter (fun n => L ≤ n) ↔
      2 ≤ n ∧ L ≤ n ∧ n ≤ U ∧ p < n ∧ n.minFac = p := by
  simp only [disjointOwnedCompositePven, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hn2, hnU⟩, hpn, hy⟩, hLn⟩
    have hmin := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).1
    exact ⟨hn2, hLn, hnU, hpn, hmin.symm.trans hy⟩
  · rintro ⟨hn2, hLn, hnU, hpn, hmin⟩
    have hy := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).1
    exact ⟨⟨⟨hn2, hnU⟩, hpn, hy.trans hmin⟩, hLn⟩

/-- A native composite owner supplies its unrestricted cofactor above the square onset. -/
theorem native_owned_cofactor_data {U p n : ℕ} (hp : p.Prime)
    (hn : n ∈ disjointOwnedCompositePven U p) :
    p ≤ n / p ∧ p * (n / p) = n ∧ n.minFac = p := by
  obtain ⟨hnI, hpn, hy⟩ := Finset.mem_filter.mp hn
  have hn2 := (Finset.mem_Icc.mp hnI).1
  have hmin : n.minFac = p :=
    (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).1.symm.trans hy
  have hcomp : ¬ n.Prime := by
    intro hprime
    have heq : p = n := hmin.symm.trans hprime.minFac_eq
    exact (ne_of_lt hpn) heq
  have hsq : p * p ≤ n := by
    simpa only [hmin, sq] using Nat.minFac_sq_le_self (show 0 < n by linarith) hcomp
  have hd : p ∣ n := hmin ▸ Nat.minFac_dvd n
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hd
  refine ⟨?_, hmul, hmin⟩
  exact (Nat.le_div_iff_mul_le hp.pos).mpr hsq

/-- Multiplication transports the whole owned cofactor carrier to the native physical layer. -/
theorem grouped_owned_window_native_image {L U p : ℕ} (hp : p.Prime) (S : Finset ℕ) :
    (groupedOwnedCofactorWindow L U p S).image (fun k => p * k) =
      (disjointOwnedCompositePven U p).filter
        (fun n => L ≤ n ∧ (n / p) % 12 ∈ S) := by
  ext n
  constructor
  · intro hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hpk, hL, hU, hS, hmin⟩ := (grouped_owned_window_membership S hp.pos).mp hk
    have hn2 : 2 ≤ p * k := by nlinarith [hp.two_le]
    have hpn : p < p * k := by nlinarith [hp.two_le]
    have hy := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).1.trans hmin
    refine Finset.mem_filter.mpr ⟨?_, hL, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hU⟩, hpn, hy⟩
    · simpa only [Nat.mul_div_right _ hp.pos] using hS
  · intro hn
    obtain ⟨hnOwn, hL, hS⟩ := Finset.mem_filter.mp hn
    obtain ⟨hk, hmul, hmin⟩ := native_owned_cofactor_data hp hnOwn
    obtain ⟨hnI, _, _⟩ := Finset.mem_filter.mp hnOwn
    have hU := (Finset.mem_Icc.mp hnI).2
    refine Finset.mem_image.mpr ⟨n / p, ?_, hmul⟩
    apply (grouped_owned_window_membership S hp.pos).mpr
    exact ⟨hk, hmul.symm ▸ hL, hmul.symm ▸ hU, hS, hmul.symm ▸ hmin⟩

/-- With all twelve residue rails, the image is exactly the requested native interval. -/
theorem grouped_owned_full_rails_native_image {L U p : ℕ} (hp : p.Prime) :
    (groupedOwnedCofactorWindow L U p (Finset.range 12)).image (fun k => p * k) =
      (disjointOwnedCompositePven U p).filter (fun n => L ≤ n) := by
  rw [grouped_owned_window_native_image hp]
  apply Finset.filter_congr
  intro n _
  have hmod : (n / p) % 12 < 12 := Nat.mod_lt _ (by norm_num)
  simp only [Finset.mem_range, hmod, and_true]

/-- Positive scaling is injective on the complete cofactor domain. -/
theorem grouped_owned_product_injective {p : ℕ} (hp : 0 < p) :
    Function.Injective (fun k : ℕ => p * k) := by
  intro k j h
  exact Nat.mul_left_cancel hp h

/-- Native physical ownership and grouped cofactor ownership have the same cardinality. -/
theorem grouped_owned_native_card {L U p : ℕ} (hp : p.Prime) (S : Finset ℕ) :
    (groupedOwnedCofactorWindow L U p S).card =
      ((disjointOwnedCompositePven U p).filter
        (fun n => L ≤ n ∧ (n / p) % 12 ∈ S)).card := by
  rw [← grouped_owned_window_native_image hp S]
  exact (Finset.card_image_of_injective _ (grouped_owned_product_injective hp.pos)).symm

theorem grouped_owned_full_rails_native_card {L U p : ℕ} (hp : p.Prime) :
    (groupedOwnedCofactorWindow L U p (Finset.range 12)).card =
      ((disjointOwnedCompositePven U p).filter (fun n => L ≤ n)).card := by
  rw [← grouped_owned_full_rails_native_image hp]
  exact (Finset.card_image_of_injective _ (grouped_owned_product_injective hp.pos)).symm

/-- The interval equality is realized by an actual bijection of physical coordinates. -/
theorem grouped_owned_full_rails_native_bijection {L U p : ℕ} (hp : p.Prime) :
    Set.BijOn (fun k => p * k)
      (↑(groupedOwnedCofactorWindow L U p (Finset.range 12)) : Set ℕ)
      (↑((disjointOwnedCompositePven U p).filter (fun n => L ≤ n)) : Set ℕ) := by
  have himage := grouped_owned_full_rails_native_image (L := L) (U := U) hp
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    change p * k ∈ (disjointOwnedCompositePven U p).filter (fun n => L ≤ n)
    rw [← himage]
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  · intro k _ j _ h
    exact grouped_owned_product_injective hp.pos h
  · intro n hn
    change n ∈ (disjointOwnedCompositePven U p).filter (fun n => L ≤ n) at hn
    rw [← himage] at hn
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hn
    exact ⟨k, hk, heq⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
