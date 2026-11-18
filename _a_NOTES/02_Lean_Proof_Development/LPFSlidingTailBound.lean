module

public import Mathlib
public import LPFPhysicalDiscrepancy

@[expose] public section

open scoped BigOperators
open Classical
open UnitProgression

namespace FiveUP

/-!
# The Direct Sliding Certificate

This module implements the exact integer existence certificate for a sliding
window. Rather than bounding a signed real-valued discrepancy against an ideal
continuous mass, this evaluates the strict integer topological identity:
  S_final ≥ S_z - ∑_{p > z} Z_p(E, W)

Because the physical hits of p inside the window W are strictly bounded
by the geometric Z-ray capacity within that window, we bypass fractional weights
entirely. If the exact integer survivor reserve at cutoff z strictly exceeds
the remaining Z-ray capacity, a Goldbach pair unconditionally exists in W.
-/

/-- Candidate offsets within a radius L from the midpoint M. -/
def slidingWindow (L : ℕ) : Finset ℕ :=
  Finset.Icc 0 L

/-- The exact geometric maximum number of ray intercepts inside the sliding window. -/
noncomputable def slidingZRayCapacity (M L p : ℕ) : ℕ :=
  (Finset.Icc ((M - L) / p) (M / p)).card + (Finset.Icc (M / p) ((M + L) / p)).card

/--
The core topological inequality: The number of raw divisibility hits
inside ANY candidate set bounded by L is strictly capped by the Z-ray capacity.
-/
lemma window_raw_hits_bound (M L p : ℕ) (_hp : 0 < p) {S : Finset ℕ} (hS : S ⊆ slidingWindow L) (hL : L ≤ M) :
    (S.filter (fun R => p ∣ M - R ∨ p ∣ M + R)).card ≤ slidingZRayCapacity M L p := by
  let S1 := S.filter (fun R => p ∣ M - R)
  let S2 := S.filter (fun R => p ∣ M + R)
  have h_sub : S.filter (fun R => p ∣ M - R ∨ p ∣ M + R) ⊆ S1 ∪ S2 := by
    intro R hR
    rcases Finset.mem_filter.mp hR with ⟨hRs, h_or⟩
    rcases h_or with h1 | h2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hRs, h1⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hRs, h2⟩))

  have h_card_le : (S.filter (fun R => p ∣ M - R ∨ p ∣ M + R)).card ≤ S1.card + S2.card := by
    calc
      (S.filter (fun R => p ∣ M - R ∨ p ∣ M + R)).card ≤ (S1 ∪ S2).card := Finset.card_le_card h_sub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2

  -- Bound S1 (Lower Endpoint Intercepts)
  let g1 : ℕ → ℕ := fun R => (M - R) / p
  have h_g1_inj : Set.InjOn g1 S1 := by
    intro R1 hR1 R2 hR2 h_eq
    have hdvd1 := (Finset.mem_filter.mp hR1).2
    have hdvd2 := (Finset.mem_filter.mp hR2).2
    dsimp [g1] at h_eq
    have h_mul : p * ((M - R1) / p) = p * ((M - R2) / p) := congrArg (fun x => p * x) h_eq
    rw [Nat.mul_div_cancel' hdvd1, Nat.mul_div_cancel' hdvd2] at h_mul
    have h1_le : R1 ≤ M := by
      have : R1 ≤ L := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hR1).1)).2
      omega
    have h2_le : R2 ≤ M := by
      have : R2 ≤ L := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hR2).1)).2
      omega
    omega
  have h_g1_maps : S1.image g1 ⊆ Finset.Icc ((M - L) / p) (M / p) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨R, hR, rfl⟩
    have hR_S := (Finset.mem_filter.mp hR).1
    have hR_le_L : R ≤ L := (Finset.mem_Icc.mp (hS hR_S)).2
    rw [Finset.mem_Icc]
    constructor
    · apply Nat.div_le_div_right
      omega
    · apply Nat.div_le_div_right
      omega
  have h_S1_card : S1.card ≤ (Finset.Icc ((M - L) / p) (M / p)).card := by
    calc
      S1.card = (S1.image g1).card := (Finset.card_image_of_injOn h_g1_inj).symm
      _ ≤ (Finset.Icc ((M - L) / p) (M / p)).card := Finset.card_le_card h_g1_maps

  -- Bound S2 (Upper Endpoint Intercepts)
  let g2 : ℕ → ℕ := fun R => (M + R) / p
  have h_g2_inj : Set.InjOn g2 S2 := by
    intro R1 hR1 R2 hR2 h_eq
    have hdvd1 := (Finset.mem_filter.mp hR1).2
    have hdvd2 := (Finset.mem_filter.mp hR2).2
    dsimp [g2] at h_eq
    have h_mul : p * ((M + R1) / p) = p * ((M + R2) / p) := congrArg (fun x => p * x) h_eq
    rw [Nat.mul_div_cancel' hdvd1, Nat.mul_div_cancel' hdvd2] at h_mul
    omega
  have h_g2_maps : S2.image g2 ⊆ Finset.Icc (M / p) ((M + L) / p) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨R, hR, rfl⟩
    have hR_S := (Finset.mem_filter.mp hR).1
    have hR_le_L : R ≤ L := (Finset.mem_Icc.mp (hS hR_S)).2
    rw [Finset.mem_Icc]
    constructor
    · apply Nat.div_le_div_right
      omega
    · apply Nat.div_le_div_right
      omega
  have h_S2_card : S2.card ≤ (Finset.Icc (M / p) ((M + L) / p)).card := by
    calc
      S2.card = (S2.image g2).card := (Finset.card_image_of_injOn h_g2_inj).symm
      _ ≤ (Finset.Icc (M / p) ((M + L) / p)).card := Finset.card_le_card h_g2_maps

  -- Combine
  unfold slidingZRayCapacity
  omega

/-- The prefix survivor reserve S_z: candidates in the window surviving all primes ≤ z. -/
noncomputable def prefixSurvivors (M L z : ℕ) : Finset ℕ :=
  (slidingWindow L ∩ goldbachOffsetSpace M).filter (fun R =>
    ∀ p ∈ primeGenerators M, p ≤ z →
      ¬ PairedObstructs p R (GoldbachL M) (GoldbachU M))

/-- The geometric tail capacity T_z for the specific window L. -/
noncomputable def slidingTailCapacity (M L z : ℕ) : ℕ :=
  ∑ p ∈ (primeGenerators M).filter (fun p => z < p), slidingZRayCapacity M L p

/-- If an offset survives the prefix but fails eventually, it must be hit by a prime > z. -/
lemma prefix_survivor_hit_in_tail (M L z R : ℕ)
    (hR_pref : R ∈ prefixSurvivors M L z)
    (hR_not_goldbach : R ∉ goldbachZeroMultiplicitySet M) :
    ∃ p ∈ (primeGenerators M).filter (fun p => z < p), p ∣ M - R ∨ p ∣ M + R := by
  have hR_space : R ∈ goldbachOffsetSpace M := by
    have h := (Finset.mem_filter.mp hR_pref).1
    exact (Finset.mem_inter.mp h).2
  have h_obs : ∃ p ∈ primeGenerators M, PairedObstructs p R (GoldbachL M) (GoldbachU M) := by
    by_contra h_no_obs
    apply hR_not_goldbach
    apply Finset.mem_filter.mpr
    refine ⟨hR_space, ?_⟩
    unfold goldbachObstructionMultiplicity
    apply Finset.card_eq_zero.mpr
    ext p
    constructor
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hp_gen, hp_obs⟩
      exact False.elim (h_no_obs ⟨p, hp_gen, hp_obs⟩)
    · intro hp
      simp at hp
  rcases h_obs with ⟨p, hp_gen, hp_obs⟩
  have hp_gt : z < p := by
    by_contra h_le
    have h_le_z : p ≤ z := by omega
    have h_no_obs_z := (Finset.mem_filter.mp hR_pref).2 p hp_gen h_le_z
    exact h_no_obs_z hp_obs
  refine ⟨p, Finset.mem_filter.mpr ⟨hp_gen, hp_gt⟩, ?_⟩
  change EndpointObstructs p (M - R) ∨ EndpointObstructs p (M + R) at hp_obs
  rcases hp_obs with hl | hr
  · exact Or.inl hl.2.1
  · exact Or.inr hr.2.1

/-- The exact bounds ledger replacing the entire continuous real-valued integral. -/
lemma card_failed_survivors_le_tailCapacity (M L z : ℕ) (hL : L ≤ M) :
    ((prefixSurvivors M L z) \ goldbachZeroMultiplicitySet M).card ≤ slidingTailCapacity M L z := by
  let bad := (prefixSurvivors M L z) \ goldbachZeroMultiplicitySet M
  have h_bad_subset : bad ⊆ ((primeGenerators M).filter (fun p => z < p)).biUnion
      (fun p => (prefixSurvivors M L z).filter (fun R => p ∣ M - R ∨ p ∣ M + R)) := by
    intro R hR
    have hR_pref := (Finset.mem_sdiff.mp hR).1
    have hR_not_g := (Finset.mem_sdiff.mp hR).2
    rcases prefix_survivor_hit_in_tail M L z R hR_pref hR_not_g with ⟨p, hp_tail, h_div⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨p, hp_tail, Finset.mem_filter.mpr ⟨hR_pref, h_div⟩⟩
  calc
    bad.card ≤ (((primeGenerators M).filter (fun p => z < p)).biUnion
      (fun p => (prefixSurvivors M L z).filter (fun R => p ∣ M - R ∨ p ∣ M + R))).card := Finset.card_le_card h_bad_subset
    _ ≤ ∑ p ∈ (primeGenerators M).filter (fun p => z < p),
          ((prefixSurvivors M L z).filter (fun R => p ∣ M - R ∨ p ∣ M + R)).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ (primeGenerators M).filter (fun p => z < p), slidingZRayCapacity M L p := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_gen := (Finset.mem_filter.mp hp).1
          have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_gen).2
          have hp_pos : 0 < p := hp_prime.pos
          have h_sub : prefixSurvivors M L z ⊆ slidingWindow L := by
            intro R hR
            have h_inter := (Finset.mem_filter.mp hR).1
            exact (Finset.mem_inter.mp h_inter).1
          exact window_raw_hits_bound M L p hp_pos h_sub hL

/--
The Direct Sliding Certificate:
If the prefix survivor reserve exceeds the tail capacity inside the window,
a Goldbach pair is mathematically guaranteed.
-/
theorem goldbach_verified_of_sliding_direct_certificate (M L z : ℕ) (hM : 3 ≤ M) (hL : L ≤ M)
    (h_cert : slidingTailCapacity M L z < (prefixSurvivors M L z).card) :
    0 < (goldbachSet M).card := by
  have h_bad_le := card_failed_survivors_le_tailCapacity M L z hL
  have h_split : (prefixSurvivors M L z).card =
      ((prefixSurvivors M L z) ∩ goldbachZeroMultiplicitySet M).card +
      ((prefixSurvivors M L z) \ goldbachZeroMultiplicitySet M).card := by
    exact (Finset.card_inter_add_card_sdiff _ _).symm
  have h_inter_pos : 0 < ((prefixSurvivors M L z) ∩ goldbachZeroMultiplicitySet M).card := by
    omega

  -- Bypass Finset.inter_subset_right to guarantee clean application
  have h_sub : (prefixSurvivors M L z) ∩ goldbachZeroMultiplicitySet M ⊆ goldbachZeroMultiplicitySet M := by
    intro x hx
    exact (Finset.mem_inter.mp hx).2

  have h_goldbach_pos : 0 < (goldbachZeroMultiplicitySet M).card := by
    calc
      0 < ((prefixSurvivors M L z) ∩ goldbachZeroMultiplicitySet M).card := h_inter_pos
      _ ≤ (goldbachZeroMultiplicitySet M).card := Finset.card_le_card h_sub

  rw [goldbachZeroMultiplicitySet_card_eq_goldbachSet_card M (by omega)] at h_goldbach_pos
  exact h_goldbach_pos

end FiveUP
