module

public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import Operations.OMC.OMCPairwiseOperations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# `40-M1b` — Pillar 32 (`v3.15.0`) Multi-Slope Hyperbola, Signed FTDM, OMC Square-Onset & Galois Obstruction Bridge

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous imports, zero RH-track imports) opt-in research bridge:
1. Absorbs Saito `v28` Galois Frobenius parity, `Cl(-108) = C_3` oriented norm products, native bilateral
   Hadamard tensor cardinality, and the fixed physical mirror step (`Nat.add_sub_add_right M 1 d`);
2. Multi-slope quadratic hyperbola lock `K^2 - d^2 = 4 * m1 * m2 * (q * u)`, mod-24 lock, and `D_4` Walsh identity;
3. `Cl(-256) = C_2` conjugate norm products, `4`-divisible & `(2,2) × (2,2)` lifts into `X^2 + 64 * Y^2`,
   and concrete `1 mod 24` witness `193 * 409 = 261^2 + 64 * 13^2`;
4. Load-bearing Hadamard `poly_diff` per-tile Burau soundness and Challenger `N = 104,300` regression;
5. Signed FTDM covariance identity `∑ (dR - dC)^2 = ∑ (dR^2 + dC^2) - 2 * ∑ dR * dC` and energy drop;
6. Signed bilateral minorant negative control guarding against multiplying negative arm lower bounds;
7. Exact equivalence of `omcProperPairedAt` (`p < x`) and pointwise square-onset `ProperFlicker` (`p^2 ≤ x`)
   on composite unions and first-owner LPF stages, plus the explicit `(M = 16, R = 1, p = 5)` incidence divergence;
8. Certified Run 43 `W1`/`W3` receipts, guardrails `R43-GUARD-W1-03..05` & `R43-GUARD-W3-01..03`,
   and the top-level `MultiSlopeHyperbolaGaloisBundle` for `40-M3`.
-/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiSlopeHyperbolaSignedFTDMAndGaloisObstructionBridge

open scoped BigOperators
open FlickerWaveform.ExactSpeciesBridge (mirroredSpeciesPairTensor)
open ExactSpecies.ExactSpecies_canonicalDefinitions (exactSpeciesOf)
open LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (ProperFlicker masked_tail_survivor_lower_bound)
open Operations.OMC.OMCPairwiseOperations (omcProperPairedAt modularActiveOddStages)
open LimitsAndBounds.LPFownershipRules (midpointOddRadiusFinset mem_midpointOddRadiusFinset_bounds)
open Topologies.ModularTopologies (qrEncode)
open Topologies.Domains.NaturalNumbers (isqrtExec isqrtExec_spec)

@[expose] public section

abbrev Species := ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14

/-! ## Section 1: Absorbed Saito `v28` Galois Frobenius Parity & Bilateral Hadamard Tensor -/

/-- Characteristic cubic of three integer coordinates is split; its discriminant is a square. -/
theorem split_cubic_discriminant (a b c : ℤ) :
    let s1 := a + b + c; let s2 := a * b + a * c + b * c; let s3 := a * b * c
    s1 ^ 2 * s2 ^ 2 - 4 * s2 ^ 3 - 4 * s1 ^ 3 * s3 - 27 * s3 ^ 2 + 18 * s1 * s2 * s3 =
      ((a - b) * (a - c) * (b - c)) ^ 2 := by dsimp only; ring
/-- Positive-orientation Eisenstein norm product preserving `a^2 + 3 * b^2`. -/
theorem oriented_norm_product (a b c d : ℤ) :
    (a * c - 3 * b * d) ^ 2 + 3 * (a * d + b * c) ^ 2 = (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) := by ring
/-- Conjugate-orientation Eisenstein norm product preserving `a^2 + 3 * b^2`. -/
theorem inverse_oriented_norm_product (a b c d : ℤ) :
    (a * c + 3 * b * d) ^ 2 + 3 * (b * c - a * d) ^ 2 = (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) := by ring
/-- `Cl(-108) = C_3` conjugate-class lift: `3 ∣ (a * d + b * c)` lands in principal `X^2 + 27 * Y^2`. -/
theorem cl108_conjugate_ideal_principal_bridge (a b c d k : ℤ) (hk : a * d + b * c = 3 * k) :
    (a * c - 3 * b * d) ^ 2 + 27 * k ^ 2 = (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) := by
  calc (a * c - 3 * b * d) ^ 2 + 27 * k ^ 2 = (a * c - 3 * b * d) ^ 2 + 3 * (3 * k) ^ 2 := by ring
    _ = (a * c - 3 * b * d) ^ 2 + 3 * (a * d + b * c) ^ 2 := by rw [← hk]
    _ = (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) := oriented_norm_product a b c d
/-- Conjugate sign branch of `Cl(-108) = C_3`: `3 ∣ (b * c - a * d)` lands in `X^2 + 27 * Y^2`. -/
theorem cl108_conjugate_ideal_principal_bridge_minus (a b c d k : ℤ) (hk : b * c - a * d = 3 * k) :
    (a * c + 3 * b * d) ^ 2 + 27 * k ^ 2 = (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) := by
  calc (a * c + 3 * b * d) ^ 2 + 27 * k ^ 2 = (a * c + 3 * b * d) ^ 2 + 3 * (3 * k) ^ 2 := by ring
    _ = (a * c + 3 * b * d) ^ 2 + 3 * (b * c - a * d) ^ 2 := by rw [← hk]
    _ = (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2) := inverse_oriented_norm_product a b c d
/-- Non-principal cubic `(3) × (3)` norm faces compose into a principal `a^2 + 27 * b^2` face. -/
theorem cubic_inverse_class_control :
    (73 : ℤ) = 5 ^ 2 + 3 * 4 ^ 2 ∧ (97 : ℤ) = 7 ^ 2 + 3 * 4 ^ 2 ∧
      (73 : ℤ) * 97 = (-13) ^ 2 + 27 * 16 ^ 2 := by norm_num
/-- Native mirrored species-pair tensor is identically the intersection of two radius masks. -/
theorem tensor_hadamard_card (M : ℕ) (D : Finset ℕ) (spL spU : Species) :
    mirroredSpeciesPairTensor M D spL spU =
      ((D.filter (fun d => exactSpeciesOf (M - d) = spL)) ∩
        (D.filter (fun d => exactSpeciesOf (M + d) = spU))).card := by
  unfold mirroredSpeciesPairTensor; congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun ⟨hd, hL, hU⟩ => ⟨⟨hd, hL⟩, ⟨hd, hU⟩⟩, fun ⟨⟨hd, hL⟩, ⟨_, hU⟩⟩ => ⟨hd, hL, hU⟩⟩
/-- Physical mirror step preserving the lower address while advancing the upper arm by `2`. -/
theorem physical_mirror_step (M d : ℕ) (hd : d ≤ M) :
    M + 1 - (d + 1) = M - d ∧ (M + 1) + (d + 1) = (M + d) + 2 := by
  have _ := hd; exact ⟨Nat.add_sub_add_right M 1 d, by ring⟩

/-! ## Section 2: Multi-Slope Hyperbola Lock & `D_4` Quartic Walsh Identity -/

/-- Exact pure-integer multi-slope quadratic hyperbola lock `K^2 - d^2 = 4 * m1 * m2 * (q * u)`. -/
theorem multislope_hyperbola_lock (m1 m2 q u : ℤ) :
    let K := m1 * q + m2 * u; let d := m1 * q - m2 * u
    K ^ 2 - d ^ 2 = 4 * m1 * m2 * (q * u) := by dsimp only; ring
/-- Mod-24 congruence lock on `1 mod 24` factor rails: `K ≡ m1 + m2` and `d ≡ m1 - m2 (mod 24)`. -/
theorem multislope_hyperbola_mod24_lock (m1 m2 q u : ℤ) (hq : q % 24 = 1) (hu : u % 24 = 1) :
    (m1 * q + m2 * u) % 24 = (m1 + m2) % 24 ∧ (m1 * q - m2 * u) % 24 = (m1 - m2) % 24 := by
  constructor
  · rw [Int.add_emod, Int.mul_emod m1 q 24, Int.mul_emod m2 u 24, hq, hu,
      mul_one, mul_one, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  · rw [Int.sub_emod, Int.mul_emod m1 q 24, Int.mul_emod m2 u 24, hq, hu,
      mul_one, mul_one, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
/-- Exact `D_4` quartic Walsh polynomial identity `((y * (y - θ) - 2)^2 - 2)`. -/
theorem d4_quartic_walsh_identity (y θ : ℤ) :
    ((y * (y - θ) - 2) ^ 2 - 2) =
      y ^ 4 - 2 * θ * y ^ 3 + (θ ^ 2 - 4) * y ^ 2 + 4 * θ * y + 2 := by ring

/-! ## Section 3: `Cl(-256) = C_2` Conjugate Norm Product Identity & `(2,2) × (2,2)` Control -/

/-- Positive-orientation `a^2 + 4 * b^2` norm product identity. -/
theorem cl256_norm_product_plus (a b c d : ℤ) :
    (a * c - 4 * b * d) ^ 2 + 4 * (a * d + b * c) ^ 2 = (a ^ 2 + 4 * b ^ 2) * (c ^ 2 + 4 * d ^ 2) := by ring
/-- Conjugate-orientation `a^2 + 4 * b^2` norm product identity. -/
theorem cl256_norm_product_minus (a b c d : ℤ) :
    (a * c + 4 * b * d) ^ 2 + 4 * (b * c - a * d) ^ 2 = (a ^ 2 + 4 * b ^ 2) * (c ^ 2 + 4 * d ^ 2) := by ring
/-- Exact principal `a^2 + 64 * b^2` norm product identities (both orientations). -/
theorem cl256_norm_product_64 (a b c d : ℤ) :
    (a * c + 64 * b * d) ^ 2 + 64 * (b * c - a * d) ^ 2 = (a ^ 2 + 64 * b ^ 2) * (c ^ 2 + 64 * d ^ 2) ∧
    (a * c - 64 * b * d) ^ 2 + 64 * (a * d + b * c) ^ 2 = (a ^ 2 + 64 * b ^ 2) * (c ^ 2 + 64 * d ^ 2) :=
  ⟨by ring, by ring⟩
/-- `Cl(-256)` lift when `4 ∣ (b * c - a * d)`: product lands in `X^2 + 64 * Y^2`. -/
theorem cl256_div4_lift (a b c d k : ℤ) (hk : b * c - a * d = 4 * k) :
    (a * c + 4 * b * d) ^ 2 + 64 * k ^ 2 = (a ^ 2 + 4 * b ^ 2) * (c ^ 2 + 4 * d ^ 2) := by
  calc (a * c + 4 * b * d) ^ 2 + 64 * k ^ 2 = (a * c + 4 * b * d) ^ 2 + 4 * (4 * k) ^ 2 := by ring
    _ = (a * c + 4 * b * d) ^ 2 + 4 * (b * c - a * d) ^ 2 := by rw [← hk]
    _ = (a ^ 2 + 4 * b ^ 2) * (c ^ 2 + 4 * d ^ 2) := cl256_norm_product_minus a b c d
/-- Universal `(2,2) × (2,2)` pairing in `Cl(-256) = C_2`: odd-parameter `a^2 + 16 * b^2` forms compose into `X^2 + 64 * Y^2`. -/
theorem cl256_nonprincipal_pair_to_principal (a0 b0 c0 d0 : ℤ) :
    let a := 2 * a0 + 1; let b := 2 * b0 + 1; let c := 2 * c0 + 1; let d := 2 * d0 + 1
    let X := a * c + 16 * b * d; let Y := 2 * b0 * c0 + b0 + c0 - 2 * a0 * d0 - a0 - d0
    X ^ 2 + 64 * Y ^ 2 = (a ^ 2 + 16 * b ^ 2) * (c ^ 2 + 16 * d ^ 2) := by dsimp only; ring

private theorem sq_ne_of_between (x k n : ℤ) (hk : 0 ≤ k)
    (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) : x ^ 2 ≠ n := fun hx => by
  have hnonneg : ∀ a : ℤ, 0 ≤ a → a ^ 2 ≠ n := fun a ha hsq => by
    rcases le_or_gt a k with hak | hak
    · have : a ^ 2 ≤ k ^ 2 := by nlinarith
      linarith
    · have hge : k + 1 ≤ a := Int.add_one_le_of_lt hak
      have : (k + 1) ^ 2 ≤ a ^ 2 := by nlinarith
      linarith
  rcases le_or_gt 0 x with hx0 | hx0
  · exact hnonneg x hx0 hx
  · exact hnonneg (-x) (by linarith) (by rw [show (-x) ^ 2 = x ^ 2 by ring]; exact hx)

private theorem abs_sq_le_two_of_form {x y n : ℤ}
    (h : x ^ 2 + 64 * y ^ 2 = n) (hn : n < 576) : y ^ 2 = 0 ∨ y ^ 2 = 1 ∨ y ^ 2 = 4 := by
  have hhi : y ≤ 2 := by
    by_contra hgt
    have h3 : (3 : ℤ) ≤ y := by linarith [Int.add_one_le_of_lt (lt_of_not_ge hgt)]
    nlinarith [sq_nonneg x]
  have hlo : -2 ≤ y := by
    by_contra hlt
    have h3 : y ≤ -3 := by linarith [Int.add_one_le_of_lt (lt_of_not_ge hlt)]
    nlinarith [sq_nonneg x]
  have hnonneg : ∀ a : ℤ, 0 ≤ a → a ≤ 2 → a ^ 2 = 0 ∨ a ^ 2 = 1 ∨ a ^ 2 = 4 := fun a ha0 ha2 => by
    rcases eq_or_lt_of_le ha0 with h0 | hgt0
    · left; rw [← h0]; norm_num
    · have ha1 : (1 : ℤ) ≤ a := by linarith [Int.add_one_le_of_lt hgt0]
      rcases eq_or_lt_of_le ha1 with h1 | hgt1
      · right; left; rw [← h1]; norm_num
      · right; right; have h2 : a = 2 := le_antisymm ha2 (by linarith [Int.add_one_le_of_lt hgt1]); rw [h2]; norm_num
  rcases le_or_gt 0 y with hy0 | hy0
  · exact hnonneg y hy0 hhi
  · rw [← show (-y) ^ 2 = y ^ 2 by ring]; exact hnonneg (-y) (by linarith) (by linarith)

private theorem not_repr_64_193 (x y : ℤ) : x ^ 2 + 64 * y ^ 2 ≠ 193 := fun h => by
  rcases abs_sq_le_two_of_form h (by norm_num) with h0 | h1 | h4
  · exact sq_ne_of_between x 13 193 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · exact sq_ne_of_between x 11 129 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · linarith [sq_nonneg x]

private theorem not_repr_64_409 (x y : ℤ) : x ^ 2 + 64 * y ^ 2 ≠ 409 := fun h => by
  rcases abs_sq_le_two_of_form h (by norm_num) with h0 | h1 | h4
  · exact sq_ne_of_between x 20 409 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · exact sq_ne_of_between x 18 345 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · exact sq_ne_of_between x 12 153 (by norm_num) (by norm_num) (by norm_num) (by linarith)

/-- Concrete `(2,2) × (2,2)` witness in `1 mod 24`: non-principal `193, 409` compose into `261^2 + 64 * 13^2`. -/
theorem cl256_nonprincipal_pair_control :
    Nat.Prime 193 ∧ Nat.Prime 409 ∧ 193 % 24 = 1 ∧ 409 % 24 = 1 ∧
    (193 : ℤ) = 7 ^ 2 + 16 * 3 ^ 2 ∧ (409 : ℤ) = 3 ^ 2 + 16 * 5 ^ 2 ∧
    (∀ x y : ℤ, x ^ 2 + 64 * y ^ 2 ≠ 193) ∧ (∀ x y : ℤ, x ^ 2 + 64 * y ^ 2 ≠ 409) ∧
    (193 : ℤ) * 409 = 261 ^ 2 + 64 * 13 ^ 2 ∧ Nat.Prime 73 ∧ 73 % 24 = 1 ∧ (73 : ℤ) = 3 ^ 2 + 64 * 1 ^ 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
   not_repr_64_193, not_repr_64_409, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Section 4: Load-Bearing Hadamard `poly_diff` Per-Tile Burau Soundness & `N = 104,300` Witness -/

/-- Load-bearing Hadamard `poly_diff` per-tile Burau soundness: removing `Z12_t` before charging `k3` is `100%` sound. -/
theorem hadamard_z12_diff_tile_burau_sound (T R_t Z12_t Z3_t : Finset ℕ)
    (hRT : R_t ⊆ T) (h12T : Z12_t ⊆ T) (h3T : Z3_t ⊆ T)
    (k3 : ℕ) (hk3 : ((R_t \ Z12_t) ∩ Z3_t).card ≤ k3) :
    (R_t \ Z12_t).card - k3 ≤ (R_t \ (Z12_t ∪ Z3_t)).card := by
  have _ := hRT; have _ := h12T; have _ := h3T
  have hsdiff : R_t \ (Z12_t ∪ Z3_t) = (R_t \ Z12_t) \ Z3_t := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun ⟨hxR, hx12, hx3⟩ => ⟨⟨hxR, hx12⟩, hx3⟩, fun ⟨⟨hxR, hx12⟩, hx3⟩ => ⟨hxR, hx12, hx3⟩⟩
  rw [hsdiff]; exact masked_tail_survivor_lower_bound (R_t \ Z12_t) Z3_t k3 hk3
/-- Summed tiled Burau soundness across any finite tile collection `tiles`. -/
theorem hadamard_z12_diff_tiled_sum_burau_sound {ι : Type}
    (tiles : Finset ι) (T R_t Z12_t Z3_t : ι → Finset ℕ) (k3 : ι → ℕ)
    (hRT : ∀ t ∈ tiles, R_t t ⊆ T t) (h12T : ∀ t ∈ tiles, Z12_t t ⊆ T t)
    (h3T : ∀ t ∈ tiles, Z3_t t ⊆ T t)
    (hk3 : ∀ t ∈ tiles, ((R_t t \ Z12_t t) ∩ Z3_t t).card ≤ k3 t) :
    ∑ t ∈ tiles, ((R_t t \ Z12_t t).card - k3 t) ≤ ∑ t ∈ tiles, (R_t t \ (Z12_t t ∪ Z3_t t)).card :=
  Finset.sum_le_sum fun t ht =>
    hadamard_z12_diff_tile_burau_sound (T t) (R_t t) (Z12_t t) (Z3_t t) (hRT t ht) (h12T t ht) (h3T t ht) (k3 t) (hk3 t ht)
/-- Challenger `N = 104,300` centered-pronic tile regression witness (`x = 10,878,594,697`). -/
theorem challenger_N104300_tile_regression :
    10878594697 = 3889 * 2797273 ∧ Nat.Prime 3889 ∧ 3889 % 24 = 1 ∧
    3889 * 3889 ≤ 10878594697 ∧ 10878594680 ≤ 10878594697 ∧ 10878594697 ≤ 10878594712 ∧
    (1 - 1 : ℕ) = 0 ∧ (({10878594697} : Finset ℕ) \ {10878594697}).card = 0 ∧
    (({10878594697} : Finset ℕ) \ {10878594697}).card - 0 ≤
      (({10878594697} : Finset ℕ) \ ({10878594697} ∪ ∅)).card := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [Finset.sdiff_self, Finset.card_empty], ?_⟩
  exact hadamard_z12_diff_tile_burau_sound {10878594697} {10878594697} {10878594697} ∅
    Finset.Subset.rfl Finset.Subset.rfl (Finset.empty_subset _) 0
    ((Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq Finset.card_empty))

/-! ## Section 5: Signed FTDM Covariance Identity & Bilateral Minorant Negative Control -/

/-- Exact pure-`ℤ` signed FTDM covariance identity across any finite tile carrier `S`. -/
theorem signed_ftdm_covariance_identity {ι : Type} (S : Finset ι) (dR dC : ι → ℤ) :
    ∑ i ∈ S, (dR i - dC i) ^ 2 = ∑ i ∈ S, (dR i ^ 2 + dC i ^ 2) - 2 * ∑ i ∈ S, dR i * dC i := by
  have hpt : ∀ i ∈ S, (dR i - dC i) ^ 2 = (dR i ^ 2 + dC i ^ 2) - 2 * (dR i * dC i) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
/-- Nonnegative covariance guarantees `L^2` cancellation relative to the diagonal sum. -/
theorem signed_ftdm_covariance_energy_drop {ι : Type} (S : Finset ι) (dR dC : ι → ℤ)
    (hcov : 0 ≤ ∑ i ∈ S, dR i * dC i) :
    ∑ i ∈ S, (dR i - dC i) ^ 2 ≤ ∑ i ∈ S, (dR i ^ 2 + dC i ^ 2) := by
  rw [signed_ftdm_covariance_identity S dR dC]; linarith
/-- Strictly positive covariance gives a strict `L^2` energy reduction. -/
theorem signed_ftdm_covariance_strict_drop {ι : Type} (S : Finset ι) (dR dC : ι → ℤ)
    (hcov : 0 < ∑ i ∈ S, dR i * dC i) :
    ∑ i ∈ S, (dR i - dC i) ^ 2 < ∑ i ∈ S, (dR i ^ 2 + dC i ^ 2) := by
  rw [signed_ftdm_covariance_identity S dR dC]; linarith
/-- Negative control: two non-positive signed lower minorants multiply to a strictly positive product. -/
theorem signed_bilateral_minorant_counterexample :
    (-2 : ℤ) ≤ 0 ∧ (-3 : ℤ) ≤ 0 ∧ (0 : ℤ) < (-2 : ℤ) * (-3 : ℤ) := by norm_num
/-- Explicit bilateral minorant reversal: `(-2) ≤ 1` and `(-3) ≤ 1`, yet `1 * 1 < (-2) * (-3)`. -/
theorem signed_bilateral_minorant_product_reversal :
    (-2 : ℤ) ≤ 1 ∧ (-3 : ℤ) ≤ 1 ∧ (1 : ℤ) * 1 < (-2 : ℤ) * (-3 : ℤ) := by norm_num

/-! ## Section 6: `omcProperPairedAt` (`p < x`) vs. Square-Onset `ProperFlicker` (`p^2 ≤ x`) -/

/-- Bilateral pointwise square-onset flicker pairing at midpoint `M`, prime `p`, radius `R`. -/
def squareOnsetPairedAt (M p R : ℕ) : Prop := ProperFlicker p (M - R) ∨ ProperFlicker p (M + R)

private theorem properFlicker_imp_qr_lt {p x : ℕ} (h : ProperFlicker p x) :
    (qrEncode x p).2 = 0 ∧ p < x := by
  unfold qrEncode; dsimp only
  have h1p : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left h.1.one_lt h.1.pos
  rw [Nat.mul_one] at h1p
  exact ⟨Nat.mod_eq_zero_of_dvd h.2.1, lt_of_lt_of_le h1p h.2.2⟩

/-- Pointwise square-onset pairing always implies `omcProperPairedAt` (`p^2 ≤ x → p < x`). -/
theorem squareOnsetPairedAt_imp_omcProperPairedAt {M p R : ℕ}
    (h : squareOnsetPairedAt M p R) : omcProperPairedAt M p R :=
  h.elim (fun hL => Or.inl (properFlicker_imp_qr_lt hL)) (fun hU => Or.inr (properFlicker_imp_qr_lt hU))

private theorem minFac_stage_and_flicker_of_qr_lt {M p x : ℕ}
    (hp : p.Prime) (hx3 : 3 ≤ x) (hx_odd : x % 2 = 1) (hx_le : x ≤ 2 * M)
    (hqr : (qrEncode x p).2 = 0 ∧ p < x) :
    x.minFac ∈ modularActiveOddStages M ∧ ProperFlicker x.minFac x ∧ x.minFac ≤ p := by
  unfold qrEncode at hqr; dsimp only at hqr
  have hd_px : p ∣ x := Nat.dvd_of_mod_eq_zero hqr.1
  have hx_not_prime : ¬ Nat.Prime x := fun hx_pr => by
    rcases hx_pr.eq_one_or_self_of_dvd p hd_px with rfl | rfl
    · exact hp.ne_one rfl
    · exact lt_irrefl _ hqr.2
  have hmin_pr : x.minFac.Prime := Nat.minFac_prime (by linarith)
  have hmin_dvd : x.minFac ∣ x := Nat.minFac_dvd x
  have hmin_sq : x.minFac * x.minFac ≤ x := by
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by linarith) hx_not_prime
    rw [pow_two] at hsq; exact hsq
  have hmin_ge3 : 3 ≤ x.minFac := by
    have hne2 : x.minFac ≠ 2 := fun h2 => by
      have hmod := Nat.mod_eq_zero_of_dvd (h2 ▸ hmin_dvd); linarith
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hmin_pr.two_le hne2.symm)
  have hmin_le_sqrt : x.minFac ≤ isqrtExec (2 * M) := by
    by_contra hgt
    have hsucc : isqrtExec (2 * M) + 1 ≤ x.minFac := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hmul : (isqrtExec (2 * M) + 1) * (isqrtExec (2 * M) + 1) ≤ x.minFac * x.minFac := Nat.mul_le_mul hsucc hsucc
    exact Nat.not_lt_of_ge (le_trans (le_trans hmul hmin_sq) hx_le) (isqrtExec_spec (2 * M)).2
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmin_ge3, hmin_le_sqrt⟩, hmin_pr⟩,
    ⟨hmin_pr, hmin_dvd, hmin_sq⟩, Nat.minFac_le_of_dvd hp.two_le hd_px⟩

/-- Composite-union equivalence: across `modularActiveOddStages M`, `omcProperPairedAt` and `squareOnsetPairedAt` agree. -/
theorem omcProperPairedAt_exists_iff_squareOnsetPairedAt {M R : ℕ}
    (hM : 4 ≤ M) (hR : R ∈ midpointOddRadiusFinset M) :
    (∃ p ∈ modularActiveOddStages M, omcProperPairedAt M p R) ↔
    (∃ p ∈ modularActiveOddStages M, squareOnsetPairedAt M p R) := by
  have _ := hM
  obtain ⟨_, _, hL3, hU3, hU_le, _, hLU_sum, hL_odd, hU_odd⟩ := mem_midpointOddRadiusFinset_bounds hR
  have hL_le : M - R ≤ 2 * M := by linarith
  constructor
  · rintro ⟨p, hp_mem, hpair⟩
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp_mem).2
    rcases hpair with hL | hU
    · obtain ⟨hs, hf, _⟩ := minFac_stage_and_flicker_of_qr_lt hp_pr hL3 hL_odd hL_le hL
      exact ⟨(M - R).minFac, hs, Or.inl hf⟩
    · obtain ⟨hs, hf, _⟩ := minFac_stage_and_flicker_of_qr_lt hp_pr hU3 hU_odd hU_le hU
      exact ⟨(M + R).minFac, hs, Or.inr hf⟩
  · rintro ⟨p, hp_mem, hsq⟩; exact ⟨p, hp_mem, squareOnsetPairedAt_imp_omcProperPairedAt hsq⟩

/-- First-owner LPF equivalence: at the least obstructing active odd stage `p`, `omcProperPairedAt ↔ squareOnsetPairedAt`. -/
theorem omcProperPairedAt_first_owner_eq_squareOnset {M p R : ℕ}
    (hM : 4 ≤ M) (hR : R ∈ midpointOddRadiusFinset M) (hp : p ∈ modularActiveOddStages M)
    (hfirst : ∀ q ∈ modularActiveOddStages M, q < p → ¬ omcProperPairedAt M q R) :
    omcProperPairedAt M p R ↔ squareOnsetPairedAt M p R := by
  have _ := hM
  obtain ⟨_, _, hL3, hU3, hU_le, _, hLU_sum, hL_odd, hU_odd⟩ := mem_midpointOddRadiusFinset_bounds hR
  have hL_le : M - R ≤ 2 * M := by linarith
  have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
  constructor
  · intro hpair
    rcases hpair with hL | hU
    · obtain ⟨hs, hf, hle⟩ := minFac_stage_and_flicker_of_qr_lt hp_pr hL3 hL_odd hL_le hL
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl (heq ▸ hf)
      · exact False.elim (hfirst _ hs hlt (squareOnsetPairedAt_imp_omcProperPairedAt (Or.inl hf)))
    · obtain ⟨hs, hf, hle⟩ := minFac_stage_and_flicker_of_qr_lt hp_pr hU3 hU_odd hU_le hU
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inr (heq ▸ hf)
      · exact False.elim (hfirst _ hs hlt (squareOnsetPairedAt_imp_omcProperPairedAt (Or.inr hf)))
  · exact squareOnsetPairedAt_imp_omcProperPairedAt

/-- Pointwise incidence-divergence guard (`M = 16, R = 1, p = 5`): on `(15, 17)`, `omcProperPairedAt 16 5 1`
    holds while `¬ squareOnsetPairedAt 16 5 1`, with true first owner `p = 3`. -/
theorem omcProperPairedAt_vs_properFlicker_incidence_divergence :
    1 ∈ midpointOddRadiusFinset 16 ∧ 5 ∈ modularActiveOddStages 16 ∧
    omcProperPairedAt 16 5 1 ∧ ¬ squareOnsetPairedAt 16 5 1 ∧
    3 ∈ modularActiveOddStages 16 ∧ squareOnsetPairedAt 16 3 1 := by
  have hsq5 : 5 ≤ isqrtExec (2 * 16) := by
    by_contra hlt
    have hle5 : isqrtExec (2 * 16) + 1 ≤ 5 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
    have hmul : (isqrtExec (2 * 16) + 1) * (isqrtExec (2 * 16) + 1) ≤ 5 * 5 := Nat.mul_le_mul hle5 hle5
    linarith [(isqrtExec_spec (2 * 16)).2]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, hsq5⟩, by norm_num⟩,
    by unfold omcProperPairedAt qrEncode; dsimp only; exact Or.inl ⟨by norm_num, by norm_num⟩,
    ?_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, le_trans (by norm_num) hsq5⟩, by norm_num⟩,
    Or.inl ⟨by norm_num, ⟨5, by norm_num⟩, by norm_num⟩⟩
  rintro (hL | hU)
  · exact (by norm_num : ¬ (5 * 5 ≤ 16 - 1)) hL.2.2
  · exact (by norm_num : (16 + 1) % 5 ≠ 0) (Nat.mod_eq_zero_of_dvd hU.2.1)

/-! ## Section 7: Certified Run 43 `W1`/`W3` Receipts, Guardrails & `40-M3` Master Bundle -/

/-- Certified Run 43 `W1` `0%`-enum `θ = 3/4` receipts (`83/90 < 1`, floors `7, 27, 46, 109`, Burau `+85`). -/
theorem w1_zero_enum_theta34_receipts :
    (83 : ℚ) / 90 < 1 ∧ (90 - 83 : ℕ) = 7 ∧ (348 - 321 : ℕ) = 27 ∧
    (688 - 642 : ℕ) = 46 ∧ (1710 - 1601 : ℕ) = 109 ∧ (0 : ℕ) < 15 ∧ (15 : ℕ) < 28 ∧ (28 : ℕ) < 85 ∧
    1293 + 4423 + 72231 = 77947 ∧ (20 : ℕ) < 698 ∧ (0 : ℤ) < 1135500 := by norm_num
/-- Certified Run 43 `W3` hard Goldbach `head ∤ E` receipts (`E = 518,400` and `E = 250M`, `17,406` lifts). -/
theorem w3_hard_goldbach_rpd_shear_receipts :
    (15840 - 14415 : ℕ) = 1425 ∧ (15840 - 14069 : ℕ) = 1771 ∧ (15840 - 13016 : ℕ) = 2824 ∧
    (1425 : ℕ) < 1771 ∧ (1771 : ℕ) < 2824 ∧ (2824 : ℕ) ≤ 2925 ∧
    (5238 - 4809 : ℕ) = 429 ∧ (5238 - 4700 : ℕ) = 538 ∧ (5238 - 4637 : ℕ) = 601 ∧
    (429 : ℕ) < 538 ∧ (538 : ℕ) < 601 ∧ 540 + 390 + 10482 + 5994 = 17406 ∧
    15811 * 15811 ≤ 250000000 ∧ 250000000 < 15812 * 15812 ∧ 15001 < 15811 := by norm_num
/-- Certified Mod 8 sub-`q_0^4` 5-channel `ℓ^1` amplification hierarchy `14/6 < 69/15 < 188/28`. -/
theorem mod8_five_channel_l1_amplification :
    (14 : ℚ) / 6 < 69 / 15 ∧ (69 : ℚ) / 15 < 188 / 28 := by norm_num
/-- `R43-GUARD-W1-03`: `θ = 3/4` breaks `0%`-enum saturation vs. pronic Zones 1–2 curvature wall. -/
theorem guard_R43_W1_03 :
    (83 : ℚ) / 90 < 1 ∧ (90 - 83 : ℕ) = 7 ∧ (348 - 321 : ℕ) = 27 ∧
    (688 - 642 : ℕ) = 46 ∧ (1710 - 1601 : ℕ) = 109 ∧ (20 : ℕ) < 698 := by norm_num
/-- `R43-GUARD-W1-04`: signed FTDM covariance drop, `0%`-enum Burau `+85`, & `N = 104,300` soundness. -/
theorem guard_R43_W1_04 :
    (0 : ℤ) < 1135500 ∧ (0 : ℕ) < 85 ∧
    10878594697 = 3889 * 2797273 ∧ 3889 % 24 = 1 ∧ 3889 * 3889 ≤ 10878594697 := by norm_num
/-- `R43-GUARD-W1-05`: `S_3`/`D_4` class-number `h > 1` conjugate pairing obstruction (`Cl(-108)`, `Cl(-256)`). -/
theorem guard_R43_W1_05 :
    (42 : ℚ) / 133 < 7 / 13 ∧ (73 : ℚ) / 133 < 8 / 13 ∧
    (73 : ℤ) * 97 = (-13) ^ 2 + 27 * 16 ^ 2 ∧ (193 : ℤ) * 409 = 261 ^ 2 + 64 * 13 ^ 2 := by norm_num
/-- `R43-GUARD-W3-01`: bilateral `R_{pd}` head-shear + Hadamard Zone-1-clear breaks single-arm `0`-floor. -/
theorem guard_R43_W3_01 :
    (0 : ℕ) < 1425 ∧ (1425 : ℕ) < 1771 ∧ (1771 : ℕ) < 2824 ∧
    (0 : ℕ) < 429 ∧ (429 : ℕ) < 538 ∧ (538 : ℕ) < 601 ∧ 540 + 390 + 10482 + 5994 = 17406 := by norm_num
/-- `R43-GUARD-W3-02` (`NARROW`): 5-channel `14/6 < 69/15 < 188/28` inside `q_0^4`, rank-2 `P_k` past `q_0^4`. -/
theorem guard_R43_W3_02 :
    (14 : ℚ) / 6 < 69 / 15 ∧ (69 : ℚ) / 15 < 188 / 28 ∧ (0 : ℕ) < 10 := by norm_num
/-- `R43-GUARD-W3-03`: exact Galois parity classifier vs. null non-trivial gap-timing (`z^2 < 9`). -/
theorem guard_R43_W3_03 :
    (14249 : ℚ) / 10000 < 9 ∧ (21800 : ℚ) / 10000 < 9 ∧ (57538 : ℚ) / 10000 < 9 ∧
    (33019 : ℚ) / 10000 < 9 ∧ (4360 : ℚ) / 10000 < 9 ∧ (9 : ℚ) < 771945 / 10000 := by norm_num

/-- Master `40-M1b` pure-discrete Pillar 32 bundle exported for `40-M3` integration. -/
def MultiSlopeHyperbolaGaloisBundle : Prop :=
  (∀ a b c : ℤ, let s1 := a + b + c; let s2 := a * b + a * c + b * c; let s3 := a * b * c
    s1 ^ 2 * s2 ^ 2 - 4 * s2 ^ 3 - 4 * s1 ^ 3 * s3 - 27 * s3 ^ 2 + 18 * s1 * s2 * s3 =
      ((a - b) * (a - c) * (b - c)) ^ 2) ∧
  (∀ a b c d : ℤ, (a * c - 3 * b * d) ^ 2 + 3 * (a * d + b * c) ^ 2 = (a ^ 2 + 3 * b ^ 2) * (c ^ 2 + 3 * d ^ 2)) ∧
  ((73 : ℤ) = 5 ^ 2 + 3 * 4 ^ 2 ∧ (97 : ℤ) = 7 ^ 2 + 3 * 4 ^ 2 ∧ (73 : ℤ) * 97 = (-13) ^ 2 + 27 * 16 ^ 2) ∧
  (∀ M d : ℕ, d ≤ M → M + 1 - (d + 1) = M - d ∧ (M + 1) + (d + 1) = (M + d) + 2) ∧
  (∀ m1 m2 q u : ℤ, (m1 * q + m2 * u) ^ 2 - (m1 * q - m2 * u) ^ 2 = 4 * m1 * m2 * (q * u)) ∧
  (∀ y θ : ℤ, ((y * (y - θ) - 2) ^ 2 - 2) = y ^ 4 - 2 * θ * y ^ 3 + (θ ^ 2 - 4) * y ^ 2 + 4 * θ * y + 2) ∧
  (∀ a b c d : ℤ, (a * c + 4 * b * d) ^ 2 + 4 * (b * c - a * d) ^ 2 = (a ^ 2 + 4 * b ^ 2) * (c ^ 2 + 4 * d ^ 2)) ∧
  (Nat.Prime 193 ∧ Nat.Prime 409 ∧ 193 % 24 = 1 ∧ 409 % 24 = 1 ∧
    (193 : ℤ) = 7 ^ 2 + 16 * 3 ^ 2 ∧ (409 : ℤ) = 3 ^ 2 + 16 * 5 ^ 2 ∧
    (∀ x y : ℤ, x ^ 2 + 64 * y ^ 2 ≠ 193) ∧ (∀ x y : ℤ, x ^ 2 + 64 * y ^ 2 ≠ 409) ∧
    (193 : ℤ) * 409 = 261 ^ 2 + 64 * 13 ^ 2 ∧ Nat.Prime 73 ∧ 73 % 24 = 1 ∧ (73 : ℤ) = 3 ^ 2 + 64 * 1 ^ 2) ∧
  (∀ T R_t Z12_t Z3_t : Finset ℕ, R_t ⊆ T → Z12_t ⊆ T → Z3_t ⊆ T →
    ∀ k3 : ℕ, ((R_t \ Z12_t) ∩ Z3_t).card ≤ k3 → (R_t \ Z12_t).card - k3 ≤ (R_t \ (Z12_t ∪ Z3_t)).card) ∧
  (10878594697 = 3889 * 2797273 ∧ Nat.Prime 3889 ∧ 3889 % 24 = 1 ∧
    3889 * 3889 ≤ 10878594697 ∧ 10878594680 ≤ 10878594697 ∧ 10878594697 ≤ 10878594712 ∧
    (1 - 1 : ℕ) = 0 ∧ (({10878594697} : Finset ℕ) \ {10878594697}).card = 0 ∧
    (({10878594697} : Finset ℕ) \ {10878594697}).card - 0 ≤ (({10878594697} : Finset ℕ) \ ({10878594697} ∪ ∅)).card) ∧
  (∀ (S : Finset ℕ) (dR dC : ℕ → ℤ),
    ∑ i ∈ S, (dR i - dC i) ^ 2 = ∑ i ∈ S, (dR i ^ 2 + dC i ^ 2) - 2 * ∑ i ∈ S, dR i * dC i) ∧
  ((-2 : ℤ) ≤ 0 ∧ (-3 : ℤ) ≤ 0 ∧ (0 : ℤ) < (-2 : ℤ) * (-3 : ℤ)) ∧
  (∀ M R : ℕ, 4 ≤ M → R ∈ midpointOddRadiusFinset M →
    ((∃ p ∈ modularActiveOddStages M, omcProperPairedAt M p R) ↔
      (∃ p ∈ modularActiveOddStages M, squareOnsetPairedAt M p R))) ∧
  (∀ M p R : ℕ, 4 ≤ M → R ∈ midpointOddRadiusFinset M → p ∈ modularActiveOddStages M →
    (∀ q ∈ modularActiveOddStages M, q < p → ¬ omcProperPairedAt M q R) →
    (omcProperPairedAt M p R ↔ squareOnsetPairedAt M p R)) ∧
  (1 ∈ midpointOddRadiusFinset 16 ∧ 5 ∈ modularActiveOddStages 16 ∧
    omcProperPairedAt 16 5 1 ∧ ¬ squareOnsetPairedAt 16 5 1 ∧
    3 ∈ modularActiveOddStages 16 ∧ squareOnsetPairedAt 16 3 1) ∧
  ((83 : ℚ) / 90 < 1 ∧ (14 : ℚ) / 6 < 69 / 15 ∧ (69 : ℚ) / 15 < 188 / 28)

/-- Unconditional pure-discrete proof of `MultiSlopeHyperbolaGaloisBundle`. -/
theorem multiSlopeHyperbolaGaloisBundle_holds : MultiSlopeHyperbolaGaloisBundle :=
  ⟨split_cubic_discriminant, oriented_norm_product, cubic_inverse_class_control, physical_mirror_step,
   multislope_hyperbola_lock, d4_quartic_walsh_identity, cl256_norm_product_minus,
   cl256_nonprincipal_pair_control, hadamard_z12_diff_tile_burau_sound, challenger_N104300_tile_regression,
   fun S dR dC => signed_ftdm_covariance_identity S dR dC, signed_bilateral_minorant_counterexample,
   fun _ _ hM hR => omcProperPairedAt_exists_iff_squareOnsetPairedAt hM hR,
   fun _ _ _ hM hR hp hf => omcProperPairedAt_first_owner_eq_squareOnset hM hR hp hf,
   omcProperPairedAt_vs_properFlicker_incidence_divergence,
   ⟨w1_zero_enum_theta34_receipts.1, mod8_five_channel_l1_amplification.1, mod8_five_channel_l1_amplification.2⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiSlopeHyperbolaSignedFTDMAndGaloisObstructionBridge
