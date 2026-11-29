module

public import RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
public import Mathlib.Data.Int.GCD

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.PrimeModularSignatures
  (fmsPmsZeroSurplus t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (linExp)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (dehydrateNat)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx
  (rehydrateR rehydrateS rehydrateC rehydrateValue_dehydrateNat_eq)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
open ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge

/-!
# 2D Exact Species, Gauge-Pinned `FullGaussRSC` (`Ω = 2` Hinge) & HNF Ideal Bridge

Pure-discrete algebraic bridge (`0` `ℝ`/`ℂ` imports) pairing with
`ImaginaryModularSignatureAndSpeciesBridge`:
1. **`#012` `T6`–`T8` (`Σ₀ = 0 ↔ Ω = 2`), Square Cutoff & 2D 14 Exact Species:** primary Gaussian
   primality via `N(π)² ≤ N(α)` (zero CubeShell), zero-surplus theorem `gaussZeroSurplusOf fs = 0 ↔
   gaussBigOmegaOf fs = 2`, rational-to-`ℤ[i]`/`ℤ[ω]` splitting (`2, 5, 3, p ≡ 3 (4)`), `e = 1`
   squarefree conservation, and `H_P * H_Q` decoupling.
2. **Gauge-Pinned 3-Channel `FullGaussRSC` (`CGA-GUARD-C1`):** proves exact recovery
   `evalFullGaussRSC (mkCanonicalFullGaussRSC n) = triadicIndexedRotor I.k I.B I.ell * n =
   omegaQuarterTurnRotor (bigOmega5UP n) * n` and proves the unlabelled stabilizer has card `16`.
3. **Unified `Ω = 2` Hinge & HNF `D = 23` / Hurwitz Boundary Controls (`CGA-GUARD-B1`, `D1`/`D2`).**
-/

-- ============================================================================
-- SECTION 1: `#012` `T6`–`T8` LIFT (`Ω = 2`), SQUARE CUTOFF & 2D 14 EXACT SPECIES
-- ============================================================================

/-- Primary Gaussian prime predicate enforcing `CGA-GUARD-A4` (`2 ≤ gaussNormSq π`). -/
def isGaussPrimaryPrime (π : GaussInt) : Prop :=
  gaussInPrimaryQ1 π ∧ 2 ≤ gaussNormSq π ∧
  ∀ δ : GaussInt, gaussInPrimaryQ1 δ → 2 ≤ gaussNormSq δ → δ ∣ π → δ = π

/-- **Square Cutoff Primality Theorem (Zero CubeShell):** primary `α` (`2 ≤ N(α)`) is a
    Gaussian prime iff it has no primary divisor `δ` with `2 ≤ N(δ)` and `N(δ)² ≤ N(α)`. -/
theorem gaussPrime_iff_squareCutoff {α : GaussInt} (hQ : gaussInPrimaryQ1 α) (h2 : 2 ≤ gaussNormSq α) :
    isGaussPrimaryPrime α ↔
    ∀ δ : GaussInt, gaussInPrimaryQ1 δ → 2 ≤ gaussNormSq δ →
      gaussNormSq δ * gaussNormSq δ ≤ gaussNormSq α → ¬ (δ ∣ α) := by
  constructor
  · intro hpr δ hδQ hδ2 hsq hdvd
    have heq := hpr.2.2 δ hδQ hδ2 hdvd
    subst heq
    nlinarith
  · intro hcut
    refine ⟨hQ, h2, fun δ hδQ hδ2 hdvd => ?_⟩
    rcases hdvd with ⟨γ, hγ⟩
    have hα_pos : 0 < gaussNormSq α := by linarith
    have hmul : gaussNormSq α = gaussNormSq δ * gaussNormSq γ := by rw [hγ, gaussNormSq_mul]
    have hγ_ne : γ ≠ 0 := by
      intro h0
      have hns0 : gaussNormSq γ = 0 := (gaussNormSq_eq_zero_iff γ).mpr h0
      rw [hns0, mul_zero] at hmul; linarith
    have hdec := gaussPrimaryDecompose hγ_ne
    set u := gaussPrimaryUnit γ
    set γ₁ := gaussPrimaryPart γ
    have hu_ns : gaussNormSq u = 1 := hdec.1
    have hγ₁_ns : gaussNormSq γ₁ = gaussNormSq γ := by
      calc gaussNormSq γ₁ = 1 * gaussNormSq γ₁ := (one_mul _).symm
        _ = gaussNormSq u * gaussNormSq γ₁ := by rw [hu_ns]
        _ = gaussNormSq (u * γ₁) := (gaussNormSq_mul u γ₁).symm
        _ = gaussNormSq γ := by rw [hdec.2.2]
    by_cases hγ1 : gaussNormSq γ₁ = 1
    · have hα_div : α = (u * δ) * γ₁ := by rw [hγ, ← hdec.2.2]; ring
      have hq_u : γ₁ = 1 := by
        have hγ₁Q := hdec.2.1
        have him0 : γ₁.im = 0 := by unfold gaussNormSq at hγ1; nlinarith [hγ₁Q.1, hγ₁Q.2]
        have hre1 : γ₁.re = 1 := by unfold gaussNormSq at hγ1; rw [him0] at hγ1; nlinarith [hγ₁Q.1]
        ext <;> assumption
      have hu_eq : u * δ = α := by rw [hα_div, hq_u, mul_one]
      have hunit_id : u = 1 := by
        by_contra hune
        have hre_le : (u * δ).re ≤ 0 := by
          have hu_cases : u = gaussI ∨ u = -1 ∨ u = -gaussI := by
            dsimp only [u, gaussPrimaryUnit]
            split_ifs
            · exfalso; exact hune (by dsimp only [u, gaussPrimaryUnit]; split_ifs; rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          rcases hu_cases with h_eq | h_eq | h_eq
          · rw [h_eq]; simp only [gaussI, gauss_mul_re, zero_mul, one_mul, zero_sub]; linarith [hδQ.2]
          · rw [h_eq]; simp only [gauss_neg_re, neg_mul, one_mul]; linarith [hδQ.1]
          · exfalso
            have him_neg : α.im < 0 := by
              rw [← hu_eq, h_eq]
              simp only [gaussI, gauss_neg_im, gauss_mul_im, zero_mul, neg_mul, one_mul, zero_add]
              linarith [hδQ.1]
            linarith [hQ.2]
        linarith [hu_eq ▸ hQ.1]
      rw [← hu_eq, hunit_id, one_mul]
    · have hγ₂ : 2 ≤ gaussNormSq γ₁ := by
        have hp := (gaussNormSq_pos_iff γ₁).mpr (by
          intro h0
          have hz0 : gaussNormSq γ₁ = 0 := (gaussNormSq_eq_zero_iff γ₁).mpr h0
          rw [hz0] at hγ₁_ns
          exact hγ_ne ((gaussNormSq_eq_zero_iff γ).mp hγ₁_ns.symm))
        by_contra hlt; have : gaussNormSq γ₁ = 1 := by linarith
        exact hγ1 this
      have hγ₁_dvd : γ₁ ∣ α := ⟨u * δ, by rw [hγ, ← hdec.2.2]; ring⟩
      rcases le_or_gt (gaussNormSq δ) (gaussNormSq γ₁) with hle | hgt
      · exact False.elim (hcut δ hδQ hδ2 (by nlinarith [hγ₁_ns]) ⟨γ, hγ⟩)
      · exact False.elim (hcut γ₁ hdec.2.1 hγ₂ (by nlinarith [hγ₁_ns]) hγ₁_dvd)

/-- Primary factorization divisor statistics lifting `#011` `T7` and `#012` `T6`–`T8`. -/
def gaussTauOf (fs : List (GaussInt × ℕ)) : ℕ :=
  (fs.map (fun pe => pe.2 + 1)).prod

def gaussSmallOmegaOf (fs : List (GaussInt × ℕ)) : ℕ :=
  fs.length

def gaussBigOmegaOf (fs : List (GaussInt × ℕ)) : ℕ :=
  (fs.map Prod.snd).sum

def gaussZeroSurplusOf (fs : List (GaussInt × ℕ)) : ℕ :=
  gaussTauOf fs - 2 - gaussSmallOmegaOf fs

private lemma list_prod_add_one_ge_sum (ls : List ℕ) (hpos : ∀ e ∈ ls, 1 ≤ e) :
    ls.sum + 1 ≤ (ls.map (· + 1)).prod := by
  induction ls with
  | nil => simp
  | cons a rest ih =>
    have ha1 : 1 ≤ a := hpos a List.mem_cons_self
    have hr1 : ∀ e ∈ rest, 1 ≤ e := fun e he => hpos e (List.mem_cons_of_mem a he)
    have ihr := ih hr1
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    have h1 : 1 ≤ (rest.map (· + 1)).prod := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos _) ihr)
    calc a + rest.sum + 1 = a * 1 + (rest.sum + 1) := by ring
      _ ≤ a * (rest.map (· + 1)).prod + (rest.map (· + 1)).prod :=
          Nat.add_le_add (Nat.mul_le_mul_left a h1) ihr
      _ = (a + 1) * (rest.map (· + 1)).prod := by ring

private lemma list_prod_add_one_ge_two_plus (a b : ℕ) (rest : List ℕ)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hpos : ∀ e ∈ rest, 1 ≤ e) :
    (a :: b :: rest).length + (a :: b :: rest).sum ≤ ((a :: b :: rest).map (· + 1)).prod := by
  induction rest generalizing a b with
  | nil =>
    simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, add_zero]
    have h1 : 1 ≤ a * b := Nat.mul_le_mul ha1 hb1
    nlinarith
  | cons c rest ih =>
    have hc1 : 1 ≤ c := hpos c List.mem_cons_self
    have hr1 : ∀ e ∈ rest, 1 ≤ e := fun e he => hpos e (List.mem_cons_of_mem c he)
    have ihr := ih b c hb1 hc1 hr1
    simp only [List.length_cons, List.sum_cons, List.map_cons, List.prod_cons] at ihr ⊢
    have hP_ge2 : 2 ≤ (b + 1) * ((c + 1) * (rest.map (· + 1)).prod) := by
      have hlen : 2 ≤ rest.length + 1 + 1 + (b + (c + rest.sum)) := by
        linarith [hb1, hc1, Nat.zero_le rest.length, Nat.zero_le rest.sum]
      linarith
    have hlen_c : (b + 1) * ((c + 1) * (rest.map (· + 1)).prod) ≥
        rest.length + 1 + 1 + (b + (c + rest.sum)) := ihr
    calc rest.length + 1 + 1 + 1 + (a + (b + (c + rest.sum)))
        = (a + 1) + (rest.length + 1 + 1 + (b + (c + rest.sum))) := by ring
      _ ≤ (a * 2) + ((b + 1) * ((c + 1) * (rest.map (· + 1)).prod)) := by
          have : a + 1 ≤ a * 2 := by nlinarith
          exact Nat.add_le_add this hlen_c
      _ ≤ a * ((b + 1) * ((c + 1) * (rest.map (· + 1)).prod)) +
            ((b + 1) * ((c + 1) * (rest.map (· + 1)).prod)) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left a hP_ge2) _
      _ = (a + 1) * ((b + 1) * ((c + 1) * (rest.map (· + 1)).prod)) := by ring

private lemma list_prod_add_one_eq_iff (ls : List ℕ) (hpos : ∀ e ∈ ls, 1 ≤ e)
    (hsum2 : 2 ≤ ls.sum) :
    ls.length + 2 ≤ (ls.map (· + 1)).prod ∧ ((ls.map (· + 1)).prod = ls.length + 2 ↔ ls.sum = 2) := by
  cases ls with
  | nil => simp at hsum2
  | cons a rest =>
    have ha1 : 1 ≤ a := hpos a List.mem_cons_self
    have hr1 : ∀ e ∈ rest, 1 ≤ e := fun e he => hpos e (List.mem_cons_of_mem a he)
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, add_zero] at hsum2 ⊢
      exact ⟨by linarith, by constructor <;> intro h <;> linarith⟩
    | cons b rest' =>
      have hb1 : 1 ≤ b := hr1 b List.mem_cons_self
      have hr'1 : ∀ e ∈ rest', 1 ≤ e := fun e he => hr1 e (List.mem_cons_of_mem b he)
      have hge := list_prod_add_one_ge_two_plus a b rest' ha1 hb1 hr'1
      have hsum_ge2 : 2 ≤ (a :: b :: rest').sum := hsum2
      have hle_total : (a :: b :: rest').length + 2 ≤ ((a :: b :: rest').map (· + 1)).prod :=
        le_trans (Nat.add_le_add_left hsum_ge2 _) hge
      refine ⟨hle_total, ?_⟩
      simp only [List.length_cons, List.sum_cons, List.map_cons, List.prod_cons] at hge hle_total ⊢
      constructor
      · intro heq
        cases rest' with
        | nil =>
          simp only [List.length_nil, List.sum_nil, List.map_nil, List.prod_nil, mul_one, add_zero] at heq ⊢
          nlinarith
        | cons c rest'' =>
          exfalso
          have hc1 : 1 ≤ c := hr'1 c List.mem_cons_self
          simp only [List.length_cons, List.sum_cons, List.map_cons, List.prod_cons] at hge heq
          linarith [ha1, hb1, hc1, Nat.zero_le rest''.sum]
      · intro hsum_eq
        cases rest' with
        | nil =>
          simp only [List.length_nil, List.sum_nil, List.map_nil, List.prod_nil, mul_one, add_zero] at hsum_eq ⊢
          have ha_eq : a = 1 := by linarith
          have hb_eq : b = 1 := by linarith
          simp [ha_eq, hb_eq]
        | cons c rest'' =>
          exfalso
          have hc1 : 1 ≤ c := hr'1 c List.mem_cons_self
          simp only [List.sum_cons] at hsum_eq
          linarith [ha1, hb1, hc1, Nat.zero_le rest''.sum]

/-- **2D `#012` `T8` Seam (`Σ₀ = 0 ↔ Ω = 2`):** for any non-unit composite primary factorization
    list `fs` (`∀ (_, e) ∈ fs, 1 ≤ e`, `2 ≤ gaussBigOmegaOf fs`), zero divisor surplus characterizes `Ω = 2`. -/
theorem gauss_t8_zeroSurplus_eq_zero_iff_omega2 (fs : List (GaussInt × ℕ))
    (hpos : ∀ pe ∈ fs, 1 ≤ pe.2) (hΩ2 : 2 ≤ gaussBigOmegaOf fs) :
    gaussZeroSurplusOf fs = 0 ↔ gaussBigOmegaOf fs = 2 := by
  have heq := list_prod_add_one_eq_iff (fs.map Prod.snd) (by
    intro e he; rcases List.mem_map.mp he with ⟨pe, hmem, rfl⟩; exact hpos pe hmem) hΩ2
  have htau_eq : ((fs.map Prod.snd).map (· + 1)).prod = gaussTauOf fs := by
    unfold gaussTauOf; simp [List.map_map, Function.comp_def]
  have hlen : (fs.map Prod.snd).length = gaussSmallOmegaOf fs := List.length_map _
  rw [htau_eq, hlen] at heq
  unfold gaussZeroSurplusOf
  constructor
  · intro h0
    have h1 : gaussTauOf fs - 2 ≤ gaussSmallOmegaOf fs := Nat.le_of_sub_eq_zero h0
    have hsub : gaussTauOf fs ≤ gaussSmallOmegaOf fs + 2 := by
      have := Nat.sub_le_iff_le_add.mp h1; linarith
    exact heq.2.mp (Nat.le_antisymm hsub heq.1)
  · intro hΩ
    have hτ := heq.2.mpr hΩ
    rw [hτ, Nat.add_sub_cancel, Nat.sub_self]

/-- Explicit `Ω = 2` vs `Ω = 1` rational-to-Gaussian/Eisenstein prime splitting witnesses (`2`, `5`, `3`, and `p ≡ 3 (4)`). -/
theorem rational_to_imaginary_omega2_and_inert_witnesses :
    (⟨2, 0⟩ : GaussInt) = (-gaussI) * (⟨1, 1⟩ : GaussInt) ^ 2 ∧
    (⟨5, 0⟩ : GaussInt) = (-gaussI) * (⟨2, 1⟩ : GaussInt) * ⟨1, 2⟩ ∧
    (⟨3, 0⟩ : EisenInt) = (-eisenOmega ^ 2) * (1 - eisenOmega) ^ 2 ∧
    (∀ p : ℕ, p % 4 = 3 → ∀ a b : ℤ, a * a + b * b ≠ (p : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [gaussI, pow_two]
  · ext <;> simp [gaussI]
  · ext <;> simp [eisenOmega, pow_two]
  · intro p hp a b heq
    have hmod : (a * a + b * b) % 4 = 3 := by rw [heq]; exact_mod_cast hp
    have hsq : ∀ x : ℤ, (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := fun x => by
      have h := Int.mul_ediv_add_emod x 2
      set q := x / 2; set r := x % 2
      have hr0 : 0 ≤ r := Int.emod_nonneg x (by norm_num)
      have hr2 : r < 2 := Int.emod_lt_of_pos x (by norm_num)
      have hx : x = 2 * q + r := by linarith
      have hr_cases : r = 0 ∨ r = 1 := by
        by_cases hz : r = 0
        · exact Or.inl hz
        · right
          have hge1 : 1 ≤ r := Int.add_one_le_of_lt (lt_of_le_of_ne hr0 (Ne.symm hz))
          linarith
      rcases hr_cases with h_r | h_r
      · left; rw [hx, h_r]; ring_nf; rw [Int.mul_emod_left]
      · right; rw [hx, h_r]
        have h4 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by ring
        rw [h4, Int.add_emod, Int.mul_emod_right]; norm_num
    rcases hsq a with ha | ha <;> rcases hsq b with hb | hb <;>
      rw [Int.add_emod, ha, hb] at hmod <;> norm_num at hmod

/-- `e = 1` squarefree conservation (`linExp e = 1 ↔ e = 1`) and 2D 14 Exact Species `H_P * H_Q` decoupling. -/
theorem gaussSpecies_squarefree_and_HP_HQ_decoupling {R : Type*} [CommRing R]
    (S : Finset GaussInt) (P SQ_A SQ_B : GaussInt → R)
    (h_disj : ∀ π ∈ S, P π * (SQ_A π + SQ_B π) = 0) (e : ℕ) :
    (linExp e = 1 ↔ e = 1) ∧
    (∏ π ∈ S, (1 + P π)) * (∏ π ∈ S, (1 + (SQ_A π + SQ_B π))) =
      ∏ π ∈ S, (1 + P π + (SQ_A π + SQ_B π)) := by
  refine ⟨?_, ?_⟩
  · rcases e with _ | _ | k
    · norm_num [linExp, ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp,
        Topologies.Domains.NaturalNumbers.natMin]
    · norm_num [linExp, ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp,
        Topologies.Domains.NaturalNumbers.natMin]
    · have hk2 : 1 ≤ (k + 2) / 2 := Nat.div_pos (by linarith) (by norm_num)
      have hmod_le : (k + 2) % 2 ≤ (k + 2) / 2 :=
        le_trans (Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))) hk2
      have hcb : ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (k + 2) = (k + 2) % 2 := by
        unfold ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
          Topologies.Domains.NaturalNumbers.natMin
        rw [Nat.sub_eq_zero_of_le hmod_le, Nat.sub_zero]
      have hlin0 : linExp (k + 2) = 0 := by
        unfold linExp; rw [hcb, Nat.sub_self]
      constructor
      · intro h1; rw [hlin0] at h1; exact False.elim (one_ne_zero h1.symm)
      · intro h1; exfalso; linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun π hπ => ?_
    have hd := h_disj π hπ
    linear_combination hd

-- ============================================================================
-- SECTION 2: FULL 3-CHANNEL `(k, B, ℓ)`-PINNED `FullGaussRSC` & `Ω = 2` HINGE
-- ============================================================================

/-- Complete 3-channel Gaussian RSC carrier (`(R, S, C) ∈ ℤ[i]³` pinned to `(k, j, ℓ, s, B)`). -/
structure FullGaussRSC where
  rSpine  : GaussInt
  sAmp    : GaussInt
  cPhase  : GaussInt
  k       : ℕ
  j       : ℕ
  ell     : ℕ
  sShared : ℕ
  B       : ℕ
  deriving DecidableEq, Repr

def evalFullGaussRSC (g : FullGaussRSC) : GaussInt :=
  g.rSpine * (g.sAmp * g.sAmp) * (g.cPhase * g.cPhase * g.cPhase)

def mkCanonicalFullGaussRSC (n : ℕ) : FullGaussRSC :=
  let D := dehydrateNat n
  let R := rehydrateR D
  let S := rehydrateS D
  let C := rehydrateC D
  let I := indexedRSC5Of n
  { rSpine  := gaussI ^ I.k * ⟨(R : ℤ), 0⟩
    sAmp    := gaussI ^ I.B * ⟨(S : ℤ), 0⟩
    cPhase  := gaussI ^ I.ell * ⟨(C : ℤ), 0⟩
    k       := I.k
    j       := I.j
    ell     := I.ell
    sShared := I.s
    B       := I.B }

/-- **Gauge-Pinned `FullGaussRSC` Recovery (`CGA-GUARD-C1`):** evaluates canonically to
    `triadicIndexedRotor I.k I.B I.ell * n = omegaQuarterTurnRotor (bigOmega5UP n) * n`. -/
theorem evalFullGaussRSC_mkCanonical {n : ℕ} (hn : 1 ≤ n) :
    let I := indexedRSC5Of n
    evalFullGaussRSC (mkCanonicalFullGaussRSC n) =
      triadicIndexedRotor I.k I.B I.ell * ⟨(n : ℤ), 0⟩ ∧
    evalFullGaussRSC (mkCanonicalFullGaussRSC n) =
      omegaQuarterTurnRotor (bigOmega5UP n) * ⟨(n : ℤ), 0⟩ := by
  dsimp only
  set D := dehydrateNat n
  set R := rehydrateR D
  set S := rehydrateS D
  set C := rehydrateC D
  set I := indexedRSC5Of n
  have hreh : R * S ^ 2 * C ^ 3 = n := rehydrateValue_dehydrateNat_eq hn
  have hsq : gaussI ^ (2 * I.B) = (-1 : GaussInt) ^ I.B := by
    rw [pow_mul, pow_two, gaussI_sq]
  have hid : (gaussI ^ I.B * ⟨(S : ℤ), 0⟩) * (gaussI ^ I.B * ⟨(S : ℤ), 0⟩) =
      (-1 : GaussInt) ^ I.B * ⟨((S ^ 2 : ℕ) : ℤ), 0⟩ := by
    have hmul_int : (⟨(S : ℤ), 0⟩ : GaussInt) * ⟨(S : ℤ), 0⟩ = ⟨((S ^ 2 : ℕ) : ℤ), 0⟩ := by
      ext <;> simp only [gauss_mul_re, gauss_mul_im, mul_zero, zero_mul, sub_zero, add_zero]
      · push_cast; ring
    calc (gaussI ^ I.B * ⟨(S : ℤ), 0⟩) * (gaussI ^ I.B * ⟨(S : ℤ), 0⟩)
        = (gaussI ^ I.B * gaussI ^ I.B) * (⟨(S : ℤ), 0⟩ * ⟨(S : ℤ), 0⟩) := by ring
      _ = gaussI ^ (2 * I.B) * ⟨((S ^ 2 : ℕ) : ℤ), 0⟩ := by
          rw [← pow_add, show I.B + I.B = 2 * I.B by ring, hmul_int]
      _ = (-1 : GaussInt) ^ I.B * ⟨((S ^ 2 : ℕ) : ℤ), 0⟩ := by rw [hsq]
  have hcb_unit : (gaussI ^ I.ell) ^ 3 = (-gaussI) ^ I.ell := by
    have h3 : gaussI ^ 3 = -gaussI := by ext <;> simp [gaussI, pow_succ]
    calc (gaussI ^ I.ell) ^ 3 = (gaussI ^ 3) ^ I.ell := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (-gaussI) ^ I.ell := by rw [h3]
  have hcb : (gaussI ^ I.ell * ⟨(C : ℤ), 0⟩) * (gaussI ^ I.ell * ⟨(C : ℤ), 0⟩) *
      (gaussI ^ I.ell * ⟨(C : ℤ), 0⟩) = (-gaussI) ^ I.ell * ⟨((C ^ 3 : ℕ) : ℤ), 0⟩ := by
    have hmul_int : (⟨(C : ℤ), 0⟩ : GaussInt) * ⟨(C : ℤ), 0⟩ * ⟨(C : ℤ), 0⟩ = ⟨((C ^ 3 : ℕ) : ℤ), 0⟩ := by
      ext <;> simp only [gauss_mul_re, gauss_mul_im, mul_zero, zero_mul, sub_zero, add_zero]
      · push_cast; ring
    calc (gaussI ^ I.ell * ⟨(C : ℤ), 0⟩) * (gaussI ^ I.ell * ⟨(C : ℤ), 0⟩) *
          (gaussI ^ I.ell * ⟨(C : ℤ), 0⟩)
        = (gaussI ^ I.ell) ^ 3 * (⟨(C : ℤ), 0⟩ * ⟨(C : ℤ), 0⟩ * ⟨(C : ℤ), 0⟩) := by ring
      _ = (-gaussI) ^ I.ell * ⟨((C ^ 3 : ℕ) : ℤ), 0⟩ := by rw [hcb_unit, hmul_int]
  have hprod_int : (⟨(R : ℤ), 0⟩ : GaussInt) * ⟨((S ^ 2 : ℕ) : ℤ), 0⟩ * ⟨((C ^ 3 : ℕ) : ℤ), 0⟩ =
      ⟨(n : ℤ), 0⟩ := by
    rw [← hreh]; ext <;> simp [Nat.cast_mul, mul_assoc]
  have hev : evalFullGaussRSC (mkCanonicalFullGaussRSC n) =
      triadicIndexedRotor I.k I.B I.ell * ⟨(n : ℤ), 0⟩ := by
    unfold evalFullGaussRSC mkCanonicalFullGaussRSC triadicIndexedRotor
    dsimp only [D, R, S, C, I]
    rw [hid, hcb]
    calc (gaussI ^ I.k * ⟨(R : ℤ), 0⟩) * ((-1 : GaussInt) ^ I.B * ⟨((S ^ 2 : ℕ) : ℤ), 0⟩) *
          ((-gaussI) ^ I.ell * ⟨((C ^ 3 : ℕ) : ℤ), 0⟩)
        = (gaussI ^ I.k * (-1 : GaussInt) ^ I.B * (-gaussI) ^ I.ell) *
            (⟨(R : ℤ), 0⟩ * ⟨((S ^ 2 : ℕ) : ℤ), 0⟩ * ⟨((C ^ 3 : ℕ) : ℤ), 0⟩) := by ring
      _ = (gaussI ^ I.k * (-1 : GaussInt) ^ I.B * (-gaussI) ^ I.ell) * ⟨(n : ℤ), 0⟩ := by rw [hprod_int]
  exact ⟨hev, hev.trans (by rw [← omegaQuarterTurnRotor_eq_triadicIndexedRotor hn])⟩

/-- **`CGA-GUARD-C1` (16-Element Unlabelled Unit Gauge Stabilizer):**
    Among `(a, b, c) ∈ Fin 4 × Fin 4 × Fin 4` representing `(i^a, i^b, i^c) ∈ μ₄³`,
    exact 16 triples satisfy `i^a * (i^b)^2 * (i^c)^3 = 1`. -/
theorem fullGaussRSC_unitGaugeStabilizer_card_16 :
    ((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter (fun t =>
      gaussI ^ t.1.1 * (gaussI ^ t.2.1.1) ^ 2 * (gaussI ^ t.2.2.1) ^ 3 = 1)).card = 16 := by
  let f : Fin 4 × Fin 4 ↪ Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun bc => (⟨(4 - (2 * bc.1.1 + 3 * bc.2.1) % 4) % 4, Nat.mod_lt _ (by norm_num)⟩, bc.1, bc.2)
      inj' := fun x y h =>
        Prod.ext (congrArg (fun (t : Fin 4 × Fin 4 × Fin 4) => t.2.1) h)
          (congrArg (fun (t : Fin 4 × Fin 4 × Fin 4) => t.2.2) h) }
  have hmem : ∀ t : Fin 4 × Fin 4 × Fin 4,
      (gaussI ^ t.1.1 * (gaussI ^ t.2.1.1) ^ 2 * (gaussI ^ t.2.2.1) ^ 3 = 1) ↔
      ∃ bc : Fin 4 × Fin 4, f bc = t := by
    intro ⟨a, b, c⟩
    have hpow4 : ∀ m : ℕ, gaussI ^ m = 1 ↔ m % 4 = 0 := fun m => by
      have h := omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 m
      unfold omegaQuarterTurnRotor at h
      have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
      constructor
      · intro heq
        match hm : m % 4 with
        | 0 => rfl
        | 1 => rw [h.2.2.1 hm] at heq; exact False.elim (by injection heq with hre _; exact one_ne_zero hre.symm)
        | 2 => rw [h.2.2.2.1 hm] at heq; exact False.elim (by injection heq with hre _; norm_num at hre)
        | 3 => rw [h.2.2.2.2.1 hm] at heq; exact False.elim (by injection heq with hre _; exact one_ne_zero hre.symm)
        | k + 4 => rw [hm] at hlt; linarith
      · exact h.2.1
    have hexp : gaussI ^ a.1 * (gaussI ^ b.1) ^ 2 * (gaussI ^ c.1) ^ 3 =
        gaussI ^ (a.1 + 2 * b.1 + 3 * c.1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [hexp, hpow4]
    constructor
    · intro hmod
      refine ⟨(b, c), ?_⟩
      apply Prod.ext
      · apply Fin.ext
        change (4 - (2 * b.1 + 3 * c.1) % 4) % 4 = a.1
        have ha4 : a.1 < 4 := a.2
        have hadd : (a.1 + (2 * b.1 + 3 * c.1)) % 4 = 0 := by simpa [add_assoc] using hmod
        have hrem : (a.1 + (2 * b.1 + 3 * c.1) % 4) % 4 = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hadd
        by_cases hz : (2 * b.1 + 3 * c.1) % 4 = 0
        · rw [hz, Nat.sub_zero, Nat.mod_self]
          rw [hz, add_zero, Nat.mod_eq_of_lt ha4] at hrem; exact hrem.symm
        · have hne0 : a.1 + (2 * b.1 + 3 * c.1) % 4 = 4 := by
            have hr_lt : (2 * b.1 + 3 * c.1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
            have hle : a.1 + (2 * b.1 + 3 * c.1) % 4 < 8 := by linarith
            have hdvd : 4 ∣ a.1 + (2 * b.1 + 3 * c.1) % 4 := Nat.dvd_of_mod_eq_zero hrem
            rcases hdvd with ⟨k, hk⟩
            have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => by
              rw [hk0, mul_zero] at hk; exact hz (Nat.eq_zero_of_add_eq_zero_left hk))
            have hk_lt : k < 2 := by nlinarith
            have hk1 : k = 1 := by linarith
            linarith
          have hsub : 4 - (2 * b.1 + 3 * c.1) % 4 = a.1 := Nat.sub_eq_of_eq_add hne0.symm
          rw [hsub, Nat.mod_eq_of_lt ha4]
      · rfl
    · rintro ⟨⟨b', c'⟩, h⟩
      injection h with ha hbc
      have hb_eq : b' = b := congrArg Prod.fst hbc
      have hc_eq : c' = c := congrArg Prod.snd hbc
      subst hb_eq hc_eq
      have ha_eq : a.1 = (4 - (2 * b'.1 + 3 * c'.1) % 4) % 4 := by rw [← ha]
      rw [ha_eq]
      have hr_lt : (2 * b'.1 + 3 * c'.1) % 4 ≤ 4 := (Nat.mod_lt _ (by norm_num)).le
      calc ((4 - (2 * b'.1 + 3 * c'.1) % 4) % 4 + 2 * b'.1 + 3 * c'.1) % 4
          = ((4 - (2 * b'.1 + 3 * c'.1) % 4) % 4 + (2 * b'.1 + 3 * c'.1)) % 4 := by
              congr 1; ring
        _ = ((4 - (2 * b'.1 + 3 * c'.1) % 4) % 4 + (2 * b'.1 + 3 * c'.1) % 4) % 4 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = ((4 - (2 * b'.1 + 3 * c'.1) % 4) + (2 * b'.1 + 3 * c'.1) % 4) % 4 := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = 4 % 4 := by rw [Nat.sub_add_cancel hr_lt]
        _ = 0 := by norm_num
  have hsub : (Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter (fun t =>
      gaussI ^ t.1.1 * (gaussI ^ t.2.1.1) ^ 2 * (gaussI ^ t.2.2.1) ^ 3 = 1) =
      (Finset.univ : Finset (Fin 4 × Fin 4)).map f := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact hmem t
  rw [hsub, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- **Unified `Ω = 2` Hinge Theorem:** links `#012` `T8` zero-surplus, `#139` pure-imaginary
    `sAmp` & Mod-12 `11` rail, `#146` negative-grid exit & quarter-turn rotor, and
    `EvenOmegaSquareAndPBExactFlicker` sub-cubic `SQ-A ⊔ P-2` collapse at `Ω(n) = 2`. -/
theorem omega2_hinge_unified_theorem
    {n N_s q_next T : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) (hT : 1 ≤ T)
    (hq_min : ∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p)
    (hn_cop : Nat.Coprime n (FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s))
    (h_sub_cb : n < q_next ^ 3) (hT2 : T % 2 ≠ 0) (hT3 : T % 3 ≠ 0) :
    (fmsPmsZeroSurplus n = 0 ∧ bigOmega n = 2) ∧
    ((isGroup1SQA n ∧ isGroup1PseudoSquare n) ∨
     (isGroup2PureP2 n ∧ isGroup2EvenOmegaPB n ∧ isGroup2PseudoEvenPB n)) ∧
    omegaQuarterTurnRotor (bigOmega5UP n) = ⟨-1, 0⟩ ∧
    evalFullGaussRSC (mkCanonicalFullGaussRSC n) = ⟨-(n : ℤ), 0⟩ ∧
    (∀ g : GaussCanonicalRSC, g.rSpine = 1 → g.cPhase = 1 →
      (evalGaussRSC g = GaussInt.mk (-((T * T : ℕ) : Int)) 0 ↔
        g.sAmp.re = 0 ∧ g.sAmp.im * g.sAmp.im = ((T * T : ℕ) : Int))) ∧
    (((T * T : ℕ) : ℤ) % 12 = 1 ∧ (-((T * T : ℕ) : ℤ)) % 12 = 11) := by
  have hsub := sub_cubic_rough_composite_pure_group1_or_group2a hq_min hn_cop hn hnp h_sub_cb
  have hΩ2 : bigOmega n = 2 := by
    rcases hsub with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h
  have ht8 := (t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero hn hnp).mpr hΩ2
  have hbo : bigOmega5UP n = 2 := hΩ2
  have hrot : omegaQuarterTurnRotor (bigOmega5UP n) = ⟨-1, 0⟩ :=
    (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 (bigOmega5UP n)).2.2.2.1 (by rw [hbo])
  have hev : evalFullGaussRSC (mkCanonicalFullGaussRSC n) = ⟨-(n : ℤ), 0⟩ := by
    rw [(evalFullGaussRSC_mkCanonical (by linarith)).2, hrot]
    ext <;> simp
  refine ⟨⟨ht8, hΩ2⟩, ?_, hrot, hev, ?_, rough_pseudosquare_mod12_rail_split T hT2 hT3⟩
  · rcases hsub with ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  · exact fun g hR hC => neg_pseudosquare_forces_pure_imag_sAmp g T hT hR hC

-- ============================================================================
-- SECTION 3: HNF INTEGRAL IDEALS (`D = 23` NON-UFD) & HURWITZ BOUNDARY CONTROL
-- ============================================================================

/-- Integral ideal in Hermite Normal Form (`a ∣ b`, `c ∣ a`, norm `a * c`) for arbitrary `ℚ(√-D)`. -/
structure IdealHNF (D : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

def idealNorm {D : ℕ} (I : IdealHNF D) : ℕ :=
  I.a * I.c

structure IdealQRSignature (D : ℕ) where
  quotientNorm  : ℕ
  remainderNorm : ℕ
  deriving DecidableEq, Repr

def idealQRSignature {D : ℕ} (A B : IdealHNF D) : IdealQRSignature D :=
  if idealNorm B = 0 then ⟨0, 0⟩
  else ⟨idealNorm A / idealNorm B, idealNorm A % idealNorm B⟩

theorem idealQRSignature_reconstruct {D : ℕ} (A B : IdealHNF D) (hB : 0 < idealNorm B) :
    (idealQRSignature A B).quotientNorm * idealNorm B + (idealQRSignature A B).remainderNorm =
      idealNorm A ∧
    (idealQRSignature A B).remainderNorm < idealNorm B := by
  unfold idealQRSignature
  rw [ite_eq_right (fun h => absurd h (ne_of_gt hB))]
  exact ⟨by rw [mul_comm]; exact Nat.div_add_mod _ _, Nat.mod_lt _ hB⟩

/-- Formal HNF ideal validity predicate in `O_{ℚ(√-D)}`. -/
def IsValidIdealHNF (D : ℕ) (I : IdealHNF D) : Prop :=
  0 < I.c ∧ I.c ∣ I.a ∧ I.c ∣ I.b ∧ I.b < I.a ∧
    (if D % 4 = 3 then I.a * I.c ∣ I.b * I.b + I.b * I.c + ((D + 1) / 4) * I.c * I.c
     else I.a * I.c ∣ I.b * I.b + D * I.c * I.c)

theorem isValidIdealHNF_iff_div_mod3 {D : ℕ} {I : IdealHNF D} (_hD : D % 4 = 3)
    (hdiv : 0 < I.c ∧ I.c ∣ I.a ∧ I.c ∣ I.b) :
    let m := I.a / I.c
    let r := I.b / I.c
    let k := (D + 1) / 4
    I.a * I.c ∣ I.b * I.b + I.b * I.c + k * I.c * I.c ↔ m ∣ (r * r + r + k) := by
  dsimp only; rcases hdiv with ⟨hc, ha, hb⟩
  have ha_eq : I.a / I.c * I.c = I.a := Nat.div_mul_cancel ha
  have hb_eq : I.b / I.c * I.c = I.b := Nat.div_mul_cancel hb
  have hc2 : 0 < I.c * I.c := Nat.mul_pos hc hc
  have hL : (I.b / I.c * (I.b / I.c) + I.b / I.c + (D + 1) / 4) * (I.c * I.c) =
      I.b * I.b + I.b * I.c + ((D + 1) / 4) * I.c * I.c := by
    calc (I.b / I.c * (I.b / I.c) + I.b / I.c + (D + 1) / 4) * (I.c * I.c)
        = (I.b / I.c * I.c) * (I.b / I.c * I.c) + (I.b / I.c * I.c) * I.c + ((D + 1) / 4) * I.c * I.c := by ring
      _ = I.b * I.b + I.b * I.c + ((D + 1) / 4) * I.c * I.c := by rw [hb_eq]
  constructor
  · rintro ⟨t, ht⟩; refine ⟨t, Nat.eq_of_mul_eq_mul_right hc2 ?_⟩
    calc (I.b / I.c * (I.b / I.c) + I.b / I.c + (D + 1) / 4) * (I.c * I.c)
        = I.a * I.c * t := by rw [hL, ht]
      _ = (I.a / I.c * I.c) * I.c * t := by nth_rw 1 [← ha_eq]
      _ = I.a / I.c * t * (I.c * I.c) := by ring
  · rintro ⟨t, ht⟩; refine ⟨t, ?_⟩
    calc I.b * I.b + I.b * I.c + (D + 1) / 4 * I.c * I.c
        = (I.b / I.c * (I.b / I.c) + I.b / I.c + (D + 1) / 4) * (I.c * I.c) := hL.symm
      _ = (I.a / I.c * t) * (I.c * I.c) := by rw [ht]
      _ = (I.a / I.c * I.c) * I.c * t := by ring
      _ = I.a * I.c * t := by rw [ha_eq]

/-- Bezout combination step on `(x1, y1)` and `(x2, y2)` returning `(newX, gcd(|y1|, |y2|))`. -/
def bezoutCombinePair (x1 y1 x2 y2 : ℤ) : ℤ × ℤ :=
  (Int.gcdA y1 y2 * x1 + Int.gcdB y1 y2 * x2, (Int.gcd y1 y2 : ℤ))

/-- Constructive HNF ideal multiplication over `O_{ℚ(√-D)}`. -/
def idealMul {D : ℕ} (I J : IdealHNF D) : IdealHNF D :=
  let k : ℤ := if D % 4 = 3 then (((D + 1) / 4 : ℕ) : ℤ) else (D : ℤ)
  let cCoeff : ℤ := if D % 4 = 3 then 1 else 0
  let g0x : ℤ := ((I.a * J.a : ℕ) : ℤ)
  let g1 : ℤ × ℤ := (((I.a * J.b : ℕ) : ℤ), ((I.a * J.c : ℕ) : ℤ))
  let g2 : ℤ × ℤ := (((J.a * I.b : ℕ) : ℤ), ((J.a * I.c : ℕ) : ℤ))
  let g3 : ℤ × ℤ :=
    (((I.b * J.b : ℕ) : ℤ) - k * ((I.c * J.c : ℕ) : ℤ),
     ((I.b * J.c + J.b * I.c : ℕ) : ℤ) + cCoeff * ((I.c * J.c : ℕ) : ℤ))
  let p12 := bezoutCombinePair g1.1 g1.2 g2.1 g2.2
  let p123 := bezoutCombinePair p12.1 p12.2 g3.1 g3.2
  let curX := p123.1; let c := p123.2
  let a : ℕ :=
    Nat.gcd g0x.natAbs
      (Nat.gcd (g1.1 - (g1.2 / c) * curX).natAbs
        (Nat.gcd (g2.1 - (g2.2 / c) * curX).natAbs (g3.1 - (g3.2 / c) * curX).natAbs))
  if c = 0 ∨ a = 0 then ⟨0, 0, 0⟩ else ⟨a, (curX % (a : ℤ)).toNat, c.toNat⟩

private lemma bezoutCombinePair_nat_dvd (x1 x2 : ℤ) (r y : ℕ) (hr : 0 < r) (hdvd : y % r = 0) :
    bezoutCombinePair x1 (r : ℤ) x2 (y : ℤ) = (x1, (r : ℤ)) := by
  unfold bezoutCombinePair
  have hA : Int.gcdA (r : ℤ) (y : ℤ) = 1 := by
    change Nat.gcdA r y = 1; unfold Nat.gcdA Nat.xgcd
    rw [Nat.xgcdAux_rec hr, hdvd, Nat.xgcd_zero_left]
  have hB : Int.gcdB (r : ℤ) (y : ℤ) = 0 := by
    change Nat.gcdB r y = 0; unfold Nat.gcdB Nat.xgcd
    rw [Nat.xgcdAux_rec hr, hdvd, Nat.xgcd_zero_left]
  have hG : Int.gcd (r : ℤ) (y : ℤ) = r := by
    rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
    exact Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hdvd)
  rw [hA, hB, hG, one_mul, zero_mul, add_zero]

private lemma idealMul_d23_eq {I J R : IdealHNF 23}
    (h0 : 0 < I.a * J.a) (h1 : 0 < I.a * J.c)
    (h2 : (J.a * I.c) % (I.a * J.c) = 0)
    (h3 : (I.b * J.c + J.b * I.c + I.c * J.c) % (I.a * J.c) = 0)
    (ha : Nat.gcd (I.a * J.a)
      (Nat.gcd (((J.a * I.b : ℕ) : ℤ) -
          (((J.a * I.c : ℕ) : ℤ) / ((I.a * J.c : ℕ) : ℤ)) * ((I.a * J.b : ℕ) : ℤ)).natAbs
        ((((I.b * J.b : ℕ) : ℤ) - 6 * ((I.c * J.c : ℕ) : ℤ) -
          (((I.b * J.c + J.b * I.c + I.c * J.c : ℕ) : ℤ) / ((I.a * J.c : ℕ) : ℤ)) *
            ((I.a * J.b : ℕ) : ℤ)).natAbs)) = R.a)
    (hb : ((I.a * J.b : ℕ) : ℤ) % (R.a : ℤ) = (R.b : ℤ))
    (hc : I.a * J.c = R.c) :
    idealMul I J = R := by
  unfold idealMul; dsimp only
  have h23 : (23 : ℕ) % 4 = 3 := by norm_num
  have hk : (((23 + 1) / 4 : ℕ) : ℤ) = 6 := by norm_num
  simp only [h23, ↓reduceIte, hk, one_mul]
  have hg3y : ((I.b * J.c + J.b * I.c : ℕ) : ℤ) + ((I.c * J.c : ℕ) : ℤ) =
      ((I.b * J.c + J.b * I.c + I.c * J.c : ℕ) : ℤ) := by push_cast; ring
  rw [hg3y, bezoutCombinePair_nat_dvd _ _ (I.a * J.c) (J.a * I.c) h1 h2]
  dsimp only
  rw [bezoutCombinePair_nat_dvd _ _ (I.a * J.c) (I.b * J.c + J.b * I.c + I.c * J.c) h1 h3]
  dsimp only
  have hc_ne : ((I.a * J.c : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt h1)
  rw [Int.ediv_self hc_ne, one_mul, sub_self, Int.natAbs_zero, Nat.gcd_zero_left,
    Int.natAbs_natCast]
  rw [ite_eq_right (fun h => by
    rcases h with hc0 | ha0
    · exact hc_ne hc0
    · exact Nat.ne_of_gt h0 (Nat.gcd_eq_zero_iff.mp ha0).1), Int.toNat_natCast]
  rcases R with ⟨ra, rb, rc⟩
  dsimp only at ha hb hc ⊢
  rw [ha, hb, Int.toNat_natCast, hc]

/-- **`CGA-GUARD-B1` (`D = 23` Element Non-UFD Falsification):** in `ℤ[(1+√-23)/2]`
    (`η² - η + 6 = 0`, norm `a² + ab + 6b²`), no elements have norm `2` or `3`, while `2 * 3 = 6`
    equals `N(η)` and the norm-`36` principal ideal factors into 4 prime ideals of norms `2, 2, 3, 3`. -/
theorem d23_element_nonUFD_counterexample :
    (∀ a b : ℤ, a * a + a * b + 6 * (b * b) ≠ 2 ∧ a * a + a * b + 6 * (b * b) ≠ 3) ∧
    (2 * 3 = 6 ∧ (0 : ℤ) ^ 2 + 0 * 1 + 6 * 1 ^ 2 = 6) ∧
    idealNorm (⟨6, 0, 6⟩ : IdealHNF 23) =
      idealNorm (⟨2, 0, 1⟩ : IdealHNF 23) * idealNorm (⟨2, 1, 1⟩ : IdealHNF 23) *
      idealNorm (⟨3, 0, 1⟩ : IdealHNF 23) * idealNorm (⟨3, 2, 1⟩ : IdealHNF 23) := by
  refine ⟨fun a b => ?_, ⟨by norm_num, by norm_num⟩, by norm_num [idealNorm]⟩
  have h4 : 4 * (a * a + a * b + 6 * (b * b)) = (2 * a + b) ^ 2 + 23 * (b * b) := by ring
  by_cases hb0 : b = 0
  · subst hb0
    simp only [mul_zero, add_zero]
    have hsq23 : a * a ≠ 2 ∧ a * a ≠ 3 := by
      rcases le_or_gt a 0 with ha | ha
      · by_cases ha2 : a ≤ -2
        · constructor <;> (intro h; nlinarith)
        · rcases eq_or_lt_of_le ha with rfl | hlt
          · constructor <;> norm_num
          · have ha1 : a = -1 := by linarith
            subst ha1; constructor <;> norm_num
      · by_cases ha2 : 2 ≤ a
        · constructor <;> (intro h; nlinarith)
        · have ha1 : a = 1 := by linarith
          subst ha1; constructor <;> norm_num
    exact hsq23
  · have hb1 : 1 ≤ b * b := by
      have := Int.one_le_abs hb0
      rcases abs_cases b with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith
    have hge : 23 ≤ 4 * (a * a + a * b + 6 * (b * b)) := by
      rw [h4]; nlinarith [sq_nonneg (2 * a + b)]
    exact ⟨by linarith, by linarith⟩

/-- Invalid HNF falsification (`⟨3, 1, 1⟩` fails `3 ∣ 8` at `D = 23`). -/
theorem d23_invalid_hnf_311 : ¬ IsValidIdealHNF 23 ⟨3, 1, 1⟩ := by
  intro ⟨_, _, _, _, h⟩
  have h23 : (23 : ℕ) % 4 = 3 := by norm_num
  simp only [h23, ↓reduceIte] at h
  rcases h with ⟨k, hk⟩
  rcases Nat.lt_or_ge k 3 with hlt | hge <;> linarith

/-- Valid prime ideals and exact HNF ideal multiplication for `D = 23`. -/
theorem d23_valid_prime_ideals_and_exact_mul :
    (IsValidIdealHNF 23 ⟨2, 0, 1⟩ ∧ IsValidIdealHNF 23 ⟨2, 1, 1⟩ ∧
     IsValidIdealHNF 23 ⟨3, 0, 1⟩ ∧ IsValidIdealHNF 23 ⟨3, 2, 1⟩ ∧
     IsValidIdealHNF 23 ⟨6, 0, 6⟩) ∧
    idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩ = ⟨2, 0, 2⟩ ∧
    idealMul (⟨3, 0, 1⟩ : IdealHNF 23) ⟨3, 2, 1⟩ = ⟨3, 0, 3⟩ ∧
    idealMul (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩)
      (idealMul ⟨3, 0, 1⟩ ⟨3, 2, 1⟩) = ⟨6, 0, 6⟩ ∧
    idealMul (idealMul (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩) ⟨3, 0, 1⟩)
      ⟨3, 2, 1⟩ = ⟨6, 0, 6⟩ := by
  have h23 : (23 : ℕ) % 4 = 3 := by norm_num
  have h201 : IsValidIdealHNF 23 ⟨2, 0, 1⟩ := by simp only [IsValidIdealHNF, h23, ↓reduceIte]; exact ⟨by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num, ⟨3, by norm_num⟩⟩
  have h211 : IsValidIdealHNF 23 ⟨2, 1, 1⟩ := by simp only [IsValidIdealHNF, h23, ↓reduceIte]; exact ⟨by norm_num, ⟨2, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num, ⟨4, by norm_num⟩⟩
  have h301 : IsValidIdealHNF 23 ⟨3, 0, 1⟩ := by simp only [IsValidIdealHNF, h23, ↓reduceIte]; exact ⟨by norm_num, ⟨3, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num, ⟨2, by norm_num⟩⟩
  have h321 : IsValidIdealHNF 23 ⟨3, 2, 1⟩ := by simp only [IsValidIdealHNF, h23, ↓reduceIte]; exact ⟨by norm_num, ⟨3, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num, ⟨4, by norm_num⟩⟩
  have h606 : IsValidIdealHNF 23 ⟨6, 0, 6⟩ := by simp only [IsValidIdealHNF, h23, ↓reduceIte]; exact ⟨by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num, ⟨6, by norm_num⟩⟩
  have hm2 : idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩ = ⟨2, 0, 2⟩ := idealMul_d23_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm3 : idealMul (⟨3, 0, 1⟩ : IdealHNF 23) ⟨3, 2, 1⟩ = ⟨3, 0, 3⟩ := idealMul_d23_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm6 : idealMul (⟨2, 0, 2⟩ : IdealHNF 23) ⟨3, 0, 3⟩ = ⟨6, 0, 6⟩ := idealMul_d23_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm23 : idealMul (⟨2, 0, 2⟩ : IdealHNF 23) ⟨3, 0, 1⟩ = ⟨6, 0, 2⟩ := idealMul_d23_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm6' : idealMul (⟨6, 0, 2⟩ : IdealHNF 23) ⟨3, 2, 1⟩ = ⟨6, 0, 6⟩ := idealMul_d23_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨h201, h211, h301, h321, h606⟩, hm2, hm3, by rw [hm2, hm3]; exact hm6, by rw [hm2, hm23]; exact hm6'⟩

/-- Norm multiplicativity across the `D = 23` HNF ideal products. -/
theorem idealNorm_idealMul_d23 :
    idealNorm (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩) =
      idealNorm (⟨2, 0, 1⟩ : IdealHNF 23) * idealNorm (⟨2, 1, 1⟩ : IdealHNF 23) ∧
    idealNorm (idealMul (⟨3, 0, 1⟩ : IdealHNF 23) ⟨3, 2, 1⟩) =
      idealNorm (⟨3, 0, 1⟩ : IdealHNF 23) * idealNorm (⟨3, 2, 1⟩ : IdealHNF 23) ∧
    idealNorm (idealMul (⟨2, 0, 2⟩ : IdealHNF 23) ⟨3, 0, 3⟩) =
      idealNorm (⟨2, 0, 2⟩ : IdealHNF 23) * idealNorm (⟨3, 0, 3⟩ : IdealHNF 23) := by
  have hm := d23_valid_prime_ideals_and_exact_mul
  have hm6 : idealMul (⟨2, 0, 2⟩ : IdealHNF 23) ⟨3, 0, 3⟩ = ⟨6, 0, 6⟩ := by rw [← hm.2.1, ← hm.2.2.1]; exact hm.2.2.2.1
  rw [hm.2.1, hm.2.2.1, hm6]; norm_num [idealNorm]

/-- **`CGA-GUARD-D1`/`D2` (4D Quaternionic Boundary Control):**
    Lipschitz `ℍ_L` fails Euclidean reduction at `((1,1,1,1), (2,0,0,0))` (`min N(r) = 4 = N(β)`),
    and quaternion basis multiplication breaks commutative quarter-turn rotors (`(ij)(ji) = +1 ≠ -1 = (ij)^2`). -/
theorem hurwitz_and_lipschitz_boundary_controls :
    (∀ q0 q1 q2 q3 : ℤ,
      (1 - 2 * q0) ^ 2 + (1 - 2 * q1) ^ 2 + (1 - 2 * q2) ^ 2 + (1 - 2 * q3) ^ 2 ≥ 2 ^ 2) ∧
    (let mulQ : (ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ) :=
      fun x y =>
        (x.1 * y.1 - x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2,
         x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1,
         x.1 * y.2.2.1 - x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + x.2.2.2 * y.2.1,
         x.1 * y.2.2.2 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1 + x.2.2.2 * y.1)
     let qi : ℤ × ℤ × ℤ × ℤ := (0, 1, 0, 0)
     let qj : ℤ × ℤ × ℤ × ℤ := (0, 0, 1, 0)
     mulQ (mulQ qi qj) (mulQ qj qi) = (1, 0, 0, 0) ∧
     mulQ (mulQ qi qj) (mulQ qi qj) = (-1, 0, 0, 0)) := by
  have hodd : ∀ q : ℤ, 1 ≤ (1 - 2 * q) ^ 2 := fun q => by
    by_cases hq : q ≤ 0
    · have : 1 ≤ 1 - 2 * q := by linarith
      nlinarith
    · have : 1 ≤ 2 * q - 1 := by linarith
      have : (1 - 2 * q) ^ 2 = (2 * q - 1) ^ 2 := by ring
      rw [this]; nlinarith
  refine ⟨fun q0 q1 q2 q3 => ?_, ?_⟩
  · have h0 := hodd q0; have h1 := hodd q1; have h2 := hodd q2; have h3 := hodd q3; linarith
  · constructor <;> rfl

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
