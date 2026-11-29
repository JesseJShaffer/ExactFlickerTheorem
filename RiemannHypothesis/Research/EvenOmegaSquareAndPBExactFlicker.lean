module

public import FlickerWaveform.ExactFlicker
public import FlickerWaveform.ExactSpeciesBridge
public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import ExactSpecies.PseudoExactSpeciesDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega eDepthExec eMaxExec)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (sqExp sqInd)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (IndexedRSC5Tuple indexedRSC5Of IsPurePk indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 classify5Tuple exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions
  (pseudoRankModelA pseudoRankModelB IsChain2PseudoSquare)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions
  (PseudoSpecies9 presenceCoarse9Of pseudoSpeciesOf)
open ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition (bFilterW)
open ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection
  (isPseudoSquare modelB_rank_one_dichotomy_and_cube_split
    roughCoset_sub_cubic_pure_semiprime_or_sqa)
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge
  (wavesetFlicker5MarkerPoly fiveMarkerDeg
    exactSpeciesOf_ne_unit_of_ge_two mem_thirteen_species_of_ne_unit)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
  (wavesetPlacementMonomial pulseGridFlickerPoly quotientZoneFlickerPoly
    gpfMaxPrime pulseGridFlickerPoly_eq_quotientZoneFlickerPoly)

/-! ## Section 1: Elementary Native-Arithmetic Helpers (Pure Discrete) -/

private lemma natMin_one_succ (k : ℕ) : natMin 1 (k + 1) = 1 := by
  unfold natMin
  have hsub : 1 - (k + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le k))
  rw [hsub]

private lemma eq_zero_of_natMin_one_eq_zero {m : ℕ} (h : natMin 1 m = 0) : m = 0 := by
  cases m with
  | zero => rfl
  | succ k =>
    exfalso
    rw [natMin_one_succ k] at h
    exact Nat.one_ne_zero h

private lemma zero_pow_eq_ite_int (m : ℕ) :
    (0 : ℤ) ^ m = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ k => simp [pow_succ]

private lemma neg_one_pow_eq_ite_mod_two (m : ℕ) :
    (-1 : ℤ) ^ m = if m % 2 = 0 then 1 else -1 := by
  have hdiv : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  have hlt : m % 2 < 2 := Nat.mod_lt m (by norm_num)
  rw [← hdiv, pow_add, pow_mul]
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rw [hsq, one_pow, one_mul]
  cases hrem : m % 2 with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ j =>
      exfalso
      rw [hrem] at hlt
      exact Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))) hlt

/-- Native conservation: `I.j = 0 ↔ I.B = 0` for every `n : ℕ`. -/
theorem indexedRSC5_j_eq_zero_iff_B_eq_zero (n : ℕ) :
    (indexedRSC5Of n).j = 0 ↔ (indexedRSC5Of n).B = 0 := by
  simp only [indexedRSC5Of, Finset.sum_eq_zero_iff]
  constructor
  · intro hj p hp
    exact eq_zero_of_natMin_one_eq_zero (hj p hp)
  · intro hB p hp
    rw [sqInd, hB p hp]
    rfl

/-! ## Section 2: Target Group Predicates (Exact Species & PseudoSpecies) -/

/-- Group 1a: Exact prime squares `SQ-A` (`p^2`). -/
def isGroup1SQA (n : ℕ) : Prop :=
  exactSpeciesOf n = .SQ_A

/-- Group 1b: Full pure square backbone (`SQ-A ⊔ SQ-B ⊔ SQ/SQ`). -/
def isGroup1PureSquareBackbone (n : ℕ) : Prop :=
  exactSpeciesOf n = .SQ_A ∨ exactSpeciesOf n = .SQ_B ∨ exactSpeciesOf n = .SQ_SQ

/-- Group 1b (PseudoSpecies): Chain-2 PseudoSquare `.PS_SQ` (`T^2`, `T ≥ 2`). -/
def isGroup1PseudoSquare (n : ℕ) : Prop :=
  pseudoSpeciesOf n = .PS_SQ

/-- Group 2a: Distinct semiprimes `PureP(2)` (`P-2`, `p_1 * p_2`). -/
def isGroup2PureP2 (n : ℕ) : Prop :=
  IsPurePk 2 n

/-- Group 2b: Squarefree even-`Ω` `P-B` (`PureP(2m)`, `m ≥ 1`). -/
def isGroup2EvenOmegaPB (n : ℕ) : Prop :=
  exactSpeciesOf n = .P_B ∧ bigOmega n % 2 = 0

/-- Group 2b (PseudoSpecies): Even Model-B rank `.PS_PB`. -/
def isGroup2PseudoEvenPB (n : ℕ) : Prop :=
  pseudoSpeciesOf n = .PS_PB ∧ pseudoRankModelB (indexedRSC5Of n) % 2 = 0

/-- Group 2c: All even-`Ω` composites (`n ≥ 2`, `2 ∣ Ω(n)`). -/
def isGroup2AllEvenOmegaComp (n : ℕ) : Prop :=
  2 ≤ n ∧ bigOmega n % 2 = 0

/-- Residual mixed powered even-`Ω` composites (`T ≥ 2` and `A_sq > 1`, `2 ∣ Ω(n)`). -/
def isGroup2MixedEvenOmega (n : ℕ) : Prop :=
  2 ≤ n ∧
  1 ≤ (indexedRSC5Of n).B + (indexedRSC5Of n).ell ∧
  1 ≤ (indexedRSC5Of n).k + (indexedRSC5Of n).ell ∧
  bigOmega n % 2 = 0

instance : DecidablePred isGroup1SQA :=
  fun n => inferInstanceAs (Decidable (exactSpeciesOf n = .SQ_A))

instance : DecidablePred isGroup1PureSquareBackbone :=
  fun n => inferInstanceAs
    (Decidable (exactSpeciesOf n = .SQ_A ∨ exactSpeciesOf n = .SQ_B ∨ exactSpeciesOf n = .SQ_SQ))

instance : DecidablePred isGroup1PseudoSquare :=
  fun n => inferInstanceAs (Decidable (pseudoSpeciesOf n = .PS_SQ))

instance : DecidablePred isGroup2PureP2 :=
  fun n => inferInstanceAs
    (Decidable (1 ≤ n ∧ (indexedRSC5Of n).k = 2 ∧ (indexedRSC5Of n).j = 0 ∧ (indexedRSC5Of n).ell = 0))

instance : DecidablePred isGroup2EvenOmegaPB :=
  fun n => inferInstanceAs (Decidable (exactSpeciesOf n = .P_B ∧ bigOmega n % 2 = 0))

instance : DecidablePred isGroup2PseudoEvenPB :=
  fun n => inferInstanceAs
    (Decidable (pseudoSpeciesOf n = .PS_PB ∧ pseudoRankModelB (indexedRSC5Of n) % 2 = 0))

instance : DecidablePred isGroup2AllEvenOmegaComp :=
  fun n => inferInstanceAs (Decidable (2 ≤ n ∧ bigOmega n % 2 = 0))

instance : DecidablePred isGroup2MixedEvenOmega :=
  fun n => inferInstanceAs
    (Decidable (2 ≤ n ∧ 1 ≤ (indexedRSC5Of n).B + (indexedRSC5Of n).ell ∧
      1 ≤ (indexedRSC5Of n).k + (indexedRSC5Of n).ell ∧ bigOmega n % 2 = 0))

/-! ## Section 3: Exact Species ↔ PseudoSpecies Coincidence Theorems -/

/-- Group 1b Exact ↔ PseudoSpecies coincidence on any `IndexedRSC5Tuple`. -/
theorem classify5Tuple_pureSquare_iff_presenceCoarse9_PSSQ (I : IndexedRSC5Tuple) :
    (classify5Tuple I = .SQ_A ∨ classify5Tuple I = .SQ_B ∨ classify5Tuple I = .SQ_SQ) ↔
      presenceCoarse9Of I = .PS_SQ := by
  unfold classify5Tuple presenceCoarse9Of
  by_cases h1 : (I.k == 0 && I.j == 0 && I.ell == 0) = true
  · simp [h1]
  · by_cases h2 : (I.j == 0 && I.ell == 0) = true
    · by_cases hk1 : (I.k == 1) = true <;> simp [h1, h2, hk1]
    · by_cases h3 : (I.k == 0 && I.ell == 0) = true
      · by_cases hj1 : (I.j == 1) = true
        · by_cases hB1 : (I.B == 1) = true <;> simp [h1, h2, h3, hj1, hB1]
        · simp [h1, h2, h3, hj1]
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp

/-- Group 2 `P-B` Exact ↔ PseudoSpecies coincidence on any `IndexedRSC5Tuple`. -/
theorem classify5Tuple_PB_iff_presenceCoarse9_PSPB (I : IndexedRSC5Tuple) :
    classify5Tuple I = .P_B ↔ presenceCoarse9Of I = .PS_PB := by
  unfold classify5Tuple presenceCoarse9Of
  by_cases h1 : (I.k == 0 && I.j == 0 && I.ell == 0) = true
  · simp [h1]
  · by_cases h2 : (I.j == 0 && I.ell == 0) = true
    · by_cases hk1 : (I.k == 1) = true <;> simp [h1, h2, hk1]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp

/-- On `.P_B` / `.PS_PB`, `ρ_A = ρ_B = k = Ω` identically, so Group 2b Exact ↔ PseudoSpecies. -/
theorem group1_and_group2b_exact_iff_pseudo {n : ℕ} (hn : 1 ≤ n) :
    (isGroup1PureSquareBackbone n ↔ isGroup1PseudoSquare n) ∧
    (isGroup2EvenOmegaPB n ↔ isGroup2PseudoEvenPB n) ∧
    (exactSpeciesOf n = .P_B →
      pseudoRankModelA (indexedRSC5Of n) = bigOmega n ∧
      pseudoRankModelB (indexedRSC5Of n) = bigOmega n) := by
  have hcons := indexedRSC5_omega_and_bigOmega_conservation hn
  have hΩ : (indexedRSC5Of n).k + 2 * (indexedRSC5Of n).B + 3 * (indexedRSC5Of n).ell = bigOmega n :=
    hcons.2.2.2.2.2.2
  have hPB_ranks : exactSpeciesOf n = .P_B →
      pseudoRankModelA (indexedRSC5Of n) = bigOmega n ∧
      pseudoRankModelB (indexedRSC5Of n) = bigOmega n := by
    intro hPB
    have hI : (indexedRSC5Of n).j = 0 ∧ (indexedRSC5Of n).ell = 0 := by
      unfold exactSpeciesOf classify5Tuple at hPB
      by_cases h1 : ((indexedRSC5Of n).k == 0 && (indexedRSC5Of n).j == 0 &&
          (indexedRSC5Of n).ell == 0) = true
      · simp [h1] at hPB
      · by_cases h2 : ((indexedRSC5Of n).j == 0 && (indexedRSC5Of n).ell == 0) = true
        · simpa [Bool.and_eq_true, beq_iff_eq] using h2
        · exfalso
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hPB
          split_ifs at hPB
    have hB : (indexedRSC5Of n).B = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero n).mp hI.1
    constructor
    · unfold pseudoRankModelA
      rw [← hΩ, hB, hI.2]
    · unfold pseudoRankModelB
      rw [← hΩ, hB, hI.2]
      have hmin : natMin 1 (0 + 0) = 0 := rfl
      rw [hmin]
  refine ⟨classify5Tuple_pureSquare_iff_presenceCoarse9_PSSQ (indexedRSC5Of n), ?_, hPB_ranks⟩
  constructor
  · rintro ⟨hPB, hev⟩
    refine ⟨(classify5Tuple_PB_iff_presenceCoarse9_PSPB (indexedRSC5Of n)).mp hPB, ?_⟩
    rw [(hPB_ranks hPB).2]
    exact hev
  · rintro ⟨hPSPB, hev⟩
    have hPB := (classify5Tuple_PB_iff_presenceCoarse9_PSPB (indexedRSC5Of n)).mpr hPSPB
    refine ⟨hPB, ?_⟩
    rw [← (hPB_ranks hPB).2]
    exact hev

/-! ## Section 4: Generalized 5-Marker Exact Flicker & Model-B Walsh–Hadamard Selectors -/

/-- Evaluation points on `MvPolynomial (Fin 5) ℤ` (`0=u, 1=v_0, 2=w, 3=h, 4=a`). -/
def evOmegaParity (i : Fin 5) : ℤ :=
  match i.1 with
  | 0 => -1
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | _ => 1

def evPureSquareSpine (i : Fin 5) : ℤ :=
  match i.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | _ => 1

def evSquarefreeSpine (i : Fin 5) : ℤ :=
  match i.1 with
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | _ => 1

def evMobiusSpine (i : Fin 5) : ℤ :=
  match i.1 with
  | 0 => -1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | _ => 1

@[simp] private lemma evOmegaParity_0 : evOmegaParity 0 = -1 := rfl
@[simp] private lemma evOmegaParity_1 : evOmegaParity 1 = 1 := rfl
@[simp] private lemma evOmegaParity_2 : evOmegaParity 2 = -1 := rfl
@[simp] private lemma evOmegaParity_3 : evOmegaParity 3 = 1 := rfl
@[simp] private lemma evOmegaParity_4 : evOmegaParity 4 = 1 := rfl

@[simp] private lemma evPureSquareSpine_0 : evPureSquareSpine 0 = 0 := rfl
@[simp] private lemma evPureSquareSpine_1 : evPureSquareSpine 1 = 1 := rfl
@[simp] private lemma evPureSquareSpine_2 : evPureSquareSpine 2 = 0 := rfl
@[simp] private lemma evPureSquareSpine_3 : evPureSquareSpine 3 = 1 := rfl
@[simp] private lemma evPureSquareSpine_4 : evPureSquareSpine 4 = 1 := rfl

@[simp] private lemma evSquarefreeSpine_0 : evSquarefreeSpine 0 = 1 := rfl
@[simp] private lemma evSquarefreeSpine_1 : evSquarefreeSpine 1 = 0 := rfl
@[simp] private lemma evSquarefreeSpine_2 : evSquarefreeSpine 2 = 0 := rfl
@[simp] private lemma evSquarefreeSpine_3 : evSquarefreeSpine 3 = 1 := rfl
@[simp] private lemma evSquarefreeSpine_4 : evSquarefreeSpine 4 = 1 := rfl

@[simp] private lemma evMobiusSpine_0 : evMobiusSpine 0 = -1 := rfl
@[simp] private lemma evMobiusSpine_1 : evMobiusSpine 1 = 0 := rfl
@[simp] private lemma evMobiusSpine_2 : evMobiusSpine 2 = 0 := rfl
@[simp] private lemma evMobiusSpine_3 : evMobiusSpine 3 = 1 := rfl
@[simp] private lemma evMobiusSpine_4 : evMobiusSpine 4 = 1 := rfl

/-- Discrete Liouville parity `(-1)^Ω(n)` and Pseudo-Model B parity `(-1)^{ρ_B(n)}`. -/
def liouvilleParityZ (n : ℕ) : ℤ := (-1 : ℤ) ^ (bigOmega n)
def pseudoModelBParityZ (n : ℕ) : ℤ := (-1 : ℤ) ^ (pseudoRankModelB (indexedRSC5Of n))

/-- Pointwise conditional WaveSet Flicker selectors (`b_W(r) * [...]`) for Groups 1 & 2. -/
noncomputable def flickerGroup1SQA (A W t r : ℕ) : ℤ :=
  (bFilterW W r : ℤ) * (wavesetFlicker5MarkerPoly A t r).coeff (fiveMarkerDeg 0 1 0 0 1)

noncomputable def flickerGroup1PseudoSquare (A W t r : ℕ) : ℤ :=
  (bFilterW W r : ℤ) * MvPolynomial.eval evPureSquareSpine (wavesetFlicker5MarkerPoly A t r)

noncomputable def flickerGroup2PureP2 (A W t r : ℕ) : ℤ :=
  (bFilterW W r : ℤ) * (wavesetFlicker5MarkerPoly A t r).coeff (fiveMarkerDeg 2 0 0 0 0)

noncomputable def flickerGroup2EvenOmegaPB (A W t r : ℕ) : ℤ :=
  (bFilterW W r : ℤ) *
    ((MvPolynomial.eval evSquarefreeSpine (wavesetFlicker5MarkerPoly A t r) +
      MvPolynomial.eval evMobiusSpine (wavesetFlicker5MarkerPoly A t r)) / 2)

noncomputable def flickerGroup2AllEvenOmega (A W t r : ℕ) : ℤ :=
  (bFilterW W r : ℤ) *
    ((1 + MvPolynomial.eval evOmegaParity (wavesetFlicker5MarkerPoly A t r)) / 2)

/-- **Master 5-Marker WaveSet Evaluation & Model-B Walsh–Hadamard Parity Theorem:**
For every WaveSet coordinate `X = A * t + r ≥ 2`:
1. `eval evOmegaParity Φ = (-1)^Ω(X) = liouvilleParityZ X`,
2. `eval evPureSquareSpine Φ = [X ∈ PS_SQ] = [X ∈ SQ-A ⊔ SQ-B ⊔ SQ/SQ]`,
3. `eval evSquarefreeSpine Φ = [B + ℓ = 0]` and `eval evMobiusSpine Φ = [B + ℓ = 0] * (-1)^Ω(X)`,
4. `liouvilleParityZ X * pseudoModelBParityZ X = if B + ℓ = 0 then 1 else -1`,
5. Exact 3-way Walsh–Hadamard even-`Ω` conservation:
   `[2 ∣ Ω(X)] = [X ∈ PS_SQ] + [X ∈ EvenΩ-PB] + [X ∈ MixedEvenΩ]`. -/
theorem wavesetFlicker_walshHadamard_and_evenOmega_partition {A t r : ℕ}
    (hX2 : 2 ≤ A * t + r) :
    let X := A * t + r
    let I := indexedRSC5Of X
    let Φ := wavesetFlicker5MarkerPoly A t r
    MvPolynomial.eval evOmegaParity Φ = liouvilleParityZ X ∧
    MvPolynomial.eval evPureSquareSpine Φ = (if isGroup1PseudoSquare X then 1 else 0) ∧
    MvPolynomial.eval evSquarefreeSpine Φ = (if I.B + I.ell = 0 then 1 else 0) ∧
    MvPolynomial.eval evMobiusSpine Φ = (if I.B + I.ell = 0 then liouvilleParityZ X else 0) ∧
    liouvilleParityZ X * pseudoModelBParityZ X = (if I.B + I.ell = 0 then 1 else -1) ∧
    ((if isGroup2AllEvenOmegaComp X then (1 : ℤ) else 0) =
      (if isGroup1PseudoSquare X then 1 else 0) +
      (if isGroup2EvenOmegaPB X then 1 else 0) +
      (if isGroup2MixedEvenOmega X then 1 else 0)) := by
  intro X I Φ
  have hX1 : 1 ≤ X := le_trans (by norm_num) hX2
  have hcons := indexedRSC5_omega_and_bigOmega_conservation hX1
  have hs_le_l : I.s ≤ I.ell := hcons.2.1
  have hj0_eq : I.j0 = I.j - I.s := hcons.2.2.1
  have hΩ : I.k + 2 * I.B + 3 * I.ell = bigOmega X := hcons.2.2.2.2.2.2
  have hLiou : (-1 : ℤ) ^ (I.k + I.ell) = liouvilleParityZ X := by
    unfold liouvilleParityZ
    have hsplit : bigOmega X = (I.k + I.ell) + 2 * (I.B + I.ell) := by
      rw [← hΩ]; ring
    conv_rhs => rw [hsplit, pow_add, pow_mul]
    have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
    conv_rhs => rw [hsq, one_pow, mul_one]
  have hne_unit : exactSpeciesOf X ≠ .UNIT := exactSpeciesOf_ne_unit_of_ge_two hX2
  have hnot_all0 : ¬ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 0) := by
    intro h0
    apply hne_unit
    have hk0 : (indexedRSC5Of X).k = 0 := h0.1
    have hj0 : (indexedRSC5Of X).j = 0 := h0.2.1
    have hl0 : (indexedRSC5Of X).ell = 0 := h0.2.2
    unfold exactSpeciesOf classify5Tuple
    rw [hk0, hj0, hl0]
    simp
  have hsqf_iff : (I.j0 = 0 ∧ I.ell = 0) ↔ I.B + I.ell = 0 := by
    constructor
    · rintro ⟨hj0, hl0⟩
      have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hl0 ▸ hs_le_l)
      have hj : I.j = 0 := by
        rw [hj0_eq, hs0, Nat.sub_zero] at hj0
        exact hj0
      have hB : I.B = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero X).mp hj
      rw [hB, hl0]
    · intro hBl
      have hB : I.B = 0 := (Nat.add_eq_zero_iff.mp hBl).1
      have hl0 : I.ell = 0 := (Nat.add_eq_zero_iff.mp hBl).2
      have hj : I.j = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero X).mpr hB
      have hs0 : I.s = 0 := Nat.eq_zero_of_le_zero (hl0 ▸ hs_le_l)
      refine ⟨?_, hl0⟩
      rw [hj0_eq, hj, hs0]
  have h1 : MvPolynomial.eval evOmegaParity Φ = liouvilleParityZ X := by
    simp only [Φ, wavesetFlicker5MarkerPoly, map_mul, map_pow, MvPolynomial.eval_X,
      evOmegaParity_0, evOmegaParity_1, evOmegaParity_2, evOmegaParity_3, evOmegaParity_4,
      one_pow, mul_one, ← pow_add]
    exact hLiou
  have hPSSQ_iff : isGroup1PseudoSquare X ↔ (I.k = 0 ∧ I.ell = 0) := by
    unfold isGroup1PseudoSquare pseudoSpeciesOf presenceCoarse9Of
    dsimp only [I, X]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h
      by_cases h1 : ((indexedRSC5Of (A * t + r)).k = 0 ∧ (indexedRSC5Of (A * t + r)).j = 0) ∧
          (indexedRSC5Of (A * t + r)).ell = 0
      · simp [h1] at h
      · by_cases h2 : (indexedRSC5Of (A * t + r)).j = 0 ∧ (indexedRSC5Of (A * t + r)).ell = 0
        · by_cases hk0 : (indexedRSC5Of (A * t + r)).k = 0
          · exact False.elim (h1 ⟨⟨hk0, h2.1⟩, h2.2⟩)
          · simp only [hk0, h2.1, h2.2, and_self, false_and, ↓reduceIte] at h; split_ifs at h
        · by_cases h3 : (indexedRSC5Of (A * t + r)).k = 0 ∧ (indexedRSC5Of (A * t + r)).ell = 0
          · exact h3
          · exfalso; simp only [h1, h2, h3, ↓reduceIte] at h; split_ifs at h
    · rintro ⟨hk0, hl0⟩
      have hj_ne : (indexedRSC5Of (A * t + r)).j ≠ 0 := fun hj0 => hnot_all0 ⟨hk0, hj0, hl0⟩
      simp [hk0, hl0, hj_ne]
  have h2 : MvPolynomial.eval evPureSquareSpine Φ = (if isGroup1PseudoSquare X then 1 else 0) := by
    simp only [Φ, wavesetFlicker5MarkerPoly, map_mul, map_pow, MvPolynomial.eval_X,
      evPureSquareSpine_0, evPureSquareSpine_1, evPureSquareSpine_2, evPureSquareSpine_3,
      evPureSquareSpine_4, one_pow, mul_one, zero_pow_eq_ite_int]
    simp only [hPSSQ_iff]
    dsimp only [I, X]
    by_cases hk0 : (indexedRSC5Of (A * t + r)).k = 0 <;>
      by_cases hl0 : (indexedRSC5Of (A * t + r)).ell = 0 <;> simp [hk0, hl0]
  have h3 : MvPolynomial.eval evSquarefreeSpine Φ = (if I.B + I.ell = 0 then 1 else 0) := by
    simp only [Φ, wavesetFlicker5MarkerPoly, map_mul, map_pow, MvPolynomial.eval_X,
      evSquarefreeSpine_0, evSquarefreeSpine_1, evSquarefreeSpine_2, evSquarefreeSpine_3,
      evSquarefreeSpine_4, one_pow, mul_one, zero_pow_eq_ite_int]
    simp only [← hsqf_iff]
    dsimp only [I, X]
    by_cases hj0 : (indexedRSC5Of (A * t + r)).j0 = 0 <;>
      by_cases hl0 : (indexedRSC5Of (A * t + r)).ell = 0 <;> simp [hj0, hl0]
  have h4 : MvPolynomial.eval evMobiusSpine Φ = (if I.B + I.ell = 0 then liouvilleParityZ X else 0) := by
    simp only [Φ, wavesetFlicker5MarkerPoly, map_mul, map_pow, MvPolynomial.eval_X,
      evMobiusSpine_0, evMobiusSpine_1, evMobiusSpine_2, evMobiusSpine_3,
      evMobiusSpine_4, one_pow, mul_one, zero_pow_eq_ite_int]
    simp only [← hsqf_iff]
    dsimp only [I, X]
    by_cases hj0 : (indexedRSC5Of (A * t + r)).j0 = 0 <;>
      by_cases hl0 : (indexedRSC5Of (A * t + r)).ell = 0
    · simp only [hj0, hl0, and_self, ↓reduceIte]
      rw [← hLiou]
      dsimp only [I, X]
      rw [hl0, Nat.add_zero, mul_one, mul_one]
    · simp [hj0, hl0]
    · simp [hj0, hl0]
    · simp [hj0, hl0]
  have h5 : liouvilleParityZ X * pseudoModelBParityZ X = (if I.B + I.ell = 0 then 1 else -1) := by
    rw [← hLiou]
    unfold pseudoModelBParityZ pseudoRankModelB
    dsimp only [I, X]
    rw [← pow_add]
    by_cases hBl : (indexedRSC5Of (A * t + r)).B + (indexedRSC5Of (A * t + r)).ell = 0
    · simp only [hBl, ↓reduceIte]
      have hmin : natMin 1 0 = 0 := rfl
      rw [hmin]
      have hev : (indexedRSC5Of (A * t + r)).k + (indexedRSC5Of (A * t + r)).ell +
          ((indexedRSC5Of (A * t + r)).k + (indexedRSC5Of (A * t + r)).ell + 0) =
          2 * ((indexedRSC5Of (A * t + r)).k + (indexedRSC5Of (A * t + r)).ell) := by ring
      rw [hev, pow_mul]
      norm_num
    · simp only [hBl, ↓reduceIte]
      have hpos : 1 ≤ (indexedRSC5Of (A * t + r)).B + (indexedRSC5Of (A * t + r)).ell :=
        Nat.pos_of_ne_zero hBl
      have hsucc : (indexedRSC5Of (A * t + r)).B + (indexedRSC5Of (A * t + r)).ell =
          ((indexedRSC5Of (A * t + r)).B + (indexedRSC5Of (A * t + r)).ell - 1) + 1 :=
        (Nat.sub_add_cancel hpos).symm
      rw [hsucc, natMin_one_succ]
      have hodd : (indexedRSC5Of (A * t + r)).k + (indexedRSC5Of (A * t + r)).ell +
          ((indexedRSC5Of (A * t + r)).k + (indexedRSC5Of (A * t + r)).ell + 1) =
          2 * ((indexedRSC5Of (A * t + r)).k + (indexedRSC5Of (A * t + r)).ell) + 1 := by ring
      rw [hodd, pow_add, pow_mul, pow_one]
      norm_num
  have h6 :
      (if isGroup2AllEvenOmegaComp X then (1 : ℤ) else 0) =
        (if isGroup1PseudoSquare X then 1 else 0) +
        (if isGroup2EvenOmegaPB X then 1 else 0) +
        (if isGroup2MixedEvenOmega X then 1 else 0) := by
    by_cases hev : bigOmega X % 2 = 0
    · have hAll : isGroup2AllEvenOmegaComp X := ⟨hX2, hev⟩
      by_cases hkl : I.k + I.ell = 0
      · have hk0 : I.k = 0 := (Nat.add_eq_zero_iff.mp hkl).1
        have hl0 : I.ell = 0 := (Nat.add_eq_zero_iff.mp hkl).2
        have hG1 : isGroup1PseudoSquare X := hPSSQ_iff.mpr ⟨hk0, hl0⟩
        have hnotPB : ¬ isGroup2EvenOmegaPB X := by
          intro hPB
          have hPS := (classify5Tuple_PB_iff_presenceCoarse9_PSPB I).mp hPB.1
          have hsq : presenceCoarse9Of I = .PS_SQ := hG1
          rw [hsq] at hPS
          exact PseudoSpecies9.noConfusion hPS
        have hnotMix : ¬ isGroup2MixedEvenOmega X := by
          intro hm
          have h1le := hm.2.2.1
          rw [hkl] at h1le
          exact Nat.not_succ_le_zero 0 h1le
        simp [hAll, hG1, hnotPB, hnotMix]
      · have hkl_pos : 1 ≤ I.k + I.ell := Nat.pos_of_ne_zero hkl
        have hnotG1 : ¬ isGroup1PseudoSquare X := by
          intro hG1
          have ⟨hk0, hl0⟩ := hPSSQ_iff.mp hG1
          exact hkl (by rw [hk0, hl0])
        by_cases hBl : I.B + I.ell = 0
        · have hB0 : I.B = 0 := (Nat.add_eq_zero_iff.mp hBl).1
          have hl0 : I.ell = 0 := (Nat.add_eq_zero_iff.mp hBl).2
          have hj0 : I.j = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero X).mpr hB0
          have hk_ne0 : I.k ≠ 0 := fun hk0 => hkl (by rw [hk0, hl0])
          have hk_ne1 : I.k ≠ 1 := by
            intro hk1
            have hΩ1 : bigOmega X = 1 := by rw [← hΩ, hk1, hB0, hl0]
            rw [hΩ1] at hev
            exact Nat.one_ne_zero hev
          have hPB : isGroup2EvenOmegaPB X := by
            refine ⟨?_, hev⟩
            unfold exactSpeciesOf classify5Tuple
            have hk_ne0' : (indexedRSC5Of X).k ≠ 0 := hk_ne0
            have hk_ne1' : (indexedRSC5Of X).k ≠ 1 := hk_ne1
            have hj0' : (indexedRSC5Of X).j = 0 := hj0
            have hl0' : (indexedRSC5Of X).ell = 0 := hl0
            simp [hk_ne0', hk_ne1', hj0', hl0']
          have hnotMix : ¬ isGroup2MixedEvenOmega X := by
            intro hm
            have h1le := hm.2.1
            rw [hBl] at h1le
            exact Nat.not_succ_le_zero 0 h1le
          simp [hAll, hnotG1, hPB, hnotMix]
        · have hBl_pos : 1 ≤ I.B + I.ell := Nat.pos_of_ne_zero hBl
          have hMix : isGroup2MixedEvenOmega X := ⟨hX2, hBl_pos, hkl_pos, hev⟩
          have hnotPB : ¬ isGroup2EvenOmegaPB X := by
            intro hPB
            have hI : I.j = 0 ∧ I.ell = 0 := by
              have hPS := (classify5Tuple_PB_iff_presenceCoarse9_PSPB I).mp hPB.1
              unfold pseudoSpeciesOf presenceCoarse9Of at hPS
              by_cases ha : (I.k == 0 && I.j == 0 && I.ell == 0) = true
              · simp [ha] at hPS
              · by_cases hb : (I.j == 0 && I.ell == 0) = true
                · simpa [Bool.and_eq_true, beq_iff_eq] using hb
                · exfalso
                  simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hPS
                  split_ifs at hPS
            have hB0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero X).mp hI.1
            exact hBl (by rw [hB0, hI.2])
          simp [hAll, hnotG1, hnotPB, hMix]
    · have hnotAll : ¬ isGroup2AllEvenOmegaComp X := fun h => hev h.2
      have hnotG1 : ¬ isGroup1PseudoSquare X := by
        intro hG1
        have ⟨hk0, hl0⟩ := hPSSQ_iff.mp hG1
        have hΩ2B : bigOmega X = 2 * I.B := by rw [← hΩ, hk0, hl0]; ring
        exact hev (by rw [hΩ2B, Nat.mul_mod_right])
      have hnotPB : ¬ isGroup2EvenOmegaPB X := fun h => hev h.2
      have hnotMix : ¬ isGroup2MixedEvenOmega X := fun h => hev h.2.2.2
      simp [hnotAll, hnotG1, hnotPB, hnotMix]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Section 5: Ring-Generic Euler / Catalan & Pseudo-Model B Factorization -/

/-- **Global Exact & Pseudo-Model B Even-`Ω` Euler Factorization (`SmoothFlicker.pdf`):**
Over any `CommRing R` (e.g. `ℚ` for Catalan `z_p = χ_4(p)/p^2`), setting `H_P(r) = ∏ (1 + r z_p)`
and `H_Q = ∏ (1 + Q_p)` decouples all even-`Ω` composites into Group 1 (`PS_SQ`), Group 2b
(`EvenΩ-PB`), and Group 2c (`MixedEvenΩ`), and ties Model B `D_B(-1)` directly to `H_P(-1)`. -/
theorem euler_exact_and_pseudoModelB_evenOmega_factorization {R : Type*} [CommRing R]
    (S : Finset ℕ) (z Q : ℕ → R) :
    let H_P_pos : R := ∏ p ∈ S, (1 + z p)
    let H_P_neg : R := ∏ p ∈ S, (1 - z p)
    let H_Q : R := ∏ p ∈ S, (1 + Q p)
    let D_PS_SQ : R := H_Q - 1
    let two_D_EvenPB : R := H_P_pos + H_P_neg - 2
    let two_D_MixedEven : R := two_D_EvenPB * D_PS_SQ
    let D_B_pos : R := H_P_pos * H_Q
    let D_B_neg : R := H_P_neg * (1 - (H_Q - 1))
    ((H_P_pos + H_P_neg) * H_Q - 2 = 2 * D_PS_SQ + two_D_EvenPB + two_D_MixedEven) ∧
    (D_B_pos + H_P_neg * H_Q = 2 + 2 * D_PS_SQ + two_D_EvenPB + two_D_MixedEven) ∧
    (D_B_neg + H_P_neg * H_Q = 2 * H_P_neg) := by
  intro H_P_pos H_P_neg H_Q D_PS_SQ two_D_EvenPB two_D_MixedEven D_B_pos D_B_neg
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ## Section 6: Dual Positional WaveSet Flicker (`Pulse-Grid = Disjoint Quotient-Zone`) -/

/-- Target-masked rational weight `w_P(n) = [P n] * w(n)`. -/
def maskWeight (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  if P n then w n else 0

/-- Representation 1: Generalized Pulse-Grid Flicker Series. -/
noncomputable def targetPulseGridFlickerPoly
    (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) (A W U : ℕ) :
    Polynomial (Polynomial ℚ) :=
  ∑ t ∈ Finset.range (U / A + 1),
    ∑ r ∈ (Finset.range A).filter (fun r => Nat.Coprime r W),
      let n := A * t + r
      if 2 ≤ n ∧ n ≤ U ∧ P n then wavesetPlacementMonomial A n w else 0

/-- Representation 2: Generalized Disjoint Quotient-Zone Series. -/
noncomputable def targetQuotientZoneFlickerPoly
    (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) (A W U : ℕ) :
    Polynomial (Polynomial ℚ) :=
  ∑ p ∈ (Finset.Icc 2 U).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ W)),
    ∑ m_sh ∈ (Finset.Icc 1 (U / p)).filter
        (fun m => Nat.Coprime m W ∧ (m = 1 ∨ gpfMaxPrime m < p)),
      ∑ e ∈ Finset.Icc 1 (eMaxExec (U / m_sh) p),
        let n := m_sh * (p ^ e)
        if n ≤ U ∧ P n then wavesetPlacementMonomial A n w else 0

private def allThirteenSpecies : Finset ExactSpecies14 :=
  ([.P_A, .P_B, .SQ_A, .SQ_B, .SQ_SQ, .C_A, .SQ_A_C_A,
    .SQ_B_C_A, .C_C, .P_SQ, .P_C, .SQ_C, .P_SQ_C] : List ExactSpecies14).toFinset

private lemma mem_allThirteenSpecies_ne_unit {sp : ExactSpecies14}
    (hsp : sp ∈ allThirteenSpecies) : sp ≠ .UNIT := by
  intro h; subst h; simp [allThirteenSpecies] at hsp

private lemma wavesetPlacementMonomial_maskWeight
    (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) (A n : ℕ) :
    wavesetPlacementMonomial A n (maskWeight P w) =
      if P n then wavesetPlacementMonomial A n w else 0 := by
  by_cases hP : P n
  · simp [wavesetPlacementMonomial, maskWeight, hP]
  · simp [wavesetPlacementMonomial, maskWeight, hP]

/-- **Main Dual-Form Identity (`Pulse-Grid = Disjoint Quotient-Zone`) for Any Predicate `P` & Weight `w`:** -/
theorem targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly
    (P : ℕ → Prop) [DecidablePred P] (w : ℕ → ℚ) {A W U : ℕ}
    (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) :
    targetPulseGridFlickerPoly P w A W U = targetQuotientZoneFlickerPoly P w A W U := by
  have hGrid :
      targetPulseGridFlickerPoly P w A W U =
        ∑ sp ∈ allThirteenSpecies, pulseGridFlickerPoly sp (maskWeight P w) A W U := by
    unfold targetPulseGridFlickerPoly pulseGridFlickerPoly
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    set n := A * t + r
    by_cases h2U : 2 ≤ n ∧ n ≤ U
    · have hn2 : 2 ≤ n := h2U.1
      have hmem : exactSpeciesOf n ∈ allThirteenSpecies :=
        mem_thirteen_species_of_ne_unit _ (exactSpeciesOf_ne_unit_of_ge_two hn2)
      have hite :
          (∑ sp ∈ allThirteenSpecies,
            if 2 ≤ n ∧ n ≤ U ∧ exactSpeciesOf n = sp then
              wavesetPlacementMonomial A n (maskWeight P w)
            else 0) =
          ∑ sp ∈ allThirteenSpecies,
            if exactSpeciesOf n = sp then wavesetPlacementMonomial A n (maskWeight P w) else 0 := by
        refine Finset.sum_congr rfl fun sp _ => ?_
        simp [h2U.1, h2U.2]
      rw [hite]
      simp [hmem, wavesetPlacementMonomial_maskWeight, h2U.1, h2U.2]
    · have hzero :
          (∑ sp ∈ allThirteenSpecies,
            if 2 ≤ n ∧ n ≤ U ∧ exactSpeciesOf n = sp then
              wavesetPlacementMonomial A n (maskWeight P w)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun sp _ => ?_
        have hnot : ¬ (2 ≤ n ∧ n ≤ U ∧ exactSpeciesOf n = sp) := fun h => h2U ⟨h.1, h.2.1⟩
        simp only [hnot, ↓reduceIte]
      have hnotL : ¬ (2 ≤ n ∧ n ≤ U ∧ P n) := fun h => h2U ⟨h.1, h.2.1⟩
      simp only [hzero, hnotL, ↓reduceIte]
  have hQZ :
      targetQuotientZoneFlickerPoly P w A W U =
        ∑ sp ∈ allThirteenSpecies, quotientZoneFlickerPoly sp (maskWeight P w) A W U := by
    unfold targetQuotientZoneFlickerPoly quotientZoneFlickerPoly
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m_sh hm => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    set n := m_sh * (p ^ e)
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hm1 : 1 ≤ m_sh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hpow2 : 2 ≤ p ^ e ∨ e = 0 := by
      rcases Nat.eq_zero_or_pos e with rfl | he1
      · right; rfl
      · left; exact le_trans hp2 (Nat.le_self_pow (Nat.ne_of_gt he1) p)
    by_cases hU : n ≤ U
    · by_cases he0 : e = 0
      · subst he0
        have he1 : 1 ≤ 0 := (Finset.mem_Icc.mp he).1
        exact False.elim (Nat.not_succ_le_zero 0 he1)
      · have hp_pow : 2 ≤ p ^ e := hpow2.resolve_right he0
        have hn2 : 2 ≤ n := by
          have := Nat.mul_le_mul hm1 hp_pow
          simpa [n] using this
        have hmem : exactSpeciesOf n ∈ allThirteenSpecies :=
          mem_thirteen_species_of_ne_unit _ (exactSpeciesOf_ne_unit_of_ge_two hn2)
        have hite :
            (∑ sp ∈ allThirteenSpecies,
              if n ≤ U ∧ exactSpeciesOf n = sp then
                wavesetPlacementMonomial A n (maskWeight P w)
              else 0) =
            ∑ sp ∈ allThirteenSpecies,
              if exactSpeciesOf n = sp then wavesetPlacementMonomial A n (maskWeight P w) else 0 := by
          refine Finset.sum_congr rfl fun sp _ => ?_
          simp [hU]
        rw [hite]
        simp [hmem, wavesetPlacementMonomial_maskWeight, hU]
    · have hzero :
          (∑ sp ∈ allThirteenSpecies,
            if n ≤ U ∧ exactSpeciesOf n = sp then
              wavesetPlacementMonomial A n (maskWeight P w)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun sp _ => ?_
        have hnot : ¬ (n ≤ U ∧ exactSpeciesOf n = sp) := fun h => hU h.1
        simp only [hnot, ↓reduceIte]
      have hnotL : ¬ (n ≤ U ∧ P n) := fun h => hU h.1
      simp only [hzero, hnotL, ↓reduceIte]
  rw [hGrid, hQZ]
  refine Finset.sum_congr rfl fun sp hsp => ?_
  exact pulseGridFlickerPoly_eq_quotientZoneFlickerPoly sp
    (mem_allThirteenSpecies_ne_unit hsp) (maskWeight P w) hA hW hdvd

/-- Direct specializations to Group 1 (`SQ-A`, `PS_SQ`) and Group 2 (`P-2`, `EvenΩ-PB`, `AllEvenΩ`),
plus exact equality of Exact vs. PseudoSpecies Flicker series on `PS_SQ` and `EvenΩ-PB`. -/
theorem dual_positional_flicker_for_groups_1_and_2
    (w : ℕ → ℚ) {A W U : ℕ} (hA : 1 ≤ A) (hW : 1 ≤ W) (hdvd : W ∣ A) :
    targetPulseGridFlickerPoly isGroup1SQA w A W U =
      targetQuotientZoneFlickerPoly isGroup1SQA w A W U ∧
    targetPulseGridFlickerPoly isGroup1PseudoSquare w A W U =
      targetQuotientZoneFlickerPoly isGroup1PseudoSquare w A W U ∧
    targetPulseGridFlickerPoly isGroup1PureSquareBackbone w A W U =
      targetPulseGridFlickerPoly isGroup1PseudoSquare w A W U ∧
    targetPulseGridFlickerPoly isGroup2PureP2 w A W U =
      targetQuotientZoneFlickerPoly isGroup2PureP2 w A W U ∧
    targetPulseGridFlickerPoly isGroup2EvenOmegaPB w A W U =
      targetQuotientZoneFlickerPoly isGroup2EvenOmegaPB w A W U ∧
    targetPulseGridFlickerPoly isGroup2EvenOmegaPB w A W U =
      targetPulseGridFlickerPoly isGroup2PseudoEvenPB w A W U ∧
    targetPulseGridFlickerPoly isGroup2AllEvenOmegaComp w A W U =
      targetQuotientZoneFlickerPoly isGroup2AllEvenOmegaComp w A W U := by
  refine ⟨
    targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly isGroup1SQA w hA hW hdvd,
    targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly isGroup1PseudoSquare w hA hW hdvd,
    ?_,
    targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly isGroup2PureP2 w hA hW hdvd,
    targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly isGroup2EvenOmegaPB w hA hW hdvd,
    ?_,
    targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly isGroup2AllEvenOmegaComp w hA hW hdvd⟩
  · unfold targetPulseGridFlickerPoly
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
    have hiff : isGroup1PureSquareBackbone (A * t + r) ↔ isGroup1PseudoSquare (A * t + r) :=
      classify5Tuple_pureSquare_iff_presenceCoarse9_PSSQ (indexedRSC5Of (A * t + r))
    simp [hiff]
  · unfold targetPulseGridFlickerPoly
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h2 : 2 ≤ A * t + r
    · have hiff := (group1_and_group2b_exact_iff_pseudo (le_trans (by norm_num) h2)).2.1
      simp [h2, hiff]
    · simp [h2]

/-! ## Section 7: Sub-Cubic Rough-Window Exact Collapse Into Group 1a ⊔ Group 2a -/

/-- **Post-Cube-Root Collapse:**
Every `W_s`-rough composite `n < q_next^3` is strictly `SQ-A` (`= PS_SQ`, Group 1) or
`PureP(2)` (`= P-2 ⊂ PS_PB`, Group 2a), forcing `bigOmega n = 2` (100% Even-`Ω` composites). -/
theorem sub_cubic_rough_composite_pure_group1_or_group2a
    {N_s q_next n : ℕ}
    (hq_min : ∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p)
    (hn_cop : Nat.Coprime n
      (FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s))
    (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) (h_sub_cb : n < q_next ^ 3) :
    (isGroup1SQA n ∧ isGroup1PseudoSquare n ∧ bigOmega n = 2) ∨
    (isGroup2PureP2 n ∧ isGroup2EvenOmegaPB n ∧ isGroup2PseudoEvenPB n ∧ bigOmega n = 2) := by
  have h1 : 1 ≤ n := le_trans (by norm_num) h2
  have hΩ := (indexedRSC5_omega_and_bigOmega_conservation h1).2.2.2.2.2.2
  rcases roughCoset_sub_cubic_pure_semiprime_or_sqa hq_min hn_cop h2 hnp h_sub_cb with hSQA | ⟨hPB, hk2⟩
  · left
    have hPS := (classify5Tuple_pureSquare_iff_presenceCoarse9_PSSQ (indexedRSC5Of n)).mp (Or.inl hSQA)
    have hI : (indexedRSC5Of n).k = 0 ∧ (indexedRSC5Of n).ell = 0 ∧ (indexedRSC5Of n).B = 1 := by
      unfold exactSpeciesOf classify5Tuple at hSQA
      by_cases ha : ((indexedRSC5Of n).k == 0 && (indexedRSC5Of n).j == 0 &&
          (indexedRSC5Of n).ell == 0) = true
      · simp [ha] at hSQA
      · by_cases hb : ((indexedRSC5Of n).j == 0 && (indexedRSC5Of n).ell == 0) = true
        · by_cases hk1 : ((indexedRSC5Of n).k == 1) = true <;> simp [ha, hb, hk1] at hSQA
        · by_cases hc : ((indexedRSC5Of n).k == 0 && (indexedRSC5Of n).ell == 0) = true
          · by_cases hj1 : ((indexedRSC5Of n).j == 1) = true
            · by_cases hB1 : ((indexedRSC5Of n).B == 1) = true
              · have ⟨hk0, hl0⟩ : (indexedRSC5Of n).k = 0 ∧ (indexedRSC5Of n).ell = 0 := by
                  simpa [Bool.and_eq_true, beq_iff_eq] using hc
                have hB : (indexedRSC5Of n).B = 1 := by simpa [beq_iff_eq] using hB1
                exact ⟨hk0, hl0, hB⟩
              · simp [ha, hb, hc, hj1, hB1] at hSQA
            · simp [ha, hb, hc, hj1] at hSQA
          · exfalso
            simp only [ha, hb, hc, Bool.false_eq_true, ↓reduceIte] at hSQA
            split_ifs at hSQA
    have hΩ2 : bigOmega n = 2 := by rw [← hΩ, hI.1, hI.2.1, hI.2.2]
    exact ⟨hSQA, hPS, hΩ2⟩
  · right
    have hjl : (indexedRSC5Of n).j = 0 ∧ (indexedRSC5Of n).ell = 0 := by
      unfold exactSpeciesOf classify5Tuple at hPB
      by_cases ha : ((indexedRSC5Of n).k == 0 && (indexedRSC5Of n).j == 0 &&
          (indexedRSC5Of n).ell == 0) = true
      · simp [ha] at hPB
      · by_cases hb : ((indexedRSC5Of n).j == 0 && (indexedRSC5Of n).ell == 0) = true
        · simpa [Bool.and_eq_true, beq_iff_eq] using hb
        · exfalso
          simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hPB
          split_ifs at hPB
    have hB0 : (indexedRSC5Of n).B = 0 := (indexedRSC5_j_eq_zero_iff_B_eq_zero n).mp hjl.1
    have hΩ2 : bigOmega n = 2 := by rw [← hΩ, hk2, hB0, hjl.2]
    have hPure2 : isGroup2PureP2 n := ⟨h1, hk2, hjl.1, hjl.2⟩
    have hEvPB : isGroup2EvenOmegaPB n := ⟨hPB, by rw [hΩ2]⟩
    have hPsPB : isGroup2PseudoEvenPB n :=
      (group1_and_group2b_exact_iff_pseudo h1).2.1.mp hEvPB
    exact ⟨hPure2, hEvPB, hPsPB, hΩ2⟩

/-! ## Section 8: Smooth Square-Dilated Model-B `r = -1` Cancellation,
`q`-Smooth Finite-Horizon Recurrences & Log-Free `Z_EFT` Ratio (`GRH40`) -/

/-- Pointwise Model-B rank-weighted parity on arbitrary `CommRing R` (`r ^ (B+ℓ > 0 ? 1 : 0)`):
when `r = -1`, all mixed powered even-`Ω` coordinates (`T ≥ 2, A_sq ≥ 1`) cancel identically
against `r = +1`, leaving `2 * [squarefree even-Ω]`. -/
def smoothWindowSum (U : ℕ) (S : ℕ → Prop) [DecidablePred S] (w : ℕ → ℚ) : ℚ :=
  ∑ n ∈ Finset.Icc 1 U, if S n then w n else 0

/-- Generic Model-B rank multiplier `(r : ℚ) ^ (if (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0 then 0 else 1)`. -/
def modelBRankWeight (r : ℚ) (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  (r ^ (if (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0 then 0 else 1)) * w n

/-- **Exact Smooth Window Model-B `r = -1` Cancellation Law (`SmoothFlicker.pdf` p. 49):**
For every cutoff `U` and every weight `w : ℕ → ℚ`, summing Model-B rank-weighted `(-1)` plus
untwisted `(1)` over any predicate `S` isolates `2 *` the squarefree part `(B + ℓ = 0)`: -/
theorem smoothWindowSum_modelB_neg_one_add_eq_two_sqf
    (U : ℕ) (S : ℕ → Prop) [DecidablePred S] (w : ℕ → ℚ) :
    smoothWindowSum U S (modelBRankWeight (-1) w) + smoothWindowSum U S w =
      2 * smoothWindowSum U (fun n => S n ∧ (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0) w := by
  unfold smoothWindowSum modelBRankWeight
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hS : S n
  · by_cases hBl : (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0
    · simp [hS, hBl]; ring
    · simp only [hS, hBl, and_false, ↓reduceIte, pow_one]; ring
  · simp [hS]

/-- Discrete finite-window `q`-smooth recurrence step operators (`SmoothFlicker.pdf` p. 50)
on `Polynomial ℤ` truncated to `[0, U]` (`X ↦ X ^ m` substitution modulo `U`): -/
noncomputable def qSmoothTruncCompose (U : ℕ) (P : Polynomial ℤ) (k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (U / k + 1), Polynomial.C (P.coeff j) * (Polynomial.X : Polynomial ℤ) ^ (j * k)

/-- Discrete `q'`-step recurrences for Group 1a (`SQ-A`), Group 1b (`PS_SQ`), Group 2a (`P-2`),
and coupled Group 2b (`EvenPB`/`OddPB`) over any prime step `q ≥ 2` and ceiling `U`: -/
noncomputable def qSmoothStepSQA (Φ_SQA : Polynomial ℤ) (q : ℕ) : Polynomial ℤ :=
  Φ_SQA + (Polynomial.X : Polynomial ℤ) ^ (q ^ 2)

noncomputable def qSmoothStepP2 (U : ℕ) (Φ_P2 Φ_PA : Polynomial ℤ) (q : ℕ) : Polynomial ℤ :=
  Φ_P2 + qSmoothTruncCompose U Φ_PA q

noncomputable def qSmoothStepPSSQ (U B_max : ℕ) (Φ_PSSQ : Polynomial ℤ) (q : ℕ) : Polynomial ℤ :=
  Φ_PSSQ + ∑ b ∈ Finset.Icc 1 B_max, qSmoothTruncCompose U Φ_PSSQ (q ^ (2 * b))

noncomputable def qSmoothStepCoupledPB (U : ℕ) (Φ_EvenPB Φ_OddPB : Polynomial ℤ) (q : ℕ) :
    Polynomial ℤ × Polynomial ℤ :=
  (Φ_EvenPB + qSmoothTruncCompose U Φ_OddPB q, Φ_OddPB + qSmoothTruncCompose U Φ_EvenPB q)

/-- Parity conservation of the finite-horizon coupled `q`-smooth PB step:
evaluating `Φ_EvenPB(1) + Φ_OddPB(1)` multiplies by `2` when truncated sums are preserved
without degree overflow (`qSmoothTruncCompose U P k` evaluated at `1` equals `∑ j ≤ U/k, P.coeff j`). -/
theorem qSmoothStepCoupledPB_eval_one (U : ℕ) (Φ_EvenPB Φ_OddPB : Polynomial ℤ) (q : ℕ) :
    let (E', O') := qSmoothStepCoupledPB U Φ_EvenPB Φ_OddPB q
    E'.eval 1 + O'.eval 1 =
      Φ_EvenPB.eval 1 + Φ_OddPB.eval 1 +
        (∑ j ∈ Finset.range (U / q + 1), (Φ_OddPB.coeff j + Φ_EvenPB.coeff j)) := by
  dsimp only [qSmoothStepCoupledPB, qSmoothTruncCompose]
  have heval_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ),
      (∑ j ∈ s, f j).eval 1 = ∑ j ∈ s, (f j).eval 1 := fun s f =>
    map_sum (Polynomial.evalRingHom 1) f s
  rw [Polynomial.eval_add, Polynomial.eval_add, heval_sum, heval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, Finset.sum_add_distrib]
  ring

/-- **Log-Free `Z_EFT` Algebraic Reconstitution Identity (`SpecificSolutions-EF.pdf`):**
In any commutative ring `R`, if `1 - z` and `1 + z` are units (equivalently `1 - z^2` has inverse `inv2`),
`(1 + z) * inv2 = inv1m` (`(1 + z)(1 - z^2)^{-1} = (1 - z)^{-1}`). -/
theorem eft_logFree_euler_reconstitution {R : Type*} [CommRing R]
    (z inv1m inv2 : R) (h1m : (1 - z) * inv1m = 1) (h2 : (1 - z ^ 2) * inv2 = 1) :
    (1 + z) * inv2 = inv1m := by
  have hfact : (1 - z) * (1 + z) = 1 - z ^ 2 := by ring
  calc (1 + z) * inv2
      = inv1m * (1 - z) * (1 + z) * inv2 := by rw [mul_comm inv1m (1 - z), h1m, one_mul]
    _ = inv1m * ((1 - z) * (1 + z) * inv2) := by ring
    _ = inv1m * ((1 - z ^ 2) * inv2) := by rw [hfact]
    _ = inv1m := by rw [h2, mul_one]

/-- Pure-`ℚ` prime-power multiplicative pulse ratio `R_χ` over a finite carrier `S`
separating Group 1 pure squares (`χ(p^{2b}) = +1`, numerator-only whenever `gcd(p, D) = 1`)
from signed odd-depth terms: -/
def rationalFlickerCharRatio (S : Finset ℕ) (Λ : ℕ → ℚ) (χ : ℕ → ℤ) : ℚ :=
  (∏ n ∈ S.filter (fun n => χ n = 1), Λ n) / (∏ n ∈ S.filter (fun n => χ n = -1), Λ n)

theorem rationalFlickerCharRatio_unit_denom_of_all_one
    (S : Finset ℕ) (Λ : ℕ → ℚ) (χ : ℕ → ℤ) (hall : ∀ n ∈ S, χ n = 1) :
    rationalFlickerCharRatio S Λ χ = ∏ n ∈ S, Λ n := by
  unfold rationalFlickerCharRatio
  have hnum : S.filter (fun n => χ n = 1) = S := Finset.filter_true_of_mem hall
  have hden : S.filter (fun n => χ n = -1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn heq
    have h1 := hall n hn
    rw [h1] at heq
    exact absurd heq (by norm_num)
  rw [hnum, hden, Finset.prod_empty, div_one]

end

#print axioms indexedRSC5_j_eq_zero_iff_B_eq_zero
#print axioms classify5Tuple_pureSquare_iff_presenceCoarse9_PSSQ
#print axioms classify5Tuple_PB_iff_presenceCoarse9_PSPB
#print axioms group1_and_group2b_exact_iff_pseudo
#print axioms wavesetFlicker_walshHadamard_and_evenOmega_partition
#print axioms euler_exact_and_pseudoModelB_evenOmega_factorization
#print axioms targetPulseGridFlickerPoly_eq_targetQuotientZoneFlickerPoly
#print axioms dual_positional_flicker_for_groups_1_and_2
#print axioms sub_cubic_rough_composite_pure_group1_or_group2a
#print axioms smoothWindowSum_modelB_neg_one_add_eq_two_sqf
#print axioms qSmoothStepCoupledPB_eval_one
#print axioms eft_logFree_euler_reconstitution
#print axioms rationalFlickerCharRatio_unit_denom_of_all_one

end ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
