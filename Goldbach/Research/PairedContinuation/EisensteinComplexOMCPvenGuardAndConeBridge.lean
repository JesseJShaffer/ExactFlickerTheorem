module

public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
public import RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.EisensteinComplexOMCPvenGuardAndConeBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
  (primaryBox2D gaussPow cayleyU chebyshevT cayleyU_gaussPow_re_eq_chebyshevT)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (sHat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
  (squier_cone_sHat_gauss_bridge)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
  (eisenConj eisenNormSq eisenNormSq_nonneg eisenNormSq_pos_iff eisenNormSq_eq_zero_iff eisenNormSq_mul
   eisenQRSignature eisenQRSignature_reconstruct eisenQRSignature_normSq_bound)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
  (eisenInPrimaryS6 isEisenPrimaryPrime eisenPrime_iff_squareCutoff eisenPrimaryDecompose
   eisenPrimaryPart eisenPrimaryUnit)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
  (bPulseEisen bPulseEisen_eq_one_iff_dvd instDecidableDvdEisenInt)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
  (eisenLexLT eisenLexLE instDecidableRelEisenLexLT instDecidableRelEisenLexLE
   IsEisenLPF instDecidableRelIsEisenLPF isEisenLPF_unique exists_isEisenLPF
   pven_guard_e1_eisenstein_dyadic_priority)

private abbrev RHEisen :=
  ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.EisenInt

/-! # Eisenstein `ℤ[ω]` 2D Complex OMC, `R12-GUARD-ZW1` & Cayley `X^2` ↔ Squier `H_3` Cone Bridge (`LAW-4`/`LAW-5`) -/
-- SECTION 1: EISENSTEIN `(a, b)` ARITHMETIC, `eisenDivides`, `S_6` WELL-ORDER & `PVEN-GUARD-E1`
def eisenZero2D : ℤ × ℤ := (0, 0)
def eisenOne2D : ℤ × ℤ := (1, 0)
def eisenOmega2D : ℤ × ℤ := (0, 1)
def eisenAdd2D (α β : ℤ × ℤ) : ℤ × ℤ := (α.1 + β.1, α.2 + β.2)
def eisenMul2D (α β : ℤ × ℤ) : ℤ × ℤ := (α.1 * β.1 - α.2 * β.2, α.1 * β.2 + α.2 * β.1 - α.2 * β.2)
def eisenConj2D (α : ℤ × ℤ) : ℤ × ℤ := (α.1 - α.2, -α.2)
def eisenNormSqZ2D (α : ℤ × ℤ) : ℤ := α.1 * α.1 - α.1 * α.2 + α.2 * α.2
def eisenNormSq2D (α : ℤ × ℤ) : ℕ := (eisenNormSqZ2D α).toNat

def toEisen2D (α : ℤ × ℤ) :
    ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.EisenInt :=
  ⟨α.1, α.2⟩
private lemma toEisen2D_inj {α β : ℤ × ℤ} (h : toEisen2D α = toEisen2D β) : α = β :=
  Prod.ext (congrArg (fun z : RHEisen => z.re) h) (congrArg (fun z : RHEisen => z.om) h)
private lemma toEisen2D_mul (α β : ℤ × ℤ) : toEisen2D (eisenMul2D α β) = toEisen2D α * toEisen2D β := rfl
private lemma toEisen2D_normSq (α : ℤ × ℤ) : eisenNormSq (toEisen2D α) = eisenNormSqZ2D α := rfl

theorem eisenOmega2D_minpoly :
    eisenAdd2D (eisenAdd2D (eisenMul2D eisenOmega2D eisenOmega2D) eisenOmega2D) eisenOne2D = eisenZero2D := rfl
theorem eisenNormSqZ2D_nonneg (α : ℤ × ℤ) : 0 ≤ eisenNormSqZ2D α := by
  simpa [toEisen2D_normSq] using eisenNormSq_nonneg (toEisen2D α)
theorem eisenNormSq2D_coe (α : ℤ × ℤ) : (eisenNormSq2D α : ℤ) = eisenNormSqZ2D α :=
  Int.toNat_of_nonneg (eisenNormSqZ2D_nonneg α)
theorem eisenNormSqZ2D_mul (α β : ℤ × ℤ) :
    eisenNormSqZ2D (eisenMul2D α β) = eisenNormSqZ2D α * eisenNormSqZ2D β := by
  unfold eisenNormSqZ2D eisenMul2D; ring
theorem eisenNormSq2D_mul (α β : ℤ × ℤ) :
    eisenNormSq2D (eisenMul2D α β) = eisenNormSq2D α * eisenNormSq2D β := by
  rw [← Int.ofNat_inj, Nat.cast_mul, eisenNormSq2D_coe, eisenNormSq2D_coe, eisenNormSq2D_coe]
  exact eisenNormSqZ2D_mul α β

def eisenDivides (π α : ℤ × ℤ) : Prop := toEisen2D π ∣ toEisen2D α
instance instDecidableEisenDivides (π α : ℤ × ℤ) : Decidable (eisenDivides π α) :=
  instDecidableDvdEisenInt (toEisen2D π) (toEisen2D α)
theorem eisenDivides_iff_bPulseEisen {π α : ℤ × ℤ} (hπ : π ≠ (0, 0)) :
    eisenDivides π α ↔ bPulseEisen (toEisen2D π) (toEisen2D α) = 1 :=
  (bPulseEisen_eq_one_iff_dvd (fun h => hπ (toEisen2D_inj h))).symm

private lemma eisen2D_mul_conj (π : RHEisen) : π * eisenConj π = ⟨eisenNormSq π, 0⟩ := by
  ext <;> [ (simp [eisenConj, eisenNormSq]; ring); (simp [eisenConj]; ring) ]
private lemma eisen2D_normSq_conj (π : RHEisen) : eisenNormSq (eisenConj π) = eisenNormSq π := by
  unfold eisenNormSq eisenConj; ring

theorem eisenDvd_iff_check (π α : ℤ × ℤ) :
    eisenDivides π α ↔ if π = (0, 0) then α = (0, 0)
      else (eisenMul2D α (eisenConj2D π)).1 % eisenNormSqZ2D π = 0 ∧
        (eisenMul2D α (eisenConj2D π)).2 % eisenNormSqZ2D π = 0 := by
  by_cases h0 : π = (0, 0)
  · subst h0; simp only [↓reduceIte, eisenDivides, toEisen2D]
    exact ⟨fun ⟨γ, hγ⟩ => by
      have hre := congrArg (fun z : RHEisen => z.re) hγ
      have hom := congrArg (fun z : RHEisen => z.om) hγ
      simp at hre hom; exact Prod.ext hre hom,
      fun h => by subst h; exact ⟨0, rfl⟩⟩
  · simp only [h0, ↓reduceIte, eisenDivides]
    have hπ0 : toEisen2D π ≠ 0 := fun h => h0 (toEisen2D_inj h)
    have hN : 0 < eisenNormSqZ2D π := (eisenNormSq_pos_iff (toEisen2D π)).mpr hπ0
    have hmul_eq : toEisen2D (eisenMul2D α (eisenConj2D π)) = toEisen2D α * eisenConj (toEisen2D π) := rfl
    refine ⟨fun ⟨γ, hγ⟩ => ?_, fun ⟨hr0, ho0⟩ => ?_⟩
    · have hprod : toEisen2D α * eisenConj (toEisen2D π) = ⟨eisenNormSqZ2D π * γ.re, eisenNormSqZ2D π * γ.om⟩ := by
        calc toEisen2D α * eisenConj (toEisen2D π) = (toEisen2D π * eisenConj (toEisen2D π)) * γ := by rw [hγ]; ring
          _ = ⟨eisenNormSqZ2D π * γ.re, eisenNormSqZ2D π * γ.om⟩ := by rw [eisen2D_mul_conj]; ext <;> simp [toEisen2D_normSq]
      have h1 : (eisenMul2D α (eisenConj2D π)).1 = eisenNormSqZ2D π * γ.re := by
        have := congrArg (fun z : RHEisen => z.re) (hmul_eq.trans hprod); exact this
      have h2 : (eisenMul2D α (eisenConj2D π)).2 = eisenNormSqZ2D π * γ.om := by
        have := congrArg (fun z : RHEisen => z.om) (hmul_eq.trans hprod); exact this
      rw [h1, h2]; exact ⟨Int.mul_emod_right _ _, Int.mul_emod_right _ _⟩
    · set N := eisenNormSqZ2D π
      set q₁ := (eisenMul2D α (eisenConj2D π)).1 / N; set q₂ := (eisenMul2D α (eisenConj2D π)).2 / N
      have hq₁ : N * q₁ = (eisenMul2D α (eisenConj2D π)).1 := by
        linarith [Int.mul_ediv_add_emod (eisenMul2D α (eisenConj2D π)).1 N]
      have hq₂ : N * q₂ = (eisenMul2D α (eisenConj2D π)).2 := by
        linarith [Int.mul_ediv_add_emod (eisenMul2D α (eisenConj2D π)).2 N]
      refine ⟨⟨q₁, q₂⟩, sub_eq_zero.mp ((eisenNormSq_eq_zero_iff _).mp
        ((Int.mul_eq_zero.mp ?_).resolve_right (ne_of_gt hN)))⟩
      have h1 : toEisen2D α * eisenConj (toEisen2D π) = ⟨N, 0⟩ * ⟨q₁, q₂⟩ := by
        rw [← hmul_eq]; ext <;> [ (simpa [toEisen2D] using hq₁.symm); (simpa [toEisen2D] using hq₂.symm) ]
      have heq : (toEisen2D α - toEisen2D π * ⟨q₁, q₂⟩) * eisenConj (toEisen2D π) = 0 := by
        calc (toEisen2D α - toEisen2D π * ⟨q₁, q₂⟩) * eisenConj (toEisen2D π)
            = toEisen2D α * eisenConj (toEisen2D π) - (toEisen2D π * eisenConj (toEisen2D π)) * ⟨q₁, q₂⟩ := by ring
          _ = 0 := by rw [h1, eisen2D_mul_conj, toEisen2D_normSq, sub_self]
      rw [show N = eisenNormSq (eisenConj (toEisen2D π)) from (eisen2D_normSq_conj (toEisen2D π)).symm,
        ← eisenNormSq_mul, heq]; simp [eisenNormSq]

def inS6_2D (α : ℤ × ℤ) : Prop := α.2 < α.1 ∧ 0 ≤ α.2
instance instDecidableInS6_2D (α : ℤ × ℤ) : Decidable (inS6_2D α) :=
  decidable_of_iff (α.2 < α.1 ∧ 0 ≤ α.2) Iff.rfl
def IsEisenPrime2D (α : ℤ × ℤ) : Prop :=
  (α.2 = 0 ∧ α.1.natAbs % 3 = 2 ∧ Nat.Prime α.1.natAbs) ∨
  (α.1 = 0 ∧ α.2.natAbs % 3 = 2 ∧ Nat.Prime α.2.natAbs) ∨
  (α.1 = α.2 ∧ α.1.natAbs % 3 = 2 ∧ Nat.Prime α.1.natAbs) ∨
  (α.1 ≠ 0 ∧ α.2 ≠ 0 ∧ α.1 ≠ α.2 ∧ Nat.Prime (eisenNormSq2D α))
instance instDecidableIsEisenPrime2D (α : ℤ × ℤ) : Decidable (IsEisenPrime2D α) :=
  decidable_of_iff ((α.2 = 0 ∧ α.1.natAbs % 3 = 2 ∧ Nat.Prime α.1.natAbs) ∨
    (α.1 = 0 ∧ α.2.natAbs % 3 = 2 ∧ Nat.Prime α.2.natAbs) ∨
    (α.1 = α.2 ∧ α.1.natAbs % 3 = 2 ∧ Nat.Prime α.1.natAbs) ∨
    (α.1 ≠ 0 ∧ α.2 ≠ 0 ∧ α.1 ≠ α.2 ∧ Nat.Prime (eisenNormSq2D α))) Iff.rfl

def eisenLexLT2D (α β : ℤ × ℤ) : Prop := eisenLexLT (toEisen2D α) (toEisen2D β)
def eisenLexLE2D (α β : ℤ × ℤ) : Prop := eisenLexLE (toEisen2D α) (toEisen2D β)
instance instDecidableEisenLexLT2D (α β : ℤ × ℤ) : Decidable (eisenLexLT2D α β) :=
  instDecidableRelEisenLexLT (toEisen2D α) (toEisen2D β)
instance instDecidableEisenLexLE2D (α β : ℤ × ℤ) : Decidable (eisenLexLE2D α β) :=
  instDecidableRelEisenLexLE (toEisen2D α) (toEisen2D β)
def IsEisenLPF2D (π β : ℤ × ℤ) : Prop := IsEisenLPF (toEisen2D π) (toEisen2D β)
instance instDecidableIsEisenLPF2D (π β : ℤ × ℤ) : Decidable (IsEisenLPF2D π β) :=
  instDecidableRelIsEisenLPF (toEisen2D π) (toEisen2D β)
theorem isEisenLPF2D_unique {π₁ π₂ β : ℤ × ℤ} (h₁ : IsEisenLPF2D π₁ β) (h₂ : IsEisenLPF2D π₂ β) : π₁ = π₂ :=
  toEisen2D_inj (isEisenLPF_unique h₁ h₂)
theorem exists_isEisenLPF2D {β : ℤ × ℤ} (h2 : 2 ≤ eisenNormSq2D β) : ∃ π : ℤ × ℤ, IsEisenLPF2D π β := by
  have h2Z : 2 ≤ eisenNormSq (toEisen2D β) := by rw [toEisen2D_normSq, ← eisenNormSq2D_coe]; exact_mod_cast h2
  obtain ⟨π, hπ⟩ := exists_isEisenLPF h2Z; exact ⟨(π.re, π.om), hπ⟩

theorem eisen_pven_guard_e1_2d :
    (4, 2) = eisenMul2D (2, 0) (2, 1) ∧ eisenNormSq2D (4, 2) = 12 ∧ eisenNormSq2D (2, 1) = 3 ∧
    eisenNormSq2D (2, 0) = 4 ∧ eisenNormSq2D (4, 2) < eisenNormSq2D (2, 0) ^ 2 ∧
    IsEisenLPF2D (2, 1) (4, 2) ∧ ¬ IsEisenLPF2D (2, 0) (4, 2) ∧
    eisenDivides (2, 0) (4, 2) ∧ eisenDivides (2, 1) (4, 2) := by
  have hw := pven_guard_e1_eisenstein_dyadic_priority
  refine ⟨by norm_num [eisenMul2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D],
    by norm_num [eisenNormSq2D, eisenNormSqZ2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D],
    by norm_num [eisenNormSq2D, eisenNormSqZ2D], hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
    ⟨⟨2, 1⟩, hw.1⟩, hw.2.2.2.2.2.2.2.1.2.1⟩

-- SECTION 2: 2D COMPLEX OMC CONSERVATION ON `ℤ[ω]` (`R12-POS-OMC1`)
private lemma card_filter_add_not_eisen2d {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun ha => if hp : p a then Or.inl ⟨ha, hp⟩ else Or.inr ⟨ha, hp⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

def eisenOmcLowerPrimes2D (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter IsEisenPrime2D
def eisenOmcUpperPrimes2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter (fun α => IsEisenPrime2D (E.1 - α.1, E.2 - α.2))
def eisenOmcWitnessPA2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter (fun α => IsEisenPrime2D α ∧ IsEisenPrime2D (E.1 - α.1, E.2 - α.2))
def eisenOmcMissSet2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter (fun α => IsEisenPrime2D α ∧ ¬ IsEisenPrime2D (E.1 - α.1, E.2 - α.2))
def eisenOmcCCSet2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter (fun α => ¬ IsEisenPrime2D α ∧ ¬ IsEisenPrime2D (E.1 - α.1, E.2 - α.2))
def eisenLpfSlice2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) (π : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (eisenOmcMissSet2D E W_win).filter (fun α => IsEisenLPF2D π (E.1 - α.1, E.2 - α.2))
def eisenPrimeBank2D (M : ℕ) : Finset (ℤ × ℤ) :=
  (primaryBox2D M).filter (fun π => inS6_2D π ∧ isEisenPrimaryPrime (toEisen2D π))

private lemma mem_primaryBox2D_of_eisenS6_le {π β : ℤ × ℤ} {M : ℕ}
    (hS : inS6_2D π) (hdvd : eisenDivides π β) (h2 : 2 ≤ eisenNormSq2D β) (hleM : eisenNormSq2D β ≤ M) :
    π ∈ primaryBox2D M := by
  have hβ_ne : toEisen2D β ≠ 0 := fun h0 => by
    have hz : eisenNormSq2D β = 0 := by unfold eisenNormSq2D; rw [← toEisen2D_normSq, h0]; simp [eisenNormSq]
    linarith
  have hle_ns : eisenNormSq (toEisen2D π) ≤ eisenNormSq (toEisen2D β) := by
    rcases hdvd with ⟨c, hc⟩; have hc_ne : c ≠ 0 := fun h0 => hβ_ne (by rw [hc, h0, mul_zero])
    have hc1 : 1 ≤ eisenNormSq c := (eisenNormSq_pos_iff c).mpr hc_ne
    rw [hc, eisenNormSq_mul]; nlinarith [eisenNormSq_nonneg (toEisen2D π)]
  have hβZ : eisenNormSq (toEisen2D β) ≤ (M : ℤ) := by rw [toEisen2D_normSq, ← eisenNormSq2D_coe]; exact_mod_cast hleM
  have hπ_le : eisenNormSqZ2D π ≤ (M : ℤ) := (toEisen2D_normSq π ▸ hle_ns).trans hβZ
  have h1 : 1 ≤ π.1 - π.2 := by linarith [hS.1]
  have hre0 : 0 ≤ π.1 := by linarith [hS.1, hS.2]
  have hre_le : π.1 ≤ (M : ℤ) := by
    have hmul : π.1 ≤ π.1 * (π.1 - π.2) := by nlinarith
    have hns_eq : eisenNormSqZ2D π = π.1 * (π.1 - π.2) + π.2 * π.2 := by unfold eisenNormSqZ2D; ring
    nlinarith [mul_self_nonneg π.2]
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [hS.2, h1], hre_le⟩, Finset.mem_Icc.mpr ⟨hS.2, by linarith [hS.1, hre_le]⟩⟩

theorem eisen_omc_six_cardinality_conservation_2d (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) :
    (eisenOmcLowerPrimes2D W_win).card = (eisenOmcWitnessPA2D E W_win).card + (eisenOmcMissSet2D E W_win).card ∧
    (eisenOmcWitnessPA2D E W_win).card + W_win.card =
      (eisenOmcLowerPrimes2D W_win).card + (eisenOmcUpperPrimes2D E W_win).card + (eisenOmcCCSet2D E W_win).card := by
  have h1 : (eisenOmcLowerPrimes2D W_win).card = (eisenOmcWitnessPA2D E W_win).card + (eisenOmcMissSet2D E W_win).card := by
    have hs := card_filter_add_not_eisen2d (eisenOmcLowerPrimes2D W_win) (fun α => IsEisenPrime2D (E.1 - α.1, E.2 - α.2))
    rw [show (eisenOmcLowerPrimes2D W_win).filter (fun α => IsEisenPrime2D (E.1 - α.1, E.2 - α.2)) = eisenOmcWitnessPA2D E W_win by ext α; simp [eisenOmcLowerPrimes2D, eisenOmcWitnessPA2D, and_assoc],
        show (eisenOmcLowerPrimes2D W_win).filter (fun α => ¬ IsEisenPrime2D (E.1 - α.1, E.2 - α.2)) = eisenOmcMissSet2D E W_win by ext α; simp [eisenOmcLowerPrimes2D, eisenOmcMissSet2D, and_assoc]] at hs; exact hs.symm
  have h2 : (W_win.filter (fun α => ¬ IsEisenPrime2D α)).card =
      (W_win.filter (fun α => ¬ IsEisenPrime2D α ∧ IsEisenPrime2D (E.1 - α.1, E.2 - α.2))).card + (eisenOmcCCSet2D E W_win).card := by
    have hs := card_filter_add_not_eisen2d (W_win.filter (fun α => ¬ IsEisenPrime2D α)) (fun α => IsEisenPrime2D (E.1 - α.1, E.2 - α.2))
    rw [show (W_win.filter (fun α => ¬ IsEisenPrime2D α)).filter (fun α => IsEisenPrime2D (E.1 - α.1, E.2 - α.2)) = W_win.filter (fun α => ¬ IsEisenPrime2D α ∧ IsEisenPrime2D (E.1 - α.1, E.2 - α.2)) by ext α; simp [and_assoc],
        show (W_win.filter (fun α => ¬ IsEisenPrime2D α)).filter (fun α => ¬ IsEisenPrime2D (E.1 - α.1, E.2 - α.2)) = eisenOmcCCSet2D E W_win by ext α; simp [eisenOmcCCSet2D, and_assoc]] at hs; exact hs.symm
  have h3 : (eisenOmcUpperPrimes2D E W_win).card = (eisenOmcWitnessPA2D E W_win).card + (W_win.filter (fun α => ¬ IsEisenPrime2D α ∧ IsEisenPrime2D (E.1 - α.1, E.2 - α.2))).card := by
    have hs := card_filter_add_not_eisen2d (eisenOmcUpperPrimes2D E W_win) IsEisenPrime2D
    rw [show (eisenOmcUpperPrimes2D E W_win).filter IsEisenPrime2D = eisenOmcWitnessPA2D E W_win by ext α; simp only [eisenOmcUpperPrimes2D, eisenOmcWitnessPA2D, Finset.mem_filter]; tauto,
        show (eisenOmcUpperPrimes2D E W_win).filter (fun α => ¬ IsEisenPrime2D α) = W_win.filter (fun α => ¬ IsEisenPrime2D α ∧ IsEisenPrime2D (E.1 - α.1, E.2 - α.2)) by ext α; simp only [eisenOmcUpperPrimes2D, Finset.mem_filter]; tauto] at hs; exact hs.symm
  have htot := card_filter_add_not_eisen2d W_win IsEisenPrime2D
  change (eisenOmcLowerPrimes2D W_win).card + (W_win.filter (fun α => ¬ IsEisenPrime2D α)).card = W_win.card at htot
  exact ⟨h1, by linarith⟩

theorem eisen_disjoint_lpf_owner_partition_2d {E : ℤ × ℤ} {W_win : Finset (ℤ × ℤ)} {M : ℕ}
    (hwin : ∀ α ∈ W_win, 2 ≤ eisenNormSq2D (E.1 - α.1, E.2 - α.2) ∧ eisenNormSq2D (E.1 - α.1, E.2 - α.2) ≤ M) :
    let P_bank := eisenPrimeBank2D M
    (P_bank : Set (ℤ × ℤ)).PairwiseDisjoint (eisenLpfSlice2D E W_win) ∧
    (∑ π ∈ P_bank, (eisenLpfSlice2D E W_win π).card) = (eisenOmcMissSet2D E W_win).card ∧
    (eisenOmcWitnessPA2D E W_win).card + (∑ π ∈ P_bank, (eisenLpfSlice2D E W_win π).card) = (eisenOmcLowerPrimes2D W_win).card := by
  intro P_bank
  have hdisj : (P_bank : Set (ℤ × ℤ)).PairwiseDisjoint (eisenLpfSlice2D E W_win) := fun π₁ _ π₂ _ hne =>
    Finset.disjoint_left.mpr fun α h1 h2 => hne (isEisenLPF2D_unique (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hbi : P_bank.biUnion (eisenLpfSlice2D E W_win) = eisenOmcMissSet2D E W_win := by
    ext α; simp only [Finset.mem_biUnion, eisenLpfSlice2D, Finset.mem_filter]; refine ⟨fun ⟨_, _, hαm, _⟩ => hαm, fun hαm => ?_⟩
    obtain ⟨h2, hleM⟩ := hwin α (Finset.mem_filter.mp hαm).1; obtain ⟨π, hπ⟩ := exists_isEisenLPF2D h2
    exact ⟨π, Finset.mem_filter.mpr ⟨mem_primaryBox2D_of_eisenS6_le hπ.1.1 hπ.2.1 h2 hleM, hπ.1.1, hπ.1⟩, hαm, hπ⟩
  have hsum : (∑ π ∈ P_bank, (eisenLpfSlice2D E W_win π).card) = (eisenOmcMissSet2D E W_win).card := by rw [← Finset.card_biUnion hdisj, hbi]
  exact ⟨hdisj, hsum, by linarith [(eisen_omc_six_cardinality_conservation_2d E W_win).1]⟩

-- SECTION 3: `R12-GUARD-ZW1` (INERT `2 mod 3` vs. SPLIT `1 mod 3`, REAL-AXIS COLLAPSE & 2D RECOVERY)
private lemma int_sq_mod3_ne_two (x : ℤ) : (x * x) % 3 ≠ 2 := by
  have hr0 := Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0); have hr3 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 3)
  rw [show (x * x) % 3 = ((x % 3) * (x % 3)) % 3 from Int.mul_emod x x 3]
  rcases eq_or_lt_of_le hr0 with h0 | hp; · rw [← h0]; norm_num
  · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hp) with h1 | hg1
    · rw [show x % 3 = 1 by linarith]; norm_num
    · rw [show x % 3 = 2 by linarith [Int.add_one_le_of_lt hg1]]; norm_num

theorem eisen_realAxis_inert_of_mod3_eq_two {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 3 = 2) :
    IsEisenPrime2D ((p : ℤ), 0) ∧ isEisenPrimaryPrime ⟨(p : ℤ), 0⟩ := by
  have hp2D : IsEisenPrime2D ((p : ℤ), 0) := Or.inl ⟨rfl, by simpa [Int.natAbs_natCast] using hp3, hp⟩
  have hS : eisenInPrimaryS6 ⟨(p : ℤ), 0⟩ := ⟨by simp; exact_mod_cast hp.pos, by simp⟩
  have h2 : 2 ≤ eisenNormSq ⟨(p : ℤ), 0⟩ := by
    unfold eisenNormSq; dsimp only; nlinarith [show (2 : ℤ) ≤ (p : ℤ) by exact_mod_cast hp.two_le]
  refine ⟨hp2D, (eisenPrime_iff_squareCutoff hS h2).mpr ?_⟩
  intro δ _ hδ2 hsq ⟨γ, hγ⟩
  have hmul : (p : ℤ) * (p : ℤ) = eisenNormSq δ * eisenNormSq γ := by
    have hns := congrArg eisenNormSq hγ; rw [eisenNormSq_mul] at hns; simpa [eisenNormSq] using hns
  set d : ℕ := (eisenNormSq δ).toNat
  have hd_coe : (d : ℤ) = eisenNormSq δ := Int.toNat_of_nonneg (by linarith)
  have hd2 : 2 ≤ d := by rw [← Int.ofNat_le, hd_coe]; exact hδ2
  have hd_le : d ≤ p := by
    have hsqN : d * d ≤ p * p := by rw [← Int.ofNat_le, Nat.cast_mul, Nat.cast_mul, hd_coe]; simpa [eisenNormSq] using hsq
    nlinarith
  have hd_dvd : d ∣ p * p := Int.ofNat_dvd.mp (by rw [hd_coe]; exact ⟨eisenNormSq γ, by push_cast; exact hmul⟩)
  have hm := Nat.minFac_prime (by linarith : d ≠ 1)
  have hdp : d = p := le_antisymm hd_le
    (((hp.eq_one_or_self_of_dvd d.minFac ((hm.dvd_mul.mp (dvd_trans (Nat.minFac_dvd d) hd_dvd)).elim id id)).resolve_left hm.ne_one) ▸ Nat.minFac_le (by linarith))
  have hδ_eq : eisenNormSq δ = (p : ℤ) := by rw [← hd_coe, hdp]
  have h4 : (2 * δ.re - δ.om) * (2 * δ.re - δ.om) = 4 * (p : ℤ) + (-(δ.om * δ.om)) * 3 := by unfold eisenNormSq at hδ_eq; linarith
  have hmod : ((2 * δ.re - δ.om) * (2 * δ.re - δ.om)) % 3 = 2 := by
    rw [h4, Int.add_mul_emod_self_right, Int.mul_emod, show (p : ℤ) % 3 = 2 by exact_mod_cast hp3]; norm_num
  exact int_sq_mod3_ne_two (2 * δ.re - δ.om) hmod

private lemma exists_cube_root_ne_one_mod_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 3 = 1) :
    ∃ k : ℕ, 2 ≤ k ∧ k < p ∧ (p : ℤ) ∣ (k : ℤ) ^ 2 + (k : ℤ) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := by
    by_contra hlt
    rcases p with _ | _ | _ | _ | _ | _ | _ | p'
    · exact hp.ne_zero rfl
    · exact hp.ne_one rfl
    · norm_num at hp3
    · norm_num at hp3
    · exact (by norm_num : ¬ Nat.Prime 4) hp
    · norm_num at hp3
    · exact (by norm_num : ¬ Nat.Prime 6) hp
    · have : 7 ≤ p' + 7 := Nat.le_add_left 7 p'
      exact hlt this
  have hp1_ge : 6 ≤ p - 1 := Nat.le_sub_of_add_le (by linarith)
  set m : ℕ := (p - 1) / 3
  have hm_pos : 1 ≤ m := Nat.div_pos (by linarith) (by norm_num)
  have hm_eq : 3 * m = p - 1 := by
    have hdm := Nat.div_add_mod p 3; rw [hp3] at hdm
    have hd : 3 ∣ p - 1 := ⟨p / 3, Nat.sub_eq_of_eq_add (by linarith)⟩
    exact Nat.mul_div_cancel' hd
  set f : ℕ → ℕ := fun u => (u ^ 3) % p; set Im := (Finset.Ico 1 p).image f
  have hcard_U : (Finset.Ico 1 p).card = p - 1 := Nat.card_Ico 1 p
  have h1_in_Im : 1 ∈ Im := Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by linarith⟩, by simp [f, Nat.mod_eq_of_lt (by linarith : 1 < p)]⟩
  have h_im_le_m : Im.card ≤ m := by
    let Q_poly : Polynomial (ZMod p) := Polynomial.X ^ m - Polynomial.C (1 : ZMod p)
    have hQ_deg : Q_poly.natDegree = m := Polynomial.natDegree_X_pow_sub_C (n := m) (a := (1 : ZMod p))
    have hQ_ne0 : Q_poly ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hQ_deg; linarith
    have hinj : Set.InjOn (fun y : ℕ => (y : ZMod p)) (Im : Set ℕ) := fun y₁ hy₁ y₂ hy₂ heq => by
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hy₁; obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hy₂
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hval
    calc Im.card = (Im.image (fun y : ℕ => (y : ZMod p))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q_poly.roots.toFinset.card := Finset.card_le_card fun z hz => by
          obtain ⟨y, hy_mem, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hy_mem
          obtain ⟨_, hup⟩ := Finset.mem_Ico.mp hu_mem
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot]
          simp only [Q_poly, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, ZMod.natCast_mod, Nat.cast_pow]
          rw [← pow_mul, hm_eq]
          exact ZMod.pow_card_sub_one_eq_one fun h0 => by have hv := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt hup, ZMod.val_zero] at hv; linarith
      _ ≤ Q_poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q_poly.natDegree := Polynomial.card_roots' Q_poly
      _ = m := hQ_deg
  have h_fib_le3 : ∀ y ∈ Im, ((Finset.Ico 1 p).filter (fun u => f u = y)).card ≤ 3 := fun y _ => by
    let P_poly : Polynomial (ZMod p) := Polynomial.X ^ 3 - Polynomial.C (y : ZMod p)
    have hdeg3 : P_poly.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C (n := 3) (a := (y : ZMod p))
    have hP_ne0 : P_poly ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg3; norm_num at hdeg3
    have hinj : Set.InjOn (fun u : ℕ => (u : ZMod p)) (((Finset.Ico 1 p).filter (fun u => f u = y)) : Set ℕ) := fun u₁ hu₁ u₂ hu₂ heq => by
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hu₁).1).2, ZMod.val_natCast_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hu₂).1).2] at hval
    calc ((Finset.Ico 1 p).filter (fun u => f u = y)).card
        = (((Finset.Ico 1 p).filter (fun u => f u = y)).image (fun u : ℕ => (u : ZMod p))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P_poly.roots.toFinset.card := Finset.card_le_card fun z hz => by
          obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hz; have hfu : (u ^ 3) % p = y := (Finset.mem_filter.mp hu_mem).2
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot]
          simp only [P_poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
          rw [← hfu, ZMod.natCast_mod, Nat.cast_pow]
      _ ≤ P_poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ P_poly.natDegree := Polynomial.card_roots' P_poly
      _ = 3 := hdeg3
  have hex : ∃ k ∈ Finset.Ico 2 p, f k = 1 := by
    by_contra hno; push Not at hno
    have hfib1 : (Finset.Ico 1 p).filter (fun u => f u = 1) = {1} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hu1, hup⟩, hfu⟩ => (eq_or_lt_of_le hu1).elim Eq.symm (fun hu2 => absurd hfu (hno u (Finset.mem_Ico.mpr ⟨hu2, hup⟩))), ?_⟩
      rintro rfl; exact ⟨⟨le_rfl, by linarith⟩, by dsimp only [f]; rw [one_pow, Nat.mod_eq_of_lt (by linarith)]⟩
    have hsum := Finset.card_eq_sum_card_image f (Finset.Ico 1 p)
    rw [hcard_U, ← Finset.add_sum_erase Im _ h1_in_Im, hfib1, Finset.card_singleton] at hsum
    have hrest : ∑ y ∈ Im.erase 1, ((Finset.Ico 1 p).filter (fun u => f u = y)).card ≤ 3 * (Im.erase 1).card :=
      (Finset.sum_le_sum fun y hy => h_fib_le3 y (Finset.mem_of_mem_erase hy)).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    rw [Finset.card_erase_of_mem h1_in_Im] at hrest
    linarith [Nat.mul_le_mul_left 3 (Nat.sub_le_sub_right h_im_le_m 1), Nat.sub_add_cancel hm_pos]
  obtain ⟨k, hk_mem, hk_mod⟩ := hex; obtain ⟨hk2, hkp⟩ := Finset.mem_Ico.mp hk_mem
  have hdvd_cube : p ∣ k ^ 3 - 1 := by
    have hdm := Nat.div_add_mod (k ^ 3) p; dsimp only [f] at hk_mod; rw [hk_mod] at hdm
    exact ⟨k ^ 3 / p, Nat.sub_eq_of_eq_add (by linarith)⟩
  have hfact : k ^ 3 - 1 = (k - 1) * (k ^ 2 + k + 1) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by linarith)).symm
    exact Nat.sub_eq_of_eq_add (calc k ^ 3 = ((k - 1) + 1) ^ 3 := by rw [← hk_eq]
      _ = (k - 1) * (((k - 1) + 1) ^ 2 + ((k - 1) + 1) + 1) + 1 := by ring
      _ = (k - 1) * (k ^ 2 + k + 1) + 1 := by rw [← hk_eq])
  rw [hfact] at hdvd_cube
  have hk1_pos : 0 < k - 1 := Nat.sub_pos_of_lt (by linarith)
  have hk1_lt : k - 1 < p := lt_of_le_of_lt (Nat.sub_le k 1) hkp
  have hnd : ¬ (p ∣ k - 1) := Nat.not_dvd_of_pos_of_lt hk1_pos hk1_lt
  have hd_nat : p ∣ k ^ 2 + k + 1 := (hp.dvd_mul.mp hdvd_cube).resolve_left hnd
  exact ⟨k, hk2, hkp, by simpa using Int.ofNat_dvd.mpr hd_nat⟩

private lemma eisen_bezout_2d :
    ∀ (n : ℕ) (x y : RHEisen), (eisenNormSq y).toNat = n →
      ∃ g u v : RHEisen, g ∣ x ∧ g ∣ y ∧ g = u * x + v * y := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro x y hn; by_cases hy : y = 0; · subst hy; exact ⟨x, 1, 0, dvd_refl x, dvd_zero x, by ring⟩
    set sig := eisenQRSignature x y; have hrec := eisenQRSignature_reconstruct hy (α := x)
    have hbd := eisenQRSignature_normSq_bound x y
    have hlt : (eisenNormSq sig.remainder).toNat < n := by
      rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (eisenNormSq_nonneg _), Int.toNat_of_nonneg ((eisenNormSq_pos_iff y).mpr hy).le]
      linarith [hbd, eisenNormSq_nonneg sig.remainder, (eisenNormSq_pos_iff y).mpr hy]
    obtain ⟨g, u', v', hgy, hgr, hlin⟩ := ih _ hlt y sig.remainder rfl
    exact ⟨g, v', u' - v' * sig.quotient, hrec ▸ dvd_add (dvd_mul_of_dvd_right hgy _) hgr, hgy,
      by rw [hlin, show sig.remainder = x - sig.quotient * y by dsimp only [sig]; linear_combination hrec]; ring⟩

theorem eisen_realAxis_splits_of_mod3_eq_one {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 3 = 1) :
    ∃ π γ : ℤ × ℤ, inS6_2D π ∧ eisenNormSq2D π = p ∧ eisenNormSq2D γ = p ∧
      eisenMul2D π γ = ((p : ℤ), 0) ∧ IsEisenPrime2D π ∧ ¬ IsEisenPrime2D ((p : ℤ), 0) := by
  obtain ⟨k, _, _, m, hm⟩ := exists_cube_root_ne_one_mod_prime hp hp3
  set x : RHEisen := ⟨(p : ℤ), 0⟩; set y : RHEisen := ⟨(k : ℤ), -1⟩
  have hy_mul : y * ⟨(k : ℤ) + 1, 1⟩ = x * ⟨m, 0⟩ := by
    ext
    · change (k : ℤ) * ((k : ℤ) + 1) - (-1 : ℤ) * 1 = (p : ℤ) * m - 0 * 0; linarith
    · change (k : ℤ) * 1 + (-1 : ℤ) * ((k : ℤ) + 1) - (-1 : ℤ) * 1 = (p : ℤ) * 0 + 0 * m - 0 * 0; ring
  obtain ⟨g, u, v, hgx, hgy, hlin⟩ := eisen_bezout_2d (eisenNormSq y).toNat x y rfl
  have hx_ns : eisenNormSq x = (p : ℤ) * (p : ℤ) := by simp [x, eisenNormSq]
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hgx; exact hp.ne_zero (by exact_mod_cast (by simpa [x] using congrArg (fun z : RHEisen => z.re) hgx))
  have hg_pos : 0 < eisenNormSq g := (eisenNormSq_pos_iff g).mpr hg_ne
  set d : ℕ := (eisenNormSq g).toNat
  have hd_coe : (d : ℤ) = eisenNormSq g := Int.toNat_of_nonneg hg_pos.le
  have hd_dvd : d ∣ p * p := by
    rcases hgx with ⟨c, hc⟩; have hmul := congrArg eisenNormSq hc; rw [hx_ns, eisenNormSq_mul] at hmul
    exact Int.ofNat_dvd.mp ⟨eisenNormSq c, by rw [hd_coe]; push_cast; exact hmul⟩
  have hdp_cases : d = 1 ∨ d = p ∨ d = p * p := by
    by_cases hd1 : d = 1; · exact Or.inl hd1
    · have hm_pr := Nat.minFac_prime hd1
      have hm_eq : d.minFac = p := (hp.eq_one_or_self_of_dvd d.minFac ((hm_pr.dvd_mul.mp (dvd_trans (Nat.minFac_dvd d) hd_dvd)).elim id id)).resolve_left hm_pr.ne_one
      obtain ⟨e, he⟩ := hm_eq ▸ Nat.minFac_dvd d
      have he_dvd : e ∣ p := by rcases hd_dvd with ⟨c, hc⟩; exact ⟨c, Nat.mul_left_cancel hp.pos (by rw [hc, he]; ring)⟩
      rcases hp.eq_one_or_self_of_dvd e he_dvd with rfl | rfl; exact Or.inr (Or.inl (by simpa using he)); exact Or.inr (Or.inr he)
  have hd_ne1 : d ≠ 1 := fun hd1 => by
    have hgu : g * eisenConj g = 1 := by rw [eisen2D_mul_conj, ← hd_coe, hd1]; rfl
    have h1 : (u * eisenConj g) * x + (v * eisenConj g) * y = 1 := by
      calc (u * eisenConj g) * x + (v * eisenConj g) * y = (u * x + v * y) * eisenConj g := by ring
        _ = 1 := by rw [← hlin, hgu]
    have hx_dvd : x ∣ ⟨(k : ℤ) + 1, 1⟩ :=
      ⟨(u * eisenConj g) * ⟨(k : ℤ) + 1, 1⟩ + (v * eisenConj g) * ⟨m, 0⟩,
        (calc x * ((u * eisenConj g) * ⟨(k : ℤ) + 1, 1⟩ + (v * eisenConj g) * ⟨m, 0⟩)
            = ((u * eisenConj g) * x) * ⟨(k : ℤ) + 1, 1⟩ + (v * eisenConj g) * (x * ⟨m, 0⟩) := by ring
          _ = ((u * eisenConj g) * x + (v * eisenConj g) * y) * ⟨(k : ℤ) + 1, 1⟩ := by rw [← hy_mul]; ring
          _ = ⟨(k : ℤ) + 1, 1⟩ := by rw [h1, one_mul]).symm⟩
    rcases hx_dvd with ⟨⟨c₁, c₂⟩, hc⟩; have ho := congrArg (fun z : RHEisen => z.om) hc; simp [x] at ho
    linarith [hp.two_le, Int.ofNat_le.mp (Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) (⟨c₂, ho⟩ : (p : ℤ) ∣ 1))]
  have hd_ne_sq : d ≠ p * p := fun hdsq => by
    have hgx_eq : eisenNormSq g = (p : ℤ) * (p : ℤ) := by rw [← hd_coe, hdsq]; push_cast; rfl
    rcases hgx with ⟨c, hc⟩
    have hcm : eisenNormSq c = 1 := by
      have hmul := congrArg eisenNormSq hc; rw [hx_ns, eisenNormSq_mul, hgx_eq] at hmul
      exact mul_left_cancel₀ (mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) (Int.natCast_ne_zero.mpr hp.ne_zero)) (by linarith)
    have hxy_dvd : x ∣ y := dvd_trans ⟨eisenConj c, by rw [hc, mul_assoc, eisen2D_mul_conj, hcm]; exact (mul_one g).symm⟩ hgy
    rcases hxy_dvd with ⟨⟨c₁, c₂⟩, hc⟩; have ho := congrArg (fun z : RHEisen => z.om) hc; simp [x, y] at ho
    linarith [hp.two_le, Int.ofNat_le.mp (Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) (⟨-c₂, by linarith⟩ : (p : ℤ) ∣ 1))]
  have hg_p : eisenNormSq g = (p : ℤ) := by rw [← hd_coe, (hdp_cases.resolve_left hd_ne1).resolve_right hd_ne_sq]
  have hdec := eisenPrimaryDecompose hg_ne; set π₀ := eisenPrimaryPart g
  have hπ₀_ns : eisenNormSq π₀ = (p : ℤ) := by
    have h := congrArg eisenNormSq hdec.2.2; rw [eisenNormSq_mul, hdec.1, one_mul, hg_p] at h; exact h
  obtain ⟨γ₀, hγ₀⟩ := dvd_trans ⟨eisenPrimaryUnit g, by rw [mul_comm, hdec.2.2]⟩ hgx
  have hγ₀_ns : eisenNormSq γ₀ = (p : ℤ) := by
    have hmul := congrArg eisenNormSq hγ₀; rw [hx_ns, eisenNormSq_mul, hπ₀_ns] at hmul
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by linarith)
  set π : ℤ × ℤ := (π₀.re, π₀.om); set γ : ℤ × ℤ := (γ₀.re, γ₀.om)
  have hπ_ns : eisenNormSq2D π = p := by rw [← Int.ofNat_inj, eisenNormSq2D_coe, ← toEisen2D_normSq]; exact hπ₀_ns
  have hγ_ns : eisenNormSq2D γ = p := by rw [← Int.ofNat_inj, eisenNormSq2D_coe, ← toEisen2D_normSq]; exact hγ₀_ns
  have hπ_om_ne : π.2 ≠ 0 := fun hom0 => by
    have hsq : π.1.natAbs * π.1.natAbs = p := by
      have hz : eisenNormSqZ2D π = (p : ℤ) := hπ₀_ns; unfold eisenNormSqZ2D at hz; rw [hom0] at hz
      have hcoe : (π.1.natAbs : ℤ) * (π.1.natAbs : ℤ) = (p : ℤ) := by rw [Int.natAbs_of_nonneg (by linarith [hdec.2.1.1, hdec.2.1.2])]; linarith
      exact_mod_cast hcoe
    rcases hp.eq_one_or_self_of_dvd π.1.natAbs ⟨π.1.natAbs, hsq.symm⟩ with h1 | hself
    · rw [h1] at hsq; norm_num at hsq; exact hp.ne_one hsq.symm
    · rw [hself] at hsq; nlinarith [hp.two_le]
  have hp_not_2d : ¬ IsEisenPrime2D ((p : ℤ), 0) := by
    rintro (⟨_, h3, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, h0, _⟩)
    · linarith [show p % 3 = 2 by simpa [Int.natAbs_natCast] using h3]
    · exact hp.ne_zero (Int.natCast_eq_zero.mp (by simpa using h0))
    · exact hp.ne_zero (Int.natCast_eq_zero.mp (by simpa using h0))
    · exact h0 rfl
  exact ⟨π, γ, hdec.2.1, hπ_ns, hγ_ns, toEisen2D_inj (by rw [toEisen2D_mul]; exact hγ₀.symm),
    Or.inr (Or.inr (Or.inr ⟨by linarith [hdec.2.1.1, hdec.2.1.2], hπ_om_ne, by linarith [hdec.2.1.1], hπ_ns ▸ hp⟩)), hp_not_2d⟩

theorem r12_guard_zw1_split_7_witness :
    eisenMul2D (3, 1) (2, -1) = (7, 0) ∧ eisenNormSq2D (3, 1) = 7 ∧ eisenNormSq2D (2, -1) = 7 ∧
    IsEisenPrime2D (3, 1) ∧ IsEisenPrime2D (2, -1) ∧ ¬ IsEisenPrime2D (7, 0) := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp1 : IsEisenPrime2D (3, 1) := Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by simpa [eisenNormSq2D, eisenNormSqZ2D] using hp7⟩))
  have hp2 : IsEisenPrime2D (2, -1) := Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by simpa [eisenNormSq2D, eisenNormSqZ2D] using hp7⟩))
  have hnot : ¬ IsEisenPrime2D (7, 0) := by rintro (⟨_, h3, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, h0, _⟩) <;> norm_num at *
  exact ⟨by norm_num [eisenMul2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D], hp1, hp2, hnot⟩

theorem r12_guard_zw1_real_axis_collapse (E₀ a b : ℤ) (hmod : E₀ % 3 ≠ 1) (ha : 2 ≤ a) (hb : 2 ≤ b) (hsum : a + b = E₀) :
    ¬ (IsEisenPrime2D (a, 0) ∧ IsEisenPrime2D (b, 0)) := by
  rintro ⟨hpa, hpb⟩
  have hm3 : ∀ x : ℤ, 2 ≤ x → IsEisenPrime2D (x, 0) → x % 3 = 2 := fun x hx hpx => by
    rcases hpx with ⟨_, hm3, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, h0, _⟩
    · have h : (x.natAbs : ℤ) % 3 = 2 := by exact_mod_cast hm3
      rwa [Int.natAbs_of_nonneg (by linarith)] at h
    · linarith
    · linarith
    · exact absurd rfl h0
  apply hmod; rw [← hsum, Int.add_emod, hm3 a ha hpa, hm3 b hb hpb]; norm_num

theorem r12_guard_zw1_real_axis_window_zero (E₀ : ℤ) (hmod : E₀ % 3 ≠ 1) (W_win : Finset (ℤ × ℤ))
    (hreal : ∀ α ∈ W_win, α.2 = 0 ∧ 2 ≤ α.1 ∧ 2 ≤ E₀ - α.1) :
    eisenOmcWitnessPA2D (E₀, 0) W_win = ∅ ∧ (eisenOmcWitnessPA2D (E₀, 0) W_win).card = 0 := by
  have hempty : eisenOmcWitnessPA2D (E₀, 0) W_win = ∅ := by
    ext α; simp only [eisenOmcWitnessPA2D, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hαW, hpa, hpb⟩; obtain ⟨hom, ha2, hb2⟩ := hreal α hαW
    have hα_eq : α = (α.1, 0) := Prod.ext rfl hom
    rw [hα_eq] at hpa; rw [show (E₀ - α.1, (0 : ℤ) - α.2) = (E₀ - α.1, 0) by simp [hom]] at hpb
    exact r12_guard_zw1_real_axis_collapse E₀ α.1 (E₀ - α.1) hmod ha2 hb2 (by ring) ⟨hpa, hpb⟩
  exact ⟨hempty, by rw [hempty, Finset.card_empty]⟩

theorem r12_guard_zw1_2d_midpoint_recovery :
    eisenAdd2D (6, 1) (6, -1) = (12, 0) ∧ eisenNormSq2D (6, 1) = 31 ∧ eisenNormSq2D (6, -1) = 43 ∧
    (6, 1) ∈ eisenOmcWitnessPA2D (12, 0) {(6, 1)} ∧ 0 < (eisenOmcWitnessPA2D (12, 0) {(6, 1)}).card ∧
    eisenAdd2D (9, 2) (9, -2) = (18, 0) ∧ eisenNormSq2D (9, 2) = 67 ∧ eisenNormSq2D (9, -2) = 103 ∧
    (9, 2) ∈ eisenOmcWitnessPA2D (18, 0) {(9, 2)} ∧ 0 < (eisenOmcWitnessPA2D (18, 0) {(9, 2)}).card ∧
    eisenAdd2D (10, 3) (10, -3) = (20, 0) ∧ eisenNormSq2D (10, 3) = 79 ∧ eisenNormSq2D (10, -3) = 139 ∧
    (10, 3) ∈ eisenOmcWitnessPA2D (20, 0) {(10, 3)} ∧ 0 < (eisenOmcWitnessPA2D (20, 0) {(10, 3)}).card := by
  have hp31 : IsEisenPrime2D (6, 1) := Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by rw [show eisenNormSq2D (6, 1) = 31 by norm_num [eisenNormSq2D, eisenNormSqZ2D]]; norm_num⟩))
  have hp43 : IsEisenPrime2D (6, -1) := Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by rw [show eisenNormSq2D (6, -1) = 43 by norm_num [eisenNormSq2D, eisenNormSqZ2D]]; norm_num⟩))
  have hp67 : IsEisenPrime2D (9, 2) := Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by rw [show eisenNormSq2D (9, 2) = 67 by norm_num [eisenNormSq2D, eisenNormSqZ2D]]; norm_num⟩))
  have hp103 : IsEisenPrime2D (9, -2) := Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by rw [show eisenNormSq2D (9, -2) = 103 by norm_num [eisenNormSq2D, eisenNormSqZ2D]]; norm_num⟩))
  have hp79 : IsEisenPrime2D (10, 3) := Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by rw [show eisenNormSq2D (10, 3) = 79 by norm_num [eisenNormSq2D, eisenNormSqZ2D]]; norm_num⟩))
  have hp139 : IsEisenPrime2D (10, -3) := Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, by rw [show eisenNormSq2D (10, -3) = 139 by norm_num [eisenNormSq2D, eisenNormSqZ2D]]; norm_num⟩))
  have hm12 : (6, 1) ∈ eisenOmcWitnessPA2D (12, 0) {(6, 1)} := Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hp31, by simpa using hp43⟩
  have hm18 : (9, 2) ∈ eisenOmcWitnessPA2D (18, 0) {(9, 2)} := Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hp67, by simpa using hp103⟩
  have hm20 : (10, 3) ∈ eisenOmcWitnessPA2D (20, 0) {(10, 3)} := Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hp79, by simpa using hp139⟩
  exact ⟨by norm_num [eisenAdd2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D], hm12, Finset.card_pos.mpr ⟨_, hm12⟩,
    by norm_num [eisenAdd2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D], hm18, Finset.card_pos.mpr ⟨_, hm18⟩,
    by norm_num [eisenAdd2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D], by norm_num [eisenNormSq2D, eisenNormSqZ2D], hm20, Finset.card_pos.mpr ⟨_, hm20⟩⟩

-- SECTION 4: CAYLEY `X^2` ↔ SQUIER `H_3` CONE UNIFICATION (`R12-POS-CAY1`)
theorem chebyshevT_two_cayleyU_eq (a b : ℤ) (h : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0) :
    chebyshevT 2 (((a : ℚ) ^ 2 - (b : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (b : ℚ) ^ 2)) =
      ((a : ℚ) ^ 4 + (b : ℚ) ^ 4 - 6 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) ^ 2 := by
  simp only [chebyshevT]; field_simp [h]; ring

theorem chebyshevT_two_pos_iff_squier_cone (a b : ℤ) (h : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0) :
    chebyshevT 2 (((a : ℚ) ^ 2 - (b : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (b : ℚ) ^ 2)) > 0 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2 := by
  rw [chebyshevT_two_cayleyU_eq a b h, gt_iff_lt, div_pos_iff_of_pos_right (sq_pos_of_ne_zero h)]
  have hcast : ((6 * a ^ 2 * b ^ 2 : ℤ) : ℚ) < ((a ^ 4 + b ^ 4 : ℤ) : ℚ) ↔ 6 * a ^ 2 * b ^ 2 < a ^ 4 + b ^ 4 := Int.cast_lt
  push_cast at hcast; rw [gt_iff_lt, ← hcast]; exact ⟨fun hs => by linarith, fun hs => by linarith⟩

theorem cayley_x2_squier_h3_cone_unification (a b : ℤ) (h : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0) :
    (chebyshevT 2 (((a : ℚ) ^ 2 - (b : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (b : ℚ) ^ 2)) > 0 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
    ((cayleyU (gaussPow (a, b) 2).1 (gaussPow (a, b) 2).2).1 > 0 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
    (4 * (sHat a b - (a + b)) ^ 2 > (sHat (b - a) (b + a) - 2 * b) ^ 2 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2) ∧
    ((((⟨b, a⟩ : GaussInt) ^ 2).re) ^ 2 > (((⟨b, a⟩ : GaussInt) ^ 2).im) ^ 2 ↔ a ^ 4 + b ^ 4 > 6 * a ^ 2 * b ^ 2) := by
  have hT := chebyshevT_two_pos_iff_squier_cone a b h
  have hC := cayleyU_gaussPow_re_eq_chebyshevT a b h 2
  have hS := squier_cone_sHat_gauss_bridge a b
  have hcomm : b ^ 4 + a ^ 4 = a ^ 4 + b ^ 4 := by ring
  refine ⟨hT, by rw [hC]; exact hT, by simpa only [hcomm] using hS.2.2.2.2.1, by simpa only [hcomm] using hS.2.2.2.2.2⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.EisensteinComplexOMCPvenGuardAndConeBridge
