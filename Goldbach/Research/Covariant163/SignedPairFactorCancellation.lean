module

public import Goldbach.Research.PronicPairBudget.ExtremisPairBudget
public import Operations.OMC.OMC5iBER_Definition
public import Topologies.ModularTopologies
public import FlickerWaveform.PrefixCoset_Definition
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachCovariant163

@[expose] public section

open Finset GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition

/-- Relative to the square of the one-arm retention (p-2)/(p-1).
    Use this read only on active primes, those which do not divide E. -/
def pairFactorQ (p : ℕ) (dividesK : Bool) : ℚ :=
  if dividesK then (p-1:ℚ)/(p-2:ℚ)
  else (p-3:ℚ)*(p-1:ℚ)/(p-2:ℚ)^2

variable {p E k q x₁ x₂ : ℕ}

open Operations.OMC.OMC5iBER_Definition

/-- The OMC complement excludes exactly the slot erased in the pair count. -/
theorem right_arm_slot_exclusion (hx : x₁ ≤ E) (hu : x₁%p ∈ unitResidueFinset p) :
    x₁%p ∈ (unitResidueFinset p).erase (E%p) ↔
      (mkOMCComplementFiberEntry (E-x₁) p).qr.2 ≠ 0 := by
  rw [mem_erase,and_iff_left hu]
  change ¬ x₁ ≡ E [MOD p] ↔ (E-x₁)%p ≠ 0
  rw [Nat.modEq_iff_dvd' hx,Nat.dvd_iff_mod_eq_zero]

/-- Deleting one forbidden slot simultaneously on both arms. The diagonal means
    equality of residues, which permits distinct physical addresses. -/
theorem active_slot_counts (hp : p.Prime) (he : ¬ p ∣ E) :
    let U := unitResidueFinset p
    let V := U.erase (E%p)
    U.card = p-1 ∧ U.offDiag.card = (p-1)*(p-2) ∧
    V.card = p-2 ∧ V.offDiag.card = (p-2)*(p-3) := by
  intro U V
  have hu : U.card = p-1 := (unitResidueFinset_card_eq_totient p).trans (Nat.totient_prime hp)
  have hm : E%p ∈ U := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),
    (hp.coprime_iff_not_dvd.mpr (fun h => he (Nat.dvd_of_mod_eq_zero (by
      simpa only [Nat.mod_mod] using Nat.mod_eq_zero_of_dvd h)))).symm⟩
  have hv : V.card = p-2 := by rw [show V = U.erase (E%p) from rfl,card_erase_of_mem hm,hu,Nat.sub_sub]
  refine ⟨hu,?_,hv,?_⟩
  · rw [offDiag_card,hu,show p-2 = p-1-1 by rw [Nat.sub_sub],Nat.mul_sub (p-1) (p-1) 1,mul_one]
  · rw [offDiag_card,hv,show p-3 = p-2-1 by rw [Nat.sub_sub],Nat.mul_sub (p-2) (p-2) 1,mul_one]

/-- Recover both multipliers from the observed cardinals, with the same
    one-arm density on both parts of the ordered square. -/
theorem active_pair_retention (hp : p.Prime) (h : 3 ≤ p) (he : ¬ p ∣ E) :
    let U := unitResidueFinset p
    let V := U.erase (E%p)
    let ρ := (V.card:ℚ) / U.card
    (V.card:ℚ) = ρ^2 * U.card * pairFactorQ p true ∧
    (V.offDiag.card:ℚ) = ρ^2 * U.offDiag.card * pairFactorQ p false := by
  obtain ⟨ha,hb,hc,hd⟩ := active_slot_counts hp he
  have h' : (3:ℚ) ≤ p := by exact_mod_cast h
  have h1 : (0:ℚ) < p-1 := by linarith
  have h2 : (0:ℚ) < p-2 := by linarith
  dsimp only
  rw [ha,hb,hc,hd]
  simp only [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_sub hp.two_le,Nat.cast_sub h,
    Nat.cast_one,Nat.cast_ofNat,pairFactorQ,ite_true,Bool.false_eq_true,ite_false]
  constructor <;> field_simp

theorem surviving_pair_identity (h : 3 ≤ p) :
    (p-2) + (p-2)*(p-3) = (p-2)^2 := by
  have he : p-2 = p-3+1 := by
    apply Nat.sub_eq_of_eq_add
    linarith [Nat.sub_add_cancel h]
  calc
    _ = (p-2)*(p-3+1) := by ring
    _ = _ := by rw [← he,pow_two]

theorem signed_pair_factor_cancellation_eq_one (h : 3 ≤ p) :
    1 / (p-1:ℚ) * pairFactorQ p true +
      ((p-2:ℚ)/(p-1:ℚ)) * pairFactorQ p false = 1 := by
  have h' : (3:ℚ) ≤ p := by exact_mod_cast h
  have h1 : (0:ℚ) < p-1 := by linarith
  have h2 : (0:ℚ) < p-2 := by linarith
  simp only [pairFactorQ,ite_true,Bool.false_eq_true,ite_false]
  field_simp
  ring

/-- Direct double sum on the native prefix coset, normalized by its exact size. -/
theorem unit_pair_factor_mean (hp : p.Prime) (h : 3 ≤ p) :
    let U := unitResidueFinset p
    (∑ a ∈ U, ∑ b ∈ U, if b = a then pairFactorQ p true else pairFactorQ p false) /
      (U.card:ℚ)^2 = 1 := by
  intro U
  have hu : (U.card:ℚ) = p-1 := by
    rw [show U.card = p-1 from (unitResidueFinset_card_eq_totient p).trans (Nat.totient_prime hp),
      Nat.cast_sub hp.one_le,Nat.cast_one]
  have hn : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hc : 0 < (p-1:ℚ) := sub_pos.mpr hn
  have hr (a) (ha : a ∈ U) :
      (∑ b ∈ U, if b = a then pairFactorQ p true else pairFactorQ p false) =
      (p-2:ℚ)*pairFactorQ p false + pairFactorQ p true := by
    rw [← sum_erase_add _ _ ha,ite_eq_left rfl]
    congr 1
    rw [sum_congr (s₂ := U.erase a) (g := fun _ => pairFactorQ p false)
      rfl (fun b hb => ite_eq_right (mem_erase.mp hb).1),sum_const,nsmul_eq_mul,
      card_erase_of_mem ha,Nat.cast_sub (card_pos.mpr ⟨a,ha⟩),Nat.cast_one,hu]
    ring
  rw [sum_congr rfl hr,sum_const,nsmul_eq_mul,hu]
  calc
    _ = 1 / (p-1:ℚ) * pairFactorQ p true +
          ((p-2:ℚ)/(p-1:ℚ)) * pairFactorQ p false := by field_simp; ring
    _ = _ := signed_pair_factor_cancellation_eq_one h

theorem factor_three_gate : pairFactorQ 3 false = 0 ∧ pairFactorQ 3 true = 2 := by
  norm_num [pairFactorQ]

theorem active_three_step (h₁ : x₁ ∈ extremisCarrierV E) (h₂ : x₂ ∈ extremisCarrierV E)
    (hlt : x₁ < x₂) (hq : q ∈ extremisLateUnshieldedBank E)
    (hk : x₂ - x₁ = k*q) (he : ¬ 3 ∣ E) :
    6 ∣ k ∧ (if 3 ∣ k then pairFactorQ 3 true else pairFactorQ 3 false) = 2 := by
  have h6 := (coincidence_step_lock h₁ h₂ hlt hq hk).2 he
  exact ⟨h6,by rw [ite_eq_left (dvd_trans (by norm_num : 3 ∣ 6) h6),factor_three_gate.2]⟩

theorem factor_strict_damping (h : 5 ≤ p) :
    pairFactorQ p false = 1 - 1 / (p-2:ℚ)^2 ∧
    0 < pairFactorQ p false ∧ pairFactorQ p false < 1 ∧ 1 < pairFactorQ p true := by
  have h' : (5:ℚ) ≤ p := by exact_mod_cast h
  have h1 : (0:ℚ) < p-1 := by linarith
  have h2 : (0:ℚ) < p-2 := by linarith
  have h3 : (0:ℚ) < p-3 := by linarith
  have he : pairFactorQ p false = 1 - 1 / (p-2:ℚ)^2 := by
    change (p-3:ℚ)*(p-1:ℚ)/(p-2:ℚ)^2 = _
    field_simp
    ring
  exact ⟨he,div_pos (mul_pos h3 h1) (pow_pos h2 _),by rw [he]; exact sub_lt_self _ (by positivity),
    (one_lt_div h2).mpr (by linarith)⟩

end

end ExactFlickerTheorem.Research.GoldbachCovariant163
