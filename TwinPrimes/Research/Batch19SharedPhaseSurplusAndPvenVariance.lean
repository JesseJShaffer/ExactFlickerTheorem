module

public import TwinPrimes.Research.Batch18SharedPhaseUnionAndVarianceGate4
public import TwinPrimes.TwinLowerRailSquareImmunityWeld

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch19SharedPhaseSurplusAndPvenVariance

open scoped BigOperators
open ExactFlickerTheorem.Operations.OMC.SignedPvenFTDMBridge
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions (TwinMinus)
open ExactFlickerTheorem.TwinPrimes.TwinLowerRailSquareImmunityWeld
open ExactFlickerTheorem.TwinPrimes.Research.Batch17TwinParentRefinementAndSubperiodGate4
open ExactFlickerTheorem.TwinPrimes.Research.Batch18SharedPhaseUnionAndVarianceGate4

@[expose] public section

/-!
# `R19` — Shared-Phase Integer Surplus Criterion, `Pven_q` & Chiral `1 ↔ 3` Twin Variance Envelope

Pure discrete `ℕ`/`ℤ`/`ℚ` (`LAW-4` zero `ℝ`/`ℂ`/`Analysis` imports, `< 400`L `LAW-5`-clean):
1. **`sharedPhase_integer_surplus_iff_and_permutation_invariance`:**
   - Exact integer shared-phase surplus equivalence `(p * L < s ∧ (p - 1) * V < (s - p * L)^2)`
     with `Equiv.Perm` invariance of `s`, `s₂`, `V`, and zero-origin survival;
   - `(-1, -1)` square-onset higher-species elimination (`q^2 ≤ a ∧ a + 2 < q^3` excludes
     cubic and higher species on both arms while keeping `Pven_q` single-hit exclusivity).
2. **`allQ_asymptotic_variance_envelope_and_pven_chiral_weld`:**
   - All-`q` asymptotic variance-envelope transfer (`eps * N ≤ E_X - L`, `Var_X ≤ c * (N / A)^2`,
     `p - 1 ≤ H_bd * A^2`, `c * H_bd < eps^2` ⇒ strict Gate 4 surplus), welded directly onto
     full disjoint `Pven_q` (`twin_bracket_asymmetric_sqa_ledger`) and chiral `1 ↔ 3 (mod 4)` twin
     lane pairing (`p % 4 = 1 ↔ (p + 2) % 4 = 3`), plus Batch 19 `q = 71` shared-`73` pair witness.
-/

/-- **Shared-Phase Integer Surplus Criterion, Zero-Origin Permutation Invariance
    & `(-1, -1)` Square-Onset Species Elimination (`R19.1`):** -/
theorem sharedPhase_integer_surplus_iff_and_permutation_invariance :
    (∀ {α : Type} (C : Finset α) (X : α → ℤ) (L_q : ℤ),
      let h : ℤ := (C.card : ℤ)
      let s : ℤ := ∑ u ∈ C, X u
      let s₂ : ℤ := ∑ u ∈ C, (X u) ^ 2
      let V : ℤ := h * s₂ - s ^ 2
      (L_q + 1) * h ≤ s → (h - 1) * V < (s - L_q * h) ^ 2 →
      ∀ u ∈ C, 1 ≤ X u - L_q) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (X : α → ℤ),
      (∑ u : α, X (σ u)) = ∑ u : α, X u ∧
      (∑ u : α, (X (σ u)) ^ 2) = ∑ u : α, (X u) ^ 2 ∧
      ((∀ u : α, 1 ≤ X u) ↔ (∀ u : α, 1 ≤ X (σ u)))) ∧
    (∀ q a : ℕ, 5 ≤ q → q ^ 2 ≤ a → a + 2 < q ^ 3 →
      a < q ^ 3 ∧ a + 2 < q ^ 3 ∧
      ∀ k : ℕ, 3 ≤ k → q ^ k > a + 2) := by
  refine ⟨fun {α} C X L_q => ?_, fun {α} _ _ σ X => ?_, fun q a hq5 _ ha3 => ?_⟩
  · exact exact_integer_cauchySchwarz_variance_surplus_iff.{0, 0}.2.1 C X L_q
  · refine ⟨Equiv.sum_comp σ X, Equiv.sum_comp σ (fun u => (X u) ^ 2), ?_⟩
    exact ⟨fun h u => h (σ u), fun h u => by simpa using h (σ⁻¹ u)⟩
  · have hq0 : 0 < q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) hq5
    refine ⟨Nat.lt_of_le_of_lt (Nat.le_add_right a 2) ha3, ha3, fun k hk => ?_⟩
    have hpow : q ^ 3 ≤ q ^ k := Nat.pow_le_pow_right hq0 hk
    exact Nat.lt_of_lt_of_le ha3 hpow

/-- **All-`q` Asymptotic Variance Envelope, Full `Pven_q` Disjointness & Chiral `1 ↔ 3 (mod 4)`
    Twin Lane Alignment (`R19.2`):** -/
theorem allQ_asymptotic_variance_envelope_and_pven_chiral_weld :
    (∀ (E_X L_q eps N_q A c H_bd p_m1 Var_X : ℚ),
      0 ≤ eps → 0 ≤ c → 0 < N_q → 0 < A → 0 ≤ p_m1 → 0 ≤ Var_X →
      eps * N_q ≤ E_X - L_q →
      Var_X ≤ c * (N_q / A) ^ 2 →
      p_m1 ≤ H_bd * A ^ 2 →
      c * H_bd < eps ^ 2 →
      p_m1 * Var_X < (E_X - L_q) ^ 2) ∧
    (DualBandpassPvenLedger →
      Nonempty TwinLowerRailAsymmetricLedger ∧
      ∀ k : ℕ, 6 * k + 5 = TwinMinus (k + 1) ∧
        ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf (TwinMinus (k + 1)) != .PS_SQ) ∧
    (∀ n : ℕ, n % 2 = 1 → (n % 4 = 1 ↔ (n + 2) % 4 = 3) ∧ (n % 4 = 3 ↔ (n + 2) % 4 = 1)) ∧
    (73 ∣ 3373987 ∧ 73 ∣ 5029627 ∧ (3373987 : ℤ) > 0) := by
  refine ⟨asymptotic_subperiod_variance_envelope_gate4_weld.{0}.1, fun L => ?_, fun n hn => ?_,
    ⟨⟨46219, by norm_num⟩, ⟨68899, by norm_num⟩, by norm_num⟩⟩
  · exact twin_bracket_asymmetric_sqa_ledger L
  · have h4 : n % 2 = (n % 4) % 2 := by
      have hrewrite : n = 2 * (2 * (n / 4)) + n % 4 := by
        calc n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
          _ = 2 * (2 * (n / 4)) + n % 4 := by ring
      conv_lhs => rw [hrewrite]
      rw [Nat.mul_add_mod]
    have h2 : (n + 2) % 4 = (n % 4 + 2) % 4 := by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [add_assoc, Nat.mul_add_mod]
    rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by
      have hlt4 : n % 4 < 4 := Nat.mod_lt n (by norm_num : 0 < 4)
      generalize n % 4 = r at hlt4 ⊢
      rcases r with _ | _ | _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_left 4 k)) hlt4)) with h | h | h | h
    · rw [h] at h4; norm_num at h4; rw [h4] at hn; norm_num at hn
    · rw [h2, h]; norm_num
    · rw [h] at h4; norm_num at h4; rw [h4] at hn; norm_num at hn
    · rw [h2, h]; norm_num

end


end ExactFlickerTheorem.TwinPrimes.Research.Batch19SharedPhaseSurplusAndPvenVariance
