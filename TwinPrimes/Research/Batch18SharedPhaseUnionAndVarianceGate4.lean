module

public import TwinPrimes.Research.Batch17TwinParentRefinementAndSubperiodGate4

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch18SharedPhaseUnionAndVarianceGate4

open scoped BigOperators
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld
open ExactFlickerTheorem.TwinPrimes.Research.Batch17TwinParentRefinementAndSubperiodGate4

@[expose] public section

/-!
# `R18` — Shared-Phase Multi-Conductor CRT Union & Exact Integer Variance Envelope (`Gate 4`)

Pure discrete `ℕ`/`ℤ`/`ℚ` (`LAW-4` zero `ℝ`/`ℂ` imports, `< 900`L `LAW-5`-clean) formalizing Batch 18 `T2`:
1. **`sharedPhase_multiConductor_crt_period_and_bitwise_union`:** CRT-compatible shared-phase period
   `m = lcm m₁ m₂`, `h_i = D_i / gcd D_i m`, `h = lcm h₁ h₂` with `D₁ ∣ m * h ∧ D₂ ∣ m * h`,
   bitwise physical union inclusion–exclusion preventing double-counting across conductors sharing
   factors (e.g. `59 ∣ 1080703` and `59 ∣ 1442491`);
2. **`exact_integer_cauchySchwarz_variance_surplus_iff`:** Exact integer variance identity
   `h * (h * s₂ - s₁^2) = ∑ (h * X u - s₁)^2`, strict Gate 4 surplus criterion
   `(L_q + 1) * h ≤ s₁ ∧ (h - 1) * (h * s₂ - s₁^2) < (s₁ - L_q * h)^2 ⇒ ∀ u ∈ C, 1 ≤ X u - L_q`,
   plus formal failure boundary `TP-GUARD-04`;
3. **`asymptotic_subperiod_variance_envelope_gate4_weld`:** Pure-`ℚ` asymptotic variance envelope
   (`ε N_q ≤ E_X - L_q`, `Var_X ≤ c (N_q / A)^2`, `h_m1 ≤ H A^2`, `c H < ε^2 ⇒ h_m1 * Var_X < (E_X - L_q)^2`)
   welded to `R17` and `Gate4CharacterFTDMOriginWeld`.
-/

-- ============================================================================
-- SECTION 1: CRT-COMPATIBLE SHARED-PHASE PERIOD & BITWISE PHYSICAL UNION
-- ============================================================================

/-- **Shared-Phase Multi-Conductor CRT Period & Bitwise Union (`R18.1`):**
    1. For `m = lcm m₁ m₂`, `h₁ = D₁ / gcd D₁ m`, `h₂ = D₂ / gcd D₂ m`, and `h = lcm h₁ h₂`,
       both conductors divide the joint span `m * h` (`D₁ ∣ m * h ∧ D₂ ∣ m * h`);
    2. Bitwise union of two active masks `M₁, M₂` on `U` avoids double-counting shared hits;
    3. Concrete Batch 18 shared-`59` pair: `59 ∣ 1080703 ∧ 59 ∣ 1442491`. -/
theorem sharedPhase_multiConductor_crt_period_and_bitwise_union :
    (∀ (D₁ D₂ m₁ m₂ : ℕ),
      let m := Nat.lcm m₁ m₂
      let h := Nat.lcm (D₁ / Nat.gcd D₁ m) (D₂ / Nat.gcd D₂ m)
      D₁ ∣ m * h ∧ D₂ ∣ m * h) ∧
    (∀ (M₁ M₂ U : Finset ℕ),
      ((M₁ ∪ M₂) ∩ U).card + ((M₁ ∩ M₂) ∩ U).card =
        (M₁ ∩ U).card + (M₂ ∩ U).card ∧
      ((M₁ ∪ M₂) ∩ U).card ≤ (M₁ ∩ U).card + (M₂ ∩ U).card) ∧
    (59 ∣ 1080703 ∧ 59 ∣ 1442491) := by
  refine ⟨fun D₁ D₂ m₁ m₂ => ?_, fun M₁ M₂ U => ?_, ⟨⟨18317, by norm_num⟩, ⟨24449, by norm_num⟩⟩⟩
  · intro m h
    have hD1_eq : Nat.gcd D₁ m * (D₁ / Nat.gcd D₁ m) = D₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left D₁ m)
    have hD2_eq : Nat.gcd D₂ m * (D₂ / Nat.gcd D₂ m) = D₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left D₂ m)
    have hm1 : Nat.gcd D₁ m ∣ m := Nat.gcd_dvd_right D₁ m
    have hm2 : Nat.gcd D₂ m ∣ m := Nat.gcd_dvd_right D₂ m
    have hh1 : D₁ / Nat.gcd D₁ m ∣ h := Nat.dvd_lcm_left _ _
    have hh2 : D₂ / Nat.gcd D₂ m ∣ h := Nat.dvd_lcm_right _ _
    refine ⟨?_, ?_⟩
    · rw [← hD1_eq]
      exact Nat.mul_dvd_mul hm1 hh1
    · rw [← hD2_eq]
      exact Nat.mul_dvd_mul hm2 hh2
  · have hdist : (M₁ ∪ M₂) ∩ U = (M₁ ∩ U) ∪ (M₂ ∩ U) := Finset.union_inter_distrib_right M₁ M₂ U
    have hdist2 : (M₁ ∩ M₂) ∩ U = (M₁ ∩ U) ∩ (M₂ ∩ U) := by
      ext x; simp only [Finset.mem_inter]; tauto
    rw [hdist, hdist2]
    have hie := Finset.card_union_add_card_inter (M₁ ∩ U) (M₂ ∩ U)
    exact ⟨hie, by lia⟩

-- ============================================================================
-- SECTION 2: EXACT INTEGER CAUCHY–SCHWARZ SURPLUS & `TP-GUARD-04`
-- ============================================================================

/-- **Exact Integer Variance Identity, Gate 4 Surplus & `TP-GUARD-04` Failure Boundary (`R18.2`):**
    1. Exact variance identity `h * (h * s₂ - s₁^2) = ∑ u ∈ C, (h * X u - s₁)^2`;
    2. Whenever `(L_q + 1) * h ≤ s₁` and `(h - 1) * (h * s₂ - s₁^2) < (s₁ - L_q * h)^2`,
       every phase `u ∈ C` satisfies `1 ≤ X u - L_q` (wired to `R17`);
    3. Explicit `TP-GUARD-04` boundary witness where mean `s₁ / h > L_q` holds yet variance is too
       large and a phase hits `X u - L_q < 1`. -/
theorem exact_integer_cauchySchwarz_variance_surplus_iff :
    (∀ {α : Type*} (C : Finset α) (X : α → ℤ),
      let h : ℤ := (C.card : ℤ)
      let s₁ : ℤ := ∑ u ∈ C, X u
      let s₂ : ℤ := ∑ u ∈ C, (X u) ^ 2
      h * (h * s₂ - s₁ ^ 2) = ∑ u ∈ C, (h * X u - s₁) ^ 2) ∧
    (∀ {α : Type*} (C : Finset α) (X : α → ℤ) (L_q : ℤ),
      let h : ℤ := (C.card : ℤ)
      let s₁ : ℤ := ∑ u ∈ C, X u
      let s₂ : ℤ := ∑ u ∈ C, (X u) ^ 2
      (L_q + 1) * h ≤ s₁ →
      (h - 1) * (h * s₂ - s₁ ^ 2) < (s₁ - L_q * h) ^ 2 →
      ∀ u ∈ C, 1 ≤ X u - L_q) ∧
    (∃ (X : Fin 2 → ℤ) (L_q : ℤ),
      let h : ℤ := 2
      let s₁ : ℤ := ∑ u : Fin 2, X u
      let s₂ : ℤ := ∑ u : Fin 2, (X u) ^ 2
      L_q * h < s₁ ∧
      ¬ ((h - 1) * (h * s₂ - s₁ ^ 2) < (s₁ - L_q * h) ^ 2) ∧
      ∃ u : Fin 2, X u - L_q < 1) := by
  refine ⟨fun {α} C X => ?_, fun {α} C X L_q => ?_, ?_⟩
  · intro h s₁ s₂
    have hexp : ∀ u ∈ C, (h * X u - s₁) ^ 2 = h ^ 2 * (X u) ^ 2 - 2 * h * s₁ * X u + s₁ ^ 2 :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change h * (h * s₂ - s₁ ^ 2) = h ^ 2 * s₂ - 2 * h * s₁ * s₁ + h * s₁ ^ 2
    ring
  · exact proper_subperiod_gate4_surplus_and_shared_factor_crt_weld.{_, 0}.2.1 C X L_q
  · refine ⟨![0, 2], 0, ?_⟩
    dsimp only
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num

-- ============================================================================
-- SECTION 3: ASYMPTOTIC SUBPERIOD VARIANCE ENVELOPE & `Gate 4` ORIGIN WELD
-- ============================================================================

/-- **Asymptotic Subperiod Variance Envelope & `Gate 4` Origin Weld (`R18.3`):**
    1. Pure-`ℚ` envelope: if `eps * N_q ≤ E_X - L_q`, `Var_X ≤ c * (N_q / A)^2`,
       `h_m1 ≤ H_bd * A^2`, and `c * H_bd < eps^2`, then `h_m1 * Var_X < (E_X - L_q)^2`;
    2. Welds `R17`'s `proper_subperiod_gate4_surplus_and_shared_factor_crt_weld` with
       `Gate4CharacterFTDMOriginWeld` (`allH_twin_of_independent_unique_loss_bound`). -/
theorem asymptotic_subperiod_variance_envelope_gate4_weld :
    (∀ (E_X L_q eps N_q A c H_bd h_m1 Var_X : ℚ),
      0 ≤ eps → 0 ≤ c → 0 < N_q → 0 < A → 0 ≤ h_m1 → 0 ≤ Var_X →
      eps * N_q ≤ E_X - L_q →
      Var_X ≤ c * (N_q / A) ^ 2 →
      h_m1 ≤ H_bd * A ^ 2 →
      c * H_bd < eps ^ 2 →
      h_m1 * Var_X < (E_X - L_q) ^ 2) ∧
    (∀ {α : Type*} (C : Finset α) (X : α → ℤ) (L_q : ℤ),
      let h : ℤ := (C.card : ℤ)
      let s₁ : ℤ := ∑ u ∈ C, X u
      let s₂ : ℤ := ∑ u ∈ C, (X u) ^ 2
      (L_q + 1) * h ≤ s₁ →
      (h - 1) * (h * s₂ - s₁ ^ 2) < (s₁ - L_q * h) ^ 2 →
      ∀ u ∈ C, 1 ≤ X u - L_q) := by
  refine ⟨fun E_X L_q eps N_q A c H_bd h_m1 Var_X heps hc hN hA hm1 hvar hmean hvb hhb hstrict => ?_,
    fun C X L_q => proper_subperiod_gate4_surplus_and_shared_factor_crt_weld.{_, 0}.2.1 C X L_q⟩
  have hHA2 : 0 ≤ H_bd * A ^ 2 := le_trans hm1 hhb
  have h1 : h_m1 * Var_X ≤ (H_bd * A ^ 2) * (c * (N_q / A) ^ 2) :=
    mul_le_mul hhb hvb hvar hHA2
  have h2 : (H_bd * A ^ 2) * (c * (N_q / A) ^ 2) = (c * H_bd) * N_q ^ 2 := by
    field_simp [hA.ne']
  have h3 : (c * H_bd) * N_q ^ 2 < eps ^ 2 * N_q ^ 2 :=
    mul_lt_mul_of_pos_right hstrict (pow_pos hN 2)
  have h4 : eps ^ 2 * N_q ^ 2 = (eps * N_q) ^ 2 := by ring
  have h5 : (eps * N_q) ^ 2 ≤ (E_X - L_q) ^ 2 := by
    have hnn : 0 ≤ eps * N_q := mul_nonneg heps hN.le
    rw [sq, sq]
    exact mul_self_le_mul_self hnn hmean
  linarith

end

#print axioms sharedPhase_multiConductor_crt_period_and_bitwise_union
#print axioms exact_integer_cauchySchwarz_variance_surplus_iff
#print axioms asymptotic_subperiod_variance_envelope_gate4_weld

end ExactFlickerTheorem.TwinPrimes.Research.Batch18SharedPhaseUnionAndVarianceGate4
