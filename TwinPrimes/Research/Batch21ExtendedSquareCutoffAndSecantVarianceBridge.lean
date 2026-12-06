module

public import TwinPrimes.Research.Batch20TripleSharedPhaseAndSquareCutoffPvenBridge
public import Topologies.Domains.PvenDomains

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch21ExtendedSquareCutoffAndSecantVarianceBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.TwinPrimes.Research.Batch20TripleSharedPhaseAndSquareCutoffPvenBridge

@[expose] public section

/-!
# `R21` — Batch 21 Extended `U = 2q^3` Square-Cutoff `Ω ≥ 3` Completeness & Secant Variance Criterion

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ` / `ℂ` / `Analysis` imports,
zero forbidden tokens, zero kernel overrides):

1. **`twin_consecutiveScale_secantCriterion_and_nonmonotoneCompatibility` (`T2`):**
   - Exact positive-secant equivalence `(V₂ : ℚ) / V₁ < (N₂ / N₁)^2 ↔ V₂ * N₁^2 < V₁ * N₂^2`;
   - Explicit compatibility witness where Gate 4 strict squared surplus `(s - p * L)^2 > (p - 1) * V`
     holds at BOTH consecutive scales while `V₁ * N₂^2 ≤ V₂ * N₁^2` (generalizing Batch 21's `24/90`
     nonpositive consecutive-scale triple secants such as `{85507, 1534723, 2888923}` from `q = 37 → 41`).
2. **`twin_extended2q3_squareCutoff_omegaGe3_completeness_and_chiralExchange` (`T2`):**
   - For every prime `q ≥ 3`, `q^3 ∈ [q^2, 2q^3)` lies beyond the CubeShell cutoff, has `¬ (q^3).Prime`,
     `primeFactorsList.length = 3` (`Ω(q^3) = 3`), and `unitYV4 (q^3) = q ≤ NaturalNumbers.isqrtExec (2 * q^3)`;
   - Wires `R20` full disjoint `Pven_q` ownership on `[q^2, 2*q^3 - 1]`, strictly extending `q = 2` (odd-only)
     and `q ≤ 13` (for `q ≥ 17`), with exact `1 ↔ 3 (mod 4)` chiral exchange and `#013` quotient carrier.
-/

-- ============================================================================
-- SECTION 1: CONSECUTIVE-SCALE SECANT CRITERION & NONMONOTONE SURPLUS WITNESS
-- ============================================================================

/-- **Exact Consecutive-Scale Positive-Secant Criterion & Nonmonotone Gate 4 Compatibility (`R21.1`):** -/
theorem twin_consecutiveScale_secantCriterion_and_nonmonotoneCompatibility :
    (∀ (V₁ V₂ N₁ N₂ : ℕ), 0 < V₁ → 0 < N₁ →
      ((V₂ : ℚ) / (V₁ : ℚ) < ((N₂ : ℚ) / (N₁ : ℚ)) ^ 2 ↔
        V₂ * N₁ ^ 2 < V₁ * N₂ ^ 2)) ∧
    (∃ (p L₁ s₁ V₁ N₁ L₂ s₂ V₂ N₂ : ℕ),
      2 ≤ p ∧ 0 < V₁ ∧ 0 < V₂ ∧ 0 < N₁ ∧ N₁ < N₂ ∧
      (L₁ + 1) * p ≤ s₁ ∧ (p - 1) * V₁ < (s₁ - p * L₁) ^ 2 ∧
      (L₂ + 1) * p ≤ s₂ ∧ (p - 1) * V₂ < (s₂ - p * L₂) ^ 2 ∧
      ((N₂ : ℚ) / (N₁ : ℚ)) ^ 2 ≤ (V₂ : ℚ) / (V₁ : ℚ)) := by
  refine ⟨fun V₁ V₂ N₁ N₂ hV1 hN1 => ?_, ?_⟩
  · have hV1q : (0 : ℚ) < (V₁ : ℚ) := by exact_mod_cast hV1
    have hN1q : (0 : ℚ) < (N₁ : ℚ) := by exact_mod_cast hN1
    have hN1sq : (0 : ℚ) < (N₁ : ℚ) ^ 2 := sq_pos_of_pos hN1q
    have hnat : (V₂ * N₁ ^ 2 < V₁ * N₂ ^ 2 : Prop) ↔
        ((V₂ : ℚ) * (N₁ : ℚ) ^ 2 < (V₁ : ℚ) * (N₂ : ℚ) ^ 2) := by
      exact_mod_cast Iff.rfl
    rw [hnat, div_pow, div_lt_div_iff₀ hV1q hN1sq, mul_comm ((N₂ : ℚ) ^ 2) (V₁ : ℚ)]
  · refine ⟨2, 1, 10, 1, 10, 1, 12, 2, 11, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num

-- ============================================================================
-- SECTION 2: EXTENDED `U = 2q^3` SQUARE-CUTOFF `Ω ≥ 3` & CROSS-PVEN EXTENSION
-- ============================================================================

/-- **Extended `U = 2q^3` Square-Cutoff `Ω ≥ 3` Witness, Cross-Pven Strict Extension &
    Chiral `1 ↔ 3` Weld (`R21.2`):** -/
theorem twin_extended2q3_squareCutoff_omegaGe3_completeness_and_chiralExchange :
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q →
      q ^ 3 ∈ Finset.Icc (q ^ 2) (2 * q ^ 3) ∧
      ¬ Nat.Prime (q ^ 3) ∧
      (q ^ 3).primeFactorsList.length = 3 ∧
      unitYV4 (q ^ 3) = q ∧
      unitYV4 (q ^ 3) ≤ NaturalNumbers.isqrtExec (2 * q ^ 3) ∧
      let comps := (Finset.Icc (q ^ 2) (2 * q ^ 3)).filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)
      (comps.filter (fun n => unitYV4 n = 2)).card < comps.card ∧
      1 ≤ (comps.filter (fun n => unitYV4 n = q)).card) ∧
    (∀ q : ℕ, Nat.Prime q → 17 ≤ q →
      let comps := (Finset.Icc (q ^ 2) (2 * q ^ 3)).filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)
      let through13 := (Finset.Icc 2 13).filter Nat.Prime
      q ^ 3 ∈ comps ∧ unitYV4 (q ^ 3) ∉ through13 ∧
      (∑ r ∈ through13, (comps.filter (fun n => unitYV4 n = r)).card) < comps.card) ∧
    (∀ n : ℕ, n % 2 = 1 → (n % 4 = 1 ↔ (n + 2) % 4 = 3) ∧ (n % 4 = 3 ↔ (n + 2) % 4 = 1)) ∧
    (∀ (A d n : ℕ), 1 ≤ A → 1 ≤ d →
      ∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = d ∧ W.cardinal = n ∧ (W.isZeroFiberHit ↔ d ∣ n)) := by
  refine ⟨fun q hq hq3 => ?_, fun q hq hq17 => ?_,
    twin_squareCutoff_pven_ownerPartition_and_chiralExchange_law.2.2.1,
    twin_squareCutoff_pven_ownerPartition_and_chiralExchange_law.2.2.2⟩
  · have hq2_le : q ^ 2 ≤ q ^ 3 := by
      have : q ^ 2 * 1 ≤ q ^ 2 * q := Nat.mul_le_mul_left _ (by linarith)
      simpa only [mul_one, pow_succ] using this
    have hq3_le : q ^ 3 ≤ 2 * q ^ 3 := Nat.le_mul_of_pos_left (q ^ 3) (by norm_num : 0 < 2)
    have hmem : q ^ 3 ∈ Finset.Icc (q ^ 2) (2 * q ^ 3) := Finset.mem_Icc.mpr ⟨hq2_le, hq3_le⟩
    have hnp3 : ¬ Nat.Prime (q ^ 3) := by
      intro hpr
      have hpow := Nat.Prime.eq_one_or_self_of_dvd hpr q ⟨q ^ 2, by ring⟩
      rcases hpow with h1 | heq
      · exact hq.ne_one h1
      · have h2le : 2 ≤ q := hq.two_le
        have : q < q ^ 3 := by nlinarith
        linarith
    have homega : (q ^ 3).primeFactorsList.length = 3 := by
      rw [Nat.Prime.primeFactorsList_pow hq 3, List.length_replicate]
    have hq3_ge2 : 2 ≤ q ^ 3 := le_trans (by nlinarith : 2 ≤ q ^ 2) hq2_le
    have hy : unitYV4 (q ^ 3) = q := by
      rw [(c03_unitYV4_eq_minFac_and_unitZV4_eq_div hq3_ge2).1]
      have hmp := Nat.minFac_prime (Nat.ne_of_gt (by linarith : 1 < q ^ 3))
      have hdvd : (q ^ 3).minFac ∣ q := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ 3))
      exact (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hmp.ne_one
    have hq_sqrt : q ≤ NaturalNumbers.isqrtExec (2 * q ^ 3) := by
      have hq2_2q3 : q * q ≤ 2 * q ^ 3 := by nlinarith
      have hhi := (NaturalNumbers.isqrtExec_spec (2 * q ^ 3)).2
      by_contra hgt
      have h1 : NaturalNumbers.isqrtExec (2 * q ^ 3) + 1 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hsq : (NaturalNumbers.isqrtExec (2 * q ^ 3) + 1) * (NaturalNumbers.isqrtExec (2 * q ^ 3) + 1) ≤ q * q :=
        Nat.mul_le_mul h1 h1
      exact (Nat.not_lt_of_ge (hsq.trans hq2_2q3)) hhi
    have hy_sqrt : unitYV4 (q ^ 3) ≤ NaturalNumbers.isqrtExec (2 * q ^ 3) := by
      rw [hy]; exact hq_sqrt
    have hpart := twin_squareCutoff_pven_ownerPartition_and_chiralExchange_law.2.1 (q ^ 2) (2 * q ^ 3)
    dsimp only at hpart
    have hq_odd : q ∈ (Finset.Icc 3 (NaturalNumbers.isqrtExec (2 * q ^ 3))).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hq_sqrt⟩, hq⟩
    have hwin := hpart.2 q hq_odd le_rfl (by nlinarith)
    exact ⟨hmem, hnp3, homega, hy, hy_sqrt, hwin⟩
  · dsimp only
    set comps := (Finset.Icc (q ^ 2) (2 * q ^ 3)).filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)
    set through13 := (Finset.Icc 2 13).filter Nat.Prime
    have hq2_le : q ^ 2 ≤ q ^ 3 := by
      have : q ^ 2 * 1 ≤ q ^ 2 * q := Nat.mul_le_mul_left _ (by linarith)
      simpa only [mul_one, pow_succ] using this
    have hq3_ge2 : 2 ≤ q ^ 3 := le_trans (by nlinarith : 2 ≤ q ^ 2) hq2_le
    have hnp3 : ¬ Nat.Prime (q ^ 3) := by
      intro hpr
      have hpow := Nat.Prime.eq_one_or_self_of_dvd hpr q ⟨q ^ 2, by ring⟩
      rcases hpow with h1 | heq
      · exact hq.ne_one h1
      · have h2le : 2 ≤ q := hq.two_le
        have : q < q ^ 3 := by nlinarith
        linarith
    have hmem_c : q ^ 3 ∈ comps :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq2_le, Nat.le_mul_of_pos_left (q ^ 3) (by norm_num : 0 < 2)⟩,
          hq3_ge2, hnp3⟩
    have hy : unitYV4 (q ^ 3) = q := by
      rw [(c03_unitYV4_eq_minFac_and_unitZV4_eq_div hq3_ge2).1]
      have hmp := Nat.minFac_prime (Nat.ne_of_gt (by linarith : 1 < q ^ 3))
      have hdvd : (q ^ 3).minFac ∣ q := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ 3))
      exact (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left hmp.ne_one
    have hnotin13 : unitYV4 (q ^ 3) ∉ through13 := by
      rw [hy]
      simp only [through13, Finset.mem_filter, Finset.mem_Icc]
      intro h
      linarith [h.1.2]
    have hdisj_f : ∀ r₁ ∈ insert q through13, ∀ r₂ ∈ insert q through13, r₁ ≠ r₂ →
        Disjoint (comps.filter (fun n => unitYV4 n = r₁)) (comps.filter (fun n => unitYV4 n = r₂)) := by
      intro r₁ _ r₂ _ hne
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hsum_sub : (comps.filter (fun n => unitYV4 n = q)).card +
        ∑ r ∈ through13, (comps.filter (fun n => unitYV4 n = r)).card ≤ comps.card := by
      have hq_not : q ∉ through13 := by
        rw [← hy]; exact hnotin13
      have hbi : ((insert q through13).biUnion (fun r => comps.filter (fun n => unitYV4 n = r))).card =
          (comps.filter (fun n => unitYV4 n = q)).card +
            ∑ r ∈ through13, (comps.filter (fun n => unitYV4 n = r)).card := by
        rw [Finset.card_biUnion (fun r₁ hr1 r₂ hr2 hne => hdisj_f r₁ hr1 r₂ hr2 hne),
          Finset.sum_insert hq_not]
      rw [← hbi]
      exact Finset.card_le_card (by
        intro n hn
        simp only [Finset.mem_biUnion, Finset.mem_filter] at hn
        rcases hn with ⟨_, _, hnc, _⟩
        exact hnc)
    have hpos_q : 1 ≤ (comps.filter (fun n => unitYV4 n = q)).card :=
      Finset.card_pos.mpr ⟨q ^ 3, Finset.mem_filter.mpr ⟨hmem_c, hy⟩⟩
    exact ⟨hmem_c, hnotin13, by linarith⟩

end


end ExactFlickerTheorem.TwinPrimes.Research.Batch21ExtendedSquareCutoffAndSecantVarianceBridge
