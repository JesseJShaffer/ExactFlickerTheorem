import Goldbach.Research.PairedContinuation.OddCarrierConditioningAndBatch6Transfers
import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CofactorPrimalityAndBatch7Transfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
  (isRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber general_guarded_fourthRoot_bipartite_lower_bound)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CubicStrikeGPFPeelAndRungCover
  (cubic_R2_exact_zero_overlap_and_witness_eq_sub)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BoundaryAtomAbelAndReserveEnergy
  (cubic_R2_resonant_self_header_cap)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddCarrierConditioningAndBatch6Transfers
  (oddCarrier oddCarrierHitIdx oddCarrierHitIdx_dvd oddCarrierHitIdx_unique
   odd_carrier_guarded_pair_hit_eq_indicator cubic_R2_total_resonant_cap_le_two)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
  (ratchetForwardLower ratchetPinnedUpper ratchet_reset_replay_identity)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.40` — Guarded Cofactor-Primality & 4-Term `H1` Split (`T3`),
  Pure-`ℚ` One-Sided Cubic Energy & Distinct-Phase Cell Bounds (`T1`),
  Signed Ratchet Compilation, Prefix-Min Monoid & `g_u` Convolution (`T2`)

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean, zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides), formalizing all all-scale arithmetic identities
and Lean targets from Codex Gap Placement Batch 7:
1. **Batch 7 T3 (`H1`):** 4-regime cofactor roughness/primality equivalence (`z < k < (z + 1)^2`),
   odd-carrier indicator link, exact 4-term weighted split, and direct `H1` transport.
2. **Batch 7 T1 (`v23`):** Pure-`ℚ` weighted Cauchy–Schwarz one-sided cubic energy certificates
   (general & square-guarded `λ̃_p = n_p/(n(p-1))`), `D_p = n_p + 2C_p - n_p^2/(p-1)`,
   worst-case `(p-2)/(p-1) D_p` bound, and `⌈J/p⌉/J` distinct-phase cell average bound.
3. **Batch 7 T2 (`v24`/`v25`):** Signed 4-term compilation, reset sample replay, rail reflection
   & signed step, `extremis_child_clip_mono`, associative prefix-min monoid `(S, m)`, and exact
   conditional pair-sum inclusion–exclusion `g_u = g - 2 r_u + i_u`.
-/

-- ============================================================================
-- Section 1: Batch 7 T3 — Guarded Cofactor-Primality Equivalence & 4-Term Split
-- ============================================================================

/-- Removing a prime factor `p > z` preserves `isRough z` identically. -/
theorem isRough_mul_iff_of_prime_gt {z p m : ℕ} (hp : p.Prime) (hpz : z < p) :
    isRough z (p * m) ↔ isRough z m := by
  constructor
  · intro h r hr hrz hrd; exact h r hr hrz (dvd_mul_of_dvd_right hrd p)
  · intro h r hr hrz hrd
    rcases hr.dvd_mul.mp hrd with hrp | hrm
    · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp; lia
    · exact h r hr hrz hrm

/-- For primes `p, q > z` and `k ≥ 1`, `isGuardedRough z (p * q * k) ↔ isRough z k`. -/
theorem isGuardedRough_pair_mul_iff_cofactor {z p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpz : z < p) (hqz : z < q) (hk : 1 ≤ k) :
    isGuardedRough z (p * q * k) ↔ isRough z k := by
  have hrough_eq : isRough z (p * q * k) ↔ isRough z k := by
    rw [mul_assoc, isRough_mul_iff_of_prime_gt hp hpz, isRough_mul_iff_of_prime_gt hq hqz]
  rw [← hrough_eq]
  constructor
  · intro hg r hr hrz hrd
    have h1 : r * r ≤ p * q := Nat.mul_le_mul (by lia) (by lia)
    have h2 : p * q ≤ p * q * k := Nat.le_mul_of_pos_right (p * q) (by lia)
    exact hg r hr hrz ⟨hrd, le_trans h1 h2⟩
  · intro hr r hpr hrz ⟨hdvd, _⟩; exact hr r hpr hrz hdvd

/-- **Exact 4-Regime Cofactor Roughness & Primality Classification (`Batch 7 T3` Headline):**
    For primes `p, q > z`:
    1. Regime 1 (`k = 1`): `isRough z 1 ∧ isGuardedRough z (p * q * 1)`.
    2. Regime 2 (`2 ≤ k ≤ z`): `¬ isRough z k ∧ ¬ isGuardedRough z (p * q * k)`.
    3. Regime 3 (`z < k < (z + 1)^2`): `isRough z k ↔ k.Prime`, `isGuardedRough z k ↔ k.Prime`,
       and `isGuardedRough z (p * q * k) ↔ k.Prime`.
    4. Regime 4 sharp boundary (`k = (z + 1)^2`, `(z + 1).Prime`): rough & guarded-rough yet composite. -/
theorem cofactor_regime_classification {z p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpz : z < p) (hqz : z < q) :
    (isRough z 1 ∧ isGuardedRough z (p * q * 1)) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ z → ¬ isRough z k ∧ ¬ isGuardedRough z (p * q * k)) ∧
    (∀ k : ℕ, z < k → k < (z + 1) ^ 2 →
      (isRough z k ↔ k.Prime) ∧
      (isGuardedRough z k ↔ k.Prime) ∧
      (isGuardedRough z (p * q * k) ↔ k.Prime)) ∧
    ((z + 1).Prime →
      isRough z ((z + 1) ^ 2) ∧ isGuardedRough z (p * q * (z + 1) ^ 2) ∧ ¬ ((z + 1) ^ 2).Prime) := by
  have hR1_r : isRough z 1 := fun r hr _ hd => hr.not_dvd_one hd
  have hR1 : isRough z 1 ∧ isGuardedRough z (p * q * 1) :=
    ⟨hR1_r, (isGuardedRough_pair_mul_iff_cofactor hp hq hpz hqz (le_refl 1)).mpr hR1_r⟩
  have hR2 : ∀ k : ℕ, 2 ≤ k → k ≤ z → ¬ isRough z k ∧ ¬ isGuardedRough z (p * q * k) := by
    intro k hk2 hkz
    have hnr : ¬ isRough z k := fun h =>
      h k.minFac (Nat.minFac_prime (by lia)) (le_trans (Nat.minFac_le (by lia)) hkz) (Nat.minFac_dvd k)
    exact ⟨hnr, fun hg => hnr ((isGuardedRough_pair_mul_iff_cofactor hp hq hpz hqz (by lia)).mp hg)⟩
  have hR3 : ∀ k : ℕ, z < k → k < (z + 1) ^ 2 →
      (isRough z k ↔ k.Prime) ∧
      (isGuardedRough z k ↔ k.Prime) ∧
      (isGuardedRough z (p * q * k) ↔ k.Prime) := by
    intro k hzk hk_lt
    have hg_to_pr : isGuardedRough z k → k.Prime := by
      intro hg; by_contra hnp
      rcases le_or_gt k 1 with hk1 | hk2
      · have hz0 : z = 0 := by lia
        have hk1' : k = 1 := by lia
        subst hz0; subst hk1'; norm_num at hk_lt
      · have hmf_sq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by lia) hnp
        have hmf_le_z : k.minFac ≤ z := by
          by_contra hgt
          have hsq_ge : (z + 1) ^ 2 ≤ k.minFac ^ 2 := Nat.pow_le_pow_left (by lia) 2
          lia
        exact hg k.minFac (Nat.minFac_prime (by lia)) hmf_le_z
          ⟨Nat.minFac_dvd k, by simpa [sq] using hmf_sq⟩
    have hpr_to_r : k.Prime → isRough z k := fun hkp r hr hrz hrd => by
      have heq : r = k := (Nat.prime_dvd_prime_iff_eq hr hkp).mp hrd; lia
    have hr_to_g : isRough z k → isGuardedRough z k := fun hr r hpr hrz ⟨hdvd, _⟩ => hr r hpr hrz hdvd
    have hrough_iff : isRough z k ↔ k.Prime := ⟨fun hr => hg_to_pr (hr_to_g hr), hpr_to_r⟩
    have hguard_iff : isGuardedRough z k ↔ k.Prime := ⟨hg_to_pr, fun hkp => hr_to_g (hpr_to_r hkp)⟩
    have hpair_iff : isGuardedRough z (p * q * k) ↔ k.Prime := by
      rw [isGuardedRough_pair_mul_iff_cofactor hp hq hpz hqz (by lia), hrough_iff]
    exact ⟨hrough_iff, hguard_iff, hpair_iff⟩
  have hR4 : (z + 1).Prime →
      isRough z ((z + 1) ^ 2) ∧ isGuardedRough z (p * q * (z + 1) ^ 2) ∧ ¬ ((z + 1) ^ 2).Prime := by
    intro hz1
    have hr4 : isRough z ((z + 1) ^ 2) := fun r hr hrz hdvd => by
      have heq : r = z + 1 := (Nat.prime_dvd_prime_iff_eq hr hz1).mp (hr.dvd_of_dvd_pow hdvd); lia
    have hpos4 : 1 ≤ (z + 1) ^ 2 := Nat.one_le_pow 2 (z + 1) (Nat.succ_pos z)
    have hnp4 : ¬ ((z + 1) ^ 2).Prime := by
      intro hpr
      rcases Nat.prime_mul_iff.mp (show ((z + 1) * (z + 1)).Prime by simpa [sq] using hpr) with
        ⟨_, h1⟩ | ⟨_, h1⟩ <;> exact hz1.ne_one h1
    exact ⟨hr4, (isGuardedRough_pair_mul_iff_cofactor hp hq hpz hqz hpos4).mpr hr4, hnp4⟩
  exact ⟨hR1, hR2, hR3, hR4⟩

/-- **Batch 7 T3 Odd-Carrier Regime-3 Cofactor-Primality Indicator Theorem:**
    On `T_z = (oddCarrier L_o s).filter (isGuardedRough z)` with odd distinct primes `p, q > z`,
    `s ≤ p * q`, active square guard, and modular hit `j₀ = oddCarrierHitIdx L_o (p * q) < s`,
    letting `n = L_o + 2 * j₀` and `k = n / (p * q)`, we have `p * q * k = n` and whenever
    `z < k < (z + 1)^2`: `(guardedPairFiber T_z p q).card = if k.Prime then 1 else 0`. -/
theorem h1_odd_carrier_guarded_pair_hit_cofactor_prime_iff
    {L_o s z p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hpz : z < p) (hqz : z < q)
    (hodd : (p * q) % 2 = 1) (hs_le : s ≤ p * q)
    (hp_sq : p * p ≤ L_o) (hq_sq : q * q ≤ L_o)
    (hhit : oddCarrierHitIdx L_o (p * q) < s) :
    let O := oddCarrier L_o s
    let T_z := O.filter (isGuardedRough z)
    let n := L_o + 2 * oddCarrierHitIdx L_o (p * q)
    let k := n / (p * q)
    p * q * k = n ∧
    (z < k → k < (z + 1) ^ 2 →
      (guardedPairFiber T_z p q).card = if k.Prime then 1 else 0) := by
  intro O T_z n k
  have hdvd : p * q ∣ n := oddCarrierHitIdx_dvd L_o hodd
  have hmul : p * q * k = n := Nat.mul_div_cancel' hdvd
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hpair_O : guardedPairFiber O p q = {n} := by
    ext x
    rw [Finset.mem_singleton]
    simp only [guardedPairFiber, O, oddCarrier, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, ⟨hpd, _⟩, ⟨hqd, _⟩⟩
      have hj_eq : j = oddCarrierHitIdx L_o (p * q) :=
        (oddCarrierHitIdx_unique L_o hodd (lt_of_lt_of_le hj hs_le)).mp
          (hcop.mul_dvd_of_dvd_of_dvd hpd hqd)
      subst hj_eq; rfl
    · rintro rfl
      exact ⟨⟨oddCarrierHitIdx L_o (p * q), hhit, rfl⟩,
        ⟨dvd_of_mul_right_dvd hdvd, by lia⟩, ⟨dvd_of_mul_left_dvd hdvd, by lia⟩⟩
  have hpair_T : guardedPairFiber T_z p q = (guardedPairFiber O p q).filter (isGuardedRough z) := by
    ext x; simp only [guardedPairFiber, T_z, Finset.mem_filter]; tauto
  refine ⟨hmul, fun hzk hk_lt => ?_⟩
  have hiff : isGuardedRough z n ↔ k.Prime := by
    rw [← hmul]; exact ((cofactor_regime_classification hp hq hpz hqz).2.2.1 k hzk hk_lt).2.2
  rw [hpair_T, hpair_O, Finset.filter_singleton]
  by_cases hkp : k.Prime
  · have hg : isGuardedRough z n := hiff.mpr hkp
    simp [hkp, hg]
  · have hng : ¬ isGuardedRough z n := fun hg => hkp (hiff.mp hg)
    simp [hkp, hng]

/-- **Batch 7 T3 Exact Four-Term Weighted Cofactor Decomposition (`ℚ`, Any Pair Weight `ρ`):** -/
theorem legendre_exact_four_term_weighted_split_Q
    (L_o s : ℕ) (T_z : Finset ℕ) (E_pair : Finset (ℕ × ℕ)) (V_z : ℚ) (ρ : ℕ × ℕ → ℚ) :
    let O := oddCarrier L_o s
    let δ : ℚ := (T_z.card : ℚ) / (s : ℚ)
    let N : ℚ := ∑ e ∈ E_pair, ((guardedPairFiber O e.1 e.2).card : ℚ)
    let P : ℚ := ∑ e ∈ E_pair, ((guardedPairFiber T_z e.1 e.2).card : ℚ)
    let R : ℚ := ∑ e ∈ E_pair, (s : ℚ) / ((e.1 * e.2 : ℕ) : ℚ)
    let C_hit : ℚ := ∑ e ∈ E_pair, ((guardedPairFiber O e.1 e.2).card : ℚ) * ρ e
    let C_mult : ℚ := ∑ e ∈ E_pair, ((s : ℚ) / ((e.1 * e.2 : ℕ) : ℚ)) * ρ e
    P = 2 * V_z * R + (C_mult - 2 * V_z * R) + (C_hit - C_mult) + (P - C_hit) ∧
    P - δ * N = (C_hit - δ * N) + (P - C_hit) ∧
    ((∀ e ∈ E_pair, Nat.Coprime e.1 e.2 ∧ (e.1 * e.2) % 2 = 1 ∧ s ≤ e.1 * e.2 ∧
        e.1 * e.1 ≤ L_o ∧ e.2 * e.2 ≤ L_o) →
      C_hit = ∑ e ∈ E_pair,
        (if oddCarrierHitIdx L_o (e.1 * e.2) < s then (1 : ℚ) else 0) * ρ e ∧
      C_hit - C_mult = ∑ e ∈ E_pair,
        ((if oddCarrierHitIdx L_o (e.1 * e.2) < s then (1 : ℚ) else 0) -
          (s : ℚ) / ((e.1 * e.2 : ℕ) : ℚ)) * ρ e) := by
  intro O δ N P R C_hit C_mult
  refine ⟨by ring, by ring, fun hE => ?_⟩
  have hChit : C_hit = ∑ e ∈ E_pair,
      (if oddCarrierHitIdx L_o (e.1 * e.2) < s then (1 : ℚ) else 0) * ρ e := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hcop, hodd, hs_le, hp_sq, hq_sq⟩ := hE e he
    rw [(odd_carrier_guarded_pair_hit_eq_indicator L_o s e.1 e.2 hcop hodd hs_le hp_sq hq_sq).1]
    split_ifs <;> simp
  refine ⟨hChit, ?_⟩
  rw [hChit]; dsimp only [C_mult]; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- **Batch 7 T3 Headline `H1` Transport — Guarded Fourth-Root Bipartite Lower Bound with Exact
    4-Term Cofactor Decomposition & Certified Dense Floor:** -/
theorem h1_bipartite_lower_bound_with_four_term_cofactor_split
    {L_o s z c B_max : ℕ} {T_z : Finset ℕ} {E_dense : Finset (ℕ × ℕ)}
    (V_z : ℚ) (ρ : ℕ × ℕ → ℚ)
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hT : ∀ n ∈ T_z, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n)
    (hE_sub : E_dense ⊆ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max))
    (hE_active : ∀ e ∈ E_dense, Nat.Coprime e.1 e.2 ∧ (e.1 * e.2) % 2 = 1 ∧
      s ≤ e.1 * e.2 ∧ e.1 * e.1 ≤ L_o ∧ e.2 * e.2 ≤ L_o) :
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    let P_dense : ℚ := ∑ e ∈ E_dense, ((guardedPairFiber T_z e.1 e.2).card : ℚ)
    let R_dense : ℚ := ∑ e ∈ E_dense, (s : ℚ) / ((e.1 * e.2 : ℕ) : ℚ)
    let C_hit : ℚ := ∑ e ∈ E_dense,
      (if oddCarrierHitIdx L_o (e.1 * e.2) < s then (1 : ℚ) else 0) * ρ e
    let C_mult : ℚ := ∑ e ∈ E_dense, ((s : ℚ) / ((e.1 * e.2 : ℕ) : ℚ)) * ρ e
    C_hit = ∑ e ∈ E_dense, ((guardedPairFiber (oddCarrier L_o s) e.1 e.2).card : ℚ) * ρ e ∧
    (T_z.card : ℚ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T_z p).card : ℚ)) +
      (∑ e ∈ (A ×ˢ B) \ E_dense, ((guardedPairFiber T_z e.1 e.2).card : ℚ)) +
      2 * V_z * R_dense + (C_mult - 2 * V_z * R_dense) +
      (C_hit - C_mult) + (P_dense - C_hit) ≤
      ((T_z.filter Nat.Prime).card : ℚ) ∧
    (∀ L_dense : ℚ, L_dense ≤ P_dense →
      (T_z.card : ℚ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T_z p).card : ℚ)) +
        (∑ e ∈ (A ×ˢ B) \ E_dense, ((guardedPairFiber T_z e.1 e.2).card : ℚ)) + L_dense ≤
        ((T_z.filter Nat.Prime).card : ℚ)) := by
  intro A B P_dense R_dense C_hit C_mult
  have hsplit := legendre_exact_four_term_weighted_split_Q L_o s T_z E_dense V_z ρ
  have hC_eq : C_hit = ∑ e ∈ E_dense,
      ((guardedPairFiber (oddCarrier L_o s) e.1 e.2).card : ℚ) * ρ e :=
    (hsplit.2.2 hE_active).1.symm
  have hH1_Q : (T_z.card : ℚ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T_z p).card : ℚ)) +
      (∑ e ∈ (A ×ˢ B) \ E_dense, ((guardedPairFiber T_z e.1 e.2).card : ℚ)) + P_dense ≤
      ((T_z.filter Nat.Prime).card : ℚ) := by
    have hH1_Z := general_guarded_fourthRoot_bipartite_lower_bound hz_le hc_le hz4 hT
    have hQ : (T_z.card : ℚ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T_z p).card : ℚ)) +
        (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_z p q).card : ℚ)) ≤
        ((T_z.filter Nat.Prime).card : ℚ) := by exact_mod_cast hH1_Z
    have hpair_prod : (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_z p q).card : ℚ)) =
        ∑ e ∈ A ×ˢ B, ((guardedPairFiber T_z e.1 e.2).card : ℚ) := by rw [Finset.sum_product]
    have hpair_split : (∑ e ∈ A ×ˢ B, ((guardedPairFiber T_z e.1 e.2).card : ℚ)) =
        (∑ e ∈ (A ×ˢ B) \ E_dense, ((guardedPairFiber T_z e.1 e.2).card : ℚ)) + P_dense := by
      dsimp only [P_dense]; exact (Finset.sum_sdiff (s₁ := E_dense) (s₂ := A ×ˢ B) hE_sub).symm
    rw [hpair_prod, hpair_split] at hQ; linarith
  have hP_id : P_dense = 2 * V_z * R_dense + (C_mult - 2 * V_z * R_dense) +
      (C_hit - C_mult) + (P_dense - C_hit) := by ring
  exact ⟨hC_eq, by linarith, fun L_dense hL => by linarith⟩

-- ============================================================================
-- Section 2: Batch 7 T1 (`v23`) — Pure-`ℚ` One-Sided Energy, `C_p` & Cell Cap
-- ============================================================================

/-- Pure-`ℚ` weighted Cauchy–Schwarz `(∑ x_i)^2 ≤ (∑ w_i) * (∑ x_i^2 / w_i)` (`w_i > 0`). -/
theorem weighted_cauchy_schwarz_Q {ι : Type*} (S : Finset ι) (w x : ι → ℚ)
    (hw : ∀ i ∈ S, 0 < w i) :
    (∑ i ∈ S, x i) ^ 2 ≤ (∑ i ∈ S, w i) * (∑ i ∈ S, x i ^ 2 / w i) := by
  set B := ∑ i ∈ S, w i; set X := ∑ i ∈ S, x i; set V := ∑ i ∈ S, x i ^ 2 / w i
  have hquad : ∀ t : ℚ, 0 ≤ t ^ 2 * B - 2 * t * X + V := fun t => by
    have hnn : 0 ≤ ∑ i ∈ S, (t * w i - x i) ^ 2 / w i :=
      Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le
    have hpt : ∀ i ∈ S, (t * w i - x i) ^ 2 / w i =
        t ^ 2 * w i - 2 * t * x i + x i ^ 2 / w i := fun i hi => by
      field_simp [(hw i hi).ne']; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hnn
    linarith
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp [B, X, V]
  · have hB_pos : 0 < B :=
      lt_of_lt_of_le (hw i₀ hi₀) (Finset.single_le_sum (fun i hi => (hw i hi).le) hi₀)
    have hq := hquad (X / B)
    have hsimp : (X / B) ^ 2 * B - 2 * (X / B) * X + V = (B * V - X ^ 2) / B := by
      field_simp [hB_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- **Batch 7 T1 Pure-`ℚ` One-Sided Energy Certificate (`v23` Result B, Zero-Weight-Safe):** -/
theorem weighted_cauchy_schwarz_pos_dev_Q {ι : Type*} (S : Finset ι) (lam h : ι → ℚ)
    (n U_res : ℚ) (hn : 0 < n) (hlam : ∀ i ∈ S, 0 ≤ lam i)
    (hzero : ∀ i ∈ S, lam i = 0 → h i = 0) :
    let Spos := S.filter (fun i => 0 < lam i)
    let B : ℚ := ∑ i ∈ S, lam i
    let posDev : ι → ℚ := fun i => max 0 (h i / n - lam i)
    let V_plus : ℚ := ∑ i ∈ Spos, posDev i ^ 2 / lam i
    let g : ℚ := 1 - U_res / n - B
    (∑ i ∈ S, posDev i) ^ 2 ≤ B * V_plus ∧
    (B = 0 → ∑ i ∈ S, h i = 0) ∧
    (0 < B → 0 < g → B * V_plus < g ^ 2 → U_res + ∑ i ∈ S, h i < n) := by
  intro Spos B posDev V_plus g
  have hB_eq : B = ∑ i ∈ Spos, lam i := by
    dsimp only [B, Spos]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases lt_or_eq_of_le (hlam i hi) with hpos | heq
    · simp [hpos]
    · simp [heq.symm]
  have hX_eq : (∑ i ∈ S, posDev i) = ∑ i ∈ Spos, posDev i := by
    dsimp only [Spos]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases lt_or_eq_of_le (hlam i hi) with hpos | heq
    · simp [hpos]
    · have hp0 : posDev i = 0 := by dsimp only [posDev]; rw [hzero i hi heq.symm, ← heq]; simp
      simp [heq.symm, hp0]
  have hcs : (∑ i ∈ S, posDev i) ^ 2 ≤ B * V_plus := by
    rw [hB_eq, hX_eq]
    exact weighted_cauchy_schwarz_Q Spos lam posDev (fun i hi => (Finset.mem_filter.mp hi).2)
  have hB0 : B = 0 → ∑ i ∈ S, h i = 0 := fun hBz =>
    Finset.sum_eq_zero fun i hi => hzero i hi ((Finset.sum_eq_zero_iff_of_nonneg hlam).mp hBz i hi)
  refine ⟨hcs, hB0, fun _ hg_pos hlt => ?_⟩
  set X := ∑ i ∈ S, posDev i
  have hX_nn : 0 ≤ X := Finset.sum_nonneg fun i _ => le_max_left _ _
  have hX_lt_g : X < g := by
    by_contra hge; have hle : g ≤ X := not_lt.mp hge; nlinarith
  have hsum_le : (∑ i ∈ S, h i) / n - B ≤ X := by
    rw [show (∑ i ∈ S, h i) / n - B = ∑ i ∈ S, (h i / n - lam i) by
      dsimp only [B]; rw [Finset.sum_div, ← Finset.sum_sub_distrib]]
    exact Finset.sum_le_sum fun i _ => le_max_right _ _
  have hmul := mul_lt_mul_of_pos_right (show U_res / n + (∑ i ∈ S, h i) / n < 1 by
    dsimp only [g] at hX_lt_g; linarith) hn
  have hL : (U_res / n + (∑ i ∈ S, h i) / n) * n = U_res + ∑ i ∈ S, h i := by field_simp [hn.ne']
  linarith

private theorem hasGoldbachPair_of_filter_pos_b7 {F : Finset ℕ} {E : ℕ}
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E) (hpos : 0 < (F.filter (fun a => (E - a).Prime)).card) :
    HasGoldbachPair E := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haF, hEa_pr⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha_pr, ha_le⟩ := hF a haF
  rcases le_or_gt a (E - a) with hle | hgt
  · exact ⟨a, ha_pr.two_le, by lia, ha_pr, hEa_pr⟩
  · refine ⟨E - a, hEa_pr.two_le, by lia, hEa_pr, ?_⟩
    rw [show E - (E - a) = a by lia]; exact ha_pr

/-- **Batch 7 T1 Headline `R = 2` Cubic Goldbach Transfer via Pure-`ℚ` One-Sided Energy (`v23`):** -/
theorem cubic_R2_goldbach_of_one_sided_energy_Q
    (F : Finset ℕ) (p : ℕ → ℕ) (lam : ℕ → ℚ) {E z m : ℕ}
    (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hp_cov : ∀ q : ℕ, q.Prime → z < q → q ^ 2 ≤ E → ∃ j < m, p j = q)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E ∧ 2 ≤ E - a ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (E - a)))
    (hFne : F.Nonempty)
    (hlam_nn : ∀ j < m, ¬ p j ∣ E → 0 ≤ lam j)
    (hlam_zero : ∀ j < m, ¬ p j ∣ E → lam j = 0 →
      (F ∩ F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)).card = 0) :
    let S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
    let NR : Finset ℕ := (Finset.range m).filter (fun j => ¬ p j ∣ E)
    let U_res : ℕ := ∑ j ∈ (Finset.range m).filter (fun j => p j ∣ E), (F ∩ S j).card
    let B : ℚ := ∑ j ∈ NR, lam j
    let V_plus : ℚ := ∑ j ∈ NR.filter (fun j => 0 < lam j),
      (max 0 (((F ∩ S j).card : ℚ) / (F.card : ℚ) - lam j)) ^ 2 / lam j
    let g : ℚ := 1 - (U_res : ℚ) / (F.card : ℚ) - B
    U_res ≤ 2 ∧
    (B = 0 → U_res < F.card → HasGoldbachPair E) ∧
    (0 < B → 0 < g → B * V_plus < g ^ 2 → HasGoldbachPair E) := by
  intro S NR U_res B V_plus g
  obtain ⟨a₀, ha₀⟩ := hFne
  have hE_pos : 0 < E := by have := (hF a₀ ha₀).1.pos; have := (hF a₀ ha₀).2.1; lia
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a₀, ha₀⟩)
  have hF_basic : ∀ a ∈ F, a.Prime ∧ a ≤ E := fun a ha => ⟨(hF a ha).1, (hF a ha).2.1⟩
  have hUres_le2 : U_res ≤ 2 :=
    (cubic_R2_total_resonant_cap_le_two F p hE_pos hcube hp_inj hp_pr hF_basic).2.2
  have hR2 := cubic_R2_exact_zero_overlap_and_witness_eq_sub F p hcube hp_inj hp_pr hp_cov hF
  have hsplit := (cubic_R2_resonant_self_header_cap F p hF_basic (m := m)).2
  have htot_Q : ((F.filter (fun a => (E - a).Prime)).card : ℚ) +
      (U_res : ℚ) + (∑ j ∈ NR, ((F ∩ S j).card : ℚ)) = (F.card : ℚ) := by
    have hnat : (F.filter (fun a => (E - a).Prime)).card +
        (U_res + ∑ j ∈ NR, (F ∩ S j).card) = F.card := by
      have h1 := hR2.2.2.2.1; rw [hsplit] at h1; exact h1
    have hQ : (((F.filter (fun a => (E - a).Prime)).card +
        (U_res + ∑ j ∈ NR, (F ∩ S j).card) : ℕ) : ℚ) = (F.card : ℚ) := by exact_mod_cast hnat
    push_cast at hQ; linarith
  have hcs := weighted_cauchy_schwarz_pos_dev_Q NR lam (fun j => ((F ∩ S j).card : ℚ))
    (F.card : ℚ) (U_res : ℚ) hFpos
    (fun j hj => hlam_nn j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      (Finset.mem_filter.mp hj).2)
    (fun j hj hz => by
      exact_mod_cast hlam_zero j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        (Finset.mem_filter.mp hj).2 hz)
  refine ⟨hUres_le2, fun hB0 hUlt => ?_, fun hBpos hgpos hlt => ?_⟩
  · have hnr0 : (∑ j ∈ NR, ((F ∩ S j).card : ℚ)) = 0 := hcs.2.1 hB0
    have hUltQ : (U_res : ℚ) < (F.card : ℚ) := by exact_mod_cast hUlt
    have hposQ : (0 : ℚ) < ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by linarith
    exact hasGoldbachPair_of_filter_pos_b7 hF_basic (Nat.cast_pos.mp hposQ)
  · have hsum_lt := hcs.2.2 hBpos hgpos hlt
    have hposQ : (0 : ℚ) < ((F.filter (fun a => (E - a).Prime)).card : ℚ) := by linarith
    exact hasGoldbachPair_of_filter_pos_b7 hF_basic (Nat.cast_pos.mp hposQ)

/-- **Batch 7 T1 Square-Guarded Cubic Energy Specialization (`λ̃_p = n_p / (n * (p - 1))`):** -/
theorem cubic_R2_goldbach_of_square_guarded_energy_Q
    (F : Finset ℕ) (p : ℕ → ℕ) {E z m : ℕ}
    (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hp_cov : ∀ q : ℕ, q.Prime → z < q → q ^ 2 ≤ E → ∃ j < m, p j = q)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E ∧ 2 ≤ E - a ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (E - a)))
    (hFne : F.Nonempty) :
    let S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
    let Fp : ℕ → Finset ℕ := fun j => F.filter (fun a => a + (p j) ^ 2 ≤ E ∧ a ≠ p j)
    let lam : ℕ → ℚ := fun j => ((Fp j).card : ℚ) / ((F.card : ℚ) * ((p j - 1 : ℕ) : ℚ))
    let NR : Finset ℕ := (Finset.range m).filter (fun j => ¬ p j ∣ E)
    let U_res : ℕ := ∑ j ∈ (Finset.range m).filter (fun j => p j ∣ E), (F ∩ S j).card
    let B : ℚ := ∑ j ∈ NR, lam j
    let V_plus : ℚ := ∑ j ∈ NR.filter (fun j => 0 < lam j),
      (max 0 (((F ∩ S j).card : ℚ) / (F.card : ℚ) - lam j)) ^ 2 / lam j
    let g : ℚ := 1 - (U_res : ℚ) / (F.card : ℚ) - B
    (∀ j < m, ¬ p j ∣ E → F ∩ S j ⊆ Fp j) ∧
    (0 < B → 0 < g → B * V_plus < g ^ 2 → HasGoldbachPair E) := by
  intro S Fp lam NR U_res B V_plus g
  have hsub : ∀ j < m, ¬ p j ∣ E → F ∩ S j ⊆ Fp j := by
    intro j hjm hndvd a ha
    obtain ⟨haF, haS⟩ := Finset.mem_inter.mp ha
    obtain ⟨_, hdvd, hsq⟩ := Finset.mem_filter.mp haS
    have ha_le : a ≤ E := (hF a haF).2.1
    refine Finset.mem_filter.mpr ⟨haF, by lia, fun heq => hndvd ?_⟩
    exact (Nat.sub_add_cancel ha_le) ▸ dvd_add hdvd (heq ▸ dvd_refl (p j))
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  have hlam_zero : ∀ j < m, ¬ p j ∣ E → lam j = 0 → (F ∩ S j).card = 0 := by
    intro j hjm hndvd h0
    have hp2 : 2 ≤ p j := (hp_pr j hjm).1.two_le
    have hden_pos : (0 : ℚ) < (F.card : ℚ) * ((p j - 1 : ℕ) : ℚ) :=
      mul_pos hFpos (Nat.cast_pos.mpr (by lia))
    have hFp0 : (Fp j).card = 0 :=
      Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp (show ((Fp j).card : ℚ) / _ = 0 from h0)).resolve_right hden_pos.ne')
    exact Nat.eq_zero_of_le_zero ((Finset.card_le_card (hsub j hjm hndvd)).trans (le_of_eq hFp0))
  exact ⟨hsub, (cubic_R2_goldbach_of_one_sided_energy_Q F p lam hcube hp_inj hp_pr hp_cov hF hFne
    (fun _ _ _ => by dsimp only [lam]; positivity) hlam_zero).2.2⟩

/-- **Batch 7 T1 Exact Phase-Histogram Dispersion Identity & Worst-Case Single-Phase Bound (`v23`):** -/
theorem phase_histogram_dispersion_and_max_sq_Q {p : ℕ} (hp : 2 ≤ p) (H : ℕ → ℕ) :
    let R := Finset.Ico 1 p
    let n_p : ℕ := ∑ r ∈ R, H r
    let C_p : ℕ := ∑ r ∈ R, H r * (H r - 1) / 2
    let D_p : ℚ := ∑ r ∈ R, ((H r : ℚ) - (n_p : ℚ) / ((p - 1 : ℕ) : ℚ)) ^ 2
    D_p = (n_p : ℚ) + 2 * (C_p : ℚ) - (n_p : ℚ) ^ 2 / ((p - 1 : ℕ) : ℚ) ∧
    (∀ r₀ ∈ R,
      ((H r₀ : ℚ) - (n_p : ℚ) / ((p - 1 : ℕ) : ℚ)) ^ 2 ≤
        (((p - 2 : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ)) * D_p) := by
  intro R n_p C_p D_p
  have hmQ : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by lia)
  have hR_card : R.card = p - 1 := by simp [R]
  have h2C : ∀ m : ℕ, 2 * ((m * (m - 1) / 2 : ℕ) : ℚ) + (m : ℚ) = (m : ℚ) ^ 2 := fun m => by
    have heven : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        rw [Nat.add_sub_cancel]; ring
    have hnat : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' heven
    have hnat2 : 2 * (m * (m - 1) / 2) + m = m * m := by
      cases m with
      | zero => simp
      | succ k => rw [hnat]; simp only [Nat.add_sub_cancel]; ring
    have hQ : ((2 * (m * (m - 1) / 2) + m : ℕ) : ℚ) = ((m * m : ℕ) : ℚ) := by exact_mod_cast hnat2
    push_cast at hQ; linarith
  have hnpQ : (∑ r ∈ R, (H r : ℚ)) = (n_p : ℚ) := by dsimp only [n_p]; push_cast; rfl
  have hCpQ : (∑ r ∈ R, ((H r * (H r - 1) / 2 : ℕ) : ℚ)) = (C_p : ℚ) := by dsimp only [C_p]; push_cast; rfl
  have hsum_sq : (∑ r ∈ R, (H r : ℚ) ^ 2) = (n_p : ℚ) + 2 * (C_p : ℚ) := by
    rw [Finset.sum_congr rfl (fun r _ => (h2C (H r)).symm), Finset.sum_add_distrib,
      ← Finset.mul_sum, hnpQ, hCpQ]; ring
  set μ : ℚ := (n_p : ℚ) / ((p - 1 : ℕ) : ℚ)
  have hD_eq : D_p = (n_p : ℚ) + 2 * (C_p : ℚ) - (n_p : ℚ) ^ 2 / ((p - 1 : ℕ) : ℚ) := by
    have hexp : D_p = (∑ r ∈ R, (H r : ℚ) ^ 2) - 2 * μ * (∑ r ∈ R, (H r : ℚ)) +
        (R.card : ℚ) * μ ^ 2 := by
      dsimp only [D_p]
      rw [Finset.sum_congr rfl (fun r _ => show ((H r : ℚ) - μ) ^ 2 = (H r : ℚ) ^ 2 - 2 * μ * (H r : ℚ) + μ ^ 2 by ring),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hexp, hsum_sq, hnpQ, hR_card]; dsimp only [μ]; field_simp [hmQ.ne']; ring
  refine ⟨hD_eq, fun r₀ hr₀ => ?_⟩
  set x : ℕ → ℚ := fun r => (H r : ℚ) - μ
  have hsum_x : (∑ r ∈ R, x r) = 0 := by
    dsimp only [x]; rw [Finset.sum_sub_distrib, hnpQ, Finset.sum_const, hR_card, nsmul_eq_mul]
    dsimp only [μ]; field_simp [hmQ.ne']; ring
  set R' := R.erase r₀
  have hR'_card : R'.card = p - 2 := by rw [Finset.card_erase_of_mem hr₀, hR_card]; lia
  have hsum_split : (∑ r ∈ R, x r) = x r₀ + ∑ r ∈ R', x r := (Finset.add_sum_erase R x hr₀).symm
  have hD_split : D_p = x r₀ ^ 2 + ∑ r ∈ R', x r ^ 2 := (Finset.add_sum_erase R (fun r => x r ^ 2) hr₀).symm
  have hcs := weighted_cauchy_schwarz_Q R' (fun _ => (1 : ℚ)) x (fun _ _ => by norm_num)
  rw [Finset.sum_const, hR'_card, nsmul_eq_mul, mul_one,
    Finset.sum_congr rfl (fun _ _ => div_one _)] at hcs
  have hsum_sq_eq : (∑ r ∈ R', x r ^ 2) = D_p - x r₀ ^ 2 := by linarith
  have hsq_eq : x r₀ ^ 2 = (∑ r ∈ R', x r) ^ 2 := by rw [show x r₀ = -(∑ r ∈ R', x r) by linarith]; ring
  have hxr0_sq : x r₀ ^ 2 ≤ ((p - 2 : ℕ) : ℚ) * (D_p - x r₀ ^ 2) :=
    calc x r₀ ^ 2 = (∑ r ∈ R', x r) ^ 2 := hsq_eq
      _ ≤ ((p - 2 : ℕ) : ℚ) * ∑ r ∈ R', x r ^ 2 := hcs
      _ = ((p - 2 : ℕ) : ℚ) * (D_p - x r₀ ^ 2) := by rw [hsum_sq_eq]
  have hp12 : ((p - 2 : ℕ) : ℚ) + 1 = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show (p - 2) + 1 = p - 1 by lia)
  have hmul_le : ((p - 1 : ℕ) : ℚ) * x r₀ ^ 2 ≤ ((p - 2 : ℕ) : ℚ) * D_p := by rw [← hp12]; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hmQ]; linarith

/-- Residue multiplicity along a coprime progression `E_0 + t * Δ` (`t < J`) modulo `p ≥ 2`
    is at most `⌈J / p⌉ = (J + p - 1) / p`. -/
theorem progression_residue_multiplicity_le {E₀ Δ p J r : ℕ}
    (hp : 2 ≤ p) (hcop : Nat.Coprime Δ p) :
    ((Finset.range J).filter (fun t => (E₀ + t * Δ) % p = r)).card ≤ (J + p - 1) / p := by
  set S := (Finset.range J).filter (fun t => (E₀ + t * Δ) % p = r)
  have hp_pos : 0 < p := by lia
  have hstep : ∀ a b : ℕ, a < b → (E₀ + a * Δ) % p = (E₀ + b * Δ) % p → a / p + 1 ≤ b / p := by
    intro a b hab hmod
    have hmul : a * Δ ≡ b * Δ [MOD p] := Nat.ModEq.add_left_cancel' E₀ hmod
    have hadd : a * Δ + (b - a) * Δ = b * Δ := by rw [← add_mul, Nat.add_sub_of_le hab.le]
    have hdiff : (b - a) * Δ ≡ 0 [MOD p] :=
      Nat.ModEq.add_left_cancel' (a * Δ) (by rw [hadd, add_zero]; exact hmul.symm)
    have hdvd : p ∣ (b - a) := hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hdiff)
    have hge : p ≤ b - a := Nat.le_of_dvd (by lia) hdvd
    calc a / p + 1 = (a + p) / p := (Nat.add_div_right a hp_pos).symm
      _ ≤ b / p := Nat.div_le_div_right (by lia)
  have hinj : Set.InjOn (fun t => t / p) (S : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hstep t₁ t₂ hlt (h1.trans h2.symm); lia
    · have := hstep t₂ t₁ hgt (h2.trans h1.symm); lia
  have hmaps : S.image (fun t => t / p) ⊆ Finset.range ((J + p - 1) / p) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    have htJ : t < J := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact Finset.mem_range.mpr (calc t / p < t / p + 1 := Nat.lt_succ_self _
      _ = (t + p) / p := (Nat.add_div_right t hp_pos).symm
      _ ≤ (J + p - 1) / p := Nat.div_le_div_right (by lia))
  calc S.card = (S.image (fun t => t / p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((J + p - 1) / p)).card := Finset.card_le_card hmaps
    _ = (J + p - 1) / p := Finset.card_range _

/-- **Batch 7 T1 Distinct-Phase Cell-Average Energy Multiplicity Bound (`⌈J / p⌉ / J`):** -/
theorem distinct_phase_cell_energy_multiplicity_bound_Q {E₀ Δ p J : ℕ}
    (hp : 2 ≤ p) (hJ : 1 ≤ J) (hcop : Nat.Coprime Δ p) (f : ℕ → ℚ)
    (hf : ∀ r ∈ Finset.Ico 1 p, 0 ≤ f r) :
    ((1 : ℚ) / (J : ℚ)) *
        (∑ t ∈ (Finset.range J).filter (fun t => (E₀ + t * Δ) % p ≠ 0), f ((E₀ + t * Δ) % p)) ≤
      (((J + p - 1) / p : ℕ) : ℚ) / (J : ℚ) * (∑ r ∈ Finset.Ico 1 p, f r) := by
  set NZ := (Finset.range J).filter (fun t => (E₀ + t * Δ) % p ≠ 0)
  have hmaps : ∀ t ∈ NZ, (E₀ + t * Δ) % p ∈ Finset.Ico 1 p := fun t ht =>
    Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp ht).2; lia, Nat.mod_lt _ (by lia)⟩
  have hfiber : (∑ t ∈ NZ, f ((E₀ + t * Δ) % p)) =
      ∑ r ∈ Finset.Ico 1 p,
        (((NZ.filter (fun t => (E₀ + t * Δ) % p = r)).card : ℕ) : ℚ) * f r := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hsum_le : (∑ t ∈ NZ, f ((E₀ + t * Δ) % p)) ≤
      (((J + p - 1) / p : ℕ) : ℚ) * (∑ r ∈ Finset.Ico 1 p, f r) := by
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hsub : NZ.filter (fun t => (E₀ + t * Δ) % p = r) ⊆
        (Finset.range J).filter (fun t => (E₀ + t * Δ) % p = r) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hcard : (NZ.filter (fun t => (E₀ + t * Δ) % p = r)).card ≤ (J + p - 1) / p :=
      (Finset.card_le_card hsub).trans (progression_residue_multiplicity_le hp hcop)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf r hr)
  have hJpos : (0 : ℚ) < (J : ℚ) := Nat.cast_pos.mpr hJ
  have hinv_nn : (0 : ℚ) ≤ (1 : ℚ) / (J : ℚ) := div_nonneg zero_le_one hJpos.le
  have hmul := mul_le_mul_of_nonneg_left hsum_le hinv_nn
  have hrhs : (1 : ℚ) / (J : ℚ) * ((((J + p - 1) / p : ℕ) : ℚ) * ∑ r ∈ Finset.Ico 1 p, f r) =
      (((J + p - 1) / p : ℕ) : ℚ) / (J : ℚ) * ∑ r ∈ Finset.Ico 1 p, f r := by ring
  dsimp only [NZ] at hmul
  linarith

-- ============================================================================
-- Section 3: Batch 7 T2 (`v24`/`v25`) — Signed Compilation, Monoid & `g_u`
-- ============================================================================

/-- **Batch 7 T2 (`v24`) Exact Signed Four-Term Compilation (`W = C_ρ - LF_ρ - LR + X`):** -/
theorem ratchet_signed_four_term_compilation (J : Finset ℕ) (s : ℕ) (BF DF BR DR : ℕ → ℤ) :
    (∑ j ∈ J, (BF (s + j) - DF (s + j)) * (BR j - DR j)) =
      (∑ j ∈ J, BF (s + j) * BR j) - (∑ j ∈ J, DF (s + j) * BR j) -
      (∑ j ∈ J, BF (s + j) * DR j) + (∑ j ∈ J, DF (s + j) * DR j) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring

/-- **Batch 7 T2 (`v24`) Full Physical Sample Reset Replay (`A.7` Coordinate Lift):** -/
theorem ratchet_full_sample_reset_replay {α β : Type} (F : ℕ → α) (R : ℕ → β) (H k s j : ℕ) :
    (F (ratchetForwardLower s (k + j)), R (ratchetPinnedUpper (H + 2 * k) (k + j))) =
    (F (ratchetForwardLower (s + k) j), R (ratchetPinnedUpper H j)) := by
  rw [show ratchetForwardLower s (k + j) = ratchetForwardLower (s + k) j by
    simp [ratchetForwardLower, Nat.add_assoc], ratchet_reset_replay_identity]

/-- **Batch 7 T2 (`v25`) Mod-12 Rail Quotient Reflection & Fixed-Clip Signed Step:** -/
theorem rail_quotient_reflection_and_signed_step (J : Finset ℤ) (Q i j e ra rb c d : ℤ)
    (F U : ℤ → ℤ) (hc : ra + rb = e + 12 * c)
    (hsum : 12 * i + ra + (12 * j + rb) = 12 * Q + e) :
    j = Q - i - c ∧
    (∑ m ∈ J, F m * U (Q + d - m - c)) - (∑ m ∈ J, F m * U (Q - m - c)) =
      ∑ m ∈ J, F m * (U (Q + d - m - c) - U (Q - m - c)) :=
  ⟨by linarith, by simp only [mul_sub, Finset.sum_sub_distrib]⟩

/-- **Batch 7 T2 (`v25`) Extremis Child Clip Monotonicity:** -/
theorem extremis_child_clip_mono {E W W' D D' a : ℕ} (hW : W ≤ W') (hD : D' ≤ D)
    (ha : D ≤ a ∧ a + D < W ∧ 3 ≤ a ∧ a ≤ E / 2) :
    D' ≤ a ∧ a + D' < W' ∧ 3 ≤ a ∧ a ≤ E / 2 :=
  ⟨hD.trans ha.1, lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_left hD a) ha.2.1) hW,
    ha.2.2.1, ha.2.2.2⟩

/-- **Batch 7 T2 (`v25`) Exact Prefix-Min Summary Monoid `(S, m)`:** -/
structure PrefixMinSummary where
  total : ℤ
  minPrefix : ℤ
  deriving Repr, DecidableEq

def PrefixMinSummary.id : PrefixMinSummary := ⟨0, 0⟩
def PrefixMinSummary.single (d : ℤ) : PrefixMinSummary := ⟨d, min 0 d⟩
def PrefixMinSummary.comp (x y : PrefixMinSummary) : PrefixMinSummary :=
  ⟨x.total + y.total, min x.minPrefix (x.total + y.minPrefix)⟩
def PrefixMinSummary.ofList : List ℤ → PrefixMinSummary
  | [] => PrefixMinSummary.id
  | d :: ds => PrefixMinSummary.comp (PrefixMinSummary.single d) (PrefixMinSummary.ofList ds)

/-- **Batch 7 T2 (`v25`) Prefix-Min Monoid Laws & Exact Chain-Minimum Theorem:** -/
theorem prefixMinSummary_monoid_and_exact_chain_min :
    (∀ x y z : PrefixMinSummary,
      PrefixMinSummary.comp (PrefixMinSummary.comp x y) z =
        PrefixMinSummary.comp x (PrefixMinSummary.comp y z)) ∧
    (∀ x : PrefixMinSummary, x.minPrefix ≤ 0 → x.minPrefix ≤ x.total →
      PrefixMinSummary.comp PrefixMinSummary.id x = x ∧
      PrefixMinSummary.comp x PrefixMinSummary.id = x) ∧
    (∀ xs : List ℤ,
      (PrefixMinSummary.ofList xs).minPrefix ≤ 0 ∧
      (PrefixMinSummary.ofList xs).minPrefix ≤ (PrefixMinSummary.ofList xs).total) ∧
    (∀ xs ys : List ℤ,
      PrefixMinSummary.ofList (xs ++ ys) =
        PrefixMinSummary.comp (PrefixMinSummary.ofList xs) (PrefixMinSummary.ofList ys)) ∧
    (∀ xs : List ℤ,
      (PrefixMinSummary.ofList xs).total = xs.sum ∧
      (∀ (W₀ : ℤ) (k : ℕ), k ≤ xs.length →
        W₀ + (PrefixMinSummary.ofList xs).minPrefix ≤ W₀ + (xs.take k).sum) ∧
      (∃ k₀ : ℕ, k₀ ≤ xs.length ∧ (xs.take k₀).sum = (PrefixMinSummary.ofList xs).minPrefix)) := by
  have hassoc : ∀ x y z : PrefixMinSummary,
      PrefixMinSummary.comp (PrefixMinSummary.comp x y) z =
        PrefixMinSummary.comp x (PrefixMinSummary.comp y z) := by
    intro ⟨s1, m1⟩ ⟨s2, m2⟩ ⟨s3, m3⟩
    unfold PrefixMinSummary.comp; congr 1
    · ring
    · rw [add_assoc, ← min_add_add_left s1 m2 (s2 + m3), min_assoc]
  have hid : ∀ x : PrefixMinSummary, x.minPrefix ≤ 0 → x.minPrefix ≤ x.total →
      PrefixMinSummary.comp PrefixMinSummary.id x = x ∧
      PrefixMinSummary.comp x PrefixMinSummary.id = x := by
    intro ⟨s, m⟩ hm0 hms; unfold PrefixMinSummary.comp PrefixMinSummary.id
    exact ⟨by simp only [zero_add, min_eq_right hm0], by simp only [add_zero, min_eq_left hms]⟩
  have hvalid : ∀ xs : List ℤ,
      (PrefixMinSummary.ofList xs).minPrefix ≤ 0 ∧
      (PrefixMinSummary.ofList xs).minPrefix ≤ (PrefixMinSummary.ofList xs).total := by
    intro xs
    induction xs with
    | nil => simp [PrefixMinSummary.ofList, PrefixMinSummary.id]
    | cons d ds ih =>
      simp only [PrefixMinSummary.ofList, PrefixMinSummary.comp, PrefixMinSummary.single]
      exact ⟨le_trans (min_le_left _ _) (min_le_left _ _),
        le_trans (min_le_right _ _) (by linarith [ih.2])⟩
  have happend : ∀ xs ys : List ℤ,
      PrefixMinSummary.ofList (xs ++ ys) =
        PrefixMinSummary.comp (PrefixMinSummary.ofList xs) (PrefixMinSummary.ofList ys) := by
    intro xs ys
    induction xs with
    | nil =>
      simp only [List.nil_append, PrefixMinSummary.ofList]
      exact (hid (PrefixMinSummary.ofList ys) (hvalid ys).1 (hvalid ys).2).1.symm
    | cons d ds ih =>
      simp only [List.cons_append, PrefixMinSummary.ofList, ih]; exact (hassoc _ _ _).symm
  have hchain : ∀ xs : List ℤ,
      (PrefixMinSummary.ofList xs).total = xs.sum ∧
      (∀ (W₀ : ℤ) (k : ℕ), k ≤ xs.length →
        W₀ + (PrefixMinSummary.ofList xs).minPrefix ≤ W₀ + (xs.take k).sum) ∧
      (∃ k₀ : ℕ, k₀ ≤ xs.length ∧ (xs.take k₀).sum = (PrefixMinSummary.ofList xs).minPrefix) := by
    intro xs
    induction xs with
    | nil =>
      exact ⟨rfl, fun _ _ _ => by simp [PrefixMinSummary.ofList, PrefixMinSummary.id], ⟨0, le_refl 0, rfl⟩⟩
    | cons d ds ih =>
      obtain ⟨htot, hle, ⟨k₀, hk₀_le, hk₀_eq⟩⟩ := ih
      have htot' : (PrefixMinSummary.ofList (d :: ds)).total = (d :: ds).sum := by
        simp [PrefixMinSummary.ofList, PrefixMinSummary.comp, PrefixMinSummary.single, htot]
      have hmin_eq : (PrefixMinSummary.ofList (d :: ds)).minPrefix =
          min 0 (d + (PrefixMinSummary.ofList ds).minPrefix) := by
        simp only [PrefixMinSummary.ofList, PrefixMinSummary.comp, PrefixMinSummary.single]
        have hdm : d + (PrefixMinSummary.ofList ds).minPrefix ≤ d := by linarith [(hvalid ds).1]
        rw [min_assoc, min_eq_right hdm]
      refine ⟨htot', fun W₀ k hk => ?_, ?_⟩
      · cases k with
        | zero =>
          simp only [List.take_zero, List.sum_nil, add_zero]; rw [hmin_eq]
          linarith [min_le_left (0 : ℤ) (d + (PrefixMinSummary.ofList ds).minPrefix)]
        | succ j =>
          have hj : j ≤ ds.length := by simp at hk; lia
          have hstep := hle 0 j hj; simp only [zero_add] at hstep
          have htake : ((d :: ds).take (j + 1)).sum = d + (ds.take j).sum := by simp
          rw [htake, hmin_eq]
          linarith [min_le_right (0 : ℤ) (d + (PrefixMinSummary.ofList ds).minPrefix)]
      · rw [hmin_eq]
        rcases le_total (0 : ℤ) (d + (PrefixMinSummary.ofList ds).minPrefix) with h0 | h1
        · exact ⟨0, Nat.zero_le _, by simp [min_eq_left h0]⟩
        · exact ⟨k₀ + 1, by simp; lia, by simp only [List.take_succ_cons, List.sum_cons, hk₀_eq, min_eq_right h1]⟩
  exact ⟨hassoc, hid, hvalid, happend, hchain⟩

/-- **Batch 7 T2 Exact Conditional Pair-Sum Inclusion–Exclusion (`g_u = g - 2 r_u + i_u`):** -/
theorem conditional_pair_sum_inclusion_exclusion_Q {α : Type*} [DecidableEq α]
    (D U : Finset α) (hU : U ⊆ D) (w : α → α → ℚ) (hsym : ∀ a b, w a b = w b a) :
    let D_u := D \ U
    let g : ℚ := ∑ a ∈ D, ∑ b ∈ D, w a b
    let r_u : ℚ := ∑ a ∈ U, ∑ b ∈ D, w a b
    let i_u : ℚ := ∑ a ∈ U, ∑ b ∈ U, w a b
    (∑ a ∈ D_u, ∑ b ∈ D_u, w a b) = g - 2 * r_u + i_u := by
  intro D_u g r_u i_u
  have hdisj : Disjoint D_u U := disjoint_sdiff_self_left
  have hunion : D_u ∪ U = D := Finset.sdiff_union_of_subset hU
  have h1 : g = (∑ a ∈ D_u, ∑ b ∈ D, w a b) + r_u := by
    dsimp only [g, r_u]; rw [← hunion, Finset.sum_union hdisj]
  have h2 : (∑ a ∈ D_u, ∑ b ∈ D, w a b) =
      (∑ a ∈ D_u, ∑ b ∈ D_u, w a b) + ∑ a ∈ D_u, ∑ b ∈ U, w a b := by
    rw [Finset.sum_congr rfl (fun a _ => by rw [← hunion, Finset.sum_union hdisj]), Finset.sum_add_distrib]
  have h3 : (∑ a ∈ D_u, ∑ b ∈ U, w a b) = ∑ b ∈ U, ∑ a ∈ D_u, w b a := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hsym a b
  have h4 : r_u = (∑ b ∈ U, ∑ a ∈ D_u, w b a) + i_u := by
    dsimp only [r_u, i_u]
    rw [Finset.sum_congr rfl (fun b _ => by rw [← hunion, Finset.sum_union hdisj]), Finset.sum_add_distrib]
  linarith

-- ============================================================================

#print axioms isRough_mul_iff_of_prime_gt
#print axioms isGuardedRough_pair_mul_iff_cofactor
#print axioms cofactor_regime_classification
#print axioms h1_odd_carrier_guarded_pair_hit_cofactor_prime_iff
#print axioms legendre_exact_four_term_weighted_split_Q
#print axioms h1_bipartite_lower_bound_with_four_term_cofactor_split
#print axioms weighted_cauchy_schwarz_Q
#print axioms weighted_cauchy_schwarz_pos_dev_Q
#print axioms cubic_R2_goldbach_of_one_sided_energy_Q
#print axioms cubic_R2_goldbach_of_square_guarded_energy_Q
#print axioms phase_histogram_dispersion_and_max_sq_Q
#print axioms progression_residue_multiplicity_le
#print axioms distinct_phase_cell_energy_multiplicity_bound_Q
#print axioms ratchet_signed_four_term_compilation
#print axioms ratchet_full_sample_reset_replay
#print axioms rail_quotient_reflection_and_signed_step
#print axioms extremis_child_clip_mono
#print axioms prefixMinSummary_monoid_and_exact_chain_min
#print axioms conditional_pair_sum_inclusion_exclusion_Q

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CofactorPrimalityAndBatch7Transfers
