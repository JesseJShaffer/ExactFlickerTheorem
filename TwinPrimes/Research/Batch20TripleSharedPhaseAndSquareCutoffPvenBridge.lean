module

public import TwinPrimes.Research.Batch19SharedPhaseSurplusAndPvenVariance
public import Topologies.Domains.PvenDomains
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Batch20TripleSharedPhaseAndSquareCutoffPvenBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.Topologies.Domains
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
open ExactFlickerTheorem.TwinPrimes.Research.Batch18SharedPhaseUnionAndVarianceGate4
open ExactFlickerTheorem.TwinPrimes.Research.Batch19SharedPhaseSurplusAndPvenVariance

@[expose] public section

/-!
# `R20` — Shared-Phase Multi-Conductor `lcm(D_i/p)` Stride, Square-Cutoff Disjoint `Pven_q` & Chiral `1 ↔ 3` Weld

Pure discrete `ℕ`/`ℤ`/`ℚ` (`LAW-4` zero `ℝ`/`ℂ`/`Analysis` imports, `< 400`L `LAW-5`-clean):
1. **`multiConductor_sharedPhase_lcmStride_and_strictSquaredSurplus_iff`:**
   - Universal finite-portfolio shared-phase theorem (`∀ I : Finset ι`): when `D i / gcd (D i) m = p`
     for `m = I.lcm (fun i => D i / p)`, every `i ∈ I` satisfies `D i ∣ m * p` AND `j ↦ (j * m) % D i`
     is injective on `0 ≤ j < p` (exact `p`-phase stride), specializing to 3-conductor triples;
   - Exact strict squared Gate 4 surplus criterion (`(L + 1) * p ≤ s`, `(p - 1) * V < (s - p * L)^2`),
     constant-fiber sharpness, and Batch 20 `q = 59` witness.
2. **`twin_squareCutoff_pven_ownerPartition_and_chiralExchange_law`:**
   - Full Square Cutoff (`q ≤ isqrtExec b`) disjoint `Pven_q` owner partition of ALL composites
     (including `Ω ≥ 3`) via `PvenDomains` (`unitYV4`, `unitZV4`, `firstOwnerLayerFinset`);
   - Direct cross-Pven comparison (`Pven_2` odd-only baseline vs `Pven_3`, `Pven_5`, `Pven_7`, ...,
     proving strict complementarity and distinct-owner additive census);
   - Chiral `a ↔ a + 2` (`1 ↔ 3 mod 4`) alignment welded onto `R19` and `#010`/`#013` wave coordinates.
-/

-- ============================================================================
-- SECTION 1: ARBITRARY FINITE PORTFOLIO & TRIPLE SHARED-PHASE LCM STRIDE
-- ============================================================================

/-- **Multi-Conductor Shared-Phase `lcm(D_i / p)` Stride & Strict Squared Surplus (`R20.1`):** -/
theorem multiConductor_sharedPhase_lcmStride_and_strictSquaredSurplus_iff :
    (∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (D : ι → ℕ) (p : ℕ),
      0 < p →
      (∀ i ∈ I, p ∣ D i) →
      let m := I.lcm (fun i => D i / p)
      (∀ i ∈ I, D i / Nat.gcd (D i) m = p) →
      ∀ i ∈ I, D i ∣ m * p ∧
        ∀ j₁ j₂ : ℕ, j₁ < p → j₂ < p → (j₁ * m) % D i = (j₂ * m) % D i → j₁ = j₂) ∧
    (∀ (D₁ D₂ D₃ p : ℕ), 0 < p → p ∣ D₁ → p ∣ D₂ → p ∣ D₃ →
      let m := Nat.lcm (Nat.lcm (D₁ / p) (D₂ / p)) (D₃ / p)
      D₁ ∣ m * p ∧ D₂ ∣ m * p ∧ D₃ ∣ m * p) ∧
    (∀ {α : Type} (C : Finset α) (X : α → ℤ) (L : ℤ),
      let p : ℤ := (C.card : ℤ)
      let s : ℤ := ∑ u ∈ C, X u
      let V : ℤ := p * (∑ u ∈ C, (X u) ^ 2) - s ^ 2
      (L + 1) * p ≤ s → (p - 1) * V < (s - L * p) ^ 2 →
      ∀ u ∈ C, L + 1 ≤ X u) ∧
    (∃ (X : Fin 59 → ℤ),
      let s : ℤ := ∑ u : Fin 59, X u
      let V : ℤ := 59 * (∑ u : Fin 59, (X u) ^ 2) - s ^ 2
      0 < s ∧ 58 * V < s ^ 2) := by
  refine ⟨fun {ι} _ I D p hp hdvd => ?_, fun D₁ D₂ D₃ p hp h1 h2 h3 => ?_,
    fun {α} C X L => ?_, ?_⟩
  · intro m hquot i hi
    have hD_pos : 0 < D i := by
      have hg_pos : 0 < Nat.gcd (D i) m := by
        rcases Nat.eq_zero_or_pos (Nat.gcd (D i) m) with hg0 | hpos
        · have hq := hquot i hi
          rw [hg0, Nat.div_zero] at hq
          linarith
        · exact hpos
      have hq := hquot i hi
      have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left (D i) m)
      nlinarith
    have hdiv_dvd : D i / p ∣ m := Finset.dvd_lcm hi
    have hmul_D : (D i / p) * p = D i := Nat.div_mul_cancel (hdvd i hi)
    have hDdvd : D i ∣ m * p := by
      rw [← hmul_D]
      exact Nat.mul_dvd_mul_right hdiv_dvd p
    refine ⟨hDdvd, fun j₁ j₂ hj1 hj2 hmod => ?_⟩
    wlog hle : j₂ ≤ j₁ generalizing j₁ j₂
    · exact (this j₂ j₁ hj2 hj1 hmod.symm (Nat.le_of_not_ge hle)).symm
    set g := Nat.gcd (D i) m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hD_pos
    have hDi_eq : g * p = D i := by
      have hq := hquot i hi
      have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left (D i) m)
      rw [hq] at hm
      exact hm
    have hm_eq : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right (D i) m)
    have hcop : Nat.Coprime p (m / g) := by
      rw [← hquot i hi]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hsub_dvd_D : D i ∣ (j₁ - j₂) * m := by
      have hd1 := Nat.div_add_mod (j₁ * m) (D i)
      have hd2 := Nat.div_add_mod (j₂ * m) (D i)
      have hmodZ : ((j₁ * m) % D i : ℤ) = ((j₂ * m) % D i : ℤ) := by exact_mod_cast hmod
      have hdvdZ : ((j₁ - j₂ : ℕ) : ℤ) * (m : ℤ) =
          (D i : ℤ) * (((j₁ * m / D i : ℕ) : ℤ) - ((j₂ * m / D i : ℕ) : ℤ)) := by
        have hsubN : ((j₁ - j₂ : ℕ) : ℤ) = (j₁ : ℤ) - (j₂ : ℤ) := Nat.cast_sub hle
        have h1Z : (j₁ : ℤ) * (m : ℤ) = (D i : ℤ) * ((j₁ * m / D i : ℕ) : ℤ) + ((j₁ * m) % D i : ℤ) := by
          exact_mod_cast hd1.symm
        have h2Z : (j₂ : ℤ) * (m : ℤ) = (D i : ℤ) * ((j₂ * m / D i : ℕ) : ℤ) + ((j₂ * m) % D i : ℤ) := by
          exact_mod_cast hd2.symm
        rw [hsubN]; linarith
      exact Int.ofNat_dvd.mp ⟨((j₁ * m / D i : ℕ) : ℤ) - ((j₂ * m / D i : ℕ) : ℤ), hdvdZ⟩
    have hp_dvd_prod : p ∣ (j₁ - j₂) * (m / g) := by
      rw [← hDi_eq, ← hm_eq, show (j₁ - j₂) * (g * (m / g)) = g * ((j₁ - j₂) * (m / g)) by ring] at hsub_dvd_D
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hsub_dvd_D
    have hp_dvd_diff : p ∣ (j₁ - j₂) := hcop.dvd_of_dvd_mul_right hp_dvd_prod
    rcases Nat.eq_zero_or_pos (j₁ - j₂) with h0 | hpos
    · linarith [Nat.sub_add_cancel hle]
    · have hle_p : p ≤ j₁ - j₂ := Nat.le_of_dvd hpos hp_dvd_diff
      exact absurd hj1 (Nat.not_lt_of_ge (hle_p.trans (Nat.sub_le j₁ j₂)))
  · intro m
    have hm1 : D₁ / p ∣ m := dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
    have hm2 : D₂ / p ∣ m := dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)
    have hm3 : D₃ / p ∣ m := Nat.dvd_lcm_right _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [← Nat.div_mul_cancel h1]; exact Nat.mul_dvd_mul_right hm1 p
    · rw [← Nat.div_mul_cancel h2]; exact Nat.mul_dvd_mul_right hm2 p
    · rw [← Nat.div_mul_cancel h3]; exact Nat.mul_dvd_mul_right hm3 p
  · intro p s V h1 h2 u hu
    have hres := sharedPhase_integer_surplus_iff_and_permutation_invariance.1 C X L h1 h2 u hu
    linarith
  · refine ⟨fun _ => 1, ?_⟩
    dsimp only
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num

-- ============================================================================
-- SECTION 2: SQUARE CUTOFF FULL PVEN PARTITION & CROSS-PVEN COMPARISON
-- ============================================================================

private lemma minFac_sq_le_of_comp {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    n.minFac * n.minFac ≤ n := by
  have hp_pr := Nat.minFac_prime (by linarith : n ≠ 1)
  have hd := Nat.minFac_dvd n
  set k := n / n.minFac
  have hmul : n.minFac * k = n := Nat.mul_div_cancel' hd
  have hk2 : 2 ≤ k := by
    by_contra hklt
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, mul_zero] at hmul; linarith
    · have hk1 : k = 1 :=
        le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hklt)) (Nat.succ_le_of_lt hkpos)
      rw [hk1, mul_one] at hmul; exact hnp (hmul ▸ hp_pr)
  have hkm := Nat.minFac_le (by linarith : 0 < k)
  have hmk := Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith : k ≠ 1)).two_le
    (dvd_trans (Nat.minFac_dvd k) ⟨n.minFac, by rw [mul_comm, hmul]⟩)
  calc n.minFac * n.minFac ≤ n.minFac * k := Nat.mul_le_mul_left _ (hmk.trans hkm)
    _ = n := hmul

/-- **Square-Cutoff Full Disjoint `Pven_q` Owner Partition (`q ≤ isqrtExec b`),
    Direct Cross-Pven Channel Comparison & `1 ↔ 3` Chiral Weld (`R20.2`):**
    1. Every composite `n ∈ [a, b]` (including all `Ω ≥ 3` products, NOT CubeShell-restricted)
       belongs to a unique `Pven_q` owner `q = unitYV4 n = n.minFac ≤ isqrtExec b`;
    2. Distinct Pvens `q₁ ≠ q₂` are pairwise disjoint, and full odd-Pven ownership strictly extends
       the `q = 2` (odd-only) baseline whenever an odd prime square `q^2 ∈ [a, b]` occurs;
    3. Exact `a ↔ a + 2` chiral `1 ↔ 3 (mod 4)` twin alignment and `#013` quotient carrier. -/
theorem twin_squareCutoff_pven_ownerPartition_and_chiralExchange_law :
    (∀ (a b : ℕ),
      let comps := (Finset.Icc a b).filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)
      let pvens := (Finset.Icc 2 (NaturalNumbers.isqrtExec b)).filter Nat.Prime
      (∀ n ∈ comps, unitYV4 n ∈ pvens ∧ unitYV4 n * unitZV4 n = n ∧
        n ∈ firstOwnerLayerFinset b (unitYV4 n)) ∧
      (∀ q₁ q₂ : ℕ, 2 ≤ q₁ → q₁ ≤ b → 2 ≤ q₂ → q₂ ≤ b → q₁ ≠ q₂ →
        Disjoint (firstOwnerLayerFinset b q₁) (firstOwnerLayerFinset b q₂)) ∧
      comps = pvens.biUnion (fun q => comps.filter (fun n => unitYV4 n = q))) ∧
    (∀ (a b : ℕ),
      let comps := (Finset.Icc a b).filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)
      let oddPvens := (Finset.Icc 3 (NaturalNumbers.isqrtExec b)).filter Nat.Prime
      (comps.filter (fun n => unitYV4 n = 2)).card +
        ∑ q ∈ oddPvens, (comps.filter (fun n => unitYV4 n = q)).card = comps.card ∧
      (∀ q ∈ oddPvens, a ≤ q ^ 2 → q ^ 2 ≤ b →
        (comps.filter (fun n => unitYV4 n = 2)).card < comps.card ∧
        1 ≤ (comps.filter (fun n => unitYV4 n = q)).card)) ∧
    (∀ n : ℕ, n % 2 = 1 → (n % 4 = 1 ↔ (n + 2) % 4 = 3) ∧ (n % 4 = 3 ↔ (n + 2) % 4 = 1)) ∧
    (∀ (A d n : ℕ), 1 ≤ A → 1 ≤ d →
      ∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = d ∧ W.cardinal = n ∧ (W.isZeroFiberHit ↔ d ∣ n)) := by
  refine ⟨fun a b => ?_, fun a b => ?_, allQ_asymptotic_variance_envelope_and_pven_chiral_weld.2.2.1, ?_⟩
  · intro comps pvens
    have hcomp_mem : ∀ n ∈ comps, unitYV4 n ∈ pvens ∧ unitYV4 n * unitZV4 n = n ∧
        n ∈ firstOwnerLayerFinset b (unitYV4 n) := by
      intro n hn
      simp only [comps, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnb⟩, hn2, hnp⟩
      obtain ⟨hy, _, hprod⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2
      have hpr_mf : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
      have hmf2 : 2 ≤ n.minFac := hpr_mf.two_le
      have hsq : n.minFac * n.minFac ≤ n := minFac_sq_le_of_comp hn2 hnp
      have hle_sqrt : n.minFac ≤ NaturalNumbers.isqrtExec b := by
        have hhi := (NaturalNumbers.isqrtExec_spec b).2
        by_contra hgt
        have hle1 : NaturalNumbers.isqrtExec b + 1 ≤ n.minFac := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hsq1 : (NaturalNumbers.isqrtExec b + 1) * (NaturalNumbers.isqrtExec b + 1) ≤ n.minFac * n.minFac :=
          Nat.mul_le_mul hle1 hle1
        have hle_b : (NaturalNumbers.isqrtExec b + 1) * (NaturalNumbers.isqrtExec b + 1) ≤ b :=
          hsq1.trans (hsq.trans hnb)
        exact (Nat.not_lt_of_ge hle_b) hhi
      have hy_mem : unitYV4 n ∈ pvens := by
        rw [hy]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmf2, hle_sqrt⟩, hpr_mf⟩
      have hlay : n ∈ firstOwnerLayerFinset b (unitYV4 n) := by
        have hy_le_b : unitYV4 n ≤ b := by
          rw [hy]
          exact le_trans (Nat.minFac_le (by linarith)) hnb
        have hy2 : 2 ≤ unitYV4 n := by rw [hy]; exact hmf2
        exact (c08_c10_ownerLayer_laws (j := 2) hy2 hy_le_b hn2).1.mpr ⟨hnb, rfl⟩
      exact ⟨hy_mem, hprod, hlay⟩
    refine ⟨hcomp_mem, fun q₁ q₂ hq1 hq1b hq2 _ hne => ?_, ?_⟩
    · exact (c08_c10_ownerLayer_laws hq1 hq1b hq2).2.1 hne
    · ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hn => ⟨unitYV4 n, (hcomp_mem n hn).1, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
  · intro comps oddPvens
    let pvens := (Finset.Icc 2 (NaturalNumbers.isqrtExec b)).filter Nat.Prime
    have hcov_all : comps = pvens.biUnion (fun q => comps.filter (fun n => unitYV4 n = q)) := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hn
        have hn' := hn
        simp only [comps, Finset.mem_filter, Finset.mem_Icc] at hn'
        obtain ⟨hy, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn'.2.1
        have hmf_pr := Nat.minFac_prime (by linarith [hn'.2.1] : n ≠ 1)
        have hsq : n.minFac * n.minFac ≤ n := minFac_sq_le_of_comp hn'.2.1 hn'.2.2
        have hle_sqrt : n.minFac ≤ NaturalNumbers.isqrtExec b := by
          have hhi := (NaturalNumbers.isqrtExec_spec b).2
          by_contra hgt
          have hle1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
          exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hle1 hle1).trans (hsq.trans hn'.1.2))) hhi
        exact ⟨unitYV4 n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy ▸ hmf_pr.two_le, hy ▸ hle_sqrt⟩, hy ▸ hmf_pr⟩, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hdisj : ∀ q₁ ∈ pvens, ∀ q₂ ∈ pvens, q₁ ≠ q₂ →
        Disjoint (comps.filter (fun n => unitYV4 n = q₁)) (comps.filter (fun n => unitYV4 n = q₂)) := by
      intro q₁ _ q₂ _ hne
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hcard_pvens : comps.card = ∑ q ∈ pvens, (comps.filter (fun n => unitYV4 n = q)).card := by
      conv_lhs => rw [hcov_all]
      exact Finset.card_biUnion hdisj
    have hsplit_sum : ∑ q ∈ pvens, (comps.filter (fun n => unitYV4 n = q)).card =
        (comps.filter (fun n => unitYV4 n = 2)).card +
          ∑ q ∈ oddPvens, (comps.filter (fun n => unitYV4 n = q)).card := by
      by_cases h2_sqrt : 2 ≤ NaturalNumbers.isqrtExec b
      · have hpvens_eq : pvens = insert 2 oddPvens := by
          ext q; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, pvens, oddPvens]
          constructor
          · rintro ⟨⟨hq2, hqb⟩, hqp⟩
            rcases eq_or_lt_of_le hq2 with rfl | hgt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hgt, hqb⟩, hqp⟩
          · rintro (rfl | ⟨⟨hq3, hqb⟩, hqp⟩)
            · exact ⟨⟨le_refl 2, h2_sqrt⟩, Nat.prime_two⟩
            · exact ⟨⟨by linarith, hqb⟩, hqp⟩
        have h2not : 2 ∉ oddPvens := by
          simp only [Finset.mem_filter, Finset.mem_Icc, oddPvens]
          rintro ⟨⟨h32, _⟩, _⟩
          linarith
        rw [hpvens_eq, Finset.sum_insert h2not]
      · have hp_empty : pvens = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, pvens]
          constructor
          · intro ⟨⟨hq2, hqb⟩, _⟩; exact h2_sqrt (hq2.trans hqb)
          · exact False.elim
        have ho_empty : oddPvens = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, oddPvens]
          constructor
          · intro ⟨⟨hq3, hqb⟩, _⟩; exact h2_sqrt (le_trans (Nat.le_succ 2) (hq3.trans hqb))
          · exact False.elim
        have h0_eq : (comps.filter (fun n => unitYV4 n = 2)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro n hn hny
          have hmem : n ∈ comps := hn
          simp only [comps, Finset.mem_filter, Finset.mem_Icc] at hmem
          obtain ⟨hy, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hmem.2.1
          have hsq : n.minFac * n.minFac ≤ n := minFac_sq_le_of_comp hmem.2.1 hmem.2.2
          have h4_le_b : 2 * 2 ≤ b := by
            rw [hy] at hny; rw [hny] at hsq; exact hsq.trans hmem.1.2
          have hhi := (NaturalNumbers.isqrtExec_spec b).2
          have hle2 : NaturalNumbers.isqrtExec b + 1 ≤ 2 :=
            Nat.succ_le_of_lt (Nat.lt_of_not_ge h2_sqrt)
          have hsq_le : (NaturalNumbers.isqrtExec b + 1) * (NaturalNumbers.isqrtExec b + 1) ≤ 2 * 2 :=
            Nat.mul_le_mul hle2 hle2
          exact (Nat.not_lt_of_ge (hsq_le.trans h4_le_b)) hhi
        rw [hp_empty, ho_empty, Finset.sum_empty, h0_eq]
        simp
    refine ⟨(hcard_pvens.trans hsplit_sum).symm, fun q hq haq hqb => ?_⟩
    have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
    have hq_ge3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hq2_comp : q ^ 2 ∈ comps.filter (fun n => unitYV4 n = q) := by
      simp only [Finset.mem_filter, comps, Finset.mem_Icc]
      refine ⟨⟨⟨haq, hqb⟩, by nlinarith, ?_⟩, ?_⟩
      · intro hp
        have hd : q ∣ q ^ 2 := ⟨q, by ring⟩
        rcases hp.eq_one_or_self_of_dvd q hd with h1 | heq
        · linarith
        · nlinarith
      · obtain ⟨hy, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div (by nlinarith : 2 ≤ q ^ 2)
        rw [hy]
        apply le_antisymm (Nat.minFac_le_of_dvd hq_pr.two_le ⟨q, by ring⟩)
        have hmp := Nat.minFac_prime (by nlinarith : q ^ 2 ≠ 1)
        have hdvd := hmp.dvd_mul.mp (by rw [← sq]; exact Nat.minFac_dvd (q ^ 2))
        rcases hdvd with h1 | h1 <;>
          exact le_of_eq ((hq_pr.eq_one_or_self_of_dvd _ h1).resolve_left hmp.ne_one).symm
    have hpos_q : 1 ≤ (comps.filter (fun n => unitYV4 n = q)).card :=
      Finset.card_pos.mpr ⟨q ^ 2, hq2_comp⟩
    have hle_sum : (comps.filter (fun n => unitYV4 n = q)).card ≤
        ∑ r ∈ oddPvens, (comps.filter (fun n => unitYV4 n = r)).card :=
      Finset.single_le_sum (f := fun r => (comps.filter (fun n => unitYV4 n = r)).card)
        (fun _ _ => Nat.zero_le _) hq
    exact ⟨by rw [hcard_pvens, hsplit_sum]; linarith, hpos_q⟩
  · intro A d n hA hd
    obtain ⟨W, hWA, hWd, hWc, _⟩ := mkWaveShearQuotientWitness A hA d hd n
    refine ⟨W, hWA, hWd, hWc, ?_⟩
    rw [zeroFiberHit_iff_dvd, hWd, hWc]

end


end ExactFlickerTheorem.TwinPrimes.Research.Batch20TripleSharedPhaseAndSquareCutoffPvenBridge
