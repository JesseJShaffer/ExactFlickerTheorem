module

public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge
public import Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
public import Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8MultiplicityTwoPassAndP38BandSplitBridge

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (minDiv minDiv_spec minDiv_sq_le_of_lt)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
  (HeadRough)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (peel_residual_cut resolved_residual_union_bound source_multiplicity_balance)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HeadOnlyRationalSlopeLatticeAndGridNewtonBridge
  (lpfFactorPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge
  (WaveShearTuple macroStripCertificate_composite_injection)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred shellIoc headSurvivors cofactorClearSet headAlignedDebit omegaLe
   headAligned_pair_mem_composite_headSurvivors headAlignedDebit_eq_sum_omegaLe
   composite_headSurvivor_firstOwner_mem_cofactorClearSet)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge
  (overlapCredit repeatedNoncubeSurvivors sqfreeTriprimeSurvivors overlapCredit_eq_rep_add_two_mul_sqfree)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
  (MacroStripCertificateV2)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge
  (ModularFiberMultigraph card_modularFiberMultigraph_eq)

@[expose] public section

/-! # `46-M1a` — Pillar 38 Multiplicity-Credited `MacroStripCertificateV2`, Two-Pass Peeling, `P38-PF01` & Least-Source Star Debits

Pure discrete (`ℕ`, `0 real/complex`, zero `Classical.choice` on pure-`ℕ` core, `LAW-4`/`LAW-5` clean) opt-in bridge:
1. `MacroStripCertificateV2.prime_floor_with_multiplicity`: tightens `44-M1c` `MacroStripCertificateV2` additively
   via `#172.source_multiplicity_balance` on `Hits := I.sigma B`, `dest := fun ⟨_, p⟩ => p.1 * p.2` (no underflow);
2. `peel_residual_cut_two_pass`: composes `#172.peel_residual_cut` twice with `#172.resolved_residual_union_bound`
   while preserving `PF-03` uncollapsed parallel edges in `44-M1d.ModularFiberMultigraph`;
3. `P38-PF01` Two-Part Curved-Band Guardrail: `curved_band_within_mult_zero`, `curved_band_lpf_pure_semiprime`,
   and the concrete cross-band triprime witness `4003 * 4051 * 61667 = 1000000 ^ 2 + 1507051`;
4. `leastSourceNonOwnerDebits`, `least_source_star_debit_balance`, `headAlignedHits`, and
   `leastSourceNonOwnerDebits_eq_overlapCredit` (`20-M2.overlapCredit_eq_rep_add_two_mul_sqfree` cross-link);
5. `wide_shell_non_aliasing_span_guard` (`R75-GUARD-SPAN-ALIAS`). -/

/-! ## Section 1: Multiplicity-Credited `MacroStripCertificateV2` Prime Floor -/

/-- **[Conditional receiver]** Multiplicity-credited prime floor for `MacroStripCertificateV2` via
    `#172.source_multiplicity_balance` on `Hits := I.sigma B` and `dest := fun ⟨_, p⟩ => p.1 * p.2`
    (zero underflow in `ℕ`, strictly additive over `44-M1c`). -/
theorem MacroStripCertificateV2.prime_floor_with_multiplicity
    {a U q0 cutoff : ℕ} {ι τ σ : Type} [DecidableEq ι]
    {I : Finset ι} {B : ι → Finset (ℕ × ℕ)} {cap : ι → ℕ}
    {R : Finset ℕ} {preStrip : ι → Finset ℕ} {nativePreStripPred : ι → ℕ → Prop}
    {anchor : ℕ} {elemWitness : ℕ × ℕ → WaveShearTuple}
    {nativeInput : ι → σ} {blockTrace : ι → τ}
    {evalTrace : σ → τ → Finset (ℕ × ℕ)} {traceOps : τ → ℕ}
    {workBudget naiveOps Δ_mult_lb : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R preStrip nativePreStripPred
      anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps)
    (hΔ : Δ_mult_lb ≤
      let Hits : Finset (Σ _ : ι, ℕ × ℕ) := I.sigma B
      let dest : (Σ _ : ι, ℕ × ℕ) → ℕ := fun ⟨_, p⟩ => p.1 * p.2
      ∑ x ∈ Hits.image dest, ((Hits.filter (fun h => dest h = x)).card - 1)) :
    R.card - ((∑ i ∈ I, cap i) - Δ_mult_lb) ≤ (R.filter Nat.Prime).card := by
  set Hits : Finset (Σ _ : ι, ℕ × ℕ) := I.sigma B
  set dest : (Σ _ : ι, ℕ × ℕ) → ℕ := fun ⟨_, p⟩ => p.1 * p.2
  set C_phys := Hits.image dest
  set m : ℕ → ℕ := fun x => (Hits.filter (fun h => dest h = x)).card
  have hbal := source_multiplicity_balance Hits dest
  have hfib : Hits.card = ∑ x ∈ C_phys, m x :=
    Finset.card_eq_sum_card_fiberwise (s := Hits) (t := C_phys) (f := dest)
      fun h hh => Finset.mem_image_of_mem dest hh
  have hhits_le : Hits.card ≤ ∑ i ∈ I, cap i := by
    rw [Finset.card_sigma]
    exact Finset.sum_le_sum C.hBase.2.2.2
  have hinj := macroStripCertificate_composite_injection C.toV1
  have hcomp_sub : R.filter (fun x => ¬ Nat.Prime x) ⊆ C_phys := by
    intro x hx
    have hx' : x ∈ R.filter (fun x => ¬ x.Prime) := hx
    have hx_mem := hinj.2.1 x hx'
    obtain ⟨i, hi, hpB⟩ := Finset.mem_biUnion.mp hx_mem
    refine Finset.mem_image.mpr ⟨⟨i, lpfFactorPair x⟩, Finset.mem_sigma.mpr ⟨hi, hpB⟩, ?_⟩
    dsimp only [dest, lpfFactorPair]
    exact Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hcomp_le : (R.filter (fun x => ¬ Nat.Prime x)).card ≤ C_phys.card :=
    Finset.card_le_card hcomp_sub
  have hcomp_add : (R.filter (fun x => ¬ Nat.Prime x)).card + Δ_mult_lb ≤ ∑ i ∈ I, cap i := by
    calc (R.filter (fun x => ¬ Nat.Prime x)).card + Δ_mult_lb
        ≤ C_phys.card + ∑ x ∈ C_phys, (m x - 1) := Nat.add_le_add hcomp_le hΔ
      _ = ∑ x ∈ C_phys, m x := hbal.2.symm
      _ = Hits.card := hfib.symm
      _ ≤ ∑ i ∈ I, cap i := hhits_le
  have hcomp_sub_le : (R.filter (fun x => ¬ Nat.Prime x)).card ≤ (∑ i ∈ I, cap i) - Δ_mult_lb :=
    Nat.le_sub_of_add_le hcomp_add
  have hsplit : R.card = (R.filter Nat.Prime).card + (R.filter (fun x => ¬ Nat.Prime x)).card :=
    (Finset.card_filter_add_card_filter_not (s := R) Nat.Prime).symm
  exact Nat.sub_le_of_le_add (by linarith)

/-- **[Conditional receiver]** Explicit zero-underflow bound for `MacroStripCertificateV2.prime_floor_with_multiplicity`:
    `Δ_mult_lb ≤ ∑ i ∈ I, cap i` whenever `Δ_mult_lb ≤ Δ_mult`. -/
theorem MacroStripCertificateV2.multiplicity_no_underflow
    {a U q0 cutoff : ℕ} {ι τ σ : Type} [DecidableEq ι]
    {I : Finset ι} {B : ι → Finset (ℕ × ℕ)} {cap : ι → ℕ}
    {R : Finset ℕ} {preStrip : ι → Finset ℕ} {nativePreStripPred : ι → ℕ → Prop}
    {anchor : ℕ} {elemWitness : ℕ × ℕ → WaveShearTuple}
    {nativeInput : ι → σ} {blockTrace : ι → τ}
    {evalTrace : σ → τ → Finset (ℕ × ℕ)} {traceOps : τ → ℕ}
    {workBudget naiveOps Δ_mult_lb : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R preStrip nativePreStripPred
      anchor elemWitness nativeInput blockTrace evalTrace traceOps workBudget naiveOps)
    (hΔ : Δ_mult_lb ≤
      let Hits : Finset (Σ _ : ι, ℕ × ℕ) := I.sigma B
      let dest : (Σ _ : ι, ℕ × ℕ) → ℕ := fun ⟨_, p⟩ => p.1 * p.2
      ∑ x ∈ Hits.image dest, ((Hits.filter (fun h => dest h = x)).card - 1)) :
    Δ_mult_lb ≤ ∑ i ∈ I, cap i := by
  set Hits : Finset (Σ _ : ι, ℕ × ℕ) := I.sigma B
  set dest : (Σ _ : ι, ℕ × ℕ) → ℕ := fun ⟨_, p⟩ => p.1 * p.2
  set C_phys := Hits.image dest
  have hbal := source_multiplicity_balance Hits dest
  have hfib : Hits.card = ∑ x ∈ C_phys, (Hits.filter (fun h => dest h = x)).card :=
    Finset.card_eq_sum_card_fiberwise (s := Hits) (t := C_phys) (f := dest)
      fun h hh => Finset.mem_image_of_mem dest hh
  have hhits_le : Hits.card ≤ ∑ i ∈ I, cap i := by
    rw [Finset.card_sigma]
    exact Finset.sum_le_sum C.hBase.2.2.2
  have hle : Δ_mult_lb ≤ C_phys.card + ∑ x ∈ C_phys, ((Hits.filter (fun h => dest h = x)).card - 1) :=
    le_trans hΔ (Nat.le_add_left _ _)
  rw [← hbal.2, ← hfib] at hle
  exact le_trans hle hhits_le

/-! ## Section 2: Two-Pass Peeling-to-Residual-Cut Composition (`PF-03` Parallel-Edge Preserving) -/

/-- **[Exact mathematical identity]** Composes `#172.peel_residual_cut` twice across nested carriers
    `S_res₂ ⊆ S_res ⊆ S` (`C ⊆ S`) via `#172.resolved_residual_union_bound`, preserving `PF-03`
    uncollapsed parallel edges in `44-M1d.ModularFiberMultigraph`. -/
theorem peel_residual_cut_two_pass
    (S S_res S_res₂ C L₁ R₁ L₂ R₂ : Finset ℕ) (p q p' q' : ℕ) (cp cq cp' cq' : ℕ → ℕ)
    (hres₁ : S_res ⊆ S) (hres₂ : S_res₂ ⊆ S_res) (hCS : C ⊆ S)
    (hcp₁ : ∀ r ∈ S_res.image (· % p), ((C ∩ S_res).filter (fun x => x % p = r)).card ≤ cp r)
    (hcq₁ : ∀ r ∈ R₁, ((C ∩ S_res).filter (fun x => x % q = r)).card ≤ cq r)
    (hcp₂ : ∀ r ∈ S_res₂.image (· % p'), ((C ∩ S_res₂).filter (fun x => x % p' = r)).card ≤ cp' r)
    (hcq₂ : ∀ r ∈ R₂, ((C ∩ S_res₂).filter (fun x => x % q' = r)).card ≤ cq' r)
    (cap₁ cap₂ : ℕ)
    (hcap₁ : (C ∩ (S \ S_res)).card ≤ cap₁)
    (hcap₂ : (C ∩ (S_res \ S_res₂)).card ≤ cap₂) :
    let res₁ :=
      (∑ r ∈ (S_res.image (· % p)).filter (fun r => r ∉ L₁), min (cp r) ((S_res.filter (fun x => x % p = r)).card)) +
      (∑ r ∈ R₁, min (cq r) ((S_res.filter (fun x => x % q = r)).card)) +
      (S_res.filter (fun x => x % p ∈ L₁ ∧ x % q ∉ R₁)).card
    let res₂ :=
      (∑ r ∈ (S_res₂.image (· % p')).filter (fun r => r ∉ L₂), min (cp' r) ((S_res₂.filter (fun x => x % p' = r)).card)) +
      (∑ r ∈ R₂, min (cq' r) ((S_res₂.filter (fun x => x % q' = r)).card)) +
      (S_res₂.filter (fun x => x % p' ∈ L₂ ∧ x % q' ∉ R₂)).card
    (C ∩ (S \ S_res₂)).card ≤ cap₁ + cap₂ ∧
    C.card ≤ cap₁ + res₁ ∧
    (C ∩ S_res).card ≤ cap₂ + res₂ ∧
    C.card ≤ cap₁ + cap₂ + res₂ ∧
    (ModularFiberMultigraph p q S_res).card = S_res.card ∧
    (ModularFiberMultigraph p' q' S_res₂).card = S_res₂.card := by
  dsimp only
  have hsub_res : C ∩ (S \ S_res₂) ⊆ (C ∩ (S \ S_res)) ∪ (C ∩ (S_res \ S_res₂)) := by
    intro x hx
    obtain ⟨hxC, hx1⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxS, hxn2⟩ := Finset.mem_sdiff.mp hx1
    by_cases hxr : x ∈ S_res
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxC, Finset.mem_sdiff.mpr ⟨hxr, hxn2⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxC, Finset.mem_sdiff.mpr ⟨hxS, hxr⟩⟩))
  have hunion_res : (C ∩ (S \ S_res₂)).card ≤ cap₁ + cap₂ :=
    le_trans (Finset.card_le_card hsub_res) (resolved_residual_union_bound _ _ hcap₁ hcap₂)
  have hcut₁ := peel_residual_cut S S_res C L₁ R₁ p q cp cq hres₁ hCS hcp₁ hcq₁
  have hC_le₁ := le_trans hcut₁ (Nat.add_le_add_right hcap₁ _)
  have hinter : (C ∩ S_res) ∩ S_res₂ = C ∩ S_res₂ := by
    ext x; simp only [Finset.mem_inter]
    exact ⟨fun ⟨⟨hxC, _⟩, hx2⟩ => ⟨hxC, hx2⟩, fun ⟨hxC, hx2⟩ => ⟨⟨hxC, hres₂ hx2⟩, hx2⟩⟩
  have hsdiff : (C ∩ S_res) ∩ (S_res \ S_res₂) = C ∩ (S_res \ S_res₂) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨hxC, _⟩, hx⟩ => ⟨hxC, hx⟩, fun ⟨hxC, hx1, hx2⟩ => ⟨⟨hxC, hx1⟩, hx1, hx2⟩⟩
  have hcut₂_raw := peel_residual_cut S_res S_res₂ (C ∩ S_res) L₂ R₂ p' q' cp' cq' hres₂
    Finset.inter_subset_right (by rw [hinter]; exact hcp₂) (by rw [hinter]; exact hcq₂)
  rw [hsdiff] at hcut₂_raw
  have hcut₂ : (C ∩ S_res).card ≤ cap₂ +
      ((∑ r ∈ (S_res₂.image (· % p')).filter (fun r => r ∉ L₂), min (cp' r) ((S_res₂.filter (fun x => x % p' = r)).card)) +
       (∑ r ∈ R₂, min (cq' r) ((S_res₂.filter (fun x => x % q' = r)).card)) +
       (S_res₂.filter (fun x => x % p' ∈ L₂ ∧ x % q' ∉ R₂)).card) :=
    le_trans hcut₂_raw (Nat.add_le_add_right hcap₂ _)
  have hcovC : C ⊆ (C ∩ (S \ S_res)) ∪ (C ∩ S_res) := by
    intro x hx
    by_cases hxr : x ∈ S_res
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, hxr⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hCS hx, hxr⟩⟩))
  have hC_le₂ : C.card ≤ cap₁ + cap₂ +
      ((∑ r ∈ (S_res₂.image (· % p')).filter (fun r => r ∉ L₂), min (cp' r) ((S_res₂.filter (fun x => x % p' = r)).card)) +
       (∑ r ∈ R₂, min (cq' r) ((S_res₂.filter (fun x => x % q' = r)).card)) +
       (S_res₂.filter (fun x => x % p' ∈ L₂ ∧ x % q' ∉ R₂)).card) := by
    have hu := le_trans (Finset.card_le_card hcovC) (resolved_residual_union_bound _ _ hcap₁ hcut₂)
    linarith
  exact ⟨hunion_res, hC_le₁, hcut₂, hC_le₂,
    card_modularFiberMultigraph_eq p q S_res, card_modularFiberMultigraph_eq p' q' S_res₂⟩

/-! ## Section 3: `P38-PF01` Exact Two-Part Curved-Band Guardrail (Pure `ℕ`) -/

/-- **[Exact mathematical identity]** `P38-PF01` Part 1 (`Δ_mult_within((q_cut, N]) = 0`):
    inside `x ∈ (N^2, N^2 + 2N]` with `HeadRough h_cut x` and `N^2 + 2N < h_cut * q_cut^2`,
    any two prime divisors `p₁, p₂ ∈ [q_cut, N]` of `x` must coincide (`p₁ = p₂`). -/
theorem curved_band_within_mult_zero {N h_cut q_cut x p₁ p₂ : ℕ}
    (hx : x ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N))
    (hrough : HeadRough h_cut x) (hwall : N ^ 2 + 2 * N < h_cut * q_cut ^ 2)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hd₁ : p₁ ∣ x) (hd₂ : p₂ ∣ x)
    (hlo₁ : q_cut ≤ p₁) (hhi₁ : p₁ ≤ N) (hlo₂ : q_cut ≤ p₂) (hhi₂ : p₂ ≤ N) :
    p₁ = p₂ := by
  by_cases hne : p₁ = p₂
  · exact hne
  · exfalso
    obtain ⟨hx_lo, hx_hi⟩ := Finset.mem_Ioc.mp hx
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
    obtain ⟨u, hu⟩ := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    have hu2 : 2 ≤ u := by
      rcases u with _ | _ | k
      · rw [mul_zero] at hu; rw [hu] at hx_lo; exact absurd hx_lo (Nat.not_lt_zero _)
      · rw [Nat.zero_add, mul_one] at hu
        have hle : x ≤ N ^ 2 := by rw [hu, pow_two]; exact Nat.mul_le_mul hhi₁ hhi₂
        exact absurd hx_lo (Nat.not_lt_of_ge hle)
      · exact Nat.le_add_left 2 k
    have hmin_pr : Nat.Prime u.minFac := Nat.minFac_prime (by linarith)
    have hmin_dvd : u.minFac ∣ x := dvd_trans (Nat.minFac_dvd u) ⟨p₁ * p₂, by rw [hu, mul_comm]⟩
    have hcu : h_cut ≤ u := le_trans (hrough u.minFac hmin_pr hmin_dvd) (Nat.minFac_le (by linarith))
    have hmul_le : h_cut * q_cut ^ 2 ≤ x := by
      calc h_cut * q_cut ^ 2 = q_cut * q_cut * h_cut := by ring
        _ ≤ p₁ * p₂ * u := Nat.mul_le_mul (Nat.mul_le_mul hlo₁ hlo₂) hcu
        _ = x := hu.symm
    exact Nat.not_lt_of_ge (le_trans hmul_le hx_hi) hwall

/-- **[Exact mathematical identity]** `P38-PF01` Part 2 (pure semiprime):
    inside `x ∈ (N^2, N^2 + 2N]` with `N^2 + 2N < q_cut^3` and `q = minDiv x ∈ [q_cut, N]`,
    `x / q` is prime and `N < x / q` (pure semiprime with total `Δ_mult = 0`). -/
theorem curved_band_lpf_pure_semiprime {N q_cut x : ℕ}
    (hx : x ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N))
    (hcub : N ^ 2 + 2 * N < q_cut ^ 3)
    (hq_lo : q_cut ≤ minDiv x) (hq_hi : minDiv x ≤ N) :
    Nat.Prime (x / minDiv x) ∧ N < x / minDiv x ∧ x = minDiv x * (x / minDiv x) := by
  obtain ⟨hx_lo, hx_hi⟩ := Finset.mem_Ioc.mp hx
  have hN1 : 1 ≤ N := by
    rcases N with _ | k
    · simp at hx_lo hx_hi; linarith
    · exact Nat.succ_pos k
  have hx2 : 2 ≤ x := by
    have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    linarith
  set q := minDiv x
  obtain ⟨_, _, hq_dvd, _, hq_min⟩ := minDiv_spec hx2
  have hmul : x = q * (x / q) := (Nat.mul_div_cancel' hq_dvd).symm
  have hNu : N < x / q := by
    rcases Nat.lt_or_ge N (x / q) with hlt | hle
    · exact hlt
    · exfalso
      have hle_sq : x ≤ N ^ 2 := by
        calc x = q * (x / q) := hmul
          _ ≤ N * N := Nat.mul_le_mul hq_hi hle
          _ = N ^ 2 := (pow_two N).symm
      exact Nat.not_lt_of_ge hle_sq hx_lo
  have hu2 : 2 ≤ x / q := by linarith
  have hu_pr : Nat.Prime (x / q) := by
    match Nat.decidablePrime (x / q) with
    | Decidable.isTrue hp => exact hp
    | Decidable.isFalse hnp =>
      exfalso
      obtain ⟨hd2, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hu2
      have hd_lt : minDiv (x / q) < x / q :=
        (Nat.eq_or_lt_of_le hd_le).elim (fun heq => absurd (heq ▸ hd_pr) hnp) id
      have hsq : minDiv (x / q) * minDiv (x / q) ≤ x / q := minDiv_sq_le_of_lt hu2 hd_lt
      have hd_dvd_x : minDiv (x / q) ∣ x := dvd_trans hd_dvd ⟨q, by rw [mul_comm, ← hmul]⟩
      have hq_le_d : q ≤ minDiv (x / q) :=
        (Nat.lt_or_ge (minDiv (x / q)) q).elim (fun hlt => absurd hd_dvd_x (hq_min _ hd2 hlt)) id
      have hq3_le : q_cut ^ 3 ≤ x := by
        calc q_cut ^ 3 = q_cut * (q_cut * q_cut) := by ring
          _ ≤ q * (minDiv (x / q) * minDiv (x / q)) :=
            Nat.mul_le_mul hq_lo (Nat.mul_le_mul (le_trans hq_lo hq_le_d) (le_trans hq_lo hq_le_d))
          _ ≤ q * (x / q) := Nat.mul_le_mul_left q hsq
          _ = x := hmul.symm
      exact Nat.not_lt_of_ge (le_trans hq3_le hx_hi) hcub
  exact ⟨hu_pr, hNu, hmul⟩

/-- **[Finite certificate]** `P38-PF01` cross-band triprime negative control at `N = 10^6`:
    `4003 * 4051 * 61667 = 10^12 + 1507051`, showing why raw hits include cross-band triprimes
    with two primes in `(4001, 31622]` and one prime in `(31622, 10^6]`. -/
theorem p38_pf01_cross_band_triprime_witness :
    4003 * 4051 * 61667 = 1000000 ^ 2 + 1507051 ∧
    4003 * 4051 * 61667 ∈ Finset.Ioc (1000000 ^ 2) (1000000 ^ 2 + 2 * 1000000) ∧
    Nat.Prime 4003 ∧ Nat.Prime 4051 ∧ Nat.Prime 61667 ∧
    4001 < 4003 ∧ 4003 ≤ 4051 ∧ 4051 ≤ 31622 ∧ 31622 < 61667 ∧ 61667 ≤ 1000000 ∧
    ¬ Nat.Prime (4003 * 4051) := by
  refine ⟨by norm_num, Finset.mem_Ioc.mpr ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Nat.not_prime_mul (by norm_num) (by norm_num)⟩

/-! ## Section 4: Least-Source Star Debits & `20-M2` `overlapCredit` Cross-Link -/

/-- Non-owner star debits: hits `(x, q)` for which `Hits` contains a strictly smaller source `k.2 < q` at `x`. -/
def leastSourceNonOwnerDebits (Hits : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  Hits.filter fun h => 0 < (Hits.filter fun k => k.1 = h.1 ∧ k.2 < h.2).card

/-- **[Exact mathematical identity]** Least-source star debit balance (`r76_least_source_star_debit_balance`):
    `(leastSourceNonOwnerDebits Hits).card` equals `#172.source_multiplicity_balance`'s duplicate-mass
    sum `∑ x ∈ Hits.image Prod.fst, (m(x) - 1)`, and `Hits.card = (Hits.image Prod.fst).card + (leastSourceNonOwnerDebits Hits).card`. -/
theorem least_source_star_debit_balance (Hits : Finset (ℕ × ℕ)) :
    (leastSourceNonOwnerDebits Hits).card =
      ∑ x ∈ Hits.image Prod.fst, ((Hits.filter (fun h => h.1 = x)).card - 1) ∧
    Hits.card = (Hits.image Prod.fst).card + (leastSourceNonOwnerDebits Hits).card := by
  set S := Hits.image Prod.fst
  have hmaps : ∀ h ∈ leastSourceNonOwnerDebits Hits, h.1 ∈ S := fun h hh =>
    Finset.mem_image_of_mem Prod.fst (Finset.mem_filter.mp hh).1
  have hfib_deb : (leastSourceNonOwnerDebits Hits).card =
      ∑ x ∈ S, ((leastSourceNonOwnerDebits Hits).filter (fun h => h.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ x ∈ S,
      ((leastSourceNonOwnerDebits Hits).filter (fun h => h.1 = x)).card =
        (Hits.filter (fun h => h.1 = x)).card - 1 := by
    intro x hx
    set Fx := Hits.filter (fun h => h.1 = x)
    obtain ⟨h0, hh0, hx0⟩ := Finset.mem_image.mp hx
    set qs := Fx.image Prod.snd
    have hqs_ne : qs.Nonempty := ⟨h0.2, Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hh0, hx0⟩)⟩
    set qmin := qs.min' hqs_ne
    obtain ⟨hm, hhm, hmq⟩ := Finset.mem_image.mp (Finset.min'_mem qs hqs_ne)
    have hm_eq : (x, qmin) = hm := Prod.ext (Finset.mem_filter.mp hhm).2.symm hmq.symm
    have hmin_Fx : (x, qmin) ∈ Fx := hm_eq ▸ hhm
    have hfilt_eq : (leastSourceNonOwnerDebits Hits).filter (fun h => h.1 = x) = Fx.erase (x, qmin) := by
      ext h
      simp only [leastSourceNonOwnerDebits, Fx, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hh_Hits, hh_pos⟩, hh_fst⟩
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hh_pos
        obtain ⟨hk_Hits, hk_fst, hk_lt⟩ := Finset.mem_filter.mp hk
        have hk_Fx : k ∈ Fx := Finset.mem_filter.mpr ⟨hk_Hits, hk_fst.trans hh_fst⟩
        have hqmin_le : qmin ≤ k.2 := Finset.min'_le qs k.2 (Finset.mem_image_of_mem Prod.snd hk_Fx)
        have hne : h ≠ (x, qmin) := fun heq => by
          rw [heq] at hk_lt
          exact Nat.not_lt_of_ge hqmin_le hk_lt
        exact ⟨hne, hh_Hits, hh_fst⟩
      · rintro ⟨hne, hh_Hits, hh_fst⟩
        have hh_snd_ne : h.2 ≠ qmin := fun heq => hne (Prod.ext hh_fst heq)
        have hqmin_le : qmin ≤ h.2 :=
          Finset.min'_le qs h.2 (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hh_Hits, hh_fst⟩))
        have hqmin_lt : qmin < h.2 := lt_of_le_of_ne hqmin_le hh_snd_ne.symm
        have hmem_k : (x, qmin) ∈ Hits.filter fun k => k.1 = h.1 ∧ k.2 < h.2 :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmin_Fx).1, hh_fst.symm, hqmin_lt⟩
        exact ⟨⟨hh_Hits, Finset.card_pos.mpr ⟨(x, qmin), hmem_k⟩⟩, hh_fst⟩
    rw [hfilt_eq, Finset.card_erase_of_mem hmin_Fx]
  have hdeb_eq : (leastSourceNonOwnerDebits Hits).card =
      ∑ x ∈ S, ((Hits.filter (fun h => h.1 = x)).card - 1) := by
    rw [hfib_deb]
    exact Finset.sum_congr rfl hfiber
  have hbal := (source_multiplicity_balance Hits Prod.fst).2
  have hfib_hits : Hits.card = ∑ x ∈ S, (Hits.filter (fun h => h.1 = x)).card :=
    Finset.card_eq_sum_card_fiberwise fun h hh => Finset.mem_image_of_mem Prod.fst hh
  refine ⟨hdeb_eq, ?_⟩
  rw [hfib_hits, hbal, hdeb_eq]

/-- Head-aligned `(product, owner)` hit pairs `(q * u, q)` from `19-M1.cofactorClearSet N z q`. -/
def headAlignedHits (N z : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Ioc z N).filter Nat.Prime).sigma (fun q => cofactorClearSet N z q)).image
    (fun p => (p.1 * p.2, p.1))

/-- **[Exact mathematical identity]** `headAlignedHits N z` has exact cardinality `headAlignedDebit N z z`. -/
theorem headAlignedHits_card_eq_headAlignedDebit (N z : ℕ) :
    (headAlignedHits N z).card = headAlignedDebit N z z := by
  unfold headAlignedHits headAlignedDebit
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_sigma ((Finset.Ioc z N).filter Nat.Prime) (fun q => cofactorClearSet N z q)
  · intro p₁ hp₁ p₂ hp₂ heq
    have hq₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2
    have hfst : p₁.1 = p₂.1 := congrArg Prod.snd heq
    have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
      have h1 := congrArg Prod.fst heq
      dsimp only at h1
      rw [← hfst] at h1
      exact h1
    have hsnd : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hq₁.pos hmul
    cases p₁; cases p₂; simp only at hfst hsnd; subst hfst; subst hsnd; rfl

/-- **[Exact mathematical identity]** Unifies `leastSourceNonOwnerDebits` on `headAlignedHits N z`
    with `20-M2.overlapCredit N z` for all `N, z : ℕ`. -/
theorem leastSourceNonOwnerDebits_eq_overlapCredit (N z : ℕ) :
    (leastSourceNonOwnerDebits (headAlignedHits N z)).card = overlapCredit N z := by
  set Hits := headAlignedHits N z
  set C := (headSurvivors N z).filter (fun m => ¬ Nat.Prime m)
  have him : Hits.image Prod.fst = C := by
    ext m
    simp only [Hits, headAlignedHits, Finset.mem_image, Finset.mem_sigma]
    constructor
    · rintro ⟨_, ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩, rfl⟩
      exact headAligned_pair_mem_composite_headSurvivors hq hu
    · intro hm
      obtain ⟨hm_surv, hm_comp⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, hq_mem, hu_mem⟩ :=
        composite_headSurvivor_firstOwner_mem_cofactorClearSet (le_refl z) hm_surv hm_comp
      exact ⟨(m.minFac * (m / m.minFac), m.minFac),
        ⟨⟨m.minFac, m / m.minFac⟩, ⟨hq_mem, hu_mem⟩, rfl⟩,
        Nat.mul_div_cancel' (Nat.minFac_dvd m)⟩
  have hfiber : ∀ m ∈ C, (Hits.filter (fun h => h.1 = m)).card = omegaLe N m := by
    intro m hm
    unfold omegaLe
    refine Finset.card_bij (fun h _ => h.2) ?_ ?_ ?_
    · intro h hh
      obtain ⟨hh_Hits, hh_fst⟩ := Finset.mem_filter.mp hh
      obtain ⟨⟨q, u⟩, hqu_sig, hqu_eq⟩ := Finset.mem_image.mp hh_Hits
      obtain ⟨hq_mem, _⟩ := Finset.mem_sigma.mp hqu_sig
      obtain ⟨hq_Ioc, hq_pr⟩ := Finset.mem_filter.mp hq_mem
      obtain ⟨_, hq_le_N⟩ := Finset.mem_Ioc.mp hq_Ioc
      have hq_eq : h.2 = q := congrArg Prod.snd hqu_eq.symm
      have hm_eq : q * u = m := (congrArg Prod.fst hqu_eq).trans hh_fst
      rw [hq_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, hq_le_N⟩, hq_pr, ⟨u, hm_eq.symm⟩⟩
    · intro h₁ hh₁ h₂ hh₂ hsnd
      exact Prod.ext ((Finset.mem_filter.mp hh₁).2.trans (Finset.mem_filter.mp hh₂).2.symm) hsnd
    · intro q hq
      obtain ⟨hq_Icc, hq_pr, hq_dvd⟩ := Finset.mem_filter.mp hq
      obtain ⟨_, hq_le_N⟩ := Finset.mem_Icc.mp hq_Icc
      obtain ⟨hm_shell, hm_clr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
      have hz_lt_q : z < q := (Nat.lt_or_ge z q).elim id fun hle =>
        False.elim (hm_clr q hq_pr hle hq_dvd)
      have hu_mem : m / q ∈ cofactorClearSet N z q := by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm_shell
        have hdm := Nat.div_mul_cancel hq_dvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.div_lt_iff_lt_mul hq_pr.pos).mpr (hdm.symm ▸ hlo),
           (Nat.le_div_iff_mul_le hq_pr.pos).mpr (hdm.symm ▸ hhi)⟩,
          fun p hp hpz hpu => hm_clr p hp hpz (dvd_trans hpu ⟨q, hdm.symm⟩)⟩
      exact ⟨(m, q), Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨⟨q, m / q⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hz_lt_q, hq_le_N⟩, hq_pr⟩, hu_mem⟩,
          Prod.ext (Nat.mul_div_cancel' hq_dvd) rfl⟩, rfl⟩, rfl⟩
  unfold overlapCredit
  rw [(least_source_star_debit_balance Hits).1, him]
  exact Finset.sum_congr rfl fun m hm => congrArg (· - 1) (hfiber m hm)

/-- **[Exact mathematical identity]** At `z = Nat.sqrt N` (`1 ≤ N`), least-source non-owner star debits
    equal `|repeatedNoncubeSurvivors| + 2 * |sqfreeTriprimeSurvivors|` via `20-M2.overlapCredit_eq_rep_add_two_mul_sqfree`. -/
theorem leastSourceNonOwnerDebits_sqrt_eq_species (N : ℕ) (hN : 1 ≤ N) :
    (leastSourceNonOwnerDebits (headAlignedHits N (Nat.sqrt N))).card =
      (repeatedNoncubeSurvivors N (Nat.sqrt N)).card +
        2 * (sqfreeTriprimeSurvivors N (Nat.sqrt N)).card := by
  rw [leastSourceNonOwnerDebits_eq_overlapCredit N (Nat.sqrt N),
    overlapCredit_eq_rep_add_two_mul_sqfree N hN]

/-! ## Section 5: Wide-Shell Non-Aliasing Span Guard (`R75-GUARD-SPAN-ALIAS`) -/

/-- **[Exact mathematical identity]** `R75-GUARD-SPAN-ALIAS`: whenever `0 < W < U - L`, the interval `(L, U]`
    contains two distinct addresses `x < y` in the same residue class modulo `W` (`x = L + 1`, `y = L + 1 + W`),
    separating genuine periodic compression (`W < U - L`) from sliver address aliasing (`W > U - L`). -/
theorem wide_shell_non_aliasing_span_guard {W L U : ℕ} (hW : 0 < W) (hspan : W < U - L) :
    ∃ x ∈ Finset.Ioc L U, ∃ y ∈ Finset.Ioc L U, x < y ∧ x % W = y % W := by
  have hLU : L < U := (Nat.lt_or_ge L U).elim id fun hge => by
    have h0 : 0 < U - L := lt_trans hW hspan
    rw [Nat.sub_eq_zero_of_le hge] at h0
    exact absurd h0 (Nat.not_lt_zero 0)
  have hsub := Nat.sub_add_cancel (le_of_lt hLU)
  refine ⟨L + 1, Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self L, by linarith⟩,
    L + 1 + W, Finset.mem_Ioc.mpr ⟨by linarith, by linarith⟩,
    by linarith, (Nat.add_mod_right (L + 1) W).symm⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8MultiplicityTwoPassAndP38BandSplitBridge
