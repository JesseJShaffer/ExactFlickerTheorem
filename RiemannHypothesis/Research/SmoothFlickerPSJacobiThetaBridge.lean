module

public import FlickerWaveform.ExactSpeciesBridge
public import RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
public import RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerPSJacobiThetaBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators Real
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions
  (linExp sqExp cbExp local_primeEx_reconstruct_and_exclusivity)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega eDepthExec eDepthExec_spec primeDivisorSupport mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
  (isKPowerFree kFreePart kRootPart allK_powerAbsorber_unique_factorization)
open ExactFlickerTheorem.RiemannHypothesis.Research.EvenOmegaSquareAndPBExactFlicker
  (isGroup1PseudoSquare)

/-!
# SmoothFlicker `PS_SQ` Jacobi-Theta Identity & Shared Structural Equivalences

1. **WaveSet Grid Equivalence:** `smoothWaveSetGroupSum` and `smoothWaveSetGroupSum_eq_grid_tsum`.
2. **Structural Equivalences:** `eDepthExec_eq_factorization`, `bigOmega_mul`,
   `rsc_linExp_cbExp_zero_iff_even`, `isGroup1PseudoSquare_iff_exists_sq_ge_two`,
   `isSquarefree_iff_rsc_B_ell_zero`.
3. **Exact Closed Group-1b (`PS_SQ`) Jacobi-Theta Formula (`smoothFlicker_PS_SQ_jacobiTheta_exact`):**
   Zero-error closed formula for `S_{PS_SQ}(X; exp(-π u))` via `jacobiTheta_eq_tsum_nat` and
   `jacobiTheta_S_smul`.
-/

/-- Infinite-scale smooth WaveSet function `S_G(X; φ) = ∑_{n ≥ 2, gcd(n,W)=1, P n} φ(n/X)`. -/
noncomputable def smoothWaveSetGroupSum (W : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (X : ℝ) (φ : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, if 2 ≤ n ∧ Nat.Coprime n W ∧ P n then φ ((n : ℝ) / X) else 0

/-- WaveSet Grid (`n = A * t + r`, `0 ≤ r < A`, `gcd(r, W) = 1`) equivalence for `W ∣ A`. -/
theorem smoothWaveSetGroupSum_eq_grid_tsum
    {A W : ℕ} (hA : 1 ≤ A) (hdvd : W ∣ A) (P : ℕ → Prop) [DecidablePred P]
    {X : ℝ} {φ : ℝ → ℂ} (hsum : Summable fun n : ℕ => ‖φ ((n : ℝ) / X)‖) :
    smoothWaveSetGroupSum W P X φ =
      ∑ r ∈ (Finset.range A).filter (fun r => Nat.Coprime r W),
        ∑' t : ℕ, if 2 ≤ A * t + r ∧ P (A * t + r) then φ (((A * t + r : ℕ) : ℝ) / X) else 0 := by
  have hsingle : ∀ r ∈ (Finset.range A).filter (fun r => Nat.Coprime r W),
      (∑' t : ℕ, if 2 ≤ A * t + r ∧ P (A * t + r) then φ (((A * t + r : ℕ) : ℝ) / X) else 0) =
      ∑' n : ℕ, if n % A = r then
        (if 2 ≤ n ∧ Nat.Coprime n W ∧ P n then φ ((n : ℝ) / X) else 0) else 0 := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrA, hrW⟩
    have hr_lt : r < A := Finset.mem_range.mp hrA
    have hinj : Function.Injective (fun t : ℕ => A * t + r) := fun t₁ t₂ h =>
      Nat.mul_left_cancel hA (Nat.add_right_cancel h)
    let g : ℕ → ℂ := fun n =>
      if n % A = r then (if 2 ≤ n ∧ Nat.Coprime n W ∧ P n then φ ((n : ℝ) / X) else 0) else 0
    have hcongr : ∀ t : ℕ,
        (if 2 ≤ A * t + r ∧ P (A * t + r) then φ (((A * t + r : ℕ) : ℝ) / X) else 0) =
        g (A * t + r) := fun t => by
      have hmod : (A * t + r) % A = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      have hcop : Nat.Coprime (A * t + r) W ↔ Nat.Coprime r W := by
        obtain ⟨q, rfl⟩ := hdvd
        simp only [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, mul_assoc, Nat.gcd_mul_left_add_right]
      dsimp only [g]
      by_cases h1 : 2 ≤ A * t + r <;> by_cases h2 : P (A * t + r) <;>
        simp [hmod, h1, h2, hcop.mpr hrW]
    rw [tsum_congr hcongr]
    refine hinj.tsum_eq (f := g) fun n hn => ?_
    dsimp only [g] at hn
    by_cases hmod : n % A = r
    · exact ⟨n / A, by have := Nat.div_add_mod n A; linarith [hmod]⟩
    · exfalso; apply hn; simp [hmod]
  rw [Finset.sum_congr rfl hsingle]
  have hsum_n : ∀ r ∈ (Finset.range A).filter (fun r => Nat.Coprime r W),
      Summable fun n : ℕ => if n % A = r then
        (if 2 ≤ n ∧ Nat.Coprime n W ∧ P n then φ ((n : ℝ) / X) else 0) else 0 := fun r _ =>
    hsum.of_norm_bounded fun n => by split_ifs <;> simp
  rw [← Summable.tsum_finsetSum hsum_n]
  unfold smoothWaveSetGroupSum
  refine tsum_congr fun n => ?_
  have hswap : (∑ i ∈ Finset.range A with Nat.Coprime i W,
      if n % A = i then (if 2 ≤ n ∧ Nat.Coprime n W ∧ P n then φ ((n : ℝ) / X) else 0) else 0) =
      ∑ i ∈ Finset.range A with Nat.Coprime i W,
        if i = n % A then (if 2 ≤ n ∧ Nat.Coprime n W ∧ P n then φ ((n : ℝ) / X) else 0) else 0 :=
    Finset.sum_congr rfl fun i _ => by simp only [@eq_comm _ (n % A) i]
  rw [hswap, Finset.sum_ite_eq']
  have hmem : n % A ∈ (Finset.range A).filter (fun r => Nat.Coprime r W) ↔ Nat.Coprime n W := by
    rw [Finset.mem_filter, Finset.mem_range, and_iff_right (Nat.mod_lt n hA)]
    obtain ⟨q, hq⟩ := hdvd
    have heq_gcd : Nat.gcd W (n % A) = Nat.gcd W n := by
      have h1 : W * (q * (n / A)) + n % A = n := by
        rw [← mul_assoc, ← hq]; exact Nat.div_add_mod n A
      conv_rhs => rw [← h1, Nat.gcd_mul_left_add_right]
    simp only [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, heq_gcd]
  by_cases hc : Nat.Coprime n W
  · simp [hmem.mpr hc]
  · simp [show n % A ∉ (Finset.range A).filter (fun r => Nat.Coprime r W) from fun h => hc (hmem.mp h), hc]

lemma sum_divisors_moebius_eq_ite_one {m : ℕ} (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ)) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun k => if k = 1 then (1 : ℤ) else 0) (g := fun _ => (1 : ℤ))).mp (fun n hn => by
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
    rw [← Finset.sum_filter, Finset.filter_eq' _ 1]; simp [h1]) m hm
  have hrew : ∑ x ∈ m.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * 1 =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) :=
    Finset.sum_bij (fun x _ => x.1) (fun _ hx => Nat.fst_mem_divisors_of_mem_antidiagonal hx)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx₁).1
        have h2 := (Nat.mem_divisorsAntidiagonal.mp hx₂).1
        have hx1_pos : 0 < x₁.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h1; exact hm0 h1.symm
        exact Prod.ext heq (Nat.mul_left_cancel hx1_pos (by rw [h1, ← h2, heq])))
      (fun d hd => ⟨(d, m / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hm0⟩, rfl⟩)
      (fun _ _ => mul_one _)
  rw [← hrew]; exact hinv

lemma sum_divisors_moebius_div_eq_totient_div {W : ℕ} (hW : 1 ≤ W) :
    (∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (Nat.totient W : ℝ) / (W : ℝ) := by
  have hW0 : W ≠ 0 := Nat.ne_of_gt hW
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun k => (Nat.totient k : ℝ)) (g := fun k => (k : ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n) W hW
  have hrew : (∑ x ∈ W.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ)) / (W : ℝ) =
      ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun x _ => x.1) (fun _ hx => Nat.fst_mem_divisors_of_mem_antidiagonal hx)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        have h1 := (Nat.mem_divisorsAntidiagonal.mp hx₁).1
        have h2 := (Nat.mem_divisorsAntidiagonal.mp hx₂).1
        have hx1_pos : 0 < x₁.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h1; exact hW0 h1.symm
        exact Prod.ext heq (Nat.mul_left_cancel hx1_pos (by rw [h1, ← h2, heq])))
      (fun d hd => ⟨(d, W / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hW0⟩, rfl⟩)
      (fun x hx => by
        have hprod : x.1 * x.2 = W := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx1_pos : (0 : ℝ) < (x.1 : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hprod; exact hW0 hprod.symm
        have hx2_pos : (0 : ℝ) < (x.2 : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hprod; exact hW0 hprod.symm
        have hW_eq : (W : ℝ) = (x.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hprod.symm
        rw [hW_eq]; field_simp [hx1_pos.ne', hx2_pos.ne'])
  rw [← hrew, hinv]

lemma eDepthExec_eq_factorization {n p : ℕ} (hn : 1 ≤ n) (hpr : Nat.Prime p) :
    eDepthExec n p = n.factorization p := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  obtain ⟨hd1, hd2⟩ := eDepthExec_spec hn hpr.two_le
  exact le_antisymm ((hpr.pow_dvd_iff_le_factorization hn0).mp hd1)
    (by by_contra hlt; exact hd2 ((Nat.pow_dvd_pow p (by linarith)).trans ((hpr.pow_dvd_iff_le_factorization hn0).mpr le_rfl)))

lemma bigOmega_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hsupp : primeDivisorSupport (a * b) = primeDivisorSupport a ∪ primeDivisorSupport b := by
    ext q
    rw [Finset.mem_union, mem_primeDivisorSupport_iff hab, mem_primeDivisorSupport_iff ha, mem_primeDivisorSupport_iff hb]
    exact ⟨fun ⟨hq, hd⟩ => by rcases hq.dvd_mul.mp hd with h | h <;> [left; right] <;> exact ⟨hq, h⟩,
      fun h => by rcases h with ⟨hq, h⟩ | ⟨hq, h⟩; exact ⟨hq, h.trans (dvd_mul_right _ _)⟩; exact ⟨hq, h.trans (dvd_mul_left _ _)⟩⟩
  unfold bigOmega
  rw [hsupp]
  have hadd : (∑ q ∈ primeDivisorSupport a ∪ primeDivisorSupport b, eDepthExec (a * b) q) =
      (∑ q ∈ primeDivisorSupport a ∪ primeDivisorSupport b, eDepthExec a q) +
        (∑ q ∈ primeDivisorSupport a ∪ primeDivisorSupport b, eDepthExec b q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqpr : Nat.Prime q := by
      rcases Finset.mem_union.mp hq with hqa | hqb
      · exact ((mem_primeDivisorSupport_iff ha).mp hqa).1
      · exact ((mem_primeDivisorSupport_iff hb).mp hqb).1
    rw [eDepthExec_eq_factorization hab hqpr, eDepthExec_eq_factorization ha hqpr,
      eDepthExec_eq_factorization hb hqpr, Nat.factorization_mul (Nat.ne_of_gt ha) (Nat.ne_of_gt hb), Finsupp.add_apply]
  have ha_sub : (∑ q ∈ primeDivisorSupport a ∪ primeDivisorSupport b, eDepthExec a q) =
      ∑ q ∈ primeDivisorSupport a, eDepthExec a q := by
    symm; refine Finset.sum_subset Finset.subset_union_left fun q hqu hnot => ?_
    have hqpr := ((mem_primeDivisorSupport_iff hb).mp ((Finset.mem_union.mp hqu).resolve_left hnot)).1
    rw [eDepthExec_eq_factorization ha hqpr, Nat.factorization_eq_zero_of_not_dvd
      fun hd => hnot ((mem_primeDivisorSupport_iff ha).mpr ⟨hqpr, hd⟩)]
  have hb_sub : (∑ q ∈ primeDivisorSupport a ∪ primeDivisorSupport b, eDepthExec b q) =
      ∑ q ∈ primeDivisorSupport b, eDepthExec b q := by
    symm; refine Finset.sum_subset Finset.subset_union_right fun q hqu hnot => ?_
    have hqpr := ((mem_primeDivisorSupport_iff ha).mp ((Finset.mem_union.mp hqu).resolve_right hnot)).1
    rw [eDepthExec_eq_factorization hb hqpr, Nat.factorization_eq_zero_of_not_dvd
      fun hd => hnot ((mem_primeDivisorSupport_iff hb).mpr ⟨hqpr, hd⟩)]
  rw [hadd, ha_sub, hb_sub]

lemma rsc_linExp_cbExp_zero_iff_even (e : ℕ) :
    linExp e = 0 ∧ cbExp e = 0 ↔ e % 2 = 0 := by
  have hrec := (local_primeEx_reconstruct_and_exclusivity e).1
  constructor
  · rintro ⟨hl0, hc0⟩
    rw [hl0, hc0] at hrec
    have he2 : e = 2 * sqExp e := by linarith
    rw [he2, Nat.mul_mod_right]
  · intro hev; unfold cbExp linExp natMin; simp [hev]

lemma isGroup1PseudoSquare_iff_exists_sq_ge_two {n : ℕ} (hn : 2 ≤ n) :
    isGroup1PseudoSquare n ↔ ∃ T : ℕ, 2 ≤ T ∧ n = T ^ 2 := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hiff_kl : isGroup1PseudoSquare n ↔ ((indexedRSC5Of n).k = 0 ∧ (indexedRSC5Of n).ell = 0) := by
    unfold isGroup1PseudoSquare ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf
      ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of
    set I := indexedRSC5Of n
    have hnot_all0 : ¬ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 0) := fun h0 =>
      FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_ne_unit_of_ge_two hn (by
        unfold ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf
          ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
        simp [I, h0.1, h0.2.1, h0.2.2])
    constructor
    · intro h
      by_cases ha : (I.k == 0 && I.j == 0 && I.ell == 0) = true
      · simp [ha] at h
      · by_cases hb : (I.j == 0 && I.ell == 0) = true
        · by_cases hk1 : (I.k == 1) = true <;> simp [ha, hb, hk1] at h
        · by_cases hc : (I.k == 0 && I.ell == 0) = true
          · simpa [Bool.and_eq_true, beq_iff_eq] using hc
          · exfalso; simp only [ha, hb, hc, Bool.false_eq_true, ↓reduceIte] at h; split_ifs at h
    · rintro ⟨hk0, hl0⟩
      have hj_ne : I.j ≠ 0 := fun hj0 => hnot_all0 ⟨hk0, hj0, hl0⟩
      simp [hk0, hj_ne, hl0]
  rw [hiff_kl]
  constructor
  · rintro ⟨hk0, hl0⟩
    unfold indexedRSC5Of at hk0 hl0
    have hkl_all : ∀ p ∈ primeSupportFinset n, eDepthExec n p % 2 = 0 := fun p hp =>
      (rsc_linExp_cbExp_zero_iff_even _).mp
        ⟨Finset.sum_eq_zero_iff.mp hk0 p hp, Finset.sum_eq_zero_iff.mp hl0 p hp⟩
    have hkf1 : kFreePart 2 n = 1 := by
      unfold kFreePart
      have hn0 : n ≠ 0 := Nat.ne_of_gt hn1
      simp only [hn0, ↓reduceIte]
      refine Finset.prod_eq_one fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hmem : p ∈ primeSupportFinset n := (mem_primeDivisorSupport_iff hn1).mpr ⟨hpr, Nat.dvd_of_mem_primeFactors hp⟩
      rw [← eDepthExec_eq_factorization hn1 hpr, hkl_all p hmem, pow_zero]
    have hmul := (allK_powerAbsorber_unique_factorization (by norm_num : 1 ≤ 2) hn1).1
    rw [hkf1, one_mul] at hmul
    refine ⟨kRootPart 2 n, ?_, hmul.symm⟩
    have hrt1 := (allK_powerAbsorber_unique_factorization (by norm_num : 1 ≤ 2) hn1).2.2.1
    by_contra hlt; have heq1 : kRootPart 2 n = 1 := by linarith
    rw [heq1, one_pow] at hmul; linarith
  · rintro ⟨T, hT2, rfl⟩
    have h2 : ∀ p ∈ primeSupportFinset (T ^ 2), eDepthExec (T ^ 2) p % 2 = 0 := fun p hp => by
      have ⟨hpr, _⟩ := (mem_primeDivisorSupport_iff hn1).mp hp
      rw [eDepthExec_eq_factorization hn1 hpr, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.mul_mod_right]
    unfold indexedRSC5Of
    exact ⟨Finset.sum_eq_zero fun p hp => ((rsc_linExp_cbExp_zero_iff_even _).mpr (h2 p hp)).1,
      Finset.sum_eq_zero fun p hp => ((rsc_linExp_cbExp_zero_iff_even _).mpr (h2 p hp)).2⟩

lemma isSquarefree_iff_rsc_B_ell_zero {n : ℕ} (hn : 1 ≤ n) :
    isKPowerFree 2 n ↔ (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0 := by
  have hB_eq : (indexedRSC5Of n).B + (indexedRSC5Of n).ell = 0 ↔
      ∀ p ∈ primeSupportFinset n, sqExp (eDepthExec n p) = 0 ∧ cbExp (eDepthExec n p) = 0 := by
    rw [Nat.add_eq_zero_iff]
    unfold indexedRSC5Of
    exact ⟨fun ⟨hB, hl⟩ p hp => ⟨Finset.sum_eq_zero_iff.mp hB p hp, Finset.sum_eq_zero_iff.mp hl p hp⟩,
      fun hall => ⟨Finset.sum_eq_zero fun p hp => (hall p hp).1, Finset.sum_eq_zero fun p hp => (hall p hp).2⟩⟩
  rw [hB_eq]
  constructor
  · rintro ⟨_, hfree⟩ p hp
    have ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hn).mp hp
    have he1 : eDepthExec n p = 1 := by
      have ⟨hd, hnd⟩ := eDepthExec_spec hn hpr.two_le
      have hpos : 1 ≤ eDepthExec n p := by
        by_contra h0; have he0 : eDepthExec n p = 0 := by linarith
        rw [he0, zero_add, pow_one] at hnd; exact hnd hdvd
      have hle1 : eDepthExec n p ≤ 1 := by
        by_contra hgt; exact hfree p hpr ((pow_dvd_pow p (by linarith : 2 ≤ eDepthExec n p)).trans hd)
      linarith
    rw [he1]; constructor <;> rfl
  · intro hall
    refine ⟨hn, fun p hpr hdvd2 => ?_⟩
    have hdvd1 : p ∣ n := (pow_dvd_pow p (by norm_num : 1 ≤ 2)).trans hdvd2 |> dvd_trans (by rw [pow_one])
    obtain ⟨hsq0, hcb0⟩ := hall p ((mem_primeDivisorSupport_iff hn).mpr ⟨hpr, hdvd1⟩)
    have hrec := (local_primeEx_reconstruct_and_exclusivity (eDepthExec n p)).1
    have hlin_le1 : linExp (eDepthExec n p) ≤ 1 := by
      unfold linExp; rw [hcb0, Nat.sub_zero]
      have := Nat.mod_lt (eDepthExec n p) (by norm_num : 0 < 2); linarith
    have he_le1 : eDepthExec n p ≤ 1 := by linarith
    exact (eDepthExec_spec hn hpr.two_le).2 ((pow_dvd_pow p (by linarith : eDepthExec n p + 1 ≤ 2)).trans hdvd2)

/-- **Exact Closed Group-1b (`PS_SQ`) Jacobi-Theta Smooth Function (`SmoothFlicker.pdf` pp. 48–49):** -/
theorem smoothFlicker_PS_SQ_jacobiTheta_exact
    {W : ℕ} (hW : 1 ≤ W) {X : ℝ} (hX : 0 < X) :
    let φ : ℝ → ℂ := fun u => Complex.exp (-(Real.pi : ℂ) * (u : ℂ))
    smoothWaveSetGroupSum W isGroup1PseudoSquare X φ =
      ((1 / 2 : ℝ) : ℂ) *
        (∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (jacobiTheta (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)) - 1)) -
        Complex.exp (-(Real.pi : ℂ) / (X : ℂ)) ∧
    smoothWaveSetGroupSum W isGroup1PseudoSquare X φ =
      (((Nat.totient W : ℝ) / (2 * (W : ℝ)) : ℝ) : ℂ) * ((Real.sqrt X : ℝ) : ℂ) -
        (if W = 1 then ((1 / 2 : ℝ) : ℂ) else 0) -
        Complex.exp (-(Real.pi : ℂ) / (X : ℂ)) +
        ((Real.sqrt X : ℝ) : ℂ) *
          ∑ d ∈ W.divisors, ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) *
            ∑' m : ℕ, Complex.exp (-(Real.pi : ℂ) * ((((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
              (X : ℂ) / (((d : ℝ) ^ 2 : ℝ) : ℂ)) := by
  dsimp only
  set φ : ℝ → ℂ := fun u => Complex.exp (-(Real.pi : ℂ) * (u : ℂ))
  have hW0 : W ≠ 0 := Nat.ne_of_gt hW
  let G : ℕ → ℂ := fun n =>
    if 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup1PseudoSquare n then φ ((n : ℝ) / X) else 0
  have hsq_eq : smoothWaveSetGroupSum W isGroup1PseudoSquare X φ =
      ∑' T : ℕ, if 2 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0 := by
    unfold smoothWaveSetGroupSum
    have hinj : Function.Injective (fun T : ℕ => T ^ 2) := fun a b h => by
      have : ((a ^ 2 : ℕ) : ℝ) = ((b ^ 2 : ℕ) : ℝ) := congrArg Nat.cast h
      nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    have hterm : ∀ T : ℕ,
        (if 2 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0) = G (T ^ 2) := fun T => by
      dsimp only [G]
      by_cases hT2 : 2 ≤ T
      · have hT2_sq : 2 ≤ T ^ 2 := by nlinarith
        have hps := (isGroup1PseudoSquare_iff_exists_sq_ge_two hT2_sq).mpr ⟨T, hT2, rfl⟩
        have hcop := Nat.coprime_pow_left_iff (by norm_num : 0 < 2) T W
        simp [hT2, hT2_sq, hps, hcop]
      · have hT1 : T ≤ 1 := by linarith
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT1 with rfl | rfl <;> simp
    rw [tsum_congr hterm]
    exact (hinj.tsum_eq (f := G) fun n hn => by
      dsimp only [G] at hn
      by_cases h : 2 ≤ n ∧ Nat.Coprime n W ∧ isGroup1PseudoSquare n
      · obtain ⟨T, _, hT⟩ := (isGroup1PseudoSquare_iff_exists_sq_ge_two h.1).mp h.2.2; exact ⟨T, hT.symm⟩
      · exfalso; apply hn; simp [h]).symm
  have hsum_full : Summable fun T : ℕ => φ (((T ^ 2 : ℕ) : ℝ) / X) := by
    have hq : Real.exp (-Real.pi / X) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hX)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hq).of_norm_bounded fun T => ?_
    have harg : -(Real.pi : ℂ) * ((((T ^ 2 : ℕ) : ℝ) / X : ℝ) : ℂ) =
        (((-Real.pi / X) * ((T ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
    change ‖Complex.exp (-(Real.pi : ℂ) * ((((T ^ 2 : ℕ) : ℝ) / X : ℝ) : ℂ))‖ ≤ Real.exp (-Real.pi / X) ^ T
    rw [harg, Complex.norm_exp_ofReal, Real.exp_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _) hq.le
      (by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) T : (T : ℝ) ≤ ((T ^ 2 : ℕ) : ℝ))
  have hcop_moeb : ∀ T : ℕ, 1 ≤ T →
      (if Nat.Coprime T W then (1 : ℂ) else 0) =
        ∑ d ∈ W.divisors, if d ∣ T then (ArithmeticFunction.moebius d : ℂ) else 0 := fun T hT1 => by
    have hg_pos : 1 ≤ Nat.gcd T W := Nat.gcd_pos_of_pos_left W hT1
    have hsm := congrArg (Int.cast (R := ℂ)) (sum_divisors_moebius_eq_ite_one hg_pos)
    rw [Int.cast_sum] at hsm
    have hleft : (if Nat.Coprime T W then (1 : ℂ) else 0) =
        ∑ d ∈ (Nat.gcd T W).divisors, (ArithmeticFunction.moebius d : ℂ) := by
      rw [hsm]
      by_cases hc : Nat.Coprime T W <;> simp [hc]
    rw [hleft, ← Finset.sum_filter]
    exact Finset.sum_bij (fun d _ => d)
      (fun d hd => Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_right T W), hW0⟩,
          (Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left T W)⟩)
      (fun _ _ _ _ h => h)
      (fun d hd => ⟨d, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Finset.mem_filter.mp hd).2
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1), Nat.ne_of_gt (Nat.gcd_pos_of_pos_right T hW)⟩, rfl⟩)
      (fun _ _ => rfl)
  have hts_swap :
      (∑' T : ℕ, if 2 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0) =
      (∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑' m : ℕ, φ ((((d * (m + 1)) ^ 2 : ℕ) : ℝ) / X)) - φ ((1 : ℝ) / X) := by
    have h1sum : Summable fun T : ℕ => if 1 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0 :=
      hsum_full.norm.of_norm_bounded fun T => by split_ifs <;> simp
    have hsplit_all :
        (∑' T : ℕ, if 2 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0) =
        (∑' T : ℕ, if 1 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0) - φ ((1 : ℝ) / X) := by
      have hsub : ∀ T : ℕ,
          (if 2 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0) =
          (if 1 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0) -
            (if T = 1 then φ ((1 : ℝ) / X) else 0) := fun T => by
        by_cases h1 : T = 1
        · subst h1; simp
        · by_cases h0 : T = 0
          · subst h0; simp
          · have h1' : 1 ≤ T := Nat.pos_of_ne_zero h0
            have h2 : 2 ≤ T := Nat.lt_of_le_of_ne h1' (Ne.symm h1)
            simp [h1, h2, h1']
      have hfin : Summable fun T : ℕ => if T = 1 then φ ((1 : ℝ) / X) else 0 :=
        summable_of_ne_finset_zero (s := {1}) fun T hT => by simp [Finset.mem_singleton.not.mp hT]
      rw [tsum_congr hsub, h1sum.tsum_sub hfin, tsum_ite_eq 1 _]
    rw [hsplit_all]
    congr 1
    have hrew1 : ∀ T : ℕ,
        (if 1 ≤ T ∧ Nat.Coprime T W then φ (((T ^ 2 : ℕ) : ℝ) / X) else 0) =
        ∑ d ∈ W.divisors, if 1 ≤ T ∧ d ∣ T then
          (ArithmeticFunction.moebius d : ℂ) * φ (((T ^ 2 : ℕ) : ℝ) / X) else 0 := fun T => by
      by_cases hT1 : 1 ≤ T
      · have hcon : ∑ d ∈ W.divisors, (if 1 ≤ T ∧ d ∣ T then (ArithmeticFunction.moebius d : ℂ) * φ (((T ^ 2 : ℕ) : ℝ) / X) else 0) =
            (∑ d ∈ W.divisors, if d ∣ T then (ArithmeticFunction.moebius d : ℂ) else 0) * φ (((T ^ 2 : ℕ) : ℝ) / X) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by by_cases hd : d ∣ T <;> simp [hT1, hd]
        rw [hcon, ← hcop_moeb T hT1]
        by_cases hc : Nat.Coprime T W <;> simp [hT1, hc]
      · simp [hT1]
    have hsum_d : ∀ d ∈ W.divisors, Summable fun T : ℕ =>
        if 1 ≤ T ∧ d ∣ T then (ArithmeticFunction.moebius d : ℂ) * φ (((T ^ 2 : ℕ) : ℝ) / X) else 0 :=
      fun d _ => (hsum_full.norm.mul_left ‖(ArithmeticFunction.moebius d : ℂ)‖).of_norm_bounded fun T => by
        split_ifs
        · rw [norm_mul]
        · rw [norm_zero]; positivity
    rw [tsum_congr hrew1, Summable.tsum_finsetSum hsum_d]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hinj_d : Function.Injective (fun m : ℕ => d * (m + 1)) := fun m₁ m₂ h => by
      have := Nat.mul_left_cancel hd_pos h; linarith
    rw [← tsum_mul_left]
    symm
    let gd : ℕ → ℂ := fun T =>
      if 1 ≤ T ∧ d ∣ T then (ArithmeticFunction.moebius d : ℂ) * φ (((T ^ 2 : ℕ) : ℝ) / X) else 0
    have heq_m : ∀ m : ℕ, (ArithmeticFunction.moebius d : ℂ) * φ ((((d * (m + 1)) ^ 2 : ℕ) : ℝ) / X) =
        gd (d * (m + 1)) := fun m => by
      dsimp only [gd]
      split_ifs with h
      · rfl
      · exfalso; exact h ⟨Nat.mul_pos hd_pos (Nat.succ_pos m), dvd_mul_right d (m + 1)⟩
    rw [tsum_congr heq_m]
    exact hinj_d.tsum_eq (f := gd) fun T hT => by
      dsimp only [gd] at hT
      by_cases h : 1 ≤ T ∧ d ∣ T
      · obtain ⟨k, rfl⟩ := h.2
        rcases k with _ | k
        · simp at h
        · exact ⟨k, rfl⟩
      · exfalso; apply hT; simp [h]
  have hjac_d : ∀ d ∈ W.divisors,
      (∑' m : ℕ, φ ((((d * (m + 1)) ^ 2 : ℕ) : ℝ) / X)) =
        ((1 / 2 : ℝ) : ℂ) * (jacobiTheta (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)) - 1) := fun d hd => by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hτ_im : 0 < (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)).im := by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      exact div_pos (pow_pos hd_pos 2) hX
    rw [jacobiTheta_eq_tsum_nat hτ_im]
    have hsub : (1 : ℂ) + (2 : ℂ) * ∑' m : ℕ, Complex.exp (Real.pi * Complex.I * ((m : ℂ) + 1) ^ 2 *
          (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ))) - 1 =
        (2 : ℂ) * ∑' m : ℕ, φ ((((d * (m + 1)) ^ 2 : ℕ) : ℝ) / X) := by
      simp only [add_sub_cancel_left]; congr 1; refine tsum_congr fun m => ?_
      dsimp only [φ]; congr 1; have hI2 := Complex.I_sq; push_cast
      linear_combination (((Real.pi : ℂ) * (m + 1 : ℂ) ^ 2 * (d : ℂ) ^ 2) / X) * hI2
    rw [hsub]; push_cast; ring
  have hfirst : smoothWaveSetGroupSum W isGroup1PseudoSquare X φ =
      ((1 / 2 : ℝ) : ℂ) *
        (∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (jacobiTheta (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)) - 1)) -
        Complex.exp (-(Real.pi : ℂ) / (X : ℂ)) := by
    rw [hsq_eq, hts_swap, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun d hd => by rw [hjac_d d hd]; ring
    · dsimp only [φ]; congr 1; push_cast; ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hmod_d : ∀ d ∈ W.divisors,
      jacobiTheta (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)) =
        ((Real.sqrt X / (d : ℝ) : ℝ) : ℂ) *
          (1 + 2 * ∑' m : ℕ, Complex.exp (-(Real.pi : ℂ) * ((((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
            (X : ℂ) / (((d : ℝ) ^ 2 : ℝ) : ℂ))) := fun d hd => by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hτ_im : 0 < (Complex.I * (((X / (d : ℝ) ^ 2 : ℝ) : ℂ))).im := by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      exact div_pos hX (pow_pos hd_pos 2)
    let τ : UpperHalfPlane := ⟨Complex.I * (((X / (d : ℝ) ^ 2 : ℝ) : ℂ)), hτ_im⟩
    have hS := jacobiTheta_S_smul τ
    have hStau : (↑(ModularGroup.S • τ) : ℂ) = Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]
      dsimp only [τ]
      rw [inv_neg, mul_inv, Complex.inv_I]
      push_cast; simp [inv_div]
    have hnegIt : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt X / (d : ℝ) : ℝ) : ℂ) := by
      have hsimp : -Complex.I * (τ : ℂ) = (((X / (d : ℝ) ^ 2 : ℝ) : ℂ)) := by
        dsimp only [τ]; linear_combination -(((X / (d : ℝ) ^ 2 : ℝ) : ℂ)) * Complex.I_sq
      have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
      rw [hsimp, hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_div hX.le, Real.sqrt_sq hd_pos.le]
    rw [hStau, hnegIt, jacobiTheta_eq_tsum_nat τ.2] at hS
    rw [hS]; congr 1; congr 1; congr 1; refine tsum_congr fun m => ?_
    dsimp only [τ]; congr 1; have hI2 := Complex.I_sq; push_cast
    linear_combination (((Real.pi : ℂ) * (m + 1 : ℂ) ^ 2 * (X : ℂ)) / (d : ℂ) ^ 2) * hI2
  have hsum_j :
      (∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (jacobiTheta (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)) - 1)) =
      ((Real.sqrt X : ℝ) : ℂ) * (∑ d ∈ W.divisors, ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ))) -
        (if W = 1 then (1 : ℂ) else 0) +
        (2 : ℂ) * ((Real.sqrt X : ℝ) : ℂ) *
          ∑ d ∈ W.divisors, ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) *
            ∑' m : ℕ, Complex.exp (-(Real.pi : ℂ) * ((((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
              (X : ℂ) / (((d : ℝ) ^ 2 : ℝ) : ℂ)) := by
    have hsplit : ∀ d ∈ W.divisors,
        (ArithmeticFunction.moebius d : ℂ) *
          (jacobiTheta (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)) - 1) =
        ((Real.sqrt X : ℝ) : ℂ) * ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) -
          (ArithmeticFunction.moebius d : ℂ) +
          (2 : ℂ) * ((Real.sqrt X : ℝ) : ℂ) *
            (((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) *
              ∑' m : ℕ, Complex.exp (-(Real.pi : ℂ) * ((((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
                (X : ℂ) / (((d : ℝ) ^ 2 : ℝ) : ℂ))) := fun d hd => by
      have hd_pos : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd) : d ≠ 0)
      set S := ∑' m : ℕ, Complex.exp (-(Real.pi : ℂ) * ((((m + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
        (X : ℂ) / (((d : ℝ) ^ 2 : ℝ) : ℂ))
      rw [hmod_d d hd, Complex.ofReal_div, Complex.ofReal_natCast]
      change (ArithmeticFunction.moebius d : ℂ) * ((Complex.ofReal (Real.sqrt X) / (d : ℂ)) * (1 + 2 * S) - 1) =
        Complex.ofReal (Real.sqrt X) * ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) -
          (ArithmeticFunction.moebius d : ℂ) +
          (2 : ℂ) * Complex.ofReal (Real.sqrt X) * (((ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) * S)
      field_simp [hd_pos]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    have hm1 := congrArg (Int.cast (R := ℂ)) (sum_divisors_moebius_eq_ite_one hW)
    rw [Int.cast_sum] at hm1
    rw [hm1]
    split_ifs <;> norm_num
  have htot : (∑ d ∈ W.divisors, ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ))) =
      (((Nat.totient W : ℝ) / (W : ℝ) : ℝ) : ℂ) := by
    have ht := congrArg Complex.ofReal (sum_divisors_moebius_div_eq_totient_div hW)
    push_cast at ht ⊢; exact ht
  rw [hsum_j, htot]
  by_cases hW1 : W = 1
  · subst hW1; push_cast; ring
  · simp [hW1]; ring

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerPSJacobiThetaBridge
