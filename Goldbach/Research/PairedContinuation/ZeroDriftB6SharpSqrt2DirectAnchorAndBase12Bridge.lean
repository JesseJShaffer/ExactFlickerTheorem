module

public import Goldbach.Research.PairedContinuation.JordanTotientBareissCrestAndDistributedResetBridge
public import Goldbach.Research.PairedContinuation.LegendreWaveAbelCC7AbsorberAndCubeDebitBridge
public import Mathlib.Data.Nat.ModEq

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDriftB6SharpSqrt2DirectAnchorAndBase12Bridge

open scoped BigOperators
open JordanTotientBareissCrestAndDistributedResetBridge (mobiusZ divisible_anchor_floor_cancellation)
open LegendreShellMarginAndCrest30Bridge (crest30)
open LegendreWaveAbelCC7AbsorberAndCubeDebitBridge (primeCubePred cc7_absorber_universal_factorization_and_2357_capture crest30_step_eq_coprime_sub_overlap)
open NewtonianAtomAndKorialRadixWitnessBridge (additiveRung sixthAtomQuotient)
open RSCCubicGeodeCollapseAndPillar17BundleBridge (newtonian_atom_to_primeEx_f16_and_cc7_roundtrip)
open ZeroOracleShadowWeaveAndKorialCalculusBridge (b_pulse_z)
open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec primeDivisorSupport)
open ExactSpecies.RSC_canonicalDefinitions (canonicalRSCOf)
open ExactSpecies.PrimeEX
open ExactSpecies.PrimeEX.PrimeExDefinitions
  (cbExp linExp sqExp sqInd sharedInd pulseLinReg pulseSqIndReg pulseCbReg pulseSharedReg pulseSqAmpReg
   local_primeEx_reconstruct_and_exclusivity local_primeEx_source_balance cc5_pulse_registers_eq_natMin_registers)

@[expose] public section

/-!
# `27-M4a` — Kurama Tail 7: Log-Free Zero-Drift `B_6`, Sharp `√2` Direct-Anchor Energy, Base-12 `4 → 8` Lift, Mod-`120` & RSC Registers
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` & `LAW-5`): (1) zero-drift `c_6` & semiprime `c_{pq}` wired to `mobiusZ`;
(2) log-free `P_2 P_3^2 ≥ 2^N P_1 P_6^2` & four-class `B_6`; (3) squared-rational sharp `√2` energy & rotation invariance;
(4) all-depth Base-12 `4 → 8` lift (`|R_k| = 8`, `k ≥ 2`) & mod-`144` dichotomy; (5) pure-CRT `mod 120` power slots; (6) pure-`ℤ` RSC registers (`e = 3` zeroing).
-/

-- SECTION 1: ZERO-DRIFT CONDUCTOR-6 & GENERAL SEMIPRIME `c_{pq}` RECEIVER

/-- Conductor-6 Ramanujan weight `c_6(j) = (1 - 2[2∣j])(1 - 3[3∣j])` (`+1, -1, -2, +2`; `-c_6` is `-1, +1, +2, -2`). -/
def c6Weight (j : ℕ) : ℤ := (1 - 2 * if 2 ∣ j then 1 else 0) * (1 - 3 * if 3 ∣ j then 1 else 0)
/-- General semiprime weight `c_{pq}(j) = (1 - p[p∣j])(1 - q[q∣j])`. -/
def cpqWeight (p q j : ℕ) : ℤ := (1 - (p : ℤ) * if p ∣ j then 1 else 0) * (1 - (q : ℤ) * if q ∣ j then 1 else 0)

private theorem dvd6_iff (j : ℕ) : 6 ∣ j ↔ 2 ∣ j ∧ 3 ∣ j :=
  ⟨fun h => ⟨dvd_trans ⟨3, rfl⟩ h, dvd_trans ⟨2, rfl⟩ h⟩, fun ⟨a, b⟩ => (by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd a b⟩
private theorem gcd6_cases (j : ℕ) : (Nat.gcd j 6 = 1 ↔ ¬ 2 ∣ j ∧ ¬ 3 ∣ j) ∧ (Nat.gcd j 6 = 2 ↔ 2 ∣ j ∧ ¬ 3 ∣ j) ∧
    (Nat.gcd j 6 = 3 ↔ ¬ 2 ∣ j ∧ 3 ∣ j) ∧ (Nat.gcd j 6 = 6 ↔ 2 ∣ j ∧ 3 ∣ j) := by
  have hdvd : Nat.gcd j 6 ∣ 6 := Nat.gcd_dvd_right j 6
  have h2 : 2 ∣ Nat.gcd j 6 ↔ 2 ∣ j := ⟨fun h => dvd_trans h (Nat.gcd_dvd_left j 6), fun h => Nat.dvd_gcd h ⟨3, rfl⟩⟩
  have h3 : 3 ∣ Nat.gcd j 6 ↔ 3 ∣ j := ⟨fun h => dvd_trans h (Nat.gcd_dvd_left j 6), fun h => Nat.dvd_gcd h ⟨2, rfl⟩⟩
  have hmem : Nat.gcd j 6 = 1 ∨ Nat.gcd j 6 = 2 ∨ Nat.gcd j 6 = 3 ∨ Nat.gcd j 6 = 6 := by
    have hle : Nat.gcd j 6 ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd; have hpos : 0 < Nat.gcd j 6 := Nat.gcd_pos_of_pos_right j (by norm_num)
    match hg : Nat.gcd j 6 with
    | 0 => exact absurd (hg ▸ hpos) (by norm_num) | 1 => exact Or.inl rfl | 2 => exact Or.inr (Or.inl rfl) | 3 => exact Or.inr (Or.inr (Or.inl rfl))
    | 4 | 5 => exact absurd (hg ▸ hdvd) (by norm_num) | 6 => exact Or.inr (Or.inr (Or.inr rfl)) | n + 7 => exact absurd (hg ▸ hle) (by linarith)
  rcases hmem with hg | hg | hg | hg <;> rw [hg] at h2 h3 ⊢ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp_all
private theorem divisors_prime_prod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : (p * q).divisors = {1, p, q, p * q} := by
  ext d; simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hd, _⟩ => ?_, fun h => by rcases h with h | h | h | h <;> rw [h] <;> exact ⟨by first | exact one_dvd _ | exact dvd_mul_right _ _ | exact dvd_mul_left _ _ | exact dvd_rfl, mul_ne_zero hp.ne_zero hq.ne_zero⟩⟩
  by_cases hpd : p ∣ d
  · obtain ⟨k, rfl⟩ := hpd; rcases (Nat.dvd_prime hq).mp ((mul_dvd_mul_iff_left hp.ne_zero).mp hd) with rfl | rfl; exact Or.inr (Or.inl (mul_one p)); exact Or.inr (Or.inr (Or.inr rfl))
  · rcases (Nat.dvd_prime hq).mp ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd) with h1 | hq1; exact Or.inl h1; exact Or.inr (Or.inr (Or.inl hq1))
private theorem sum_range_dvd_mul {p m : ℕ} (hp : 1 ≤ p) : (∑ r ∈ Finset.range (p * m), if p ∣ r then (1 : ℤ) else 0) = (m : ℤ) := by
  have hcard : ((Finset.range (p * m)).filter (p ∣ ·)).card = m := (Finset.card_bij (fun k _ => p * k)
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hp), dvd_mul_right p k⟩)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h) (fun r hr => by obtain ⟨hlt, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hr; exact ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left (hk ▸ Finset.mem_range.mp hlt)), hk.symm⟩)).symm.trans (Finset.card_range m)
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
private theorem mobiusZ_distinct_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : mobiusZ 1 = 1 ∧ mobiusZ p = -1 ∧ mobiusZ q = -1 ∧ mobiusZ (p * q) = 1 := by
  have hpf : (p * q).primeFactors = {p, q} := (by rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]; rfl)
  exact ⟨by simp [mobiusZ], by simp [mobiusZ, hp.ne_zero, hp.primeFactors], by simp [mobiusZ, hq.ne_zero, hq.primeFactors], by unfold mobiusZ; rw [hpf, Finset.prod_pair hne, Finset.card_pair hne]; simp [mul_ne_zero hp.ne_zero hq.ne_zero]⟩

/-- **1. General Semiprime `c_{pq}` Zero-Period & Zero-Drift Law** wired to `mobiusZ d * d` on `(p * q).divisors`. -/
theorem cpqWeight_zero_period_and_semiprime_drift {p q : ℕ} (hp0 : p ≠ 0) (hq0 : q ≠ 0) :
    ((1 : ℚ) - (p : ℚ) / (p : ℚ) - (q : ℚ) / (q : ℚ) + ((p * q : ℕ) : ℚ) / ((p * q : ℕ) : ℚ) = 0) ∧
    (Nat.Coprime p q → (∀ j : ℕ, cpqWeight p q j = 1 - (p : ℤ) * (if p ∣ j then 1 else 0) - (q : ℤ) * (if q ∣ j then 1 else 0) + ((p * q : ℕ) : ℤ) * (if p * q ∣ j then 1 else 0)) ∧ (∑ r ∈ Finset.range (p * q), cpqWeight p q r = 0)) ∧
    (p.Prime → q.Prime → p ≠ q → (∀ j : ℕ, cpqWeight p q j = ∑ d ∈ (p * q).divisors, if d ∣ j then mobiusZ d * (d : ℤ) else 0) ∧ (∑ d ∈ (p * q).divisors, ((mobiusZ d * (d : ℤ) : ℤ) : ℚ) / (d : ℚ) = 0)) := by
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0; have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hcop_part : Nat.Coprime p q → (∀ j : ℕ, cpqWeight p q j = 1 - (p : ℤ) * (if p ∣ j then 1 else 0) - (q : ℤ) * (if q ∣ j then 1 else 0) + ((p * q : ℕ) : ℤ) * (if p * q ∣ j then 1 else 0)) ∧ (∑ r ∈ Finset.range (p * q), cpqWeight p q r = 0) := fun hcop => by
    have hexp : ∀ j : ℕ, cpqWeight p q j = 1 - (p : ℤ) * (if p ∣ j then 1 else 0) - (q : ℤ) * (if q ∣ j then 1 else 0) + ((p * q : ℕ) : ℤ) * (if p * q ∣ j then 1 else 0) := fun j => by
      have hiff : p * q ∣ j ↔ p ∣ j ∧ q ∣ j := ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩, fun ⟨a, b⟩ => hcop.mul_dvd_of_dvd_of_dvd a b⟩
      unfold cpqWeight; by_cases hpj : p ∣ j <;> by_cases hqj : q ∣ j <;> simp only [hiff, hpj, hqj, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero, Nat.cast_mul] <;> ring
    refine ⟨hexp, ?_⟩; simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ _r ∈ Finset.range (p * q), (1 : ℤ)) = (p : ℤ) * (q : ℤ) := (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_mul])
    have hq_s : (∑ r ∈ Finset.range (p * q), if q ∣ r then (1 : ℤ) else 0) = (p : ℤ) := (by rw [mul_comm p q]; exact sum_range_dvd_mul (Nat.pos_of_ne_zero hq0))
    have hpq_s : (∑ r ∈ Finset.range (p * q), if p * q ∣ r then (1 : ℤ) else 0) = 1 := (by simpa using sum_range_dvd_mul (p := p * q) (m := 1) (Nat.mul_pos (Nat.pos_of_ne_zero hp0) (Nat.pos_of_ne_zero hq0)))
    rw [h1, sum_range_dvd_mul (m := q) (Nat.pos_of_ne_zero hp0), hq_s, hpq_s]; push_cast; ring
  refine ⟨by rw [div_self hpQ, div_self hqQ, div_self (Nat.cast_ne_zero.mpr (mul_ne_zero hp0 hq0))]; ring, hcop_part, fun hp hq hne => ?_⟩
  have hdiv := divisors_prime_prod hp hq; have hm := mobiusZ_distinct_primes hp hq hne
  have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm; have h1q : (1 : ℕ) ≠ q := hq.ne_one.symm; have h1pq : (1 : ℕ) ≠ p * q := (by nlinarith [hp.two_le, hq.two_le])
  have hppq : p ≠ p * q := (by nlinarith [hp.two_le, hq.two_le]); have hqpq : q ≠ p * q := (by nlinarith [hp.two_le, hq.two_le])
  have hsumZ : ∀ f : ℕ → ℤ, ∑ d ∈ (p * q).divisors, f d = f 1 + f p + f q + f (p * q) := fun f => by rw [hdiv, Finset.sum_insert (by simp [h1p, h1q, h1pq]), Finset.sum_insert (by simp [hne, hppq]), Finset.sum_insert (by simp [hqpq]), Finset.sum_singleton]; ring
  have hsumQ : ∀ f : ℕ → ℚ, ∑ d ∈ (p * q).divisors, f d = f 1 + f p + f q + f (p * q) := fun f => by rw [hdiv, Finset.sum_insert (by simp [h1p, h1q, h1pq]), Finset.sum_insert (by simp [hne, hppq]), Finset.sum_insert (by simp [hqpq]), Finset.sum_singleton]; ring
  exact ⟨fun j => by rw [hsumZ, (hcop_part ((Nat.coprime_primes hp hq).mpr hne)).1 j, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]; by_cases hpj : p ∣ j <;> by_cases hqj : q ∣ j <;> by_cases hpqj : p * q ∣ j <;> simp only [one_dvd, hpj, hqj, hpqj, ↓reduceIte, mul_one, mul_zero, neg_mul, one_mul, Nat.cast_one] <;> ring,
    by rw [hsumQ, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]; push_cast; rw [div_one, neg_mul, one_mul, neg_div, div_self hpQ, neg_mul, one_mul, neg_div, div_self hqQ, one_mul, div_self (mul_ne_zero hpQ hqQ)]; ring⟩

/-- **2. Zero-Drift Conductor-`6` Receiver (`B_6`):** exact class values, `mobiusZ` sum, zero period/drift & `2v - u = c_6`. -/
theorem c6Weight_gcd_values_and_zero_drift (j : ℕ) :
    c6Weight j = cpqWeight 2 3 j ∧ (Nat.gcd j 6 = 1 → c6Weight j = 1 ∧ -c6Weight j = -1) ∧ (Nat.gcd j 6 = 2 → c6Weight j = -1 ∧ -c6Weight j = 1) ∧
    (Nat.gcd j 6 = 3 → c6Weight j = -2 ∧ -c6Weight j = 2) ∧ (Nat.gcd j 6 = 6 → c6Weight j = 2 ∧ -c6Weight j = -2) ∧
    (c6Weight j = ∑ d ∈ (6 : ℕ).divisors, if d ∣ j then mobiusZ d * (d : ℤ) else 0) ∧ (∑ r ∈ Finset.range 6, c6Weight r = 0) ∧
    (∑ r ∈ Finset.range 6, (-c6Weight r) = 0) ∧ ((1 : ℚ) / 1 - 2 / 2 - 3 / 3 + 6 / 6 = 0) ∧
    (let u : ℚ := 1 - 2 * if 2 ∣ j then 1 else 0; let v : ℚ := (u + (c6Weight j : ℚ)) / 2; 2 * v - u = (c6Weight j : ℚ)) ∧
    (∀ U : ℕ, 6 ∣ U → ∑ d ∈ (6 : ℕ).divisors, ((mobiusZ d * (d : ℤ) : ℤ) : ℚ) * ((U / d : ℕ) : ℚ) = 0) := by
  have h23 := cpqWeight_zero_period_and_semiprime_drift (p := 2) (q := 3) (by norm_num) (by norm_num)
  have hpr := h23.2.2 (by norm_num) (by norm_num) (by norm_num); have hper : ∑ r ∈ Finset.range 6, c6Weight r = 0 := (h23.2.1 (by norm_num)).2
  obtain ⟨g1, g2, g3, g6⟩ := gcd6_cases j
  exact ⟨rfl, fun h => by obtain ⟨a, b⟩ := g1.mp h; unfold c6Weight; simp [a, b], fun h => by obtain ⟨a, b⟩ := g2.mp h; unfold c6Weight; simp [a, b],
    fun h => by obtain ⟨a, b⟩ := g3.mp h; unfold c6Weight; simp [a, b], fun h => by obtain ⟨a, b⟩ := g6.mp h; unfold c6Weight; simp [a, b],
    hpr.1 j, hper, by rw [Finset.sum_neg_distrib, hper, neg_zero], by norm_num, by dsimp only; ring, fun U hU => (divisible_anchor_floor_cancellation (by norm_num : 1 ≤ 6) hU _ hpr.2).1⟩

-- SECTION 2: LOG-FREE MULTIPLICATIVE CHEBYSHEV & FOUR-CLASS `B_6` BRIDGE

/-- **3. Four-Class `B_6` Linear Combination, Feasible Range, Carrier Sum & Period-`30` Crest Recovery:** -/
theorem four_class_B6_linear_and_carrier_identity {R : Type*} [CommRing R] (H₁ H₂ H₃ H₆ : R) (S : Finset ℕ) (w : ℕ → ℤ) (j : ℕ) :
    (let T₀ := H₁ + H₂ + H₃ + H₆; let X₂ := H₂ + H₆; let X₃ := H₃ + H₆; let X₆ := H₆; -T₀ + 2 * X₂ + 3 * X₃ - 6 * X₆ = H₂ + 2 * H₃ - H₁ - 2 * H₆) ∧
    (∀ h₁ h₂ h₃ h₆ : ℤ, 0 ≤ h₁ → 0 ≤ h₂ → 0 ≤ h₃ → 0 ≤ h₆ → max 0 ((h₂ + h₆) + (h₃ + h₆) - (h₁ + h₂ + h₃ + h₆)) ≤ h₆ ∧ h₆ ≤ min (h₂ + h₆) (h₃ + h₆)) ∧
    (let h1 := ∑ m ∈ S.filter (fun m => Nat.gcd m 6 = 1), w m; let h2 := ∑ m ∈ S.filter (fun m => Nat.gcd m 6 = 2), w m
     let h3 := ∑ m ∈ S.filter (fun m => Nat.gcd m 6 = 3), w m; let h6 := ∑ m ∈ S.filter (fun m => Nat.gcd m 6 = 6), w m
     let t0 := ∑ m ∈ S, w m; let x2 := ∑ m ∈ S.filter (2 ∣ ·), w m; let x3 := ∑ m ∈ S.filter (3 ∣ ·), w m; let x6 := ∑ m ∈ S.filter (6 ∣ ·), w m
     (∑ m ∈ S, (-c6Weight m) * w m = h2 + 2 * h3 - h1 - 2 * h6) ∧ (∑ m ∈ S, (-c6Weight m) * w m = -t0 + 2 * x2 + 3 * x3 - 6 * x6)) ∧
    ((1 : ℤ) - (if 2 ∣ j + 1 then 1 else 0) - (if 3 ∣ j + 1 then 1 else 0) - (if 5 ∣ j + 1 then 1 else 0) * (1 - if 6 ∣ j + 1 then 1 else 0) = crest30 (j + 1) - crest30 j) := by
  have hpt1 : ∀ m ∈ S, (-c6Weight m) * w m = (if Nat.gcd m 6 = 2 then w m else 0) + 2 * (if Nat.gcd m 6 = 3 then w m else 0) - (if Nat.gcd m 6 = 1 then w m else 0) - 2 * (if Nat.gcd m 6 = 6 then w m else 0) := fun m _ => by
    obtain ⟨g1, g2, g3, g6⟩ := gcd6_cases m; unfold c6Weight; by_cases a : 2 ∣ m <;> by_cases b : 3 ∣ m <;> simp only [g1, g2, g3, g6, a, b, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, sub_zero] <;> ring
  have hpt2 : ∀ m ∈ S, (-c6Weight m) * w m = -(w m) + 2 * (if 2 ∣ m then w m else 0) + 3 * (if 3 ∣ m then w m else 0) - 6 * (if 6 ∣ m then w m else 0) := fun m _ => by
    unfold c6Weight; simp only [dvd6_iff]; by_cases a : 2 ∣ m <;> by_cases b : 3 ∣ m <;> simp only [a, b, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, sub_zero] <;> ring
  have hcrest : (1 : ℤ) - (if 2 ∣ j + 1 then 1 else 0) - (if 3 ∣ j + 1 then 1 else 0) - (if 5 ∣ j + 1 then 1 else 0) * (1 - if 6 ∣ j + 1 then 1 else 0) = crest30 (j + 1) - crest30 j := by
    have hcop : Nat.Coprime (j + 1) 30 ↔ ¬ 2 ∣ j + 1 ∧ ¬ 3 ∣ j + 1 ∧ ¬ 5 ∣ j + 1 := (by rw [Nat.coprime_comm, show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, (by norm_num : Nat.Prime 2).coprime_iff_not_dvd, (by norm_num : Nat.Prime 3).coprime_iff_not_dvd, (by norm_num : Nat.Prime 5).coprime_iff_not_dvd])
    have h10 : 10 ∣ j + 1 ↔ 2 ∣ j + 1 ∧ 5 ∣ j + 1 := ⟨fun h => ⟨dvd_trans ⟨5, rfl⟩ h, dvd_trans ⟨2, rfl⟩ h⟩, fun ⟨a, b⟩ => (by norm_num : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd a b⟩
    have h15 : 15 ∣ j + 1 ↔ 3 ∣ j + 1 ∧ 5 ∣ j + 1 := ⟨fun h => ⟨dvd_trans ⟨5, rfl⟩ h, dvd_trans ⟨3, rfl⟩ h⟩, fun ⟨a, b⟩ => (by norm_num : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd a b⟩
    rw [(crest30_step_eq_coprime_sub_overlap j).2]; simp only [hcop, dvd6_iff, h10, h15]; by_cases a : 2 ∣ j + 1 <;> by_cases b : 3 ∣ j + 1 <;> by_cases c : 5 ∣ j + 1 <;> simp [a, b, c]
  exact ⟨by dsimp only; ring, fun _ _ _ _ a b c d => ⟨max_le d (by linarith), le_min (by linarith) (by linarith)⟩,
    ⟨by rw [Finset.sum_congr rfl hpt1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter],
     by rw [Finset.sum_congr rfl hpt2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]⟩, hcrest⟩

/-- **4. Log-Free Multiplicative Chebyshev Four-Class Excess (`P_2 P_3^2 ≥ 2^N P_1 P_6^2`):** -/
theorem logfree_multiplicative_chebyshev_four_class_excess {P₁ P₂ P₃ P₆ N : ℕ} (hP1 : 0 < P₁) (hP6 : 0 < P₆) (h : 2 ^ N * P₁ * P₆ ^ 2 ≤ P₂ * P₃ ^ 2) :
    (∀ k : ℕ, 2 ^ (k * N) * P₁ ^ k * (P₆ ^ k) ^ 2 ≤ P₂ ^ k * (P₃ ^ k) ^ 2) ∧
    (∀ c : ℕ, 2 ^ N * (c * P₁) * P₆ ^ 2 ≤ (c * P₂) * P₃ ^ 2 ∧ 2 ^ N * P₁ * (c * P₆) ^ 2 ≤ P₂ * (c * P₃) ^ 2) ∧
    (∀ Q₁ Q₂ Q₃ Q₆ M : ℕ, 2 ^ M * Q₁ * Q₆ ^ 2 ≤ Q₂ * Q₃ ^ 2 → 2 ^ (N + M) * (P₁ * Q₁) * (P₆ * Q₆) ^ 2 ≤ (P₂ * Q₂) * (P₃ * Q₃) ^ 2) ∧
    ((2 : ℚ) ^ N ≤ ((P₂ : ℚ) * (P₃ : ℚ) ^ 2) / ((P₁ : ℚ) * (P₆ : ℚ) ^ 2)) := by
  have hden : (0 : ℚ) < (P₁ : ℚ) * (P₆ : ℚ) ^ 2 := mul_pos (Nat.cast_pos.mpr hP1) (pow_pos (Nat.cast_pos.mpr hP6) 2)
  exact ⟨fun k => by rw [show 2 ^ (k * N) * P₁ ^ k * (P₆ ^ k) ^ 2 = (2 ^ N * P₁ * P₆ ^ 2) ^ k by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm N k, mul_comm 2 k], show P₂ ^ k * (P₃ ^ k) ^ 2 = (P₂ * P₃ ^ 2) ^ k by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]]; exact Nat.pow_le_pow_left h k,
    fun c => ⟨by simpa [mul_assoc, mul_left_comm] using Nat.mul_le_mul_left c h, by have := Nat.mul_le_mul_left (c ^ 2) h; nlinarith⟩,
    fun Q₁ Q₂ Q₃ Q₆ M hQ => by rw [show 2 ^ (N + M) * (P₁ * Q₁) * (P₆ * Q₆) ^ 2 = (2 ^ N * P₁ * P₆ ^ 2) * (2 ^ M * Q₁ * Q₆ ^ 2) by rw [pow_add]; ring, show (P₂ * Q₂) * (P₃ * Q₃) ^ 2 = (P₂ * P₃ ^ 2) * (Q₂ * Q₃ ^ 2) by ring]; exact Nat.mul_le_mul h hQ,
    by rw [le_div_iff₀ hden]; have hQ : ((2 ^ N * P₁ * P₆ ^ 2 : ℕ) : ℚ) ≤ ((P₂ * P₃ ^ 2 : ℕ) : ℚ) := (by exact_mod_cast h); push_cast at hQ; linarith⟩

-- SECTION 3: PURE SQUARED-RATIONAL SHARP `√2` DIRECT-ANCHOR ENERGY INEQUALITY

/-- Translated conductor-`6` phase sum `D(s) = ∑_{r : Fin 6} c_6(r + s) u(r)` (`WAVE_AND_RATCHET.md`). -/
def c6TranslateSum (u : Fin 6 → ℚ) (s : Fin 6) : ℚ := ∑ r : Fin 6, (c6Weight (r.val + s.val) : ℚ) * u r
/-- Exact congruence-collision translation energy `E(u) = 6∑U_6^2 - 3∑U_3^2 - 2∑U_2^2 + U_1^2`. -/
def c6CollisionEnergy (u : Fin 6 → ℚ) : ℚ :=
  6 * (∑ k : Fin 6, (u k) ^ 2) - 3 * ((u 0 + u 3) ^ 2 + (u 1 + u 4) ^ 2 + (u 2 + u 5) ^ 2) - 2 * ((u 0 + u 2 + u 4) ^ 2 + (u 1 + u 3 + u 5) ^ 2) + (∑ k : Fin 6, u k) ^ 2

/-- **5. Pure Squared-Rational Sharp `√2` Direct-Anchor Energy & Exact Sharpness Witness (`WAVE_AND_RATCHET.md`):** -/
theorem sharp_sqrt2_direct_anchor_coord_energy_and_sharpness (D₀ D₁ D₂ D₃ D₄ D₅ : ℚ) (h2 : D₂ = D₁ - D₀) (h3 : D₃ = -D₀) (h4 : D₄ = -D₁) (h5 : D₅ = -D₂) :
    let E := (D₀ ^ 2 + D₁ ^ 2 + D₂ ^ 2 + D₃ ^ 2 + D₄ ^ 2 + D₅ ^ 2) / 6
    E = (D₀ ^ 2 + D₁ ^ 2 + D₂ ^ 2) / 3 ∧ E = 2 * (D₀ ^ 2 - D₀ * D₁ + D₁ ^ 2) / 3 ∧ 2 * E - D₀ ^ 2 = (D₀ - 2 * D₁) ^ 2 / 3 ∧
    D₀ ^ 2 ≤ 2 * E ∧ D₁ ^ 2 ≤ 2 * E ∧ D₂ ^ 2 ≤ 2 * E ∧ D₃ ^ 2 ≤ 2 * E ∧ (D₀ ^ 2 = 2 * E ↔ D₀ = 2 * D₁) ∧
    (D₀ ^ 2 + D₁ ^ 2 + D₂ ^ 2 + D₃ ^ 2 = (5 : ℚ) / 2 * D₀ ^ 2 + 2 * (D₁ - D₀ / 2) ^ 2) ∧
    (∀ x : ℚ, let d₀ := x; let d₁ := x / 2; let d₂ := d₁ - d₀; let d₃ := -d₀; let d₄ := -d₁; let d₅ := -d₂; d₀ ^ 2 = 2 * ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 + d₄ ^ 2 + d₅ ^ 2) / 6)) := by
  subst h2 h3 h4 h5; exact ⟨by ring, by ring, by ring, by nlinarith [sq_nonneg (D₀ - 2 * D₁)], by nlinarith [sq_nonneg (2 * D₀ - D₁)],
    by nlinarith [sq_nonneg (D₀ + D₁)], by nlinarith [sq_nonneg (D₀ - 2 * D₁)], ⟨fun h => by nlinarith [sq_nonneg (D₀ - 2 * D₁)], fun h => by rw [h]; ring⟩, by ring, fun x => by dsimp only; ring⟩

/-- **6. Conductor-`6` Collision Energy, Cyclic Rotation Invariance, Direct-Anchor Transfer & `K = 6` Head `53/30`:** -/
theorem c6_collision_energy_identity_rotation_and_direct_anchor_transfer (u : Fin 6 → ℚ) :
    c6TranslateSum u 2 = c6TranslateSum u 1 - c6TranslateSum u 0 ∧ c6TranslateSum u 3 = -c6TranslateSum u 0 ∧ c6TranslateSum u 4 = -c6TranslateSum u 1 ∧ c6TranslateSum u 5 = -c6TranslateSum u 2 ∧
    c6CollisionEnergy u = (∑ s : Fin 6, (c6TranslateSum u s) ^ 2) / 6 ∧ c6CollisionEnergy (fun r => u (r + 1)) = c6CollisionEnergy u ∧ (c6TranslateSum u 0) ^ 2 ≤ 2 * c6CollisionEnergy u ∧
    (∀ x : ℚ, let ux : Fin 6 → ℚ := fun r => if r = 0 then x / 2 else 0; c6TranslateSum ux 0 = x ∧ (c6TranslateSum ux 0) ^ 2 = 2 * c6CollisionEnergy ux) ∧
    (∀ B_a B_b h_a h_b T_a T_b r : ℚ, B_a = h_a + T_a → B_b = h_b + T_b → T_b - T_a = -c6TranslateSum u 0 → 0 ≤ r → 2 * c6CollisionEnergy u ≤ r ^ 2 → B_a + h_b - h_a - r ≤ B_b) ∧
    (2 * ∑ j ∈ Finset.Icc 2 6, ((-c6Weight j : ℚ) / (j : ℚ)) = (53 : ℚ) / 30) := by
  have hD : c6TranslateSum u 0 = 2 * u 0 + u 1 - u 2 - 2 * u 3 - u 4 + u 5 ∧ c6TranslateSum u 1 = u 0 - u 1 - 2 * u 2 - u 3 + u 4 + 2 * u 5 ∧
      c6TranslateSum u 2 = -u 0 - 2 * u 1 - u 2 + u 3 + 2 * u 4 + u 5 ∧ c6TranslateSum u 3 = -2 * u 0 - u 1 + u 2 + 2 * u 3 + u 4 - u 5 ∧
      c6TranslateSum u 4 = -u 0 + u 1 + 2 * u 2 + u 3 - u 4 - 2 * u 5 ∧ c6TranslateSum u 5 = u 0 + 2 * u 1 + u 2 - u 3 - 2 * u 4 - u 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold c6TranslateSum; rw [Fin.sum_univ_six]; norm_num [c6Weight]; ring)
  have hE : c6CollisionEnergy u = (∑ s : Fin 6, (c6TranslateSum u s) ^ 2) / 6 := (by unfold c6CollisionEnergy; rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2]; ring)
  have hsq2 : (c6TranslateSum u 0) ^ 2 ≤ 2 * c6CollisionEnergy u := by
    have hc := sharp_sqrt2_direct_anchor_coord_energy_and_sharpness (c6TranslateSum u 0) (c6TranslateSum u 1) (c6TranslateSum u 2) (c6TranslateSum u 3) (c6TranslateSum u 4) (c6TranslateSum u 5) (by linarith [hD.1, hD.2.1, hD.2.2.1]) (by linarith [hD.1, hD.2.2.2.1]) (by linarith [hD.2.1, hD.2.2.2.2.1]) (by linarith [hD.2.2.1, hD.2.2.2.2.2])
    rw [hE, Fin.sum_univ_six]; exact hc.2.2.2.1
  have hhead : 2 * ∑ j ∈ Finset.Icc 2 6, ((-c6Weight j : ℚ) / (j : ℚ)) = (53 : ℚ) / 30 := by
    have hIcc : Finset.Icc 2 6 = {2, 3, 4, 5, 6} := (by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; match x with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp | n + 7 => exact ⟨fun ⟨_, h⟩ => absurd h (by linarith), fun h => by rcases h with h | h | h | h | h <;> linarith⟩)
    rw [hIcc, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]; norm_num [c6Weight]
  exact ⟨by linarith [hD.1, hD.2.1, hD.2.2.1], by linarith [hD.1, hD.2.2.2.1], by linarith [hD.2.1, hD.2.2.2.2.1], by linarith [hD.2.2.1, hD.2.2.2.2.2], hE,
    by unfold c6CollisionEnergy; rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]; simp only [Fin.reduceAdd]; ring, hsq2,
    fun x => ⟨by unfold c6TranslateSum; rw [Fin.sum_univ_six]; norm_num [c6Weight]; ring, by unfold c6TranslateSum c6CollisionEnergy; rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]; norm_num [c6Weight]; ring⟩,
    fun B_a B_b h_a h_b T_a T_b r hBa hBb hT hr hEr => by have hdiff : (T_b - T_a) ^ 2 ≤ r ^ 2 := (by rw [hT, neg_sq]; exact hsq2.trans hEr); nlinarith [sq_nonneg (T_b - T_a + r)], hhead⟩

-- SECTION 4: COMPLETE ALL-DEPTH BASE-12 SQUARE-ONE `4 → 8` LIFT (`|R_k| = 8` FOR ALL `k ≥ 2`)

/-- Base-12 depth-`k` square-one root carrier `R_k = {r < 12^k : r^2 ≡ 1 (mod 12^k)}`. -/
def base12SquareOneRoots (k : ℕ) : Finset ℕ := (Finset.range (12 ^ k)).filter (fun r => (r * r) % (12 ^ k) = 1)
private def sqOneRootsMod (m : ℕ) : Finset ℕ := (Finset.range m).filter (fun r => (r * r) % m = 1)

private theorem sqOneRootsMod_pow3 {k : ℕ} (hk : 1 ≤ k) : sqOneRootsMod (3 ^ k) = {1, 3 ^ k - 1} ∧ (sqOneRootsMod (3 ^ k)).card = 2 := by
  have h3k : 3 ≤ 3 ^ k := (pow_one 3).symm.le.trans (Nat.pow_le_pow_right (by norm_num) hk); have h1lt : 1 < 3 ^ k := (by linarith)
  have h1ne : (1 : ℕ) ≠ 3 ^ k - 1 := (by have := Nat.sub_add_cancel (by linarith : 1 ≤ 3 ^ k); linarith)
  have heq : sqOneRootsMod (3 ^ k) = {1, 3 ^ k - 1} := by
    ext r; simp only [sqOneRootsMod, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; refine ⟨fun ⟨hr, hsq⟩ => ?_, fun h => ?_⟩
    · cases r with
      | zero => simp at hsq
      | succ s =>
        have hdvd : 3 ^ k ∣ s * (s + 2) := Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' 1 (show s * (s + 2) + 1 ≡ 0 + 1 [MOD 3 ^ k] by rw [Nat.ModEq, show s * (s + 2) + 1 = (s + 1) * (s + 1) by ring, hsq, zero_add, Nat.mod_eq_of_lt h1lt]))
        by_cases h3s : 3 ∣ s
        · have hcop : Nat.Coprime (3 ^ k) (s + 2) := ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr fun (h : 3 ∣ s + 2) => absurd ((Nat.dvd_add_right h3s).mp h) (by norm_num)).pow_left k; exact Or.inl (by linarith [Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hdvd) (by linarith)])
        · have hcop : Nat.Coprime (3 ^ k) s := ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr h3s).pow_left k; exact Or.inr (Nat.eq_sub_of_add_eq (by linarith [Nat.le_of_dvd (Nat.succ_pos _) (hcop.dvd_of_dvd_mul_left hdvd)]))
    · rcases h with rfl | rfl
      · exact ⟨h1lt, by simp [Nat.mod_eq_of_lt h1lt]⟩
      · set t := 3 ^ k - 2; have h3t : 3 ^ k = t + 2 := (Nat.sub_add_cancel (by linarith : 2 ≤ 3 ^ k)).symm; rw [show 3 ^ k - 1 = t + 1 by rw [h3t]; rfl, h3t]; exact ⟨by linarith, by rw [show (t + 1) * (t + 1) = 1 + (t + 2) * t by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)]⟩
  exact ⟨heq, by rw [heq, Finset.card_pair h1ne]⟩

private theorem sqOneRootsMod_pow4 {m : ℕ} : let q := 2 ^ (2 * m + 2); sqOneRootsMod (4 ^ (m + 2)) = {1, 2 * q - 1, 2 * q + 1, 4 * q - 1} ∧ (sqOneRootsMod (4 ^ (m + 2))).card = 4 := by
  intro q; have h4q : 4 ^ (m + 2) = 4 * q := (by dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf)
  have hq4 : 4 ≤ q := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by linarith : 2 ≤ 2 * m + 2))
  have heq : sqOneRootsMod (4 ^ (m + 2)) = {1, 2 * q - 1, 2 * q + 1, 4 * q - 1} := by
    rw [h4q]; ext r; simp only [sqOneRootsMod, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; refine ⟨fun ⟨hr, hsq⟩ => ?_, fun h => ?_⟩
    · cases r with
      | zero => simp at hsq
      | succ s =>
        have hdvd4 : 4 * q ∣ s * (s + 2) := Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' 1 (show s * (s + 2) + 1 ≡ 0 + 1 [MOD 4 * q] by rw [Nat.ModEq, show s * (s + 2) + 1 = (s + 1) * (s + 1) by ring, hsq, zero_add, Nat.mod_eq_of_lt (by linarith)]))
        have h2s : 2 ∣ s := by by_contra hns; rcases (by norm_num : Nat.Prime 2).dvd_mul.mp (dvd_trans ⟨2 * q, by ring⟩ hdvd4) with h | h; exact hns h; exact hns ((Nat.dvd_add_left (dvd_refl 2)).mp h)
        obtain ⟨a, rfl⟩ := h2s; have hdvdq : q ∣ a * (a + 1) := (mul_dvd_mul_iff_left (by norm_num : 4 ≠ 0)).mp (by simpa only [show 2 * a * (2 * a + 2) = 4 * (a * (a + 1)) by ring] using hdvd4)
        by_cases h2a : 2 ∣ a
        · have hcop : Nat.Coprime q (a + 1) := ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr fun (h : 2 ∣ a + 1) => absurd ((Nat.dvd_add_right h2a).mp h) (by norm_num)).pow_left _
          obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right hdvdq; have ht2 : t < 2 := (by nlinarith)
          match t with | 0 => exact Or.inl (by linarith) | 1 => exact Or.inr (Or.inr (Or.inl (by linarith))) | n + 2 => exact absurd ht2 (by linarith)
        · have hcop : Nat.Coprime q a := ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h2a).pow_left _
          obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left hdvdq; have ht1 : 1 ≤ t := (by nlinarith); have ht2 : t ≤ 2 := (by nlinarith)
          match t with | 0 => exact absurd ht1 (by norm_num) | 1 => exact Or.inr (Or.inl (Nat.eq_sub_of_add_eq (by linarith))) | 2 => exact Or.inr (Or.inr (Or.inr (Nat.eq_sub_of_add_eq (by linarith)))) | n + 3 => exact absurd ht2 (by linarith)
    · set t := q - 4; have hqt : q = t + 4 := (Nat.sub_add_cancel hq4).symm
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨by linarith, by simp [Nat.mod_eq_of_lt (by linarith : 1 < 4 * q)]⟩
      · rw [show 2 * q - 1 = 2 * t + 7 from Nat.sub_eq_of_eq_add (by linarith), hqt]; exact ⟨by linarith, by rw [show (2 * t + 7) * (2 * t + 7) = 1 + 4 * (t + 4) * (t + 3) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)]⟩
      · exact ⟨by linarith, by rw [show (2 * q + 1) * (2 * q + 1) = 1 + 4 * q * (q + 1) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)]⟩
      · rw [show 4 * q - 1 = 4 * t + 15 from Nat.sub_eq_of_eq_add (by linarith), hqt]; exact ⟨by linarith, by rw [show (4 * t + 15) * (4 * t + 15) = 1 + 4 * (t + 4) * (4 * t + 14) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)]⟩
  have hs2 := Nat.sub_add_cancel (by linarith : 1 ≤ 2 * q); have hs4 := Nat.sub_add_cancel (by linarith : 1 ≤ 4 * q)
  exact ⟨heq, by rw [heq, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;> linarith), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> linarith), Finset.card_pair (by linarith)]⟩

private theorem sqOneRootsMod_crt_card {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (P : ℕ → Prop) [DecidablePred P] (Pa : ℕ → Prop) [DecidablePred Pa] (Pb : ℕ → Prop) [DecidablePred Pb] (hP : ∀ r : ℕ, P r ↔ Pa (r % a) ∧ Pb (r % b)) :
    ((sqOneRootsMod (a * b)).filter P).card = ((sqOneRootsMod a).filter Pa).card * ((sqOneRootsMod b).filter Pb).card := by
  rw [← Finset.card_product]; have hab : 1 < a * b := (by nlinarith)
  refine Finset.card_bij (fun r _ => (r % a, r % b)) (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ heq => ?_) (fun p hp => ?_)
  · obtain ⟨hsq, hPr⟩ := Finset.mem_filter.mp hr; obtain ⟨_, hmod⟩ := Finset.mem_filter.mp hsq
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (by linarith)), by rw [← Nat.mul_mod, ← Nat.mod_mul_right_mod (r * r) a b, hmod, Nat.mod_eq_of_lt (by linarith)]⟩, ((hP r).mp hPr).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (by linarith)), by rw [← Nat.mul_mod, ← Nat.mod_mul_left_mod (r * r) a b, hmod, Nat.mod_eq_of_lt (by linarith)]⟩, ((hP r).mp hPr).2⟩⟩
  · have hmeq : r₁ ≡ r₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1), Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1)] at hmeq; exact hmeq
  · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp; obtain ⟨h1s, hPa⟩ := Finset.mem_filter.mp h1; obtain ⟨h1lt, h1m⟩ := Finset.mem_filter.mp h1s; obtain ⟨h2s, hPb⟩ := Finset.mem_filter.mp h2; obtain ⟨h2lt, h2m⟩ := Finset.mem_filter.mp h2s
    let c := Nat.chineseRemainder hcop p.1 p.2; let x := c.val % (a * b)
    have hxa : x % a = p.1 := (by rw [Nat.mod_mul_right_mod]; exact Eq.trans c.property.1 (Nat.mod_eq_of_lt (Finset.mem_range.mp h1lt)))
    have hxb : x % b = p.2 := (by rw [Nat.mod_mul_left_mod]; exact Eq.trans c.property.2 (Nat.mod_eq_of_lt (Finset.mem_range.mp h2lt)))
    have hxsq : (x * x) % (a * b) = 1 := (by have hmb : x * x ≡ 1 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨by rw [Nat.ModEq, Nat.mul_mod, hxa, h1m, Nat.mod_eq_of_lt (by linarith)], by rw [Nat.ModEq, Nat.mul_mod, hxb, h2m, Nat.mod_eq_of_lt (by linarith)]⟩; rwa [Nat.ModEq, Nat.mod_eq_of_lt hab] at hmb)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by linarith)), hxsq⟩, (hP x).mpr ⟨hxa ▸ hPa, hxb ▸ hPb⟩⟩, Prod.ext hxa hxb⟩

private theorem pow3_lift_card {P3 b : ℕ} (hP3 : 3 ≤ P3) (hb : b ∈ ({1, P3 - 1} : Finset ℕ)) : (({1, 3 * P3 - 1} : Finset ℕ).filter (fun B => B % P3 = b)).card = 1 := by
  have hs := Nat.sub_add_cancel (by linarith : 1 ≤ P3); have hm1 : 1 % P3 = 1 := Nat.mod_eq_of_lt (by linarith)
  have hm2 : (3 * P3 - 1) % P3 = P3 - 1 := (by rw [show 3 * P3 - 1 = (P3 - 1) + P3 * 2 from Nat.sub_eq_of_eq_add (by linarith), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl
  · simp [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, show P3 - 1 ≠ 1 by linarith]
  · simp [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, show (1 : ℕ) ≠ P3 - 1 by linarith]

private theorem pow4_lift_card_and_parity {q a : ℕ} (hq : 4 ≤ q) (h2q : 2 ∣ q) (ha : a ∈ ({1, 2 * q - 1, 2 * q + 1, 4 * q - 1} : Finset ℕ)) :
    (({1, 8 * q - 1, 8 * q + 1, 16 * q - 1} : Finset ℕ).filter (fun A => A % (4 * q) = a)).card = if ((a * a - 1) / (4 * q)) % 2 = 0 then 2 else 0 := by
  have hs2 := Nat.sub_add_cancel (by linarith : 1 ≤ 2 * q); have hs4 := Nat.sub_add_cancel (by linarith : 1 ≤ 4 * q); have hs8 := Nat.sub_add_cancel (by linarith : 1 ≤ 8 * q); have hs16 := Nat.sub_add_cancel (by linarith : 1 ≤ 16 * q)
  have hm1 : 1 % (4 * q) = 1 := Nat.mod_eq_of_lt (by linarith); have hm8p : (8 * q + 1) % (4 * q) = 1 := (by rw [show 8 * q + 1 = 1 + (4 * q) * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)])
  have hm8m : (8 * q - 1) % (4 * q) = 4 * q - 1 := (by rw [show 8 * q - 1 = (4 * q - 1) + (4 * q) * 1 from Nat.sub_eq_of_eq_add (by linarith), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)])
  have hm16m : (16 * q - 1) % (4 * q) = 4 * q - 1 := (by rw [show 16 * q - 1 = (4 * q - 1) + (4 * q) * 3 from Nat.sub_eq_of_eq_add (by linarith), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by linarith)])
  obtain ⟨k2, hk2⟩ := h2q; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · simp [Finset.filter_insert, Finset.filter_singleton, hm1, hm8m, hm8p, hm16m, show (4 * q - 1 : ℕ) ≠ 1 by linarith]; exact Finset.card_pair (by linarith)
  · have hqpar : ((2 * q - 1) * (2 * q - 1) - 1) / (4 * q) = q - 1 := (by rw [show (2 * q - 1) * (2 * q - 1) - 1 = 4 * q * (q - 1) from Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (by linarith : 1 ≤ q); nlinarith), Nat.mul_div_right _ (by linarith)])
    have hodd : (q - 1) % 2 = 1 := (by rw [show q - 1 = 1 + 2 * (k2 - 1) from Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (by linarith : 1 ≤ k2); linarith), Nat.add_mul_mod_self_left])
    rw [hqpar, hodd]; simp [Finset.filter_insert, Finset.filter_singleton, hm1, hm8m, hm8p, hm16m, show (1 : ℕ) ≠ 2 * q - 1 by linarith, show (4 * q - 1 : ℕ) ≠ 2 * q - 1 by linarith]
  · have hqpar : ((2 * q + 1) * (2 * q + 1) - 1) / (4 * q) = q + 1 := (by rw [show (2 * q + 1) * (2 * q + 1) - 1 = 4 * q * (q + 1) from Nat.sub_eq_of_eq_add (by ring), Nat.mul_div_right _ (by linarith)])
    have hodd : (q + 1) % 2 = 1 := (by rw [hk2, show 2 * k2 + 1 = 1 + 2 * k2 by ring, Nat.add_mul_mod_self_left])
    rw [hqpar, hodd]; simp [Finset.filter_insert, Finset.filter_singleton, hm1, hm8m, hm8p, hm16m, show q ≠ 0 by linarith, show (4 * q - 1 : ℕ) ≠ 2 * q + 1 by linarith]
  · have hqpar : ((4 * q - 1) * (4 * q - 1) - 1) / (4 * q) = 4 * q - 2 := (by rw [show (4 * q - 1) * (4 * q - 1) - 1 = 4 * q * (4 * q - 2) from Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (by linarith : 2 ≤ 4 * q); nlinarith), Nat.mul_div_right _ (by linarith)])
    have hev : (4 * q - 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd ⟨2 * q - 1, by have := Nat.sub_add_cancel (by linarith : 2 ≤ 4 * q); linarith⟩
    rw [hqpar, hev]; simp [Finset.filter_insert, Finset.filter_singleton, hm1, hm8m, hm8p, hm16m, show (1 : ℕ) ≠ 4 * q - 1 by linarith]; exact Finset.card_pair (by linarith)

/-- **7. Base-12 Depth-`1` Square-One Carrier (`R_1 = {1, 5, 7, 11}`, Card `4`):** -/
theorem base12SquareOneRoots_depth1_eq_and_card : base12SquareOneRoots 1 = {1, 5, 7, 11} ∧ (base12SquareOneRoots 1).card = 4 := by
  have h4 : sqOneRootsMod 4 = {1, 3} := (by ext r; simp only [sqOneRootsMod, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; match r with | 0 | 1 | 2 | 3 => simp | n + 4 => exact ⟨fun ⟨h, _⟩ => absurd h (by linarith), fun h => by rcases h with h | h <;> linarith⟩)
  have hcard : (base12SquareOneRoots 1).card = 4 := by
    have hc := sqOneRootsMod_crt_card (a := 4) (b := 3) (by norm_num) (by norm_num) (by norm_num) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => by simp); simp only [Finset.filter_true] at hc
    rw [show base12SquareOneRoots 1 = sqOneRootsMod (4 * 3) from rfl, hc, h4, Finset.card_pair (by norm_num), show (sqOneRootsMod 3).card = 2 by simpa using (sqOneRootsMod_pow3 (k := 1) le_rfl).2]
  have hsub : ({1, 5, 7, 11} : Finset ℕ) ⊆ base12SquareOneRoots 1 := fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [base12SquareOneRoots, Finset.mem_filter, Finset.mem_range]; norm_num)
  exact ⟨(Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_pair (by norm_num)])).symm, hcard⟩

/-- **8. Complete All-Depth Base-12 Square-One `4 → 8` Lift (`|R_k| = 8` & Exact `2`-vs-`0` Lifting Dichotomy for ALL `k ≥ 2`):** -/
theorem base12SquareOneRoots_card_eq_eight_all_depth {k : ℕ} (hk : 2 ≤ k) :
    (base12SquareOneRoots k).card = 8 ∧ ∀ r ∈ base12SquareOneRoots k, ((base12SquareOneRoots (k + 1)).filter (fun R => R % (12 ^ k) = r)).card = if ((r * r - 1) / (12 ^ k)) % 2 = 0 then 2 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; have h12 : ∀ n : ℕ, 12 ^ n = 4 ^ n * 3 ^ n := fun n => by rw [← Nat.mul_pow]
  have hcop : ∀ n : ℕ, Nat.Coprime (4 ^ n) (3 ^ n) := fun n => (by norm_num : Nat.Coprime 4 3).pow n n
  have h4ge : ∀ n : ℕ, 1 ≤ n → 2 ≤ 4 ^ n := fun n hn => le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 4) hn)
  have h3ge : ∀ n : ℕ, 1 ≤ n → 2 ≤ 3 ^ n := fun n hn => le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 3) hn)
  have hcard : (base12SquareOneRoots (m + 2)).card = 8 := by
    have hc := sqOneRootsMod_crt_card (h4ge (m + 2) (by linarith)) (h3ge (m + 2) (by linarith)) (hcop (m + 2)) (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => by simp); simp only [Finset.filter_true] at hc
    rw [show base12SquareOneRoots (m + 2) = sqOneRootsMod (4 ^ (m + 2) * 3 ^ (m + 2)) by unfold base12SquareOneRoots sqOneRootsMod; rw [h12], hc, (sqOneRootsMod_pow4 (m := m)).2, (sqOneRootsMod_pow3 (k := m + 2) (by linarith)).2]
  refine ⟨hcard, fun r hr => ?_⟩; have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; have hrsq := (Finset.mem_filter.mp hr).2
  have hP : ∀ R : ℕ, R % (12 ^ (m + 2)) = r ↔ (R % 4 ^ (m + 3)) % 4 ^ (m + 2) = r % 4 ^ (m + 2) ∧ (R % 3 ^ (m + 3)) % 3 ^ (m + 2) = r % 3 ^ (m + 2) := fun R => by
    rw [Nat.mod_mod_of_dvd R (pow_dvd_pow 4 (by linarith)), Nat.mod_mod_of_dvd R (pow_dvd_pow 3 (by linarith))]
    have hiff := Nat.modEq_and_modEq_iff_modEq_mul (a := R) (b := r) (hcop (m + 2)); rw [← h12] at hiff; simp only [Nat.ModEq, Nat.mod_eq_of_lt hrlt] at hiff; exact hiff.symm
  have hlift := sqOneRootsMod_crt_card (h4ge (m + 3) (by linarith)) (h3ge (m + 3) (by linarith)) (hcop (m + 3)) (fun R => R % (12 ^ (m + 2)) = r) (fun A => A % 4 ^ (m + 2) = r % 4 ^ (m + 2)) (fun B => B % 3 ^ (m + 2) = r % 3 ^ (m + 2)) hP
  rw [show base12SquareOneRoots (m + 3) = sqOneRootsMod (4 ^ (m + 3) * 3 ^ (m + 3)) by unfold base12SquareOneRoots sqOneRootsMod; rw [h12], hlift]
  have hrb : r % 3 ^ (m + 2) ∈ sqOneRootsMod (3 ^ (m + 2)) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (pow_pos (by norm_num) _)), by rw [← Nat.mul_mod, ← Nat.mod_mul_left_mod (r * r) (4 ^ (m + 2)) (3 ^ (m + 2)), ← h12, hrsq, Nat.mod_eq_of_lt (by linarith [h3ge (m + 2) (by linarith)])]⟩
  have h3c : ((sqOneRootsMod (3 ^ (m + 3))).filter (fun B => B % 3 ^ (m + 2) = r % 3 ^ (m + 2))).card = 1 := (by rw [(sqOneRootsMod_pow3 (k := m + 3) (by linarith)).1, show 3 ^ (m + 3) = 3 * 3 ^ (m + 2) by rw [pow_succ, mul_comm]]; exact pow3_lift_card ((pow_one 3).symm.le.trans (Nat.pow_le_pow_right (by norm_num) (by linarith))) ((sqOneRootsMod_pow3 (k := m + 2) (by linarith)).1 ▸ hrb))
  rw [h3c, mul_one]; set q := 2 ^ (2 * m + 2); have h4eq : 4 ^ (m + 2) = 4 * q := (by dsimp only [q]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf)
  have hq4 : 4 ≤ q := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by linarith : 2 ≤ 2 * m + 2))
  have hra : r % 4 ^ (m + 2) ∈ sqOneRootsMod (4 ^ (m + 2)) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (pow_pos (by norm_num) _)), by rw [← Nat.mul_mod, ← Nat.mod_mul_right_mod (r * r) (4 ^ (m + 2)) (3 ^ (m + 2)), ← h12, hrsq, Nat.mod_eq_of_lt (by linarith [h4ge (m + 2) (by linarith)])]⟩
  have h4n := (sqOneRootsMod_pow4 (m := m + 1)).1; rw [show 2 ^ (2 * (m + 1) + 2) = 4 * q by dsimp only [q]; rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring, pow_add]; ring, show 2 * (4 * q) = 8 * q by ring, show 4 * (4 * q) = 16 * q by ring] at h4n
  have hpar : ((r * r - 1) / (12 ^ (m + 2))) % 2 = (((r % (4 * q)) * (r % (4 * q)) - 1) / (4 * q)) % 2 := by
    have h12dvd : 12 ^ (m + 2) ∣ r * r - 1 := Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' 1 (show (r * r - 1) + 1 ≡ 0 + 1 [MOD 12 ^ (m + 2)] by have hr1 : 1 ≤ r * r := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hrsq; norm_num at hrsq); rw [Nat.ModEq, Nat.sub_add_cancel hr1, hrsq, zero_add, Nat.mod_eq_of_lt (by rw [h12, h4eq]; nlinarith [h3ge (m + 2) (by linarith)])]))
    set Q := (r * r - 1) / (12 ^ (m + 2)); set a := r % (4 * q); set c := r / (4 * q); have hdm := Nat.div_add_mod r (4 * q)
    have hdiv4 : (r * r - 1) / (4 * q) = 3 ^ (m + 2) * Q := (by rw [← show 4 * q * (3 ^ (m + 2) * Q) = r * r - 1 by rw [← mul_assoc, ← h4eq, ← h12]; exact Nat.mul_div_cancel' h12dvd, Nat.mul_div_right _ (by linarith)])
    have hQmod : Q % 2 = ((r * r - 1) / (4 * q)) % 2 := (by rw [hdiv4, Nat.mul_mod, show (3 ^ (m + 2)) % 2 = 1 by rw [Nat.pow_mod]; norm_num, one_mul, Nat.mod_mod])
    have ha1 : 1 ≤ a * a := Nat.pos_of_ne_zero fun h0 => by have ha4 : a * a % (4 * q) = 1 := (by dsimp only [a]; rw [← h4eq]; exact (Finset.mem_filter.mp hra).2); rw [h0] at ha4; norm_num at ha4
    have hrr : r * r - 1 = (a * a - 1) + 4 * q * (4 * q * c ^ 2 + 2 * c * a) := (by rw [show r * r = a * a + 4 * q * (4 * q * c ^ 2 + 2 * c * a) by rw [← hdm]; ring, Nat.sub_add_comm ha1])
    have hev : (4 * q * c ^ 2 + 2 * c * a) % 2 = 0 := Nat.mod_eq_zero_of_dvd ⟨2 * q * c ^ 2 + c * a, by ring⟩
    rw [hQmod, hrr, Nat.add_mul_div_left _ _ (by linarith : 0 < 4 * q), Nat.add_mod, hev, add_zero, Nat.mod_mod]
  rw [h4n, h4eq, hpar]; exact pow4_lift_card_and_parity hq4 (dvd_pow_self 2 (by linarith)) (by rw [(sqOneRootsMod_pow4 (m := m)).1] at hra; rwa [h4eq] at hra)

/-- **9. Exact Mod-`144` Lifting Dichotomy (`{1, 17, 127, 143}` Continuing `2` Lifts vs. `{55, 71, 73, 89}` Terminating `0` Lifts):** -/
theorem base12SquareOneRoots_mod144_lifting_dichotomy :
    base12SquareOneRoots 2 = {1, 17, 55, 71, 73, 89, 127, 143} ∧ base12SquareOneRoots 3 = {1, 161, 703, 863, 865, 1025, 1567, 1727} ∧
    (∀ r ∈ ({1, 17, 127, 143} : Finset ℕ), r ∈ base12SquareOneRoots 2 ∧ ((r * r - 1) / 144) % 2 = 0 ∧ ((base12SquareOneRoots 3).filter (fun R => R % 144 = r)).card = 2) ∧
    (∀ r ∈ ({55, 71, 73, 89} : Finset ℕ), r ∈ base12SquareOneRoots 2 ∧ ((r * r - 1) / 144) % 2 = 1 ∧ ((base12SquareOneRoots 3).filter (fun R => R % 144 = r)).card = 0) := by
  have h2 := base12SquareOneRoots_card_eq_eight_all_depth (k := 2) le_rfl; have h3 := base12SquareOneRoots_card_eq_eight_all_depth (k := 3) (by norm_num)
  have hsub2 : ({1, 17, 55, 71, 73, 89, 127, 143} : Finset ℕ) ⊆ base12SquareOneRoots 2 := fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [base12SquareOneRoots, Finset.mem_filter, Finset.mem_range]; norm_num)
  have hsub3 : ({1, 161, 703, 863, 865, 1025, 1567, 1727} : Finset ℕ) ⊆ base12SquareOneRoots 3 := fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [base12SquareOneRoots, Finset.mem_filter, Finset.mem_range]; norm_num)
  have hc2 : ({1, 17, 55, 71, 73, 89, 127, 143} : Finset ℕ).card = 8 := by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_pair (by norm_num)]
  have hc3 : ({1, 161, 703, 863, 865, 1025, 1567, 1727} : Finset ℕ).card = 8 := by rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_pair (by norm_num)]
  have h144 : ∀ r ∈ base12SquareOneRoots 2, ((base12SquareOneRoots 3).filter (fun R => R % 144 = r)).card = if ((r * r - 1) / 144) % 2 = 0 then 2 else 0 := fun r hr => by simpa only [show (12 ^ 2 : ℕ) = 144 by norm_num, show (2 + 1 : ℕ) = 3 by norm_num] using h2.2 r hr
  refine ⟨(Finset.eq_of_subset_of_card_le hsub2 (by rw [h2.1, hc2])).symm, (Finset.eq_of_subset_of_card_le hsub3 (by rw [h3.1, hc3])).symm, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨hsub2 (by simp), by norm_num, (h144 _ (hsub2 (by simp))).trans (by norm_num)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨hsub2 (by simp), by norm_num, (h144 _ (hsub2 (by simp))).trans (by norm_num)⟩

-- SECTION 5: PURE-CRT `MOD 120` POWER-SLOT THEOREM

/-- **10. Pure-CRT `mod 120` Square Power-Slot Theorem:** every `a` coprime to `30` satisfies `a^2 % 120 ∈ {1, 49}`. -/
theorem coprime30_sq_mod120_eq_1_or_49 (a : ℕ) (hcop : Nat.Coprime a 30) : a ^ 2 % 120 = 1 ∨ a ^ 2 % 120 = 49 := by
  have hcop' : ¬ 2 ∣ a ∧ ¬ 3 ∣ a ∧ ¬ 5 ∣ a := (by rw [Nat.coprime_comm, show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, (by norm_num : Nat.Prime 2).coprime_iff_not_dvd, (by norm_num : Nat.Prime 3).coprime_iff_not_dvd, (by norm_num : Nat.Prime 5).coprime_iff_not_dvd] at hcop; exact hcop)
  have h8 : a ^ 2 ≡ 1 [MOD 8] := by
    have hlt := Nat.mod_lt a (by norm_num : 0 < 8); have hdm := Nat.div_add_mod a 8; have hsq : a ^ 2 ≡ (a % 8) ^ 2 [MOD 8] := (Nat.mod_modEq a 8).symm.pow 2
    match h : a % 8 with
    | 0 => exact absurd ⟨4 * (a / 8), by linarith⟩ hcop'.1 | 2 => exact absurd ⟨4 * (a / 8) + 1, by linarith⟩ hcop'.1 | 4 => exact absurd ⟨4 * (a / 8) + 2, by linarith⟩ hcop'.1 | 6 => exact absurd ⟨4 * (a / 8) + 3, by linarith⟩ hcop'.1
    | 1 | 3 | 5 | 7 => rw [h] at hsq; exact hsq.trans (by norm_num [Nat.ModEq]) | n + 8 => exact absurd (h ▸ hlt) (by linarith)
  have h3 : a ^ 2 ≡ 1 [MOD 3] := by
    have hlt := Nat.mod_lt a (by norm_num : 0 < 3); have hdm := Nat.div_add_mod a 3; have hsq : a ^ 2 ≡ (a % 3) ^ 2 [MOD 3] := (Nat.mod_modEq a 3).symm.pow 2
    match h : a % 3 with | 0 => exact absurd ⟨a / 3, by linarith⟩ hcop'.2.1 | 1 | 2 => rw [h] at hsq; exact hsq.trans (by norm_num [Nat.ModEq]) | n + 3 => exact absurd (h ▸ hlt) (by linarith)
  have h24 : a ^ 2 ≡ 1 [MOD 24] := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 8 3)).mp ⟨h8, h3⟩
  have hlt5 := Nat.mod_lt a (by norm_num : 0 < 5); have hdm5 := Nat.div_add_mod a 5; have hsq5 : a ^ 2 ≡ (a % 5) ^ 2 [MOD 5] := (Nat.mod_modEq a 5).symm.pow 2
  match h : a % 5 with
  | 0 => exact absurd ⟨a / 5, by linarith⟩ hcop'.2.2
  | 1 | 4 => rw [h] at hsq5; exact Or.inl (by simpa [Nat.ModEq] using (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 24 5)).mp ⟨h24, hsq5.trans (by norm_num [Nat.ModEq] : _ ≡ 1 [MOD 5])⟩)
  | 2 | 3 => rw [h] at hsq5; exact Or.inr (by simpa [Nat.ModEq] using (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 24 5)).mp ⟨h24.trans (by norm_num [Nat.ModEq] : 1 ≡ 49 [MOD 24]), hsq5.trans (by norm_num [Nat.ModEq] : _ ≡ 49 [MOD 5])⟩)
  | n + 5 => exact absurd (h ▸ hlt5) (by linarith)

/-- **11. Pure-CRT `mod 120` Fourth-Power Closure:** every `a` coprime to `30` satisfies `a^4 % 120 = 1`. -/
theorem coprime30_pow4_mod120_eq_1 (a : ℕ) (hcop : Nat.Coprime a 30) : a ^ 4 % 120 = 1 ∧ ∀ m : ℕ, a ^ (4 * m) % 120 = 1 := by
  have h4 : a ^ 4 % 120 = 1 := by
    have h4eq : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rcases coprime30_sq_mod120_eq_1_or_49 a hcop with h1 | h49
    · simpa [Nat.ModEq, h4eq] using (by simpa [Nat.ModEq] using h1 : a ^ 2 ≡ 1 [MOD 120]).pow 2
    · simpa [Nat.ModEq, h4eq] using ((by simpa [Nat.ModEq] using h49 : a ^ 2 ≡ 49 [MOD 120]).pow 2).trans (by norm_num [Nat.ModEq] : 49 ^ 2 ≡ 1 [MOD 120])
  exact ⟨h4, fun m => by rw [pow_mul, Nat.pow_mod, h4, one_pow]; norm_num⟩

-- SECTION 6: CLOSED PURE-`ℤ` RSC PULSE REGISTERS (`e = 3` ZEROING) & KURAMA TAIL 7 CAPSTONE BUNDLE

private theorem eDepthExec_prime_cube {p : ℕ} (hp : p.Prime) : eDepthExec (p ^ 3) p = 3 := by
  have hpos : 1 ≤ p ^ 3 := pow_pos hp.pos 3; obtain ⟨hdvd, hnot⟩ := eDepthExec_spec hpos hp.two_le
  exact le_antisymm (by by_contra hgt; exact absurd (Nat.le_of_dvd hpos (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hdvd)) (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (by norm_num))))
    (by by_contra hlt; exact hnot (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))))

/-- **12. Closed Pure-`ℤ` RSC Pulse Registers, Period-`2` Recurrence & Cube-Depth `e = 3` Zeroing (`CC-7` Wired):** -/
theorem rsc_pulse_registers_recurrence_and_cube_depth_zeroing {e E_max : ℕ} (hE : e ≤ 2 * E_max) :
    let D : ℕ → ℤ := fun k => if k ≤ e then 1 else 0
    (pulseLinReg D + 2 * pulseSqAmpReg E_max D + 3 * pulseCbReg E_max D = (e : ℤ)) ∧ (1 ≤ e → pulseLinReg D + pulseSqIndReg D + pulseCbReg E_max D = 1 + pulseSharedReg E_max D) ∧
    (2 ≤ e → e + 2 ≤ 2 * E_max → let D₂ : ℕ → ℤ := fun k => if k ≤ e + 2 then 1 else 0; pulseLinReg D₂ = 0 ∧ pulseCbReg E_max D₂ = pulseCbReg E_max D ∧ pulseSqAmpReg E_max D₂ = pulseSqAmpReg E_max D + 1 ∧ pulseSqIndReg D₂ = 1 ∧ pulseSharedReg E_max D₂ = pulseCbReg E_max D) ∧
    (2 ≤ E_max → let D₃ : ℕ → ℤ := fun k => if k ≤ 3 then 1 else 0; pulseLinReg D₃ = 0 ∧ pulseSqIndReg D₃ = 0 ∧ pulseSharedReg E_max D₃ = 0 ∧ pulseSqAmpReg E_max D₃ = 0 ∧ pulseCbReg E_max D₃ = 1) ∧
    (∀ (p : ℕ) (hp : p.Prime), 2 ≤ E_max →
      let n := p ^ 3; let hn : 1 ≤ n := pow_pos hp.pos 3; let Dp : ℕ → ℤ := fun k => b_pulse_z n (additiveRung p k)
      let T_6 := ∏ q ∈ primeDivisorSupport n, additiveRung q (sixthAtomQuotient n q).toNat; let D_5 := ∏ q ∈ primeDivisorSupport n, additiveRung q (eDepthExec n q % 6)
      let C_rsc := canonicalRSCOf hn; let A_sq := (ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C).1; let T := (ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C).2
      primeCubePred n ∧ eDepthExec n p = 3 ∧ pulseLinReg Dp = 0 ∧ pulseSqIndReg Dp = 0 ∧ pulseSharedReg E_max Dp = 0 ∧ pulseSqAmpReg E_max Dp = 0 ∧ pulseCbReg E_max Dp = 1 ∧ C_rsc.R * C_rsc.S ^ 2 * C_rsc.C ^ 3 = D_5 * T_6 ^ 6 ∧ A_sq * T ^ 2 = n) := by
  dsimp only; obtain ⟨hL, hJ, hK, hS, hA⟩ := cc5_pulse_registers_eq_natMin_registers hE
  refine ⟨by rw [hL, hA, hK]; exact_mod_cast (local_primeEx_reconstruct_and_exclusivity e).1, fun he1 => by rw [hL, hJ, hK, hS]; exact_mod_cast local_primeEx_source_balance he1, fun he2 hE2 => ?_, fun hEm2 => ?_, fun p hp hEm2 => ?_⟩
  · obtain ⟨hL2, hJ2, hK2, hS2, hA2⟩ := cc5_pulse_registers_eq_natMin_registers hE2; have hdiv : (e + 2) / 2 = e / 2 + 1 := Nat.add_div_right e (by norm_num); have hmod : (e + 2) % 2 = e % 2 := Nat.add_mod_right e 2
    have hq1 : 1 ≤ e / 2 := Nat.div_pos he2 (by norm_num); have hle : e % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt e (by norm_num))
    have hcb : cbExp (e + 2) = cbExp e := (by unfold cbExp Topologies.Domains.NaturalNumbers.natMin; rw [hmod, hdiv, show e % 2 - (e / 2 + 1) = 0 from Nat.sub_eq_zero_of_le (by linarith), show e % 2 - e / 2 = 0 from Nat.sub_eq_zero_of_le (by linarith), Nat.sub_zero])
    have hlin : linExp (e + 2) = 0 := (by unfold linExp; rw [hmod, hcb]; unfold cbExp Topologies.Domains.NaturalNumbers.natMin; rw [show e % 2 - e / 2 = 0 from Nat.sub_eq_zero_of_le (by linarith), Nat.sub_zero, Nat.sub_self])
    have hsq : sqExp (e + 2) = sqExp e + 1 := (by unfold sqExp; rw [hdiv, hcb]; refine Nat.sub_add_comm ?_; unfold cbExp Topologies.Domains.NaturalNumbers.natMin; rw [show e % 2 - e / 2 = 0 from Nat.sub_eq_zero_of_le (by linarith), Nat.sub_zero]; linarith)
    have hsqI : sqInd (e + 2) = 1 := (by unfold sqInd Topologies.Domains.NaturalNumbers.natMin; rw [hsq, show 1 - (sqExp e + 1) = 0 from Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le _)), Nat.sub_zero])
    have hsh : sharedInd (e + 2) = cbExp e := (by unfold sharedInd; rw [hsqI, hcb, one_mul])
    rw [hL2, hK2, hK, hA2, hA, hJ2, hS2, hlin, hcb, hsq, hsqI, hsh]; exact ⟨rfl, rfl, by push_cast; ring, rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := cc5_pulse_registers_eq_natMin_registers (e := 3) (E_max := E_max) (by linarith); rw [h1, h2, h3, h4, h5]; norm_num [linExp, sqInd, sharedInd, sqExp, cbExp, Topologies.Domains.NaturalNumbers.natMin]
  · have hn : 1 ≤ p ^ 3 := pow_pos hp.pos 3; have hed := eDepthExec_prime_cube hp
    obtain ⟨rL, rJ, rK, rS, rA, _, _, _, _, _, _, _, _, _⟩ := newtonian_atom_to_primeEx_f16_and_cc7_roundtrip (n := p ^ 3) (p := p) (E_max := E_max) (A := 1) hn hp.two_le (by linarith) le_rfl
    have hcc7 := cc7_absorber_universal_factorization_and_2357_capture hn; rw [hed] at rL rJ rK rS rA
    exact ⟨⟨p, hp, rfl⟩, hed, by rw [rL]; norm_num [linExp, cbExp, Topologies.Domains.NaturalNumbers.natMin], by rw [rJ]; norm_num [sqInd, sqExp, cbExp, Topologies.Domains.NaturalNumbers.natMin],
      by rw [rS]; norm_num [sharedInd, sqInd, sqExp, cbExp, Topologies.Domains.NaturalNumbers.natMin], by rw [rA]; norm_num [sqExp, cbExp, Topologies.Domains.NaturalNumbers.natMin],
      by rw [rK]; norm_num [cbExp, Topologies.Domains.NaturalNumbers.natMin], hcc7.2.1, hcc7.2.2.2.1⟩

/-- **13. Kurama Tail 7 Capstone Bundle (`27-M4a`):** unites zero-drift `c_6`/`c_{pq}`, log-free Chebyshev
    `P_2 P_3^2 ≥ 2^N P_1 P_6^2`, sharp `√2` direct-anchor energy, Base-12 `4 → 8` lift, `mod 120` CRT & `e = 3` RSC zeroing. -/
theorem kurama_tail7_logfree_zeroDrift_sqrt2_base12_mod120_rsc_bundle :
    (∑ r ∈ Finset.range 6, c6Weight r = 0 ∧ (1 : ℚ) / 1 - 2 / 2 - 3 / 3 + 6 / 6 = 0) ∧
    (∀ u : Fin 6 → ℚ, (c6TranslateSum u 0) ^ 2 ≤ 2 * c6CollisionEnergy u ∧ c6CollisionEnergy (fun r => u (r + 1)) = c6CollisionEnergy u) ∧
    ((base12SquareOneRoots 1).card = 4 ∧ ∀ k : ℕ, 2 ≤ k → (base12SquareOneRoots k).card = 8) ∧
    (∀ a : ℕ, Nat.Coprime a 30 → (a ^ 2 % 120 = 1 ∨ a ^ 2 % 120 = 49) ∧ a ^ 4 % 120 = 1) ∧
    (∀ p : ℕ, p.Prime → let Dp : ℕ → ℤ := fun k => b_pulse_z (p ^ 3) (additiveRung p k); pulseLinReg Dp = 0 ∧ pulseSqIndReg Dp = 0 ∧ pulseSharedReg 2 Dp = 0 ∧ pulseCbReg 2 Dp = 1) := by
  have h1 := c6Weight_gcd_values_and_zero_drift 1; have hrsc := rsc_pulse_registers_recurrence_and_cube_depth_zeroing (e := 3) (E_max := 2) (by norm_num)
  exact ⟨⟨h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1⟩, fun u => ⟨(c6_collision_energy_identity_rotation_and_direct_anchor_transfer u).2.2.2.2.2.2.1, (c6_collision_energy_identity_rotation_and_direct_anchor_transfer u).2.2.2.2.2.1⟩,
    ⟨base12SquareOneRoots_depth1_eq_and_card.2, fun _ hk => (base12SquareOneRoots_card_eq_eight_all_depth hk).1⟩,
    fun a h => ⟨coprime30_sq_mod120_eq_1_or_49 a h, (coprime30_pow4_mod120_eq_1 a h).1⟩,
    fun p hp => let h := hrsc.2.2.2.2 p hp le_rfl; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroDriftB6SharpSqrt2DirectAnchorAndBase12Bridge
