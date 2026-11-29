module

public import FlickerWaveform.EuclideanAnchorBridge
public import RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge
public import LimitsAndBounds.PrimeProgressionPnPlusOneRules
public import Goldbach.limits.PureNDyadicPrimeSupply
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

open scoped Classical BigOperators
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge

@[expose] public section

/-!
# `GRH14`: Compressed Simultaneous Anchor `L_B = lcm(1..B) = e^{ψ(B)}` Shared Bridge (`#151` ↔ `GRH8` ↔ `GRH11`)

`LAW-5`-clean (`< 900` lines, strictly quarantined inside `RiemannHypothesis/Research/`, zero
forbidden tactics/overrides) bridge backed directly by canonical `#151` (`EuclideanAnchorBridge.lcmAnchorNat`):
1. **`#151` / `F0342` / `F0351` Minimal LCM Anchor:**
   `lcmAnchor B = lcmAnchorNat B = lcm(1..B)` (OEIS `A003418`), `primorialAnchor B = ∏_{p ≤ B} p`,
   and simultaneous modular-signature & affine quotient ray (`f0351_simultaneous_signature_and_quotient_ray`).
2. **`GRH8` Exact 3-Way Even-Depth `ψ` Folding (`FiniteCutoffEvenDepthPsiFolding`):**
   Proves `Real.log (lcmAnchor B) = ∑_{1 ≤ n ≤ B} Λ(n) = Re (psiChi χ₁ B)`, lifts `GRH8`'s
   3-way folding directly into the **exact pure-`ℕ` multiplicative anchor factorization**
   `lcmAnchor B = primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B`, and
   quantifies the exact anchor compression factor `L_B / W_B`.
3. **`GRH11` Legendre Open-Shell Even-Depth Extinction (`LegendreCosetShearAndPsiBridge`):**
   Proves that on EVERY Legendre shell `(S^2, (S+1)^2)`, the `√`-factor `lcmAnchor (Nat.sqrt ·)`
   cancels identically (`= lcmAnchor S`), yielding the exact pure-`ℕ` shell-jump identity
   `lcmAnchor ((S+1)^2 - 1) = lcmAnchor (S^2) * (∏_{shell primes} p) * (∏_{shell odd powers ≥ 3} n.minFac)`
   and the sharp `lcmAnchor`-jump Legendre prime existence criterion!
-/

/-- Canonical minimal simultaneous anchor `L_B = lcm(1, 2, ..., B)` via `#151 EuclideanAnchorBridge`. -/
abbrev lcmAnchor : ℕ → ℕ := lcmAnchorNat

/-- Cumulative primorial anchor `W_N = ∏_{p ≤ N} p`. -/
def primorialAnchor (N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, p

theorem lcmAnchor_succ (B : ℕ) : lcmAnchor (B + 1) = Nat.lcm (lcmAnchor B) (B + 1) := rfl

theorem lcmAnchor_pos (B : ℕ) : 0 < lcmAnchor B := lcmAnchorNat_pos B

theorem dvd_lcmAnchor_of_le {k B : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) : k ∣ lcmAnchor B := by
  induction B with
  | zero => linarith
  | succ m ih =>
    by_cases heq : k = m + 1
    · rw [heq]; exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (Nat.le_of_lt_succ (lt_of_le_of_ne hkB heq))) (Nat.dvd_lcm_left _ _)

/-- **`F0351` Simultaneous Bounded Signature & Affine Quotient Ray (`1 ≤ k ≤ B`):** -/
theorem f0351_simultaneous_signature_and_quotient_ray (B N : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkB : k ≤ B) :
    let L := lcmAnchor B
    let Q := N / L
    let R := N % L
    N % k = R % k ∧ N / k = Q * (L / k) + R / k := by
  set L := lcmAnchor B
  have hkL : k ∣ L := dvd_lcmAnchor_of_le hk1 hkB
  have hL_eq : k * (L / k) = L := Nat.mul_div_cancel' hkL
  have hN_eq : N = (N / L) * L + N % L := by
    rw [mul_comm]; exact (Nat.div_add_mod N L).symm
  dsimp only
  constructor
  · exact (Nat.mod_mod_of_dvd N hkL).symm
  · have hrew : N = N % L + k * ((N / L) * (L / k)) := by
      calc N = (N / L) * (k * (L / k)) + N % L := by rw [hL_eq]; exact hN_eq
        _ = N % L + k * ((N / L) * (L / k)) := by ring
    conv_lhs => rw [hrew]
    rw [Nat.add_mul_div_left _ _ hk1, add_comm]

theorem f0342_lcmAnchor_no_jump_of_coprime_split {n u v : ℕ}
    (hu : 1 < u) (hv : 1 < v) (hcop : Nat.Coprime u v) (hprod : n + 1 = u * v) :
    lcmAnchor (n + 1) = lcmAnchor n := by
  have hu_le : u ≤ n := by nlinarith
  have hv_le : v ≤ n := by nlinarith
  have hdu : u ∣ lcmAnchor n := dvd_lcmAnchor_of_le (by linarith) hu_le
  have hdv : v ∣ lcmAnchor n := dvd_lcmAnchor_of_le (by linarith) hv_le
  have hduv : n + 1 ∣ lcmAnchor n := by rw [hprod]; exact hcop.mul_dvd_of_dvd_of_dvd hdu hdv
  rw [lcmAnchor_succ]
  exact Nat.lcm_eq_left hduv

theorem f0342_lcmAnchor_prime_power_jump {n p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hpow : n + 1 = p ^ a) :
    lcmAnchor (n + 1) = p * lcmAnchor n := by
  have hnot_dvd : ¬ p ^ a ∣ lcmAnchor n := by
    intro hdvd
    have haux : ∀ m ≤ n, ¬ p ^ a ∣ lcmAnchor m := by
      intro m hm
      induction m with
      | zero =>
        intro h1
        have hle1 : p ^ a ≤ 1 := Nat.le_of_dvd (by norm_num) h1
        have hge2 : 2 ≤ p ^ a := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
        linarith
      | succ r ih =>
        intro hd
        have hlt : r + 1 < p ^ a := by linarith [hm]
        have hnot_r1 : ¬ p ^ a ∣ r + 1 := fun h => not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos r) h) hlt
        have hnot_r : ¬ p ^ a ∣ lcmAnchor r := ih (Nat.le_of_succ_le hm)
        rw [lcmAnchor_succ] at hd
        have hr_ne : lcmAnchor r ≠ 0 := Nat.ne_of_gt (lcmAnchor_pos r)
        have hs_ne : r + 1 ≠ 0 := Nat.succ_ne_zero r
        set k₁ := (lcmAnchor r).factorization p
        set k₂ := (r + 1).factorization p
        have hk₁_lt : k₁ < a := by
          by_contra hge
          exact hnot_r ((hp.pow_dvd_iff_le_factorization hr_ne).mpr (Nat.le_of_not_lt hge))
        have hk₂_lt : k₂ < a := by
          by_contra hge
          exact hnot_r1 ((hp.pow_dvd_iff_le_factorization hs_ne).mpr (Nat.le_of_not_lt hge))
        have hmin_gcd : p ^ min k₁ k₂ ∣ Nat.gcd (lcmAnchor r) (r + 1) :=
          Nat.dvd_gcd
            (dvd_trans (Nat.pow_dvd_pow p (min_le_left k₁ k₂)) (Nat.ordProj_dvd (lcmAnchor r) p))
            (dvd_trans (Nat.pow_dvd_pow p (min_le_right k₁ k₂)) (Nat.ordProj_dvd (r + 1) p))
        have hprod_dvd : p ^ (min k₁ k₂ + a) ∣ lcmAnchor r * (r + 1) := by
          rw [pow_add, ← Nat.gcd_mul_lcm (lcmAnchor r) (r + 1)]
          exact Nat.mul_dvd_mul hmin_gcd hd
        have hle_sum : min k₁ k₂ + a ≤ (lcmAnchor r * (r + 1)).factorization p :=
          (hp.pow_dvd_iff_le_factorization (mul_ne_zero hr_ne hs_ne)).mp hprod_dvd
        rw [Nat.factorization_mul hr_ne hs_ne, Finsupp.add_apply] at hle_sum
        have hminmax : min k₁ k₂ + max k₁ k₂ = k₁ + k₂ := min_add_max k₁ k₂
        have hmax_lt : max k₁ k₂ < a := max_lt hk₁_lt hk₂_lt
        linarith
    exact haux n (le_refl n) hdvd
  have hprev_dvd : p ^ (a - 1) ∣ lcmAnchor n := by
    rcases Nat.eq_or_lt_of_le ha with ha1 | ha1
    · subst ha1; simp
    · have hlt : p ^ (a - 1) < p ^ a := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt (by linarith) Nat.zero_lt_one)
      exact dvd_lcmAnchor_of_le (pow_pos hp.pos _) (by linarith)
  have hpa_dvd : p ^ a ∣ p * lcmAnchor n := by
    have hmul : p ^ a = p * p ^ (a - 1) := by
      have ha_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
      conv_lhs => rw [ha_eq, pow_succ, mul_comm]
    rw [hmul]
    exact Nat.mul_dvd_mul_left p hprev_dvd
  rw [lcmAnchor_succ]
  apply Nat.dvd_antisymm
  · refine Nat.lcm_dvd (dvd_mul_left (lcmAnchor n) p) ?_
    rw [hpow]; exact hpa_dvd
  · rw [hpow]
    have hcop_gcd : Nat.gcd (lcmAnchor n) (p ^ a) = p ^ (a - 1) := by
      have hdiv_pa : Nat.gcd (lcmAnchor n) (p ^ a) ∣ p ^ a := Nat.gcd_dvd_right _ _
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdiv_pa
      rw [hk_eq]
      have hk_lt : k < a := by
        by_contra hge
        have hka : k = a := le_antisymm hk_le (Nat.le_of_not_lt hge)
        rw [hka] at hk_eq
        exact hnot_dvd (hk_eq ▸ Nat.gcd_dvd_left _ _)
      have hge_prev : a - 1 ≤ k := by
        have hprev_gcd : p ^ (a - 1) ∣ p ^ k := by
          rw [← hk_eq]
          exact Nat.dvd_gcd hprev_dvd (Nat.pow_dvd_pow p (Nat.sub_le a 1))
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hprev_gcd
      have hkeq : k = a - 1 := le_antisymm (Nat.le_sub_one_of_lt hk_lt) hge_prev
      rw [hkeq]
    have hpa_split : p ^ a = p ^ (a - 1) * p := by
      have ha_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
      conv_lhs => rw [ha_eq, pow_succ]
    have hmul_eq : p ^ (a - 1) * Nat.lcm (lcmAnchor n) (p ^ a) = p ^ (a - 1) * (lcmAnchor n * p) := by
      calc p ^ (a - 1) * Nat.lcm (lcmAnchor n) (p ^ a)
          = Nat.gcd (lcmAnchor n) (p ^ a) * Nat.lcm (lcmAnchor n) (p ^ a) := by rw [hcop_gcd]
        _ = lcmAnchor n * p ^ a := Nat.gcd_mul_lcm _ _
        _ = lcmAnchor n * (p ^ (a - 1) * p) := by rw [hpa_split]
        _ = p ^ (a - 1) * (lcmAnchor n * p) := by ring
    have hcancel : Nat.lcm (lcmAnchor n) (p ^ a) = lcmAnchor n * p :=
      mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hmul_eq
    rw [hcancel, mul_comm]

/-- Pure-`ℕ` odd-depth-`≥ 3` prime-power product `M_{odd ≥ 3}(B) = ∏_{1 ≤ n ≤ B, n = p^{2k+1}, k ≥ 1} p`. -/
noncomputable def oddGeThreePowAnchor (B : ℕ) : ℕ :=
  ∏ n ∈ (Finset.Icc 1 B).filter isOddPrimePowGeThree, n.minFac

private theorem primorialAnchor_pos (B : ℕ) : 0 < primorialAnchor B := by
  unfold primorialAnchor
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private theorem oddGeThreePowAnchor_pos (B : ℕ) : 0 < oddGeThreePowAnchor B := by
  unfold oddGeThreePowAnchor
  refine Finset.prod_pos fun n hn => ?_
  obtain ⟨p, k, hp, hk, _, rfl⟩ := (Finset.mem_filter.mp hn).2
  have h1 : 1 < p ^ k := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by linarith) p)
  exact (Nat.minFac_prime (by linarith)).pos

private theorem prime_pow_minFac_eq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).minFac = p := by
  have h1 : p ^ k ≠ 1 := by
    have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by linarith) p)
    linarith
  have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime h1
  exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))

private theorem principal_char1_eq_one (n : ℕ) :
    (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one]

/-- Helper: any integer `m ≥ 2` that is not a prime power splits into `u * v` with `1 < u, 1 < v, Coprime u v`. -/
private theorem exists_coprime_split_of_not_primePow {m : ℕ} (hm2 : 2 ≤ m) (hnp : ¬ IsPrimePow m) :
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ Nat.Coprime u v ∧ m = u * v := by
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by linarith)
  set k := m.factorization p
  have hk1 : 1 ≤ k := by
    have hd : p ∣ m := Nat.minFac_dvd m
    exact (hp.pow_dvd_iff_le_factorization (by linarith : m ≠ 0)).mp (show p ^ 1 ∣ m by simpa using hd)
  set u := p ^ k
  set v := m / u
  have hu_dvd : u ∣ m := Nat.ordProj_dvd m p
  have hmul : u * v = m := Nat.mul_div_cancel' hu_dvd
  have hu_gt1 : 1 < u := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by linarith) p)
  have hv_gt1 : 1 < v := by
    by_contra hle
    have hvle1 : v ≤ 1 := le_of_not_gt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvle1 with hv0 | hv1
    · rw [hv0, mul_zero] at hmul; linarith
    · rw [hv1, mul_one] at hmul
      exact hnp (hmul ▸ hp.isPrimePow.pow (by linarith))
  have hp_ndvd_v : ¬ p ∣ v := by
    intro hdv
    have hsucc : p ^ (k + 1) ∣ m := by
      rw [← hmul, pow_succ]
      exact Nat.mul_dvd_mul_left u hdv
    have := (hp.pow_dvd_iff_le_factorization (by linarith : m ≠ 0)).mp hsucc
    linarith
  have hcop : Nat.Coprime u v :=
    (hp.coprime_iff_not_dvd.mpr hp_ndvd_v).pow_left k
  exact ⟨u, v, hu_gt1, hv_gt1, hcop, hmul.symm⟩

-- ============================================================================
-- Section 1: Exact Chebyshev–LCM Identity `log (lcmAnchor B) = ψ(B)`
-- ============================================================================

/-- **`GRH14.1` (`F0342` Exact Chebyshev–LCM Identity):**
    For EVERY `B : ℕ`, `Real.log (lcmAnchor B : ℝ) = ∑_{1 ≤ n ≤ B} Λ(n)` identically! -/
theorem log_lcmAnchor_eq_sum_vonMangoldt (B : ℕ) :
    Real.log (lcmAnchor B : ℝ) = ∑ n ∈ Finset.Icc 1 B, ArithmeticFunction.vonMangoldt n := by
  induction B with
  | zero =>
    simp [lcmAnchor, lcmAnchorNat]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.succ_pos m, le_rfl⟩
        · exact ⟨h1, Nat.le_succ_of_le h2⟩
    have hnmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnmem, ← ih]
    by_cases hpp : IsPrimePow (m + 1)
    · rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, a, hp, ha_pos, hpow⟩ := hpp
      have hjump : lcmAnchor (m + 1) = p * lcmAnchor m :=
        f0342_lcmAnchor_prime_power_jump hp ha_pos hpow.symm
      have hvm : ArithmeticFunction.vonMangoldt (m + 1) = Real.log (p : ℝ) := by
        rw [← hpow, ArithmeticFunction.vonMangoldt_apply_pow (by linarith),
            ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hL_ne : (lcmAnchor m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lcmAnchor_pos m))
      rw [hjump, hvm, Nat.cast_mul, Real.log_mul hp_ne hL_ne]
    · have hvm : ArithmeticFunction.vonMangoldt (m + 1) = 0 := by
        simp [ArithmeticFunction.vonMangoldt_apply, hpp]
      rw [hvm, zero_add]
      by_cases hm0 : m = 0
      · subst hm0; simp [lcmAnchor, lcmAnchorNat, Nat.lcm_self]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        obtain ⟨u, v, hu, hv, hcop, hprod⟩ :=
          exists_coprime_split_of_not_primePow (by linarith : 2 ≤ m + 1) hpp
        rw [f0342_lcmAnchor_no_jump_of_coprime_split hu hv hcop hprod]

/-- Exact weld between `J1`'s `lcmAnchor B` and `GRH8`'s principal `psiChi`. -/
theorem log_lcmAnchor_eq_psiChi_principal (B : ℕ) :
    ((Real.log (lcmAnchor B : ℝ)) : ℂ) = psiChi (1 : DirichletCharacter ℂ 1) B := by
  rw [log_lcmAnchor_eq_sum_vonMangoldt B]
  unfold psiChi
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [principal_char1_eq_one, one_mul, singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1 n]

/-- Exact weld between `J1`'s `primorialAnchor B` and `GRH8`'s principal `thetaDepthOneChi`. -/
theorem log_primorialAnchor_eq_thetaChi_principal (B : ℕ) :
    ((Real.log (primorialAnchor B : ℝ)) : ℂ) = thetaDepthOneChi (1 : DirichletCharacter ℂ 1) B := by
  have hlog_prod : Real.log (primorialAnchor B : ℝ) =
      ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, Real.log (p : ℝ) := by
    have hset : (Finset.Icc 2 B).filter Nat.Prime = (Finset.Icc 1 B).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, hB⟩, hp⟩ => ⟨⟨hp.one_le, hB⟩, hp⟩,
             fun ⟨⟨_, hB⟩, hp⟩ => ⟨⟨hp.two_le, hB⟩, hp⟩⟩
    unfold primorialAnchor
    rw [hset, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog_prod]
  unfold thetaDepthOneChi
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [principal_char1_eq_one, one_mul]

/-- Exact weld between `oddGeThreePowAnchor B` and `GRH8`'s principal `oddDepthGeThreeChi`. -/
theorem log_oddGeThreePowAnchor_eq_oddDepthGeThree_principal (B : ℕ) :
    ((Real.log (oddGeThreePowAnchor B : ℝ)) : ℂ) =
      oddDepthGeThreeChi (1 : DirichletCharacter ℂ 1) B := by
  have hlog_prod : Real.log (oddGeThreePowAnchor B : ℝ) =
      ∑ n ∈ (Finset.Icc 1 B).filter isOddPrimePowGeThree,
        singleSourceVonMangoldtR n := by
    unfold oddGeThreePowAnchor
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨p, k, hp, hk, _, rfl⟩ := (Finset.mem_filter.mp hn).2
      rw [prime_pow_minFac_eq hp (by linarith),
          singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1,
          ArithmeticFunction.vonMangoldt_apply_pow (by linarith),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
    · intro n hn
      obtain ⟨p, k, hp, hk, _, rfl⟩ := (Finset.mem_filter.mp hn).2
      rw [prime_pow_minFac_eq hp (by linarith)]
      exact_mod_cast hp.ne_zero
  rw [hlog_prod]
  unfold oddDepthGeThreeChi
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [principal_char1_eq_one, one_mul]

-- ============================================================================
-- Section 2: Exact Pure-`ℕ` `GRH8` Multiplicative Folding of `L_B` & Compression
-- ============================================================================

/-- **`GRH14.2` Exact Pure-`ℕ` `GRH8` 3-Way Multiplicative Folding of `J1`'s Compressed Anchor `L_B`:**
    For EVERY `B : ℕ`:
    `lcmAnchor B = primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B`! -/
theorem lcmAnchor_exact_grh8_multiplicative_folding (B : ℕ) :
    lcmAnchor B = primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B := by
  have hfoldC := (psiChi_exact_three_way_even_depth_split (1 : DirichletCharacter ℂ 1) B).1
  have hchi_sq : ((1 : DirichletCharacter ℂ 1) ^ 2) = (1 : DirichletCharacter ℂ 1) := one_pow 2
  rw [hchi_sq, ← log_lcmAnchor_eq_psiChi_principal B,
      ← log_primorialAnchor_eq_thetaChi_principal B,
      ← log_lcmAnchor_eq_psiChi_principal (Nat.sqrt B),
      ← log_oddGeThreePowAnchor_eq_oddDepthGeThree_principal B] at hfoldC
  have hfoldR : Real.log (lcmAnchor B : ℝ) =
      Real.log (primorialAnchor B : ℝ) + Real.log (lcmAnchor (Nat.sqrt B) : ℝ) +
        Real.log (oddGeThreePowAnchor B : ℝ) := by
    have hre := congrArg Complex.re hfoldC
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    exact hre
  have hW_pos : (0 : ℝ) < (primorialAnchor B : ℝ) := by exact_mod_cast primorialAnchor_pos B
  have hLs_pos : (0 : ℝ) < (lcmAnchor (Nat.sqrt B) : ℝ) := by exact_mod_cast lcmAnchor_pos (Nat.sqrt B)
  have hM_pos : (0 : ℝ) < (oddGeThreePowAnchor B : ℝ) := by exact_mod_cast oddGeThreePowAnchor_pos B
  have hL_pos : (0 : ℝ) < (lcmAnchor B : ℝ) := by exact_mod_cast lcmAnchor_pos B
  have hlog_rhs : Real.log ((primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B : ℕ) : ℝ) =
      Real.log (primorialAnchor B : ℝ) + Real.log (lcmAnchor (Nat.sqrt B) : ℝ) +
        Real.log (oddGeThreePowAnchor B : ℝ) := by
    push_cast
    rw [Real.log_mul (ne_of_gt (mul_pos hW_pos hLs_pos)) (ne_of_gt hM_pos),
        Real.log_mul (ne_of_gt hW_pos) (ne_of_gt hLs_pos)]
  have hlog_eq : Real.log (lcmAnchor B : ℝ) =
      Real.log ((primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B : ℕ) : ℝ) :=
    hfoldR.trans hlog_rhs.symm
  have hrhs_pos : (0 : ℝ) < ((primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B : ℕ) : ℝ) := by
    push_cast; positivity
  have hreal_eq : (lcmAnchor B : ℝ) =
      ((primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B : ℕ) : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr hL_pos) (Set.mem_Ioi.mpr hrhs_pos) hlog_eq
  exact_mod_cast hreal_eq

/-- **`GRH14.3` Exact Anchor Compression Factor `L_B / W_B`:**
    `lcmAnchor B / primorialAnchor B = lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B`. -/
theorem lcmAnchor_div_primorial_eq_sqrt_mul_oddPow (B : ℕ) :
    lcmAnchor B / primorialAnchor B = lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B := by
  rw [lcmAnchor_exact_grh8_multiplicative_folding B, mul_assoc,
      Nat.mul_div_right _ (primorialAnchor_pos B)]

-- ============================================================================
-- Section 3: `J1` × `GRH11` Legendre Open-Shell Even-Depth Cancellation & Jump
-- ============================================================================

/-- **`GRH14.4` (`J1` × `GRH11` Legendre Shell Exact Even-Depth Cancellation & Anchor Jump Law):**
    On EVERY Legendre open shell `(S^2, (S+1)^2)` (`S ≥ 1`, `hi = (S+1)^2 - 1`):
    1. `Nat.sqrt hi = S = Nat.sqrt (S * S)`, so the square-root anchor `lcmAnchor (Nat.sqrt ·)`
       **cancels identically** across the shell!
    2. `lcmAnchor hi = lcmAnchor (S * S) * (∏_{shell primes} p) * (∏_{shell odd powers ≥ 3} n.minFac)`!
    3. **Sharp Anchor-Jump Legendre Criterion:** If `lcmAnchor (S * S) * (∏_{shell odd powers ≥ 3} n.minFac) < lcmAnchor hi`,
       then `(S^2, (S+1)^2)` strictly contains a prime `p`! -/
theorem lcmAnchor_legendre_shell_even_cancellation_and_jump (S : ℕ) :
    let hi := (S + 1) * (S + 1) - 1
    let P_shell := ∏ p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, p
    let M_shell := ∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac
    lcmAnchor (Nat.sqrt hi) = lcmAnchor S ∧
    lcmAnchor (Nat.sqrt (S * S)) = lcmAnchor S ∧
    lcmAnchor hi = lcmAnchor (S * S) * P_shell * M_shell ∧
    (lcmAnchor (S * S) * M_shell < lcmAnchor hi →
      ∃ p : ℕ, S * S < p ∧ p < (S + 1) * (S + 1) ∧ p.Prime) := by
  dsimp only
  set hi := (S + 1) * (S + 1) - 1
  set P_shell := ∏ p ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime, p
  set M_shell := ∏ n ∈ (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter isOddPrimePowGeThree, n.minFac
  have hhi_add : hi + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hsq_hi : Nat.sqrt hi = S := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by nlinarith))
    · exact Nat.le_sqrt.mpr (by nlinarith)
  have hsq_lo : Nat.sqrt (S * S) = S := Nat.sqrt_eq S
  have hsplit_Icc : Finset.Icc 1 hi = Finset.Icc 1 (S * S) ∪ Finset.Ioo (S * S) ((S + 1) * (S + 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : m ≤ S * S
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨Nat.lt_of_not_ge hle, by nlinarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
  have hdisj : Disjoint (Finset.Icc 1 (S * S)) (Finset.Ioo (S * S) ((S + 1) * (S + 1))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_Ioo.mp h2).1 (Finset.mem_Icc.mp h1).2
  have hprim_split : primorialAnchor hi = primorialAnchor (S * S) * P_shell := by
    have h12 : ∀ B : ℕ, primorialAnchor B = ∏ p ∈ (Finset.Icc 1 B).filter Nat.Prime, p := by
      intro B; unfold primorialAnchor; congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, hB⟩, hp⟩ => ⟨⟨hp.one_le, hB⟩, hp⟩, fun ⟨⟨_, hB⟩, hp⟩ => ⟨⟨hp.two_le, hB⟩, hp⟩⟩
    rw [h12 hi, h12 (S * S), hsplit_Icc, Finset.filter_union,
        Finset.prod_union (Finset.disjoint_filter_filter hdisj)]
  have hodd_split : oddGeThreePowAnchor hi = oddGeThreePowAnchor (S * S) * M_shell := by
    unfold oddGeThreePowAnchor
    rw [hsplit_Icc, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj)]
  have hjump : lcmAnchor hi = lcmAnchor (S * S) * P_shell * M_shell := by
    rw [lcmAnchor_exact_grh8_multiplicative_folding hi,
        lcmAnchor_exact_grh8_multiplicative_folding (S * S),
        hsq_hi, hsq_lo, hprim_split, hodd_split]
    ring
  refine ⟨by rw [hsq_hi], by rw [hsq_lo], hjump, ?_⟩
  intro hlt
  have hP_ne1 : P_shell ≠ 1 := by
    intro h1
    rw [hjump, h1, mul_one] at hlt
    exact lt_irrefl _ hlt
  have hne : ((Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime).Nonempty := by
    by_contra hemp
    have h0 : (Finset.Ioo (S * S) ((S + 1) * (S + 1))).filter Nat.Prime = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hemp
    exact hP_ne1 (by unfold P_shell; rw [h0, Finset.prod_empty])
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hioo, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hioo
  exact ⟨p, hlo, hhi, hpr⟩

/-- **`GRH14.5` Master `J1` × `GRH8` × `GRH11` Compressed-Anchor Simultaneous-Ray Unification:**
    Simultaneously packages `F0351` affine quotient ray anchoring, `log L_B = ψ(B)`,
    and exact `GRH8` multiplicative anchor folding for every `B, N` and `1 ≤ k ≤ B`. -/
theorem j1_compressed_anchor_ray_and_grh8_psi_unification (B N : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkB : k ≤ B) :
    let L := lcmAnchor B
    (N % k = (N % L) % k ∧ N / k = (N / L) * (L / k) + (N % L) / k) ∧
    Real.log (L : ℝ) = ∑ n ∈ Finset.Icc 1 B, ArithmeticFunction.vonMangoldt n ∧
    L = primorialAnchor B * lcmAnchor (Nat.sqrt B) * oddGeThreePowAnchor B :=
  ⟨f0351_simultaneous_signature_and_quotient_ray B N hk1 hkB,
   log_lcmAnchor_eq_sum_vonMangoldt B,
   lcmAnchor_exact_grh8_multiplicative_folding B⟩

-- ============================================================================
-- Section 4 (`GRH36`): Pure-`ℕ` Kummer `#073` + `GRH8` Folding & 30-Wheel
--                      Factorial Chebyshev Bounds (Strictly Beating `log 4 + 4`)
-- ============================================================================

/-- Kummer `#073` + `GRH8` explicit `ψ(B) / B` upper ratio `log 4 + log B / √B`. -/
noncomputable def kummerGrh8PsiRatio (B : ℕ) : ℝ := Real.log 4 + Real.log (B : ℝ) / Real.sqrt (B : ℝ)

/-- Native 30-wheel factorial constant `A_30 = (log 2)/2 + (log 3)/3 + (log 5)/5 - (log 30)/30 ≈ 0.92129`. -/
noncomputable def wheel30LowerCoeff : ℝ := Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

/-- Asymptotic 30-wheel Chebyshev upper constant `(6 / 5) * A_30 ≈ 1.10555`. -/
noncomputable def wheel30PsiCoeff : ℝ := (6 / 5 : ℝ) * wheel30LowerCoeff

/-- Closed-form 30-wheel factorial upper ratio on `ψ(n) / n` for all `n ≥ B`. -/
noncomputable def wheel30PsiRatio (B : ℕ) : ℝ := wheel30PsiCoeff + (5 * Real.log (B : ℝ) + 2) * (Real.log (B : ℝ) / Real.log 6 + 1) / (B : ℝ)

/-- Closed-form 30-wheel factorial lower ratio on `ψ(B) / B` (`max 0 (A_30 - (5 log B + 2)/B)`). -/
noncomputable def wheel30LowerRatio (B : ℕ) : ℝ := max 0 (wheel30LowerCoeff - (5 * Real.log (B : ℝ) + 2) / (B : ℝ))

/-- Exact 30-wheel factorial alternating sum `E_30(n) = T(n) - T(n/2) - T(n/3) - T(n/5) + T(n/30)`. -/
noncomputable def chebFact30Step (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - Real.log ((n / 2).factorial : ℝ) - Real.log ((n / 3).factorial : ℝ) - Real.log ((n / 5).factorial : ℝ) + Real.log ((n / 30).factorial : ℝ)

/-- Exact equality `Chebyshev.psi (n : ℝ) = Real.log (lcmAnchor n : ℝ)`. -/
theorem chebyshev_psi_eq_log_lcmAnchor (n : ℕ) :
    Chebyshev.psi (n : ℝ) = Real.log (lcmAnchor n : ℝ) := by
  have hvm0 : ArithmeticFunction.vonMangoldt 0 = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun ⟨p, k, hp, _, h⟩ =>
      absurd h (pow_ne_zero k hp.ne_zero)
  rw [log_lcmAnchor_eq_sum_vonMangoldt n, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    show Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) from by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), hvm0, zero_add]

/-- **Mathlib-Chebyshev-free pure-`ℕ` primorial bound `primorialAnchor B ≤ 4 ^ B` via `#073`/`#102`.** -/
theorem primorialAnchor_le_four_pow (B : ℕ) : primorialAnchor B ≤ 4 ^ B := by
  have heq : primorialAnchor B = PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo B := by
    unfold primorialAnchor PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
    congr 1; ext p; rw [Finset.mem_filter, Finset.mem_Icc,
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime]
    exact ⟨fun ⟨⟨_, hB⟩, hp⟩ => ⟨hB, hp⟩, fun ⟨hB, hp⟩ => ⟨⟨hp.two_le, hB⟩, hp⟩⟩
  rw [heq]; exact Goldbach.limits.PureNDyadicPrimeSupply.odd_primorial_le_four_pow B

private theorem dvd_lcmAnchor_of_primeFactors_bound {C B : ℕ} (hC : 0 < C)
    (hpb : ∀ q : ℕ, q.Prime → q ^ (C.factorization q) ≤ B) : C ∣ lcmAnchor B := by
  have hprod : (∏ q ∈ C.primeFactors, q ^ (C.factorization q)) = C :=
    (Nat.prod_factorization_eq_prod_primeFactors fun p e => p ^ e).symm.trans
      (Nat.prod_factorization_pow_eq_self hC.ne')
  rw [← hprod]
  have hind : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ^ (C.factorization q) ≤ B) →
      (∏ q ∈ S, q ^ (C.factorization q)) ∣ lcmAnchor B := fun S => by
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hS; have ha_i := hS a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime (a ^ (C.factorization a)) (∏ q ∈ s, q ^ (C.factorization q)) :=
        Nat.Coprime.prod_right fun q hq => ((Nat.coprime_primes ha_i.1 (hS q (Finset.mem_insert_of_mem hq)).1).mpr
          fun heq => ha (heq ▸ hq)).pow _ _
      rw [Finset.prod_insert ha]
      exact hcop.mul_dvd_of_dvd_of_dvd (dvd_lcmAnchor_of_le (Nat.one_le_pow _ _ ha_i.1.pos) ha_i.2)
        (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
  exact hind C.primeFactors fun q hq => ⟨Nat.prime_of_mem_primeFactors hq, hpb q (Nat.prime_of_mem_primeFactors hq)⟩

/-- **Pure-`ℕ` `#073` Kummer × `GRH8` 3-Way Anchor Bounds:** -/
theorem native_kummer_grh8_pureNat_lcmAnchor_bounds (B : ℕ) :
    (∀ n : ℕ, 1 ≤ n → Nat.choose (2 * n) n ∣ lcmAnchor (2 * n) ∧ 4 ^ n ≤ (2 * n + 1) * lcmAnchor (2 * n)) ∧
    oddGeThreePowAnchor B ^ 2 ≤ B ^ cubeRootPrimeCount B ∧
    cubeRootPrimeCount B ^ 3 ≤ B ∧
    lcmAnchor (Nat.sqrt B) ≤ (Nat.sqrt B) ^ (Nat.sqrt B) ∧
    lcmAnchor B ^ 2 ≤ (4 ^ B * (Nat.sqrt B) ^ (Nat.sqrt B)) ^ 2 * B ^ cubeRootPrimeCount B := by
  have hkum : ∀ n : ℕ, 1 ≤ n → Nat.choose (2 * n) n ∣ lcmAnchor (2 * n) ∧ 4 ^ n ≤ (2 * n + 1) * lcmAnchor (2 * n) := fun n hn1 => by
    set C := Nat.choose (2 * n) n; have hC_pos : 0 < C := Nat.choose_pos (by lia)
    have hC_dvd : C ∣ lcmAnchor (2 * n) := dvd_lcmAnchor_of_primeFactors_bound hC_pos fun q hq => by
      have hkq := (LimitsAndBounds.PrimeProgressionPnPlusOneRules.kummer_centralBinomial_bertrand_witness (q := q) hn1).1 hq
      have hsp := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hC_pos hq.two_le
      have hfl : C.factorization q ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec C q := by
        by_contra hgt; exact hsp.2 (dvd_trans (Nat.pow_dvd_pow q (Nat.lt_of_not_ge hgt))
          ((hq.pow_dvd_iff_le_factorization hC_pos.ne').mpr le_rfl))
      exact (Nat.pow_le_pow_right hq.pos hfl).trans hkq
    have h4 : 4 ^ n ≤ (2 * n + 1) * C := by
      rw [show 4 ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num, ← Nat.sum_range_choose (2 * n)]
      exact (Finset.sum_le_sum fun k _ => Nat.choose_le_middle k (2 * n)).trans_eq (by simp [C])
    exact ⟨hC_dvd, h4.trans (Nat.mul_le_mul_left (2 * n + 1) (Nat.le_of_dvd (lcmAnchor_pos (2 * n)) hC_dvd))⟩
  have hcbrt : cubeRootPrimeCount B ^ 3 ≤ B := by
    let P3 := (Finset.Icc 1 B).filter (fun p => p.Prime ∧ p ^ 3 ≤ B); unfold cubeRootPrimeCount; change P3.card ^ 3 ≤ B
    rcases P3.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Finset.card_empty]; norm_num
    · set m := P3.max' hne; have hm := Finset.mem_filter.mp (Finset.max'_mem P3 hne)
      have hsub : P3 ⊆ Finset.Icc 1 m := fun p hp => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1, Finset.le_max' P3 p hp⟩
      have hc : (Finset.Icc 1 m).card ≤ m := by rw [Nat.card_Icc]; lia
      exact (Nat.pow_le_pow_left ((Finset.card_le_card hsub).trans hc) 3).trans hm.2.2
  have hodd_sq : oddGeThreePowAnchor B ^ 2 ≤ B ^ cubeRootPrimeCount B := by
    rcases Nat.eq_zero_or_pos B with rfl | hB1
    · have hS0 : (Finset.Icc 1 0).filter isOddPrimePowGeThree = ∅ := Finset.filter_eq_empty_iff.mpr fun n hn => by have := Finset.mem_Icc.mp hn; lia
      have hP0 : (Finset.Icc 1 0).filter (fun p => p.Prime ∧ p ^ 3 ≤ 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun n hn => by have := Finset.mem_Icc.mp hn; lia
      unfold oddGeThreePowAnchor cubeRootPrimeCount; rw [hS0, hP0, Finset.prod_empty, Finset.card_empty]; norm_num
    · have h8 := (norm_oddDepthGeThreeChi_le_half_primeCount_cbrt_mul_log (1 : DirichletCharacter ℂ 1) hB1).1
      rw [← log_oddGeThreePowAnchor_eq_oddDepthGeThree_principal B, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast oddGeThreePowAnchor_pos B))] at h8
      have hlog_le : Real.log ((oddGeThreePowAnchor B ^ 2 : ℕ) : ℝ) ≤ Real.log ((B ^ cubeRootPrimeCount B : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]; linarith
      exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast pow_pos (oddGeThreePowAnchor_pos B) 2) (by exact_mod_cast pow_pos hB1 _)).mp hlog_le
  have hfac_pow : ∀ m : ℕ, m.factorial ≤ m ^ m := fun m => by induction m with | zero => simp | succ k ih => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
  have hlcm_fac : ∀ m : ℕ, lcmAnchor m ≤ m.factorial := fun m => Nat.le_of_dvd (Nat.factorial_pos m) <| by
    induction m with | zero => simp [lcmAnchor, lcmAnchorNat] | succ k ih => rw [lcmAnchor_succ, Nat.factorial_succ]; exact Nat.lcm_dvd (dvd_mul_of_dvd_right ih (k + 1)) (dvd_mul_right (k + 1) k.factorial)
  have hsqrt_le := (hlcm_fac (Nat.sqrt B)).trans (hfac_pow (Nat.sqrt B))
  have hfold_sq : lcmAnchor B ^ 2 ≤ (4 ^ B * (Nat.sqrt B) ^ (Nat.sqrt B)) ^ 2 * B ^ cubeRootPrimeCount B := by
    rw [lcmAnchor_exact_grh8_multiplicative_folding B, mul_pow]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (primorialAnchor_le_four_pow B) hsqrt_le) 2) hodd_sq
  exact ⟨hkum, hodd_sq, hcbrt, hsqrt_le, hfold_sq⟩

private theorem antitoneOn_log_div_sqrt_from_eight : AntitoneOn (fun x : ℝ => Real.log x / Real.sqrt x) (Set.Ici (8 : ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (8 : ℝ))
    (fun x hx => ((Real.continuousAt_log (by linarith [(Set.mem_Ici.mp hx : (8 : ℝ) ≤ x)])).div Real.continuous_sqrt.continuousAt
      (Real.sqrt_pos.mpr (by linarith [(Set.mem_Ici.mp hx : (8 : ℝ) ≤ x)])).ne').continuousWithinAt)
    (fun x hx => let hp : 0 < x := by linarith [(by simpa [interior_Ici] using hx : (8 : ℝ) < x)]
      ((Real.hasDerivAt_log hp.ne').div ((hasDerivAt_id x).sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne').hasDerivWithinAt)
    fun x hx => ?_
  have hx8 : (8 : ℝ) < x := by simpa [interior_Ici] using hx
  have hx_pos : 0 < x := by linarith
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog8 : 2 < Real.log x := (by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_gt_d9] : 2 < Real.log 8).trans_le (Real.log_le_log (by norm_num) hx8.le)
  have hfrac : x⁻¹ * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x)) = (2 - Real.log x) / (2 * Real.sqrt x) := by
    have hx0 := hx_pos.ne'; have hs0 := hs_pos.ne'; field_simp [hx0, hs0]; rw [Real.sq_sqrt hx_pos.le]; ring
  simp only [id_eq]; rw [show (x⁻¹ * Real.sqrt x - Real.log x * (1 / (2 * Real.sqrt x))) / Real.sqrt x ^ 2 = (2 - Real.log x) / (2 * Real.sqrt x) / Real.sqrt x ^ 2 by rw [hfrac]]
  exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sq_nonneg _)

/-- **`GRH36.1` (Native Kummer `#073` + `GRH8` Chebyshev Upper Bound on `log (lcmAnchor B)`):** -/
theorem log_lcmAnchor_kummer_grh8_upper_bound :
    (∀ B : ℕ, Real.log (primorialAnchor B : ℝ) ≤ Real.log 4 * (B : ℝ)) ∧
    (∀ B : ℕ, 1 ≤ B → Real.log (lcmAnchor B : ℝ) ≤ Real.log 4 * (B : ℝ) + Real.sqrt (B : ℝ) * Real.log (B : ℝ)) ∧
    (∀ B : ℕ, 1 ≤ B → Real.log (lcmAnchor B : ℝ) ≤ kummerGrh8PsiRatio B * (B : ℝ) ∧
      kummerGrh8PsiRatio B ≤ Real.log 4 + 1 ∧ kummerGrh8PsiRatio B < Real.log 4 + 4) ∧
    (∀ B n : ℕ, 8 ≤ B → B ≤ n → Real.log (lcmAnchor n : ℝ) ≤ kummerGrh8PsiRatio B * (n : ℝ)) := by
  have htheta : ∀ B : ℕ, Real.log (primorialAnchor B : ℝ) ≤ Real.log 4 * (B : ℝ) := fun B =>
    (Real.log_le_log (by exact_mod_cast primorialAnchor_pos B) (by exact_mod_cast primorialAnchor_le_four_pow B : (primorialAnchor B : ℝ) ≤ ((4 ^ B : ℕ) : ℝ))).trans_eq (by push_cast; rw [Real.log_pow]; ring)
  have hpsi : ∀ B : ℕ, 1 ≤ B → Real.log (lcmAnchor B : ℝ) ≤ Real.log 4 * (B : ℝ) + Real.sqrt (B : ℝ) * Real.log (B : ℝ) := fun B hB1 => by
    rcases eq_or_lt_of_le hB1 with rfl | hB2
    · simp [lcmAnchor, lcmAnchorNat]; positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    · have hd := (psiChi_sub_thetaDepthOneChi_sqrt_bound_and_grh_equiv (1 : DirichletCharacter ℂ 1)).1 B hB2
      rw [← log_lcmAnchor_eq_psiChi_principal B, ← log_primorialAnchor_eq_thetaChi_principal B, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
      linarith [(le_abs_self _).trans hd, htheta B]
  have hratio : ∀ B : ℕ, 1 ≤ B → Real.log (lcmAnchor B : ℝ) ≤ kummerGrh8PsiRatio B * (B : ℝ) ∧ kummerGrh8PsiRatio B ≤ Real.log 4 + 1 ∧ kummerGrh8PsiRatio B < Real.log 4 + 4 := fun B hB1 => by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hs_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hB_pos
    have hdiv : (B : ℝ) / Real.sqrt (B : ℝ) = Real.sqrt (B : ℝ) := (div_eq_iff hs_pos.ne').mpr (Real.mul_self_sqrt hB_pos.le).symm
    have hmul_eq : kummerGrh8PsiRatio B * (B : ℝ) = Real.log 4 * (B : ℝ) + Real.sqrt (B : ℝ) * Real.log (B : ℝ) := by
      unfold kummerGrh8PsiRatio
      calc _ = Real.log 4 * (B : ℝ) + Real.log (B : ℝ) * ((B : ℝ) / Real.sqrt (B : ℝ)) := by ring
        _ = _ := by rw [hdiv]; ring
    have hlog_sq : Real.log (B : ℝ) ≤ Real.sqrt (B : ℝ) := by have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (B : ℝ) / 2); rw [Real.log_div hs_pos.ne' (by norm_num), Real.log_sqrt hB_pos.le] at h1; linarith [Real.log_two_lt_d9]
    unfold kummerGrh8PsiRatio; exact ⟨(hpsi B hB1).trans_eq hmul_eq.symm, by linarith [(div_le_one hs_pos).mpr hlog_sq], by linarith [(div_le_one hs_pos).mpr hlog_sq]⟩
  refine ⟨htheta, hpsi, hratio, fun B n hB8 hBn => ?_⟩
  have hmono : kummerGrh8PsiRatio n ≤ kummerGrh8PsiRatio B := by unfold kummerGrh8PsiRatio; linarith [antitoneOn_log_div_sqrt_from_eight (Set.mem_Ici.mpr (by exact_mod_cast hB8 : (8 : ℝ) ≤ (B : ℝ))) (Set.mem_Ici.mpr (by exact_mod_cast (hB8.trans hBn) : (8 : ℝ) ≤ (n : ℝ))) (by exact_mod_cast hBn)]
  exact (hratio n (by lia)).1.trans (mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg n))

private def c30Z (t : ℕ) : ℤ := (t : ℤ) - ((t / 2 : ℕ) : ℤ) - ((t / 3 : ℕ) : ℤ) - ((t / 5 : ℕ) : ℤ) + ((t / 30 : ℕ) : ℤ)

private theorem c30Z_bounds (t : ℕ) : 0 ≤ c30Z t ∧ c30Z t ≤ 1 := by
  have h2 := Nat.div_add_mod t 2; have h3 := Nat.div_add_mod t 3; have h5 := Nat.div_add_mod t 5; have h30 := Nat.div_add_mod t 30
  have h2m : t % 2 < 2 := Nat.mod_lt t (by norm_num); have h3m : t % 3 < 3 := Nat.mod_lt t (by norm_num)
  have h5m : t % 5 < 5 := Nat.mod_lt t (by norm_num); have h30m : t % 30 < 30 := Nat.mod_lt t (by norm_num)
  unfold c30Z
  have hz : (30 : ℤ) * ((t : ℤ) - ((t / 2 : ℕ) : ℤ) - ((t / 3 : ℕ) : ℤ) - ((t / 5 : ℕ) : ℤ) + ((t / 30 : ℕ) : ℤ)) =
      30 * (t : ℤ) - 15 * (2 * ((t / 2 : ℕ) : ℤ)) - 10 * (3 * ((t / 3 : ℕ) : ℤ)) - 6 * (5 * ((t / 5 : ℕ) : ℤ)) + 30 * ((t / 30 : ℕ) : ℤ) := by ring
  lia

private theorem sum_log_Icc_eq_log_factorial : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) = Real.log (m.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), sum_log_Icc_eq_log_factorial k, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hk_ne, add_comm]

private theorem log_factorial_eq_sum_vm_div (n : ℕ) : Real.log (n.factorial : ℝ) = ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m * ((n / m : ℕ) : ℝ) := by
  rw [← sum_log_Icc_eq_log_factorial n]
  have hdiv : ∀ j ∈ Finset.Icc 1 n, Real.log (j : ℝ) = ∑ m ∈ Finset.Icc 1 n, if m ∣ j then ArithmeticFunction.vonMangoldt m else 0 := fun j hj => by
    have hj1 := (Finset.mem_Icc.mp hj).1; have hjn := (Finset.mem_Icc.mp hj).2; rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext m; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]; exact ⟨fun ⟨h, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hj1, (Nat.le_of_dvd hj1 h).trans hjn⟩, h⟩, fun ⟨_, h⟩ => ⟨h, by lia⟩⟩) fun _ _ => rfl
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm => ?_; have hm1 := (Finset.mem_Icc.mp hm).1
  have hcard : ((Finset.Icc 1 n).filter (fun j => m ∣ j)).card = n / m := by
    rw [show n / m = (Finset.Icc 1 (n / m)).card by rw [Nat.card_Icc]; lia]
    exact Finset.card_bij (fun j _ => j / m)
      (fun j hj => Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 (Finset.mem_filter.mp hj).2) hm1, Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2⟩)
      (fun a ha b hb hab => by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2, ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, hab])
      (fun t ht => ⟨m * t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 (Finset.mem_Icc.mp ht).1, mul_comm m t ▸ (Nat.le_div_iff_mul_le hm1).mp (Finset.mem_Icc.mp ht).2⟩, dvd_mul_right m t⟩, Nat.mul_div_right t hm1⟩)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

private theorem log_factorial_self_and_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (n.factorial : ℝ) ∧
      Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) + 1) ∧
    (∀ D : ℕ, 2 ≤ D →
      ((n : ℝ) / (D : ℝ)) * Real.log ((n : ℝ) / (D : ℝ)) - (n : ℝ) / (D : ℝ) - Real.log (n : ℝ) ≤ Real.log ((n / D).factorial : ℝ) ∧
      Real.log ((n / D).factorial : ℝ) ≤ ((n : ℝ) / (D : ℝ)) * Real.log ((n : ℝ) / (D : ℝ)) - (n : ℝ) / (D : ℝ) + Real.log (n : ℝ) + 1) := by
  let F : ℝ → ℝ := fun t => t * Real.log t - t
  have hFd : ∀ t : ℝ, 0 < t → HasDerivAt F (Real.log t) t := fun t ht =>
    (((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub (hasDerivAt_id t)).congr_deriv (by simp only [id_eq]; field_simp [ht.ne']; ring)
  have hFmono : MonotoneOn F (Set.Ici (1 : ℝ)) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
    (fun t ht => ((continuousAt_id.mul (Real.continuousAt_log (by linarith [(Set.mem_Ici.mp ht : (1 : ℝ) ≤ t)] : t ≠ 0))).sub continuousAt_id).continuousWithinAt)
    (fun t ht => (hFd t (by linarith [(by simpa [interior_Ici] using ht : (1 : ℝ) < t)])).hasDerivWithinAt)
    fun t ht => Real.log_nonneg (by simpa [interior_Ici] using ht : (1 : ℝ) < t).le
  have hstep : ∀ k : ℕ, 1 ≤ k → Real.log (k : ℝ) ≤ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) ∧ F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := fun k hk1 => by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    obtain ⟨c, ⟨hkc, hck⟩, hc⟩ := exists_hasDerivAt_eq_slope F (fun t => Real.log t) (by push_cast; linarith : (k : ℝ) < ((k + 1 : ℕ) : ℝ))
      (fun t ht => ((continuousAt_id.mul (Real.continuousAt_log (by linarith [ht.1, hk_r] : t ≠ 0))).sub continuousAt_id).continuousWithinAt)
      fun t ht => hFd t (by linarith [ht.1, hk_r])
    rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hc
    exact ⟨hc ▸ Real.log_le_log (by linarith) hkc.le, hc ▸ Real.log_le_log (by linarith) hck.le⟩
  have hm_bounds : ∀ m : ℕ, 1 ≤ m → F (m : ℝ) + 1 ≤ Real.log (m.factorial : ℝ) ∧ Real.log (m.factorial : ℝ) ≤ F (m : ℝ) + Real.log (m : ℝ) + 1 := fun m hm1 => by
    induction m, hm1 using Nat.le_induction with
    | base => simp [F]
    | succ k hk ih =>
      have ⟨hs_lo, hs_hi⟩ := hstep k hk
      have hk_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) hk_ne]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  refine ⟨by simpa [F] using hm_bounds n hn, fun D hD2 => ?_⟩
  have hD : 1 ≤ D := by lia
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  by_cases hDn : D ≤ n
  · set m := n / D
    have hm1 : 1 ≤ m := Nat.div_pos hDn hD
    have ⟨hlo, hup⟩ := hm_bounds m hm1
    have h1x : (1 : ℝ) ≤ (n : ℝ) / (D : ℝ) := (one_le_div hD_pos).mpr (by exact_mod_cast hDn)
    have hmx : (m : ℝ) ≤ (n : ℝ) / (D : ℝ) := (le_div_iff₀ hD_pos).mpr (by exact_mod_cast (mul_comm m D ▸ Nat.mul_div_le n D))
    have hFm_x := hFmono (Set.mem_Ici.mpr (by exact_mod_cast hm1)) (Set.mem_Ici.mpr h1x) hmx
    have hm1_le_n : m + 1 ≤ n := by have : m ≤ n / 2 := Nat.div_le_div_left hD2 (by norm_num); lia
    have hmod_m : m * D + n % D = n := by dsimp [m]; linarith [Nat.div_add_mod n D, mul_comm D (n / D)]
    have hn_lt : n < (m + 1) * D := by nlinarith [Nat.mod_lt n hD]
    have hx_le : (n : ℝ) / (D : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := (div_le_iff₀ hD_pos).mpr (by exact_mod_cast hn_lt.le)
    have hFx_m1 := hFmono (Set.mem_Ici.mpr h1x) (Set.mem_Ici.mpr (by exact_mod_cast (by lia : 1 ≤ m + 1))) hx_le
    have hlog_m_n := Real.log_le_log (by positivity : (0 : ℝ) < m) (by exact_mod_cast Nat.div_le_self n D : (m : ℝ) ≤ n)
    have hlog_m1 := Real.log_le_log (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) (by exact_mod_cast hm1_le_n : ((m + 1 : ℕ) : ℝ) ≤ n)
    exact ⟨by dsimp [F] at hlo hFx_m1; linarith [(hstep m hm1).2], by dsimp [F] at hup hFm_x; linarith⟩
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hDn), Nat.factorial_zero, Nat.cast_one, Real.log_one]
    set x : ℝ := (n : ℝ) / (D : ℝ); have hx_pos : 0 < x := by positivity
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx_pos); rw [one_div, Real.log_inv] at h1
    have hmul : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hx_pos.le
    rw [mul_sub, mul_inv_cancel₀ hx_pos.ne', mul_one] at hmul
    have hln := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)); have hx_neg := Real.log_neg hx_pos ((div_lt_one hD_pos).mpr (by exact_mod_cast Nat.lt_of_not_ge hDn))
    exact ⟨by nlinarith, by nlinarith⟩

private theorem antitoneOn_wheel30_err_from_eight : AntitoneOn (fun x : ℝ => (5 * Real.log x + 2) * (Real.log x / Real.log 6 + 1) / x) (Set.Ici (8 : ℝ)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (8 : ℝ))
    (fun x hx => let hp : 0 < x := by linarith [(Set.mem_Ici.mp hx : (8 : ℝ) ≤ x)]
      (((continuousAt_const.mul (Real.continuousAt_log hp.ne')).add continuousAt_const).mul
        (((Real.continuousAt_log hp.ne').div_const (Real.log 6)).add continuousAt_const) |>.div continuousAt_id hp.ne').continuousWithinAt)
    (fun x hx => let hl := Real.hasDerivAt_log (by linarith [(by simpa [interior_Ici] using hx : (8 : ℝ) < x)] : 0 < x).ne'
      (((HasDerivAt.const_mul 5 hl).add_const 2).mul ((hl.div_const (Real.log 6)).add_const 1) |>.div (hasDerivAt_id x)
        (by linarith [(by simpa [interior_Ici] using hx : (8 : ℝ) < x)] : 0 < x).ne').hasDerivWithinAt)
    fun x hx => ?_
  simp only [Pi.mul_apply, id_eq]
  have hx8 : (8 : ℝ) < x := by simpa [interior_Ici] using hx
  have hx_pos : 0 < x := by linarith
  have hlog6_eq : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog6_lo : (179 / 100 : ℝ) < Real.log 6 := by rw [hlog6_eq]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlog6_hi : Real.log 6 < (180 / 100 : ℝ) := by rw [hlog6_eq]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  set a : ℝ := 1 / Real.log 6; set u : ℝ := Real.log x
  have ha_lo : (1 / 2 : ℝ) < a := (lt_div_iff₀ (by linarith)).mpr (by linarith); have ha_hi : a < (3 / 5 : ℝ) := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hu_ge2 : (2 : ℝ) ≤ u := (by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_gt_d9] : 2 < Real.log 8).le.trans (Real.log_le_log (by norm_num) hx8.le)
  have hnum_eq : (5 * x⁻¹ * (u / Real.log 6 + 1) + (5 * u + 2) * (x⁻¹ / Real.log 6)) * x - (5 * u + 2) * (u / Real.log 6 + 1) * 1 =
      5 * (u * a + 1) + a * (5 * u + 2) - (5 * u + 2) * (u * a + 1) := by have hx0 := hx_pos.ne'; dsimp only [a]; field_simp [hx0]
  have hsq : 2 * u ≤ u ^ 2 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by rw [hnum_eq]; nlinarith) (sq_nonneg x)

/-- **`GRH36.2` (Native 30-Wheel Factorial Chebyshev Upper & Lower Bounds on `log L_B = ψ(B)`):** -/
theorem log_lcmAnchor_wheel30_factorial_bounds :
    ((0.92129 : ℝ) < wheel30LowerCoeff ∧ wheel30LowerCoeff < 0.92130 ∧ (1.10554 : ℝ) < wheel30PsiCoeff ∧ wheel30PsiCoeff < 1.10556) ∧
    (∀ n : ℕ, 1 ≤ n → wheel30LowerCoeff * (n : ℝ) - 5 * Real.log (n : ℝ) - 2 ≤ chebFact30Step n ∧ chebFact30Step n ≤ wheel30LowerCoeff * (n : ℝ) + 5 * Real.log (n : ℝ) + 2) ∧
    (∀ n : ℕ, Real.log (lcmAnchor n : ℝ) - Real.log (lcmAnchor (n / 6) : ℝ) ≤ chebFact30Step n ∧ chebFact30Step n ≤ Real.log (lcmAnchor n : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → wheel30LowerCoeff * (n : ℝ) - 5 * Real.log (n : ℝ) - 2 ≤ Real.log (lcmAnchor n : ℝ) ∧ Real.log (lcmAnchor n : ℝ) ≤ wheel30PsiCoeff * (n : ℝ) + (5 * Real.log (n : ℝ) + 2) * (Real.log (n : ℝ) / Real.log 6 + 1)) ∧
    (∀ B n : ℕ, 8 ≤ B → B ≤ n → Real.log (lcmAnchor n : ℝ) ≤ wheel30PsiRatio B * (n : ℝ) ∧ wheel30LowerRatio B * (B : ℝ) ≤ Real.log (lcmAnchor B : ℝ) ∧ wheel30LowerRatio B ≤ wheel30PsiRatio B ∧ wheel30PsiRatio B < Real.log 4 + 4) ∧
    (wheel30PsiRatio 27720 < 1.12 ∧ kummerGrh8PsiRatio 27720 < 1.45 ∧ wheel30PsiRatio 27720 < kummerGrh8PsiRatio 27720 ∧ kummerGrh8PsiRatio 27720 < Real.log 4 + 4) := by
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hcoeff : (0.92129 : ℝ) < wheel30LowerCoeff ∧ wheel30LowerCoeff < 0.92130 ∧ (1.10554 : ℝ) < wheel30PsiCoeff ∧ wheel30PsiCoeff < 1.10556 := by
    have hA : wheel30LowerCoeff = (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 := by unfold wheel30LowerCoeff; rw [hlog30]; ring
    unfold wheel30PsiCoeff; rw [hA]
    exact ⟨by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9], by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9],
      by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9], by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]⟩
  have hE_elem : ∀ n : ℕ, 1 ≤ n → wheel30LowerCoeff * (n : ℝ) - 5 * Real.log (n : ℝ) - 2 ≤ chebFact30Step n ∧ chebFact30Step n ≤ wheel30LowerCoeff * (n : ℝ) + 5 * Real.log (n : ℝ) + 2 := fun n hn1 => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
    have hbd := log_factorial_self_and_div_bounds hn1
    have h1 := hbd.1; have h2 := hbd.2 2 (by norm_num); have h3 := hbd.2 3 (by norm_num); have h5 := hbd.2 5 (by norm_num); have h30 := hbd.2 30 (by norm_num)
    push_cast at h2 h3 h5 h30
    have hmain : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - (((n : ℝ) / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2) -
        (((n : ℝ) / 3) * Real.log ((n : ℝ) / 3) - (n : ℝ) / 3) - (((n : ℝ) / 5) * Real.log ((n : ℝ) / 5) - (n : ℝ) / 5) +
        (((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30) = wheel30LowerCoeff * (n : ℝ) := by
      rw [Real.log_div hn_pos.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_div hn_pos.ne' (by norm_num : (3 : ℝ) ≠ 0),
        Real.log_div hn_pos.ne' (by norm_num : (5 : ℝ) ≠ 0), Real.log_div hn_pos.ne' (by norm_num : (30 : ℝ) ≠ 0)]; unfold wheel30LowerCoeff; ring
    unfold chebFact30Step; exact ⟨by linarith, by linarith⟩
  have hE_psi : ∀ n : ℕ, Real.log (lcmAnchor n : ℝ) - Real.log (lcmAnchor (n / 6) : ℝ) ≤ chebFact30Step n ∧ chebFact30Step n ≤ Real.log (lcmAnchor n : ℝ) := fun n => by
    have hpad : ∀ D : ℕ, 1 ≤ D → Real.log ((n / D).factorial : ℝ) = ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m * (((n / m) / D : ℕ) : ℝ) := fun D hD => by
      rw [log_factorial_eq_sum_vm_div (n / D), ← Finset.sum_subset (fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (Nat.div_le_self n D)⟩)
        fun m hm hno => by have hmod := Nat.div_add_mod n D; have hm1 := (Finset.mem_Icc.mp hm).1; have hlt : n / D < m := by by_contra hle; exact hno (Finset.mem_Icc.mpr ⟨hm1, Nat.le_of_not_lt hle⟩)
                           have hn_lt : n < m * D := by nlinarith [Nat.mod_lt n hD]
                           rw [Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hn_lt, Nat.cast_zero, mul_zero]]
      exact Finset.sum_congr rfl fun m _ => by rw [Nat.div_div_eq_div_mul, mul_comm D m, ← Nat.div_div_eq_div_mul]
    have hE_sum : chebFact30Step n = ∑ m ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt m * (c30Z (n / m) : ℝ) := by
      unfold chebFact30Step; rw [show Real.log (n.factorial : ℝ) = _ from by simpa using hpad 1 (by norm_num),
        hpad 2 (by norm_num), hpad 3 (by norm_num), hpad 5 (by norm_num), hpad 30 (by norm_num)]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by unfold c30Z; simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
    rw [hE_sum, log_lcmAnchor_eq_sum_vonMangoldt n, log_lcmAnchor_eq_sum_vonMangoldt (n / 6)]
    refine ⟨?_, Finset.sum_le_sum fun m _ => mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (by exact_mod_cast (c30Z_bounds (n / m)).2)⟩
    have hsub6 : Finset.Icc 1 (n / 6) ⊆ Finset.Icc 1 n := fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (Nat.div_le_self n 6)⟩
    rw [← Finset.sum_sdiff hsub6, add_sub_cancel_right, show Finset.Icc 1 n \ Finset.Icc 1 (n / 6) = (Finset.Icc 1 n).filter (fun m => n / 6 < m) from by
        ext m; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]; lia, Finset.sum_filter]
    refine Finset.sum_le_sum fun m hm => ?_; have hm1 := (Finset.mem_Icc.mp hm).1; have hmn := (Finset.mem_Icc.mp hm).2; split_ifs with hgt
    · have h6m : n < m * 6 := by have := Nat.div_add_mod n 6; have := Nat.mod_lt n (by norm_num : 0 < 6); nlinarith
      have h15 : 1 ≤ n / m ∧ n / m ≤ 5 := ⟨(Nat.le_div_iff_mul_le hm1).mpr (by lia), Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm1).mpr (mul_comm m 6 ▸ h6m))⟩
      have hc1 : c30Z (n / m) = 1 := by
        generalize ht : n / m = t; rw [ht] at h15; unfold c30Z
        rcases t with _ | _ | _ | _ | _ | _ | k <;> [lia; norm_num; norm_num; norm_num; norm_num; norm_num; lia]
      rw [hc1, Int.cast_one, mul_one]
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by exact_mod_cast (c30Z_bounds (n / m)).1)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hpsi_two : ∀ n : ℕ, 1 ≤ n → wheel30LowerCoeff * (n : ℝ) - 5 * Real.log (n : ℝ) - 2 ≤ Real.log (lcmAnchor n : ℝ) ∧
      Real.log (lcmAnchor n : ℝ) ≤ wheel30PsiCoeff * (n : ℝ) + (5 * Real.log (n : ℝ) + 2) * (Real.log (n : ℝ) / Real.log 6 + 1) := fun n hn1 => by
    refine ⟨(hE_elem n hn1).1.trans (hE_psi n).2, ?_⟩
    induction n using Nat.strongRecOn with
    | ind k ih =>
      by_cases hk6 : k < 6
      · have hstep := (hE_psi k).1; rw [Nat.div_eq_of_lt hk6, show lcmAnchor 0 = 1 by rfl, Nat.cast_one, Real.log_one, sub_zero] at hstep
        have he := hstep.trans (hE_elem k hn1).2; have hA_le : wheel30LowerCoeff * (k : ℝ) ≤ wheel30PsiCoeff * (k : ℝ) := by unfold wheel30PsiCoeff; nlinarith [hcoeff.1]
        nlinarith [Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ k), div_nonneg (Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ k)) hlog6_pos.le]
      · set m := k / 6; have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by lia); have hmk : m < k := Nat.div_lt_self hn1 (by norm_num); have ihm := ih m hmk hm1
        have hstep := (hE_psi k).1; have he := (hE_elem k hn1).2; have hm_div : (m : ℝ) ≤ (k : ℝ) / 6 := (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (mul_comm m 6 ▸ Nat.mul_div_le k 6))
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hn1
        have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)
        have hlk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ k)
        have h1 : Real.log (m : ℝ) ≤ Real.log ((k : ℝ) / 6) := Real.log_le_log hm_pos hm_div; rw [Real.log_div hk_pos.ne' (by norm_num)] at h1
        have hlog_m_sub : Real.log (m : ℝ) / Real.log 6 + 1 ≤ Real.log (k : ℝ) / Real.log 6 := by
          have hdiv6 := div_le_div_of_nonneg_right h1 hlog6_pos.le; rw [sub_div, div_self hlog6_pos.ne'] at hdiv6; linarith
        have herr : (5 * Real.log (m : ℝ) + 2) * (Real.log (m : ℝ) / Real.log 6 + 1) ≤ (5 * Real.log (k : ℝ) + 2) * (Real.log (k : ℝ) / Real.log 6) :=
          mul_le_mul (by linarith [Real.log_le_log hm_pos (by exact_mod_cast hmk.le : (m : ℝ) ≤ k)]) hlog_m_sub (by positivity) (by linarith)
        have hmain : wheel30LowerCoeff * (k : ℝ) + wheel30PsiCoeff * (m : ℝ) ≤ wheel30PsiCoeff * (k : ℝ) := by
          have hceq : wheel30LowerCoeff * (k : ℝ) + wheel30PsiCoeff * ((k : ℝ) / 6) = wheel30PsiCoeff * (k : ℝ) := by unfold wheel30PsiCoeff; ring
          linarith [mul_le_mul_of_nonneg_left hm_div (by linarith [hcoeff.2.2.1] : 0 ≤ wheel30PsiCoeff)]
        linarith
  have hlog6_gt : 179 < 100 * Real.log 6 := by rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlog4_gt : 138 < 100 * Real.log 4 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_gt_d9]
  have hsuf : ∀ B n : ℕ, 8 ≤ B → B ≤ n → Real.log (lcmAnchor n : ℝ) ≤ wheel30PsiRatio B * (n : ℝ) ∧ wheel30LowerRatio B * (B : ℝ) ≤ Real.log (lcmAnchor B : ℝ) ∧ wheel30LowerRatio B ≤ wheel30PsiRatio B ∧ wheel30PsiRatio B < Real.log 4 + 4 := fun B n hB8 hBn => by
    have hB1 : 1 ≤ B := le_trans (by norm_num) hB8; have hn1 : 1 ≤ n := hB1.trans hBn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hanti := antitoneOn_wheel30_err_from_eight (Set.mem_Ici.mpr (by exact_mod_cast hB8 : (8 : ℝ) ≤ (B : ℝ))) (Set.mem_Ici.mpr (by exact_mod_cast (hB8.trans hBn) : (8 : ℝ) ≤ (n : ℝ))) (by exact_mod_cast hBn)
    have hup_n : Real.log (lcmAnchor n : ℝ) ≤ wheel30PsiRatio B * (n : ℝ) := by unfold wheel30PsiRatio; nlinarith [(hpsi_two n hn1).2, (div_le_iff₀ hn_pos).mp hanti]
    have hlo_B : wheel30LowerRatio B * (B : ℝ) ≤ Real.log (lcmAnchor B : ℝ) := by
      unfold wheel30LowerRatio; rcases le_total (wheel30LowerCoeff - (5 * Real.log (B : ℝ) + 2) / (B : ℝ)) 0 with hneg | hpos
      · rw [max_eq_left hneg, zero_mul]; exact Real.log_nonneg (by exact_mod_cast lcmAnchor_pos B)
      · rw [max_eq_right hpos, sub_mul, div_mul_cancel₀ _ hB_pos.ne']; linarith [(hpsi_two B hB1).1]
    have hmono8 : wheel30PsiRatio B ≤ wheel30PsiRatio 8 := by unfold wheel30PsiRatio; linarith [antitoneOn_wheel30_err_from_eight (Set.mem_Ici.mpr (le_rfl : (8 : ℝ) ≤ 8)) (Set.mem_Ici.mpr (by exact_mod_cast hB8 : (8 : ℝ) ≤ (B : ℝ))) (by exact_mod_cast hB8)]
    have h8_lt : wheel30PsiRatio 8 < Real.log 4 + 4 := by
      unfold wheel30PsiRatio; rw [show ((8 : ℕ) : ℝ) = 8 by norm_num]
      have hlog8 : 100 * Real.log (8 : ℝ) < 208 := by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
      have hd8 : 2 * Real.log (8 : ℝ) / Real.log 6 < 3 := (div_lt_iff₀ hlog6_pos).mpr (by linarith)
      have h5_2 : 2 * (Real.log (8 : ℝ) / Real.log 6 + 1) ≤ 5 := by rw [mul_add, ← mul_div_assoc, mul_one]; linarith
      have hm := mul_le_mul (by linarith : 5 * Real.log (8 : ℝ) + 2 ≤ 13) h5_2 (by positivity) (by norm_num)
      have herr8 : 16 * ((5 * Real.log (8 : ℝ) + 2) * (Real.log (8 : ℝ) / Real.log 6 + 1) / 8) ≤ 65 := by
        calc _ = (5 * Real.log (8 : ℝ) + 2) * (2 * (Real.log (8 : ℝ) / Real.log 6 + 1)) := by ring
          _ ≤ 13 * 5 := hm
          _ = 65 := by norm_num
      have hpsi8 : 100000 * wheel30PsiCoeff < 110556 := by rw [show (110556 : ℝ) = 100000 * 1.10556 by norm_num]; linarith [hcoeff.2.2.2]
      linarith
    have hupB : Real.log (lcmAnchor B : ℝ) ≤ wheel30PsiRatio B * (B : ℝ) := by unfold wheel30PsiRatio; rw [add_mul, div_mul_cancel₀ _ hB_pos.ne']; exact (hpsi_two B hB1).2
    exact ⟨hup_n, hlo_B, le_of_mul_le_mul_right (hlo_B.trans hupB) hB_pos, lt_of_le_of_lt hmono8 h8_lt⟩
  have h27720 : wheel30PsiRatio 27720 < 1.12 ∧ kummerGrh8PsiRatio 27720 < 1.45 ∧ wheel30PsiRatio 27720 < kummerGrh8PsiRatio 27720 ∧ kummerGrh8PsiRatio 27720 < Real.log 4 + 4 := by
    have h27eq : ((27720 : ℕ) : ℝ) = 27720 := by norm_num
    have hlog27 : 5 * Real.log (27720 : ℝ) < 52 := by
      have hle : Real.log (27720 : ℝ) ≤ Real.log ((2 : ℝ) ^ (15 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Nat.cast_ofNat] at hle; linarith [Real.log_two_lt_d9]
    have hsqrt_gt : (166 : ℝ) < Real.sqrt (27720 : ℝ) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hlog4_lt : 10000 * Real.log 4 < 13863 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
    have hd27 : 100 * (Real.log (27720 : ℝ) / Real.log 6) < 582 := by have hmul := mul_le_mul_of_nonneg_left hlog6_gt.le (by norm_num : (0 : ℝ) ≤ 582); rw [← mul_div_assoc, div_lt_iff₀ hlog6_pos]; linarith
    have h682 : 100 * (Real.log (27720 : ℝ) / Real.log 6 + 1) ≤ 682 := by linarith
    have herr27 : 2772000 * ((5 * Real.log (27720 : ℝ) + 2) * (Real.log (27720 : ℝ) / Real.log 6 + 1) / 27720) ≤ 54 * 682 :=
      (by ring : 2772000 * ((5 * Real.log (27720 : ℝ) + 2) * (Real.log (27720 : ℝ) / Real.log 6 + 1) / 27720) = (5 * Real.log (27720 : ℝ) + 2) * (100 * (Real.log (27720 : ℝ) / Real.log 6 + 1))).trans_le
        (mul_le_mul (by linarith : 5 * Real.log (27720 : ℝ) + 2 ≤ 54) h682 (by positivity) (by norm_num))
    have hpsi_c : 100000 * wheel30PsiCoeff < 110556 := by rw [show (110556 : ℝ) = 100000 * 1.10556 by norm_num]; linarith [hcoeff.2.2.2]
    have hw30 : wheel30PsiRatio 27720 < 1.12 := by refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ 277200000); unfold wheel30PsiRatio; rw [h27eq, show (277200000 : ℝ) * 1.12 = 310464000 by norm_num]; linarith
    have hk8_d : 1000 * (Real.log (27720 : ℝ) / Real.sqrt (27720 : ℝ)) < 63 := by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
    have hk8 : kummerGrh8PsiRatio 27720 < 1.45 := by refine lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ 10000); unfold kummerGrh8PsiRatio; rw [h27eq, show (10000 : ℝ) * 1.45 = 14500 by norm_num]; linarith
    have hnn : 0 ≤ Real.log ((27720 : ℕ) : ℝ) / Real.sqrt ((27720 : ℕ) : ℝ) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)
    exact ⟨hw30, hk8, by unfold kummerGrh8PsiRatio; linarith, by linarith⟩
  exact ⟨hcoeff, hE_elem, hE_psi, hpsi_two, hsuf, h27720⟩

end

#print axioms lcmAnchor_succ
#print axioms lcmAnchor_pos
#print axioms dvd_lcmAnchor_of_le
#print axioms f0351_simultaneous_signature_and_quotient_ray
#print axioms f0342_lcmAnchor_no_jump_of_coprime_split
#print axioms f0342_lcmAnchor_prime_power_jump
#print axioms log_lcmAnchor_eq_sum_vonMangoldt
#print axioms log_lcmAnchor_eq_psiChi_principal
#print axioms log_primorialAnchor_eq_thetaChi_principal
#print axioms log_oddGeThreePowAnchor_eq_oddDepthGeThree_principal
#print axioms lcmAnchor_exact_grh8_multiplicative_folding
#print axioms lcmAnchor_div_primorial_eq_sqrt_mul_oddPow
#print axioms lcmAnchor_legendre_shell_even_cancellation_and_jump
#print axioms j1_compressed_anchor_ray_and_grh8_psi_unification
#print axioms chebyshev_psi_eq_log_lcmAnchor
#print axioms primorialAnchor_le_four_pow
#print axioms native_kummer_grh8_pureNat_lcmAnchor_bounds
#print axioms log_lcmAnchor_kummer_grh8_upper_bound
#print axioms log_lcmAnchor_wheel30_factorial_bounds

end ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
