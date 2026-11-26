import Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport
import RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

open scoped Classical BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge

/-!
# `GRH14`: Compressed Simultaneous Anchor `L_B = lcm(1..B) = e^{ψ(B)}` Shared Bridge (`J1` ↔ `GRH8` ↔ `GRH11`)

`LAW-5`-clean (`< 900` lines, strictly quarantined inside `RiemannHypothesis/Research/`, zero
forbidden tactics/overrides) bridge uniting:
1. **`J1` Compressed Anchor (`CompressedAnchorsAndReciprocityArchiveImport`):**
   `lcmAnchor B = lcm(1..B)` (OEIS `A003418`), `primorialAnchor B = ∏_{p ≤ B} p`, and simultaneous
   modular-signature & affine quotient ray (`f0351_simultaneous_signature_and_quotient_ray`).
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
    simp [lcmAnchor]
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
      · subst hm0; simp [lcmAnchor]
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

#print axioms log_lcmAnchor_eq_sum_vonMangoldt
#print axioms log_lcmAnchor_eq_psiChi_principal
#print axioms log_primorialAnchor_eq_thetaChi_principal
#print axioms log_oddGeThreePowAnchor_eq_oddDepthGeThree_principal
#print axioms lcmAnchor_exact_grh8_multiplicative_folding
#print axioms lcmAnchor_div_primorial_eq_sqrt_mul_oddPow
#print axioms lcmAnchor_legendre_shell_even_cancellation_and_jump
#print axioms j1_compressed_anchor_ray_and_grh8_psi_unification

end ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
