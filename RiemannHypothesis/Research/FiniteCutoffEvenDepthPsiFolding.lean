module

public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
public import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

open Complex Filter Set
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge

@[expose] public section

-- ============================================================================
-- SECTION 1: FINITE-CUTOFF CHARACTER SUMS `psiChi`, `thetaDepthOneChi`,
--            `oddDepthGeThreeChi` & EXACT 3-WAY EVEN-DEPTH FOLDING (`GRH8.1`)
-- ============================================================================

/-- Character-twisted finite-cutoff Chebyshev prime-power sum
    `ψ_χ(x) = ∑_{1 ≤ n ≤ x} χ(n) * singleSourceVonMangoldtR(n)` on `#119`/`#120`'s carrier. -/
noncomputable def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 x, χ (n : ZMod q) * (singleSourceVonMangoldtR n : ℂ)

/-- Depth-1 primary-prime character sum `ϑ_χ(x) = ∑_{p ≤ x, p prime} χ(p) log p`. -/
noncomputable def thetaDepthOneChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ)

/-- Predicate identifying odd prime powers of depth `≥ 3` (`n = p^k`, `p` prime, `k ≥ 3`, `k` odd). -/
def isOddPrimePowGeThree (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ k % 2 = 1 ∧ n = p ^ k

/-- Predicate identifying even prime powers (`n = p^{2m}`, `p` prime, `m ≥ 1`). -/
def isEvenPrimePow (n : ℕ) : Prop :=
  ∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ n = p ^ (2 * m)

/-- Odd-depth `≥ 3` remainder sum `R_{χ, odd ≥ 3}(x)`. -/
noncomputable def oddDepthGeThreeChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 x).filter isOddPrimePowGeThree,
    χ (n : ZMod q) * (singleSourceVonMangoldtR n : ℂ)

/-- Exact prime count `π(⌊x^{1/3}⌋) = #{p ≤ x | p prime ∧ p^3 ≤ x}` without floating-point roots. -/
noncomputable def cubeRootPrimeCount (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ^ 3 ≤ x)).card

private theorem singleSourceVonMangoldtR_eq_vm (n : ℕ) :
    singleSourceVonMangoldtR n = ArithmeticFunction.vonMangoldt n :=
  singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1 n

private theorem prime_pow_inj {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 1 ≤ a) (h : p ^ a = q ^ b) : p = q ∧ a = b := by
  have hdvd1 : p ∣ q ^ b := by rw [← h]; exact dvd_pow_self p (by linarith)
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd1)
  subst hpq
  exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

private theorem prime_pow_minFac {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (p ^ k).minFac = p := by
  have h1 : p ^ k ≠ 1 := by
    have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by linarith) p)
    linarith
  have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime h1
  exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))

private theorem isEvenPrimePow_iff_exists_primePow_sq (n : ℕ) :
    isEvenPrimePow n ↔ ∃ T : ℕ, IsPrimePow T ∧ n = T ^ 2 := by
  constructor
  · rintro ⟨p, m, hp, hm, rfl⟩
    refine ⟨p ^ m, hp.isPrimePow.pow (by linarith), by rw [← pow_mul, mul_comm]⟩
  · rintro ⟨T, hT, rfl⟩
    rw [isPrimePow_nat_iff] at hT
    obtain ⟨p, m, hp, hm, rfl⟩ := hT
    exact ⟨p, m, hp, hm, by rw [← pow_mul, mul_comm]⟩

private theorem primePow_trichotomy {n : ℕ} (hn : IsPrimePow n) :
    (n.Prime ∧ ¬ isEvenPrimePow n ∧ ¬ isOddPrimePowGeThree n) ∨
    (¬ n.Prime ∧ isEvenPrimePow n ∧ ¬ isOddPrimePowGeThree n) ∨
    (¬ n.Prime ∧ ¬ isEvenPrimePow n ∧ isOddPrimePowGeThree n) := by
  rw [isPrimePow_nat_iff] at hn
  obtain ⟨p, k, hp, hk_pos, rfl⟩ := hn
  have hk : 1 ≤ k := hk_pos
  by_cases hk1 : k = 1
  · subst hk1; rw [pow_one]; left
    refine ⟨hp, ?_, ?_⟩
    · rintro ⟨q, m, hq, hm, hEq⟩
      have ⟨_, h1⟩ := prime_pow_inj hp hq le_rfl (show p ^ 1 = q ^ (2 * m) by simpa using hEq)
      linarith
    · rintro ⟨q, m, hq, hm, _, hEq⟩
      have ⟨_, h1⟩ := prime_pow_inj hp hq le_rfl (show p ^ 1 = q ^ m by simpa using hEq)
      linarith
  · have hk2 : 2 ≤ k := by
      rcases eq_or_lt_of_le hk with h | h
      · exact False.elim (hk1 h.symm)
      · exact h
    by_cases hev : k % 2 = 0
    · right; left
      have hm1 : 1 ≤ k / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
      have hkm : k = 2 * (k / 2) := by
        have hdm := Nat.div_add_mod k 2; rw [hev, add_zero] at hdm; exact hdm.symm
      refine ⟨?_, ⟨p, k / 2, hp, hm1, by rw [← hkm]⟩, ?_⟩
      · intro hpr
        have ⟨_, h1⟩ := prime_pow_inj hp hpr hk (show p ^ k = (p ^ k) ^ 1 by simp)
        linarith
      · rintro ⟨q, m, hq, hm3, hmod, hEq⟩
        have ⟨_, h1⟩ := prime_pow_inj hp hq hk hEq
        rw [h1] at hev; linarith
    · right; right
      have hodd : k % 2 = 1 := by
        have hlt := Nat.mod_lt k (by norm_num : 0 < 2)
        rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
        · exact False.elim (hev (Nat.lt_one_iff.mp h0))
        · exact h1
      have hk3 : 3 ≤ k := by
        by_contra hlt
        have hk_eq2 : k = 2 := by linarith
        rw [hk_eq2] at hev; norm_num at hev
      refine ⟨?_, ?_, ⟨p, k, hp, hk3, hodd, rfl⟩⟩
      · intro hpr
        have ⟨_, h1⟩ := prime_pow_inj hp hpr hk (show p ^ k = (p ^ k) ^ 1 by simp)
        linarith
      · rintro ⟨q, m, hq, hm1, hEq⟩
        have ⟨_, h1⟩ := prime_pow_inj hp hq hk hEq
        rw [h1] at hodd
        have h0 : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
        linarith

/-- **`GRH8.1` (Exact Finite-Cutoff 3-Way Even-Depth `ψ_χ` Folding + Guardrail A + `-25, -625, -225` Table):**
    1. Exact zero-error finite identity for EVERY `DirichletCharacter ℂ q` and EVERY `x : ℕ`:
       `psiChi χ x = thetaDepthOneChi χ x + psiChi (χ ^ 2) (Nat.sqrt x) + oddDepthGeThreeChi χ x`;
    2. Universal Negative-PseudoPrime signed-square subtraction law bound to `SignedRootSquareFiber.q2Sign = -1`
       (Guardrail A: valid for BOTH odd and even characters, contrasted with `χ(-T^2) = χ(-1) χ(T)^2`);
    3. Concrete `-25 / -625 / -225` separation table proving why both `NativeOmega` (`bigOmega5UP` rotor)
       and `singleSourceVonMangoldtR` are required together. -/
theorem psiChi_exact_three_way_even_depth_split {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :
    psiChi χ x = thetaDepthOneChi χ x + psiChi (χ ^ 2) (Nat.sqrt x) + oddDepthGeThreeChi χ x ∧
    (psiChi χ x = thetaDepthOneChi χ x -
      (∑ T ∈ Finset.Icc 1 (Nat.sqrt x),
        (((SignedRootSquareFiber.mk T 1 (-1) (Or.inl rfl) (Or.inr rfl)).q2Sign : ℂ) *
          (χ ^ 2) (T : ZMod q) * (singleSourceVonMangoldtR T : ℂ))) +
      oddDepthGeThreeChi χ x) ∧
    (∀ T : ℕ,
      (χ.Odd → χ (-((T * T : ℕ) : ZMod q)) = -(χ (T : ZMod q)) ^ 2) ∧
      (χ.Even → χ (-((T * T : ℕ) : ZMod q)) = (χ (T : ZMod q)) ^ 2)) ∧
    (bigOmega5UP 25 = 2 ∧ bigOmega5UP 625 = 4 ∧ bigOmega5UP 225 = 4 ∧
      omegaQuarterTurnRotor (bigOmega5UP 625) = omegaQuarterTurnRotor (bigOmega5UP 225) ∧
      singleSourceVonMangoldtR 25 = Real.log 5 ∧
      singleSourceVonMangoldtR 625 = Real.log 5 ∧
      singleSourceVonMangoldtR 225 = 0 ∧
      chi4Int 25 = 1 ∧ chi4Int (-25) = -1) := by
  let S := Finset.Icc 1 x
  let S1 := S.filter Nat.Prime
  let S2 := S.filter isEvenPrimePow
  let S3 := S.filter isOddPrimePowGeThree
  let f : ℕ → ℂ := fun n => χ (n : ZMod q) * (singleSourceVonMangoldtR n : ℂ)
  -- Step 1: Restrict `psiChi` to `S.filter IsPrimePow` (non-prime-powers have `Λ(n) = 0`)
  have hpsi_pp : psiChi χ x = ∑ n ∈ S.filter IsPrimePow, f n := by
    unfold psiChi
    rw [← Finset.sum_filter_add_sum_filter_not S IsPrimePow f]
    have hzero : (∑ n ∈ S.filter (fun n => ¬ IsPrimePow n), f n) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnp : ¬ IsPrimePow n := (Finset.mem_filter.mp hn).2
      dsimp only [f]
      simp only [singleSourceVonMangoldtR_eq_vm, ArithmeticFunction.vonMangoldt_apply, hnp, ↓reduceIte,
        Complex.ofReal_zero, mul_zero]
    rw [hzero, add_zero]
  -- Step 2: Partition `S.filter IsPrimePow = S1 ∪ S2 ∪ S3` disjointly
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun n _ hpr hev => by
    rcases primePow_trichotomy hpr.isPrimePow with ⟨_, hne, _⟩ | ⟨hnp, _, _⟩ | ⟨hnp, _, _⟩
    · exact hne hev
    · exact hnp hpr
    · exact hnp hpr
  have hdisj13 : Disjoint S1 S3 := Finset.disjoint_filter.mpr fun n _ hpr ho3 => by
    rcases primePow_trichotomy hpr.isPrimePow with ⟨_, _, hno⟩ | ⟨hnp, _, _⟩ | ⟨hnp, _, _⟩
    · exact hno ho3
    · exact hnp hpr
    · exact hnp hpr
  have hdisj23 : Disjoint S2 S3 := Finset.disjoint_filter.mpr fun n _ hev ho3 => by
    obtain ⟨p, m, hp, hm, rfl⟩ := hev
    rcases primePow_trichotomy (hp.isPrimePow.pow (show 2 * m ≠ 0 by linarith)) with
      ⟨_, hne, _⟩ | ⟨_, _, hno⟩ | ⟨_, hne, _⟩
    · exact hne ⟨p, m, hp, hm, rfl⟩
    · exact hno ho3
    · exact hne ⟨p, m, hp, hm, rfl⟩
  have hunion : S.filter IsPrimePow = (S1 ∪ S2) ∪ S3 := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter, S1, S2, S3]
    constructor
    · rintro ⟨hnS, hpp⟩
      rcases primePow_trichotomy hpp with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
      · exact Or.inl (Or.inl ⟨hnS, h1⟩)
      · exact Or.inl (Or.inr ⟨hnS, h2⟩)
      · exact Or.inr ⟨hnS, h3⟩
    · rintro ((⟨hnS, h1⟩ | ⟨hnS, h2⟩) | ⟨hnS, h3⟩)
      · exact ⟨hnS, h1.isPrimePow⟩
      · obtain ⟨p, m, hp, hm, rfl⟩ := h2
        exact ⟨hnS, hp.isPrimePow.pow (by linarith)⟩
      · obtain ⟨p, k, hp, hk, _, rfl⟩ := h3
        exact ⟨hnS, hp.isPrimePow.pow (by linarith)⟩
  -- Step 3: Match `S1` to `thetaDepthOneChi`
  have hS1 : (∑ n ∈ S1, f n) = thetaDepthOneChi χ x := by
    unfold thetaDepthOneChi
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    dsimp only [f]
    rw [singleSourceVonMangoldtR_eq_vm, ArithmeticFunction.vonMangoldt_apply_prime hpr]
  -- Step 4: Biject `S2` with `(Icc 1 (Nat.sqrt x)).filter IsPrimePow` via `T ↦ T ^ 2`
  have hS2 : (∑ n ∈ S2, f n) = psiChi (χ ^ 2) (Nat.sqrt x) := by
    have hpsi_sq_pp : psiChi (χ ^ 2) (Nat.sqrt x) =
        ∑ T ∈ (Finset.Icc 1 (Nat.sqrt x)).filter IsPrimePow,
          (χ ^ 2) (T : ZMod q) * (singleSourceVonMangoldtR T : ℂ) := by
      unfold psiChi
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Nat.sqrt x)) IsPrimePow]
      have hzero : (∑ T ∈ (Finset.Icc 1 (Nat.sqrt x)).filter (fun T => ¬ IsPrimePow T),
          (χ ^ 2) (T : ZMod q) * (singleSourceVonMangoldtR T : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have hnp : ¬ IsPrimePow T := (Finset.mem_filter.mp hT).2
        simp only [singleSourceVonMangoldtR_eq_vm, ArithmeticFunction.vonMangoldt_apply, hnp, ↓reduceIte,
          Complex.ofReal_zero, mul_zero]
      rw [hzero, add_zero]
    rw [hpsi_sq_pp]
    refine (Finset.sum_nbij (fun T => T ^ 2) ?_ ?_ ?_ ?_).symm
    · intro T hT
      obtain ⟨hT_icc, hT_pp⟩ := Finset.mem_filter.mp hT
      obtain ⟨hT1, hTsq⟩ := Finset.mem_Icc.mp hT_icc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩,
        (isEvenPrimePow_iff_exists_primePow_sq (T ^ 2)).mpr ⟨T, hT_pp, rfl⟩⟩
      simpa [sq] using Nat.le_sqrt.mp hTsq
    · intro T1 _ T2 _ hsq
      have hle : T1 ≤ T2 ∧ T2 ≤ T1 := ⟨by nlinarith, by nlinarith⟩
      exact le_antisymm hle.1 hle.2
    · intro n hn
      obtain ⟨hn_icc, hn_ev⟩ := Finset.mem_filter.mp hn
      obtain ⟨T, hT_pp, rfl⟩ := (isEvenPrimePow_iff_exists_primePow_sq n).mp hn_ev
      obtain ⟨h1, hx⟩ := Finset.mem_Icc.mp hn_icc
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hT_pp.one_lt.le, ?_⟩, hT_pp⟩, rfl⟩
      exact Nat.le_sqrt.mpr (by simpa [sq] using hx)
    · intro T _
      dsimp only [f]
      rw [singleSourceVonMangoldtR_eq_vm, singleSourceVonMangoldtR_eq_vm,
        ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0),
        Nat.cast_pow, map_pow, sq, sq, MulChar.mul_apply]
  have hsplit : psiChi χ x = thetaDepthOneChi χ x + psiChi (χ ^ 2) (Nat.sqrt x) + oddDepthGeThreeChi χ x := by
    rw [hpsi_pp, hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.sum_union hdisj12, hS1, hS2]
    rfl
  -- Step 5: Universal q2Sign = -1 dipole law
  have hq2_sub : psiChi χ x = thetaDepthOneChi χ x -
      (∑ T ∈ Finset.Icc 1 (Nat.sqrt x),
        (((SignedRootSquareFiber.mk T 1 (-1) (Or.inl rfl) (Or.inr rfl)).q2Sign : ℂ) *
          (χ ^ 2) (T : ZMod q) * (singleSourceVonMangoldtR T : ℂ))) +
      oddDepthGeThreeChi χ x := by
    have hsum_neg : (∑ T ∈ Finset.Icc 1 (Nat.sqrt x),
        (((SignedRootSquareFiber.mk T 1 (-1) (Or.inl rfl) (Or.inr rfl)).q2Sign : ℂ) *
          (χ ^ 2) (T : ZMod q) * (singleSourceVonMangoldtR T : ℂ))) = -psiChi (χ ^ 2) (Nat.sqrt x) := by
      unfold psiChi
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ => by simp
    rw [hsum_neg, sub_neg_eq_add, hsplit]
  -- Step 6: Guardrail A odd vs even contrast
  have hguardA : ∀ T : ℕ,
      (χ.Odd → χ (-((T * T : ℕ) : ZMod q)) = -(χ (T : ZMod q)) ^ 2) ∧
      (χ.Even → χ (-((T * T : ℕ) : ZMod q)) = (χ (T : ZMod q)) ^ 2) := fun T => by
    constructor
    · intro hodd
      rw [hodd.to_fun, Nat.cast_mul, map_mul, sq]
    · intro hev
      rw [hev.to_fun, Nat.cast_mul, map_mul, sq]
  -- Step 7: Concrete `-25 / -625 / -225` table
  have htab : bigOmega5UP 25 = 2 ∧ bigOmega5UP 625 = 4 ∧ bigOmega5UP 225 = 4 ∧
      omegaQuarterTurnRotor (bigOmega5UP 625) = omegaQuarterTurnRotor (bigOmega5UP 225) ∧
      singleSourceVonMangoldtR 25 = Real.log 5 ∧
      singleSourceVonMangoldtR 625 = Real.log 5 ∧
      singleSourceVonMangoldtR 225 = 0 ∧
      chi4Int 25 = 1 ∧ chi4Int (-25) = -1 := by
    have ho3 : bigOmega5UP 3 = 1 := by rfl
    have ho5 : bigOmega5UP 5 = 1 := by rfl
    have ho9 : bigOmega5UP 9 = 2 := by
      rw [show (9 : ℕ) = 3 * 3 by norm_num, bigOmega5UP_mul (by norm_num) (by norm_num), ho3]
    have ho25 : bigOmega5UP 25 = 2 := by
      rw [show (25 : ℕ) = 5 * 5 by norm_num, bigOmega5UP_mul (by norm_num) (by norm_num), ho5]
    have ho625 : bigOmega5UP 625 = 4 := by
      rw [show (625 : ℕ) = 25 * 25 by norm_num, bigOmega5UP_mul (by norm_num) (by norm_num), ho25]
    have ho225 : bigOmega5UP 225 = 4 := by
      rw [show (225 : ℕ) = 9 * 25 by norm_num, bigOmega5UP_mul (by norm_num) (by norm_num), ho9, ho25]
    have hvm25 : singleSourceVonMangoldtR 25 = Real.log 5 := by
      rw [singleSourceVonMangoldtR_eq_vm, show (25 : ℕ) = 5 ^ 2 by norm_num,
        ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 5)]
      norm_num
    have hvm625 : singleSourceVonMangoldtR 625 = Real.log 5 := by
      rw [singleSourceVonMangoldtR_eq_vm, show (625 : ℕ) = 5 ^ 4 by norm_num,
        ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 4 ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 5)]
      norm_num
    have hvm225 : singleSourceVonMangoldtR 225 = 0 := by
      have hnp225 : ¬ IsPrimePow 225 := by
        intro hpp
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, k, hp, _, heq⟩ := hpp
        have h3 : 3 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
          ((by norm_num : Nat.Prime 3).dvd_of_dvd_pow (heq.symm ▸ (by norm_num : 3 ∣ 225)))
        have h5 : 5 = p := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
          ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow (heq.symm ▸ (by norm_num : 5 ∣ 225)))
        linarith
      simp only [singleSourceVonMangoldtR_eq_vm, ArithmeticFunction.vonMangoldt_apply, hnp225, ↓reduceIte]
    exact ⟨ho25, ho625, ho225, by rw [ho625, ho225], hvm25, hvm625, hvm225, by rfl, by rfl⟩
  exact ⟨hsplit, hq2_sub, hguardA, htab⟩

-- ============================================================================
-- SECTION 2 (`GRH8.2`): RECURSIVE `2^r`-ROOT TOWER UNFOLDING (ZERO MÖBIUS!)
-- ============================================================================

/-- **`GRH8.2` (Recursive `2^r`-Root Tower Unfolding of `ψ_χ` into Depth-1 Prime Sums + Odd Core):**
    Iterating `GRH8.1` `R` times along `x ↦ Nat.sqrt x` unfolds `psiChi χ x` completely with zero
    Möbius weights; once `Nat.sqrt^[R] x < 2`, the residual `psiChi` vanishes identically. -/
theorem psiChi_recursive_two_pow_root_tower_unfolding {q : ℕ} (χ : DirichletCharacter ℂ q) (x R : ℕ) :
    psiChi χ x =
      (∑ r ∈ Finset.range R, thetaDepthOneChi (χ ^ (2 ^ r)) (Nat.sqrt^[r] x)) +
      (∑ r ∈ Finset.range R, oddDepthGeThreeChi (χ ^ (2 ^ r)) (Nat.sqrt^[r] x)) +
      psiChi (χ ^ (2 ^ R)) (Nat.sqrt^[R] x) ∧
    (Nat.sqrt^[R] x < 2 →
      psiChi χ x =
        (∑ r ∈ Finset.range R, thetaDepthOneChi (χ ^ (2 ^ r)) (Nat.sqrt^[r] x)) +
        (∑ r ∈ Finset.range R, oddDepthGeThreeChi (χ ^ (2 ^ r)) (Nat.sqrt^[r] x))) := by
  have hunfold : ∀ (R : ℕ) (ψ : DirichletCharacter ℂ q) (y : ℕ),
      psiChi ψ y =
        (∑ r ∈ Finset.range R, thetaDepthOneChi (ψ ^ (2 ^ r)) (Nat.sqrt^[r] y)) +
        (∑ r ∈ Finset.range R, oddDepthGeThreeChi (ψ ^ (2 ^ r)) (Nat.sqrt^[r] y)) +
        psiChi (ψ ^ (2 ^ R)) (Nat.sqrt^[R] y) := by
    intro R
    induction R with
    | zero => intro ψ y; simp
    | succ R ih =>
      intro ψ y
      have h1 := (psiChi_exact_three_way_even_depth_split ψ y).1
      have h2 := ih (ψ ^ 2) (Nat.sqrt y)
      rw [h1, h2]
      have hsum_t : (∑ r ∈ Finset.range (R + 1), thetaDepthOneChi (ψ ^ (2 ^ r)) (Nat.sqrt^[r] y)) =
          thetaDepthOneChi ψ y + ∑ r ∈ Finset.range R, thetaDepthOneChi ((ψ ^ 2) ^ (2 ^ r)) (Nat.sqrt^[r] (Nat.sqrt y)) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_one, Function.iterate_zero_apply, Function.iterate_succ_apply]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← pow_mul, ← pow_succ']
      have hsum_o : (∑ r ∈ Finset.range (R + 1), oddDepthGeThreeChi (ψ ^ (2 ^ r)) (Nat.sqrt^[r] y)) =
          oddDepthGeThreeChi ψ y + ∑ r ∈ Finset.range R, oddDepthGeThreeChi ((ψ ^ 2) ^ (2 ^ r)) (Nat.sqrt^[r] (Nat.sqrt y)) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_one, Function.iterate_zero_apply, Function.iterate_succ_apply]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← pow_mul, ← pow_succ']
      have htail : psiChi ((ψ ^ 2) ^ (2 ^ R)) (Nat.sqrt^[R] (Nat.sqrt y)) =
          psiChi (ψ ^ (2 ^ (R + 1))) (Nat.sqrt^[R + 1] y) := by
        rw [← pow_mul, ← pow_succ', Function.iterate_succ_apply]
      rw [hsum_t, hsum_o, htail]
      ring
  have hmain := hunfold R χ x
  refine ⟨hmain, fun hlt => ?_⟩
  have hzero : psiChi (χ ^ (2 ^ R)) (Nat.sqrt^[R] x) = 0 := by
    unfold psiChi
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn1 : n = 1 := by
      have h1 := (Finset.mem_Icc.mp hn).1
      have h2 := (Finset.mem_Icc.mp hn).2
      linarith
    subst hn1
    rw [singleSourceVonMangoldtR_eq_vm, ArithmeticFunction.vonMangoldt_apply_one,
      Complex.ofReal_zero, mul_zero]
  rw [hmain, hzero, add_zero]

-- ============================================================================
-- SECTION 3 (`GRH8.3`–`GRH8.5`): TIGHT ELEMENTARY `R_{odd ≥ 3}` CAP,
--                                GUARDRAIL B EQUIVALENCE & POLE ISOLATION
-- ============================================================================

/-- **`GRH8.3` (Tight Elementary Odd-Depth `≥ 3` Remainder Cap):**
    For EVERY `DirichletCharacter ℂ q` and EVERY `x ≥ 1`:
    1. `‖oddDepthGeThreeChi χ x‖ ≤ (cubeRootPrimeCount x : ℝ) * Real.log x / 2`;
    2. `‖oddDepthGeThreeChi χ x‖ ≤ (x : ℝ) ^ (1 / 3 : ℝ) * Real.log x / 2`. -/
theorem norm_oddDepthGeThreeChi_le_half_primeCount_cbrt_mul_log {q : ℕ}
    (χ : DirichletCharacter ℂ q) {x : ℕ} (hx : 1 ≤ x) :
    ‖oddDepthGeThreeChi χ x‖ ≤ (cubeRootPrimeCount x : ℝ) * Real.log (x : ℝ) / 2 ∧
    ‖oddDepthGeThreeChi χ x‖ ≤ (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ) / 2 := by
  let P3 := (Finset.Icc 1 x).filter (fun p => p.Prime ∧ p ^ 3 ≤ x)
  let S3 := (Finset.Icc 1 x).filter isOddPrimePowGeThree
  have hxR_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hxR_ge1
  -- Step 1: Bound `‖oddDepthGeThreeChi χ x‖` by `∑_{n ∈ S3} log(n.minFac)` grouped by `p = n.minFac ∈ P3`
  have hstep1 : ‖oddDepthGeThreeChi χ x‖ ≤ ∑ n ∈ S3, singleSourceVonMangoldtR n := by
    unfold oddDepthGeThreeChi
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hnn : 0 ≤ singleSourceVonMangoldtR n := by
      rw [singleSourceVonMangoldtR_eq_vm]; exact ArithmeticFunction.vonMangoldt_nonneg
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (χ.norm_le_one _)
  have hmaps : ∀ n ∈ S3, n.minFac ∈ P3 := fun n hn => by
    obtain ⟨hn_icc, p, k, hp, hk3, _, rfl⟩ := Finset.mem_filter.mp hn
    have hmin : (p ^ k).minFac = p := prime_pow_minFac hp (by linarith)
    rw [hmin]
    have hp3_le : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk3
    have hpk_le : p ^ k ≤ x := (Finset.mem_Icc.mp hn_icc).2
    have hp_le : p ≤ x := le_trans (le_trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) p) hp3_le) hpk_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩, hp, le_trans hp3_le hpk_le⟩
  have hfiber : ∀ p ∈ P3, (∑ n ∈ S3.filter (fun n => n.minFac = p), singleSourceVonMangoldtR n) ≤
      Real.log (x : ℝ) / 2 := by
    intro p hpP3
    have hp : p.Prime := (Finset.mem_filter.mp hpP3).2.1
    set F := S3.filter (fun n => n.minFac = p)
    have hterm_eq : ∀ n ∈ F, singleSourceVonMangoldtR n = Real.log (p : ℝ) := fun n hn => by
      obtain ⟨hnS3, hmin⟩ := Finset.mem_filter.mp hn
      obtain ⟨_, r, k, hr, hk3, _, rfl⟩ := Finset.mem_filter.mp hnS3
      have hrm : (r ^ k).minFac = r := prime_pow_minFac hr (by linarith)
      rw [hrm] at hmin; subst r
      rw [singleSourceVonMangoldtR_eq_vm, ArithmeticFunction.vonMangoldt_apply_pow (by linarith),
        ArithmeticFunction.vonMangoldt_apply_prime hr]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · let M_set := (Finset.range (x + 1)).filter (fun m => p ^ (2 * m + 3) ≤ x)
      have hF_sub : F ⊆ M_set.image (fun m => p ^ (2 * m + 3)) := fun n hn => by
        obtain ⟨hnS3, hmin⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_icc, r, k, hr, hk3, hodd, rfl⟩ := Finset.mem_filter.mp hnS3
        have hrm : (r ^ k).minFac = r := prime_pow_minFac hr (by linarith)
        rw [hrm] at hmin; subst r
        have hkm : 2 * ((k - 3) / 2) + 3 = k := by
          have hk_sub : k - 3 + 3 = k := Nat.sub_add_cancel hk3
          have hev : (k - 3) % 2 = 0 := by
            have h1 := Nat.div_add_mod k 2
            have h2 : k - 3 = 2 * (k / 2 - 1) := by
              have hdiv1 : 1 ≤ k / 2 := Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
              have := Nat.sub_add_cancel hdiv1
              linarith
            rw [h2, Nat.mul_mod_right]
          have hdm := Nat.div_add_mod (k - 3) 2
          rw [hev, add_zero] at hdm
          linarith
        refine Finset.mem_image.mpr ⟨(k - 3) / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · have hk_le : k ≤ p ^ k := le_trans (Nat.lt_pow_self hp.one_lt).le (le_refl _)
          have hpk_le : p ^ k ≤ x := (Finset.mem_Icc.mp hn_icc).2
          have hdiv_le : (k - 3) / 2 ≤ k := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
          linarith
        · rw [hkm]; exact (Finset.mem_Icc.mp hn_icc).2
        · rw [hkm]
      have hcard_le : F.card ≤ M_set.card := (Finset.card_le_card hF_sub).trans Finset.card_image_le
      have hM_ne : M_set.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hpos hcard_le)
      -- Downward-closed `M_set`: if `m ∈ M_set`, then every `j ≤ m` has `j ∈ M_set`, so `M_set.card ≤ M_set.max' + 1`
      let m_max := M_set.max' hM_ne
      have hm_mem : m_max ∈ M_set := Finset.max'_mem M_set hM_ne
      have hm_le_x : p ^ (2 * m_max + 3) ≤ x := (Finset.mem_filter.mp hm_mem).2
      have hM_sub : M_set ⊆ Finset.range (m_max + 1) := fun m hm =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' M_set m hm))
      have hcard_m : F.card ≤ m_max + 1 :=
        hcard_le.trans ((Finset.card_le_card hM_sub).trans (by simp))
      have hpow_le : p ^ (2 * F.card + 1) ≤ x :=
        (Nat.pow_le_pow_right hp.pos (by linarith : 2 * F.card + 1 ≤ 2 * m_max + 3)).trans hm_le_x
      have hpowR : ((p : ℝ) ^ (2 * F.card + 1)) ≤ (x : ℝ) := by exact_mod_cast hpow_le
      have hlog_le : ((2 * F.card + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (x : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hpowR
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      push_cast at hlog_le
      linarith
  have hcap1 : ‖oddDepthGeThreeChi χ x‖ ≤ (cubeRootPrimeCount x : ℝ) * Real.log (x : ℝ) / 2 := by
    have hgroup : (∑ n ∈ S3, singleSourceVonMangoldtR n) =
        ∑ p ∈ P3, ∑ n ∈ S3.filter (fun n => n.minFac = p), singleSourceVonMangoldtR n := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hsum_le : (∑ p ∈ P3, ∑ n ∈ S3.filter (fun n => n.minFac = p), singleSourceVonMangoldtR n) ≤
        ∑ _p ∈ P3, (Real.log (x : ℝ) / 2) := Finset.sum_le_sum hfiber
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    unfold cubeRootPrimeCount
    linarith [hstep1, hgroup, hsum_le]
  have hcard_cbrt : (cubeRootPrimeCount x : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
    unfold cubeRootPrimeCount
    let N3 := ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊
    have hsub : P3 ⊆ Finset.Icc 1 N3 := fun p hp => by
      obtain ⟨_, hpr, hp3⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor ?_⟩
      have hp3R : (p : ℝ) ^ 3 ≤ (x : ℝ) := by exact_mod_cast hp3
      have h1 : ((p : ℝ) ^ 3) ^ (1 / 3 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp3R (by norm_num)
      rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p)] at h1
      norm_num at h1
      exact h1
    have hleN3 : P3.card ≤ N3 := by
      have h1 := Finset.card_le_card hsub
      simpa using h1
    exact (Nat.cast_le.mpr hleN3).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) _))
  refine ⟨hcap1, hcap1.trans ?_⟩
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hcard_cbrt (by linarith)

/-- **`GRH8.4` (Guardrail B — Exact `O(√x log x)` Difference Cap & `ψ_χ ↔ ϑ_χ` GRH Equivalence):**
    1. For ALL `x ≥ 2`, `‖psiChi χ x - thetaDepthOneChi χ x‖ ≤ Real.sqrt x * Real.log x`;
    2. Consequently, bounding `‖psiChi χ x‖` at `O(√x log^2 x)` is STRICTLY EQUIVALENT to bounding
       the depth-1 prime sum `‖thetaDepthOneChi χ x‖` at `O(√x log^2 x)`! -/
theorem psiChi_sub_thetaDepthOneChi_sqrt_bound_and_grh_equiv {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    (∀ x : ℕ, 2 ≤ x → ‖psiChi χ x - thetaDepthOneChi χ x‖ ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ)) ∧
    ((∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖psiChi χ x‖ ≤ C * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) ↔
      (∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖thetaDepthOneChi χ x‖ ≤ C * Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2)) := by
  have hdiff : ∀ x : ℕ, 2 ≤ x → ‖psiChi χ x - thetaDepthOneChi χ x‖ ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    intro x hx2
    have hx1 : 1 ≤ x := by linarith
    have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
    have hsp := (psiChi_exact_three_way_even_depth_split χ x).1
    have hsub_eq : psiChi χ x - thetaDepthOneChi χ x = psiChi (χ ^ 2) (Nat.sqrt x) + oddDepthGeThreeChi χ x := by
      linear_combination hsp
    rw [hsub_eq]
    have hsq_bound : ‖psiChi (χ ^ 2) (Nat.sqrt x)‖ ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) / 2 := by
      unfold psiChi
      have hmsq : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hxpos.le, sq]
        exact_mod_cast Nat.sqrt_le x
      have hterm : ∀ n ∈ Finset.Icc 1 (Nat.sqrt x),
          ‖(χ ^ 2) (n : ZMod q) * (singleSourceVonMangoldtR n : ℂ)‖ ≤ Real.log (x : ℝ) / 2 := fun n hn => by
        have hnn : 0 ≤ singleSourceVonMangoldtR n := by
          rw [singleSourceVonMangoldtR_eq_vm]; exact ArithmeticFunction.vonMangoldt_nonneg
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        refine (mul_le_of_le_one_left hnn ((χ ^ 2).norm_le_one _)).trans ?_
        have hle_n : singleSourceVonMangoldtR n ≤ Real.log (n : ℝ) := by
          rw [singleSourceVonMangoldtR_eq_vm]; exact ArithmeticFunction.vonMangoldt_le_log
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith [(Finset.mem_Icc.mp hn).1])
        have hn_le_sq : (n : ℝ) ≤ Real.sqrt (x : ℝ) :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans hmsq
        have hlog_sq : Real.log (Real.sqrt (x : ℝ)) = Real.log (x : ℝ) / 2 := Real.log_sqrt hxpos.le
        exact hle_n.trans ((Real.log_le_log hn_pos hn_le_sq).trans_eq hlog_sq)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hmsq (by linarith)
    have hcbrt_le_sqrt : (x : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hodd_bound : ‖oddDepthGeThreeChi χ x‖ ≤ Real.sqrt (x : ℝ) * Real.log (x : ℝ) / 2 :=
      (norm_oddDepthGeThreeChi_le_half_primeCount_cbrt_mul_log χ hx1).2.trans
        (by rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hcbrt_le_sqrt (by linarith))
    exact (norm_add_le _ _).trans (by linarith)
  have hlog2_ge : ∀ x : ℕ, 2 ≤ x → Real.log (x : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ 2 := fun x hx2 => by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by
          rw [← Real.exp_natCast_mul]; norm_num
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_le_log (Real.exp_pos _) he
      rwa [Real.log_exp] at h
    have hx_ge : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
    have hlogx : (1 / 2 : ℝ) ≤ Real.log (x : ℝ) := hlog2.trans (Real.log_le_log (by norm_num) hx_ge)
    nlinarith
  refine ⟨hdiff, ?_⟩
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + 2, fun x hx2 => ?_⟩
    have h1 := hC x hx2
    have h2 := hdiff x hx2
    have h3 := hlog2_ge x hx2
    have htri : ‖thetaDepthOneChi χ x‖ ≤ ‖psiChi χ x‖ + ‖psiChi χ x - thetaDepthOneChi χ x‖ := by
      calc ‖thetaDepthOneChi χ x‖ = ‖psiChi χ x - (psiChi χ x - thetaDepthOneChi χ x)‖ := by ring_nf
        _ ≤ ‖psiChi χ x‖ + ‖psiChi χ x - thetaDepthOneChi χ x‖ := norm_sub_le _ _
    have hsqrt_nn : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
    nlinarith
  · rintro ⟨C, hC⟩
    refine ⟨C + 2, fun x hx2 => ?_⟩
    have h1 := hC x hx2
    have h2 := hdiff x hx2
    have h3 := hlog2_ge x hx2
    have htri : ‖psiChi χ x‖ ≤ ‖thetaDepthOneChi χ x‖ + ‖psiChi χ x - thetaDepthOneChi χ x‖ := by
      calc ‖psiChi χ x‖ = ‖thetaDepthOneChi χ x + (psiChi χ x - thetaDepthOneChi χ x)‖ := by ring_nf
        _ ≤ ‖thetaDepthOneChi χ x‖ + ‖psiChi χ x - thetaDepthOneChi χ x‖ := norm_add_le _ _
    have hsqrt_nn : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
    nlinarith

/-- **`GRH8.5` (Spectral Pole Isolation of Even-Depth Channel `-(L'/L)(2s, χ^2)` on `Re(s) > 1/2`):**
    Throughout the entire right half of the critical strip `1/2 < s.re`:
    1. `L(2s, χ^2)` is strictly non-vanishing (`DirichletCharacter.LFunction (χ ^ 2) (2 * s) ≠ 0`),
       so ZERO off-line zeros in `Re(s) > 1/2` can originate from the even-depth square channel;
    2. The even-depth Dirichlet series `LSeries (n ↦ χ^2(n) Λ(n)) (2s)` converges to
       `-deriv (LFunction (χ^2)) (2s) / LFunction (χ^2) (2s)` everywhere on `1/2 < s.re`;
    3. Whenever `χ^2 = 1` (every real quadratic character), the critical point `s = 1/2` (`A = 0`)
       maps directly to `2 * s = 1` (the exact pole location of `L(2s, χ_0)`!). -/
theorem even_depth_LSeries_analytic_and_pole_isolation_on_half_plane
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) :
    DirichletCharacter.LFunction (χ ^ 2) (2 * s) ≠ 0 ∧
    LSeries (fun n : ℕ => (χ ^ 2) n * (singleSourceVonMangoldtR n : ℂ)) (2 * s) =
      -deriv (DirichletCharacter.LFunction (χ ^ 2)) (2 * s) /
        DirichletCharacter.LFunction (χ ^ 2) (2 * s) ∧
    (2 * (1 / 2 : ℂ) = 1 ∧ spectralAbsorberA 0 = 1 / 4) := by
  have h2re : (1 : ℝ) < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have h2ne1 : (2 * s : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  refine ⟨dirichlet_LFunction_ne_zero_of_one_le_re (χ ^ 2) (Or.inr h2ne1) h2re.le,
    singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.2.2.2.2.2.2 (χ ^ 2) h2re,
    ⟨by norm_num, by unfold spectralAbsorberA; norm_num⟩⟩

end

#print axioms psiChi_exact_three_way_even_depth_split
#print axioms psiChi_recursive_two_pow_root_tower_unfolding
#print axioms norm_oddDepthGeThreeChi_le_half_primeCount_cbrt_mul_log
#print axioms psiChi_sub_thetaDepthOneChi_sqrt_bound_and_grh_equiv
#print axioms even_depth_LSeries_analytic_and_pole_isolation_on_half_plane

end ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding
