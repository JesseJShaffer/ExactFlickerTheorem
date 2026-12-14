module

public import Goldbach.Research.PairedContinuation.MultiplicativeChebyshevLogFreeEngine
public import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.MultiplicativeChebyshevRealBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiplicativeChebyshevLogFreeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

/-!
# `GRH62` — Quarantined Real Soundness Bridge for Log-Free Multiplicative Chebyshev (`G2.66` ↔ `ℝ`)

Strictly quarantined inside `RiemannHypothesis/Research/` (`never in defaultTargets`, one-way
import of `G2.66` `MultiplicativeChebyshevLogFreeEngine` and `GRH14` `LcmAnchorChebyshevPsiBridge`):
1. `chebyshevTheta_exp_eq_primorialUpTo` and `chebyshevPsi_exp_eq_lcmAnchorUpTo`:
   exact exponential bridge `exp(ϑ(m)) = P_≤m#` and `exp(ψ(m)) = L_m`.
2. `chebyshevPsi_sub_theta_exp_eq_excess`: `exp(ψ(m) - ϑ(m)) = Q_m`.
3. `eulerPincer_real_sound`: `e_lo(d) < Real.exp 1 < e_hi(d)` for every depth `d ≥ 1`.
4. `logFreeLowerBound_sound`, `logFreeUpperBound_sound`, `logFreeBracket_lcmAnchor_sound`,
   and `logFreeBracket_lcmAnchor_iff_exists_depth`.
5. `multiplicativeRHContract_implies_psi_error_bound`: connects `G2.66`'s pure-`ℕ` `MultiplicativeRHContract`
   directly to `|ψ(m) - m| ≤ C * m^(1/2 + ε)` for every `ε > 0`.
-/

noncomputable section

/-- Classical first Chebyshev function `ϑ(m) = ∑_{p ≤ m} log p`. -/
def chebyshevThetaR (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 m).filter Nat.Prime, Real.log (p : ℝ)

/-- Classical second Chebyshev function `ψ(m) = ∑_{1 ≤ n ≤ m} Λ(n)`. -/
def chebyshevPsiR (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n

theorem chebyshevTheta_exp_eq_primorialUpTo (m : ℕ) :
    Real.exp (chebyshevThetaR m) = (primorialUpTo m : ℝ) := by
  unfold chebyshevThetaR primorialUpTo
  rw [Real.exp_sum]
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  exact Real.exp_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)

theorem chebyshevPsi_exp_eq_lcmAnchorUpTo (m : ℕ) :
    Real.exp (chebyshevPsiR m) = (lcmAnchorUpTo m : ℝ) := by
  have heq := (lcmAnchorUpTo_eq_lcmAnchorNat_and_seq m).1
  have hlog : Real.log (lcmAnchorUpTo m : ℝ) = chebyshevPsiR m := by
    unfold chebyshevPsiR
    simpa [lcmAnchor, ← heq] using log_lcmAnchor_eq_sum_vonMangoldt m
  rw [← hlog, Real.exp_log (by exact_mod_cast lcmAnchorUpTo_pos m)]

theorem chebyshevPsi_sub_theta_exp_eq_excess (m : ℕ) :
    Real.exp (chebyshevPsiR m - chebyshevThetaR m) = (primePowerExcessQuotient m : ℝ) := by
  rw [Real.exp_sub, chebyshevPsi_exp_eq_lcmAnchorUpTo m, chebyshevTheta_exp_eq_primorialUpTo m]
  have hmul : (lcmAnchorUpTo m : ℝ) = (primorialUpTo m : ℝ) * (primePowerExcessQuotient m : ℝ) := by
    exact_mod_cast lcmAnchorUpTo_eq_primorial_mul_excess m
  have hp_ne : (primorialUpTo m : ℝ) ≠ 0 := by exact_mod_cast (primorialUpTo_pos m).ne'
  rw [hmul, mul_div_cancel_left₀ _ hp_ne]

private theorem eulerPincer_div_eq_partial_sum (d : ℕ) :
    (eulerPincerNum d : ℝ) / (eulerLoDen d : ℝ) =
      ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / ((Nat.factorial j : ℕ) : ℝ) := by
  induction d with
  | zero => simp [eulerPincerNum, eulerLoDen]
  | succ k ih =>
    rw [eulerPincerNum_succ, eulerLoDen, Finset.sum_range_succ, ← ih]
    unfold eulerLoDen
    have hfac_succ : ((Nat.factorial (k + 1) : ℕ) : ℝ) =
        ((k : ℝ) + 1) * ((Nat.factorial k : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfk : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    push_cast
    rw [hfac_succ]
    field_simp

theorem eulerPincer_real_sound (d : ℕ) (hd : 1 ≤ d) :
    (eulerPincerNum d : ℝ) / (eulerLoDen d : ℝ) < Real.exp 1 ∧
      Real.exp 1 < (eulerHiNum d : ℝ) / (eulerHiDen d : ℝ) := by
  rw [eulerPincer_div_eq_partial_sum d]
  have hlo : ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / ((Nat.factorial j : ℕ) : ℝ) < Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (d + 2)
    rw [Finset.sum_range_succ] at hs
    have hsum1 : ∑ i ∈ Finset.range (d + 1), (1 : ℝ) ^ i / ((Nat.factorial i : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / ((Nat.factorial j : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_; simp
    have hterm : (0 : ℝ) < (1 : ℝ) ^ (d + 1) / ((Nat.factorial (d + 1) : ℕ) : ℝ) := by
      have hfac : (0 : ℝ) < ((Nat.factorial (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (d + 1)
      positivity
    linarith
  have hhi_split : (eulerHiNum d : ℝ) / (eulerHiDen d : ℝ) =
      (∑ j ∈ Finset.range (d + 1), (1 : ℝ) / ((Nat.factorial j : ℕ) : ℝ)) +
        1 / ((d : ℝ) * ((Nat.factorial d : ℕ) : ℝ)) := by
    rw [← eulerPincer_div_eq_partial_sum d]
    unfold eulerHiNum eulerHiDen eulerLoDen
    push_cast
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hfac_pos : (0 : ℝ) < ((Nat.factorial d : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos d
    field_simp
  have hbd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := d + 1) (Nat.succ_pos d)
  have hsum_eq : ∑ m ∈ Finset.range (d + 1), (1 : ℝ) ^ m / ((Nat.factorial m : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / ((Nat.factorial j : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_; simp
  rw [hsum_eq, abs_one, one_pow, one_mul, Nat.succ_eq_add_one] at hbd
  have hsub : Real.exp 1 - ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / ((Nat.factorial j : ℕ) : ℝ) ≤
      ((d + 1 + 1 : ℕ) : ℝ) / (((Nat.factorial (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) :=
    (abs_le.mp hbd).2
  have hcmp : ((d + 1 + 1 : ℕ) : ℝ) / (((Nat.factorial (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) <
      1 / ((d : ℝ) * ((Nat.factorial d : ℕ) : ℝ)) := by
    have hfac_d : (0 : ℝ) < ((Nat.factorial d : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hfac_succ : ((Nat.factorial (d + 1) : ℕ) : ℝ) = ((d : ℝ) + 1) * ((Nat.factorial d : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hfac_succ]
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [mul_pos hd_pos hfac_d]
  rw [hhi_split]
  exact ⟨hlo, by linarith⟩

theorem logFreeLowerBound_sound (d a b X : ℕ) (hd : 1 ≤ d) (hb : 1 ≤ b) (hX : 1 ≤ X)
    (h : LogFreeLowerBound d a b X) : (a : ℝ) / (b : ℝ) < Real.log (X : ℝ) := by
  have hehi : Real.exp 1 < (eulerHiNum d : ℝ) / (eulerHiDen d : ℝ) := (eulerPincer_real_sound d hd).2
  have hden_pos : (0 : ℝ) < (eulerHiDen d : ℝ) := by
    unfold eulerHiDen; exact_mod_cast Nat.mul_pos hd (Nat.factorial_pos d)
  have hpow_hi : ((eulerHiNum d : ℝ) / (eulerHiDen d : ℝ)) ^ a < (X : ℝ) ^ b := by
    have hreal : ((eulerHiNum d : ℝ)) ^ a < (X : ℝ) ^ b * ((eulerHiDen d : ℝ)) ^ a := by
      exact_mod_cast h
    rw [div_pow]
    exact (div_lt_iff₀ (pow_pos hden_pos a)).mpr hreal
  have hpow_exp : (Real.exp 1) ^ a ≤ ((eulerHiNum d : ℝ) / (eulerHiDen d : ℝ)) ^ a :=
    pow_le_pow_left₀ (Real.exp_pos 1).le hehi.le a
  have hpow_lt : Real.exp (a : ℝ) < (X : ℝ) ^ b := by
    have hexp_nat : Real.exp (a : ℝ) = (Real.exp 1) ^ a := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [hexp_nat]
    exact lt_of_le_of_lt hpow_exp hpow_hi
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hlog : (a : ℝ) < Real.log ((X : ℝ) ^ b) := by
    rw [← Real.log_exp (a : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hpow_lt
  rw [Real.log_pow] at hlog
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (div_lt_iff₀ hbpos).mpr (by linarith)

theorem logFreeUpperBound_sound (d a b X : ℕ) (hd : 1 ≤ d) (hb : 1 ≤ b) (hX : 1 ≤ X)
    (h : LogFreeUpperBound d a b X) : Real.log (X : ℝ) < (a : ℝ) / (b : ℝ) := by
  have helo : (eulerPincerNum d : ℝ) / (eulerLoDen d : ℝ) < Real.exp 1 := (eulerPincer_real_sound d hd).1
  have hden_pos : (0 : ℝ) < (eulerLoDen d : ℝ) := by
    unfold eulerLoDen; exact_mod_cast Nat.factorial_pos d
  have hlo_nonneg : (0 : ℝ) ≤ (eulerPincerNum d : ℝ) / (eulerLoDen d : ℝ) := by positivity
  have hpow_lo : (X : ℝ) ^ b < ((eulerPincerNum d : ℝ) / (eulerLoDen d : ℝ)) ^ a := by
    have hreal : (X : ℝ) ^ b * ((eulerLoDen d : ℝ)) ^ a < ((eulerPincerNum d : ℝ)) ^ a := by
      exact_mod_cast h
    rw [div_pow]
    exact (lt_div_iff₀ (pow_pos hden_pos a)).mpr hreal
  have hpow_exp : ((eulerPincerNum d : ℝ) / (eulerLoDen d : ℝ)) ^ a ≤ (Real.exp 1) ^ a :=
    pow_le_pow_left₀ hlo_nonneg helo.le a
  have hpow_lt : (X : ℝ) ^ b < Real.exp (a : ℝ) := by
    have hexp_nat : Real.exp (a : ℝ) = (Real.exp 1) ^ a := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [hexp_nat]
    exact lt_of_lt_of_le hpow_lo hpow_exp
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hlog : Real.log ((X : ℝ) ^ b) < (a : ℝ) := by
    rw [← Real.log_exp (a : ℝ)]
    exact Real.log_lt_log (pow_pos hXpos b) hpow_lt
  rw [Real.log_pow] at hlog
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  exact (lt_div_iff₀ hbpos).mpr (by linarith)

theorem logFreeBracket_lcmAnchor_sound (d a_lo a_hi b m : ℕ) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (h : LogFreeBracket d a_lo a_hi b (lcmAnchorUpTo m)) :
    (a_lo : ℝ) / (b : ℝ) < chebyshevPsiR m ∧ chebyshevPsiR m < (a_hi : ℝ) / (b : ℝ) := by
  have hm1 : 1 ≤ lcmAnchorUpTo m := lcmAnchorUpTo_pos m
  have hpsi : chebyshevPsiR m = Real.log (lcmAnchorUpTo m : ℝ) := by
    rw [← chebyshevPsi_exp_eq_lcmAnchorUpTo m, Real.log_exp]
  rw [hpsi]
  exact ⟨logFreeLowerBound_sound d a_lo b (lcmAnchorUpTo m) hd hb hm1 h.1,
         logFreeUpperBound_sound d a_hi b (lcmAnchorUpTo m) hd hb hm1 h.2⟩

theorem logFreeBracket_lcmAnchor_iff_exists_depth (a_lo a_hi b m : ℕ) (hb : 1 ≤ b) :
    ((a_lo : ℝ) / (b : ℝ) < chebyshevPsiR m ∧ chebyshevPsiR m < (a_hi : ℝ) / (b : ℝ)) ↔
      ∃ d : ℕ, 1 ≤ d ∧ LogFreeBracket d a_lo a_hi b (lcmAnchorUpTo m) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hm1 : 1 ≤ lcmAnchorUpTo m := lcmAnchorUpTo_pos m
    have hm_pos : (0 : ℝ) < (lcmAnchorUpTo m : ℝ) := by exact_mod_cast hm1
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hpsi : chebyshevPsiR m = Real.log (lcmAnchorUpTo m : ℝ) := by
      rw [← chebyshevPsi_exp_eq_lcmAnchorUpTo m, Real.log_exp]
    rw [hpsi] at hlo hhi
    have hexp_lo : (Real.exp 1) ^ a_lo < (lcmAnchorUpTo m : ℝ) ^ b := by
      have ha : (a_lo : ℝ) < (b : ℝ) * Real.log (lcmAnchorUpTo m : ℝ) := by
        rw [mul_comm]; exact (div_lt_iff₀ hbpos).mp hlo
      have hexp := Real.exp_lt_exp.mpr ha
      have hlhs : Real.exp (a_lo : ℝ) = (Real.exp 1) ^ a_lo := by
        rw [← Real.exp_natCast_mul, mul_one]
      have hrhs : Real.exp ((b : ℝ) * Real.log (lcmAnchorUpTo m : ℝ)) = (lcmAnchorUpTo m : ℝ) ^ b := by
        rw [Real.exp_natCast_mul, Real.exp_log hm_pos]
      rwa [hlhs, hrhs] at hexp
    have hexp_hi : (lcmAnchorUpTo m : ℝ) ^ b < (Real.exp 1) ^ a_hi := by
      have ha : (b : ℝ) * Real.log (lcmAnchorUpTo m : ℝ) < (a_hi : ℝ) := by
        rw [mul_comm]; exact (lt_div_iff₀ hbpos).mp hhi
      have hexp := Real.exp_lt_exp.mpr ha
      rw [Real.exp_natCast_mul, Real.exp_log hm_pos] at hexp
      have hrhs : Real.exp (a_hi : ℝ) = (Real.exp 1) ^ a_hi := by
        rw [← Real.exp_natCast_mul, mul_one]
      rwa [hrhs] at hexp
    have hcont1 := (continuous_pow a_lo).continuousAt (x := Real.exp 1)
    rw [Metric.continuousAt_iff] at hcont1
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hcont1 ((lcmAnchorUpTo m : ℝ) ^ b - (Real.exp 1) ^ a_lo) (sub_pos.mpr hexp_lo)
    have hcont2 := (continuous_pow a_hi).continuousAt (x := Real.exp 1)
    rw [Metric.continuousAt_iff] at hcont2
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := hcont2 ((Real.exp 1) ^ a_hi - (lcmAnchorUpTo m : ℝ) ^ b) (sub_pos.mpr hexp_hi)
    obtain ⟨d, hd_lt⟩ := exists_nat_one_div_lt (lt_min hδ1_pos hδ2_pos)
    have hpincer := eulerPincer_real_sound (d + 1) (Nat.le_add_left 1 d)
    have hgap_bound : (eulerHiNum (d + 1) : ℝ) / (eulerHiDen (d + 1) : ℝ) -
        (eulerPincerNum (d + 1) : ℝ) / (eulerLoDen (d + 1) : ℝ) ≤ 1 / ((d : ℝ) + 1) := by
      have hgap : (eulerHiNum (d + 1) : ℝ) / (eulerHiDen (d + 1) : ℝ) -
          (eulerPincerNum (d + 1) : ℝ) / (eulerLoDen (d + 1) : ℝ) =
          1 / (((d + 1 : ℕ) : ℝ) * ((Nat.factorial (d + 1) : ℕ) : ℝ)) := by
        unfold eulerHiNum eulerHiDen eulerLoDen; push_cast
        have hf : ((Nat.factorial (d + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      have hfac1 : (1 : ℝ) ≤ ((Nat.factorial (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (d + 1)
      have hhd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hprod : (d : ℝ) + 1 ≤ ((d + 1 : ℕ) : ℝ) * ((Nat.factorial (d + 1) : ℕ) : ℝ) := by
        push_cast; exact le_mul_of_one_le_right hhd.le hfac1
      rw [hgap]
      exact one_div_le_one_div_of_le hhd hprod
    refine ⟨d + 1, Nat.le_add_left 1 d, ?_, ?_⟩
    · have hdist : dist ((eulerHiNum (d + 1) : ℝ) / (eulerHiDen (d + 1) : ℝ)) (Real.exp 1) < δ1 := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hpincer.2)]
        calc (eulerHiNum (d + 1) : ℝ) / (eulerHiDen (d + 1) : ℝ) - Real.exp 1
            < (eulerHiNum (d + 1) : ℝ) / (eulerHiDen (d + 1) : ℝ) -
                (eulerPincerNum (d + 1) : ℝ) / (eulerLoDen (d + 1) : ℝ) := by linarith [hpincer.1]
          _ ≤ 1 / ((d : ℝ) + 1) := hgap_bound
          _ < min δ1 δ2 := hd_lt
          _ ≤ δ1 := min_le_left _ _
      have hpow_close := hδ1 hdist
      rw [Real.dist_eq] at hpow_close
      have hpow_lt : ((eulerHiNum (d + 1) : ℝ) / (eulerHiDen (d + 1) : ℝ)) ^ a_lo <
          (lcmAnchorUpTo m : ℝ) ^ b := by linarith [(abs_lt.mp hpow_close).2]
      have hden_pos : (0 : ℝ) < (eulerHiDen (d + 1) : ℝ) := by
        unfold eulerHiDen; exact_mod_cast Nat.mul_pos (Nat.succ_pos d) (Nat.factorial_pos (d + 1))
      rw [div_pow, div_lt_iff₀ (pow_pos hden_pos a_lo)] at hpow_lt
      unfold LogFreeLowerBound
      exact_mod_cast hpow_lt
    · have hdist : dist ((eulerPincerNum (d + 1) : ℝ) / (eulerLoDen (d + 1) : ℝ)) (Real.exp 1) < δ2 := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hpincer.1)]
        calc Real.exp 1 - (eulerPincerNum (d + 1) : ℝ) / (eulerLoDen (d + 1) : ℝ)
            < (eulerHiNum (d + 1) : ℝ) / (eulerHiDen (d + 1) : ℝ) -
                (eulerPincerNum (d + 1) : ℝ) / (eulerLoDen (d + 1) : ℝ) := by linarith [hpincer.2]
          _ ≤ 1 / ((d : ℝ) + 1) := hgap_bound
          _ < min δ1 δ2 := hd_lt
          _ ≤ δ2 := min_le_right _ _
      have hpow_close := hδ2 hdist
      rw [Real.dist_eq, abs_sub_comm] at hpow_close
      have hpow_lt : (lcmAnchorUpTo m : ℝ) ^ b <
          ((eulerPincerNum (d + 1) : ℝ) / (eulerLoDen (d + 1) : ℝ)) ^ a_hi := by
        linarith [(abs_lt.mp hpow_close).2]
      have hden_pos : (0 : ℝ) < (eulerLoDen (d + 1) : ℝ) := by
        unfold eulerLoDen; exact_mod_cast Nat.factorial_pos (d + 1)
      rw [div_pow, lt_div_iff₀ (pow_pos hden_pos a_hi)] at hpow_lt
      unfold LogFreeUpperBound
      exact_mod_cast hpow_lt
  · rintro ⟨d, hd, hbr⟩
    exact logFreeBracket_lcmAnchor_sound d a_lo a_hi b m hd hb hbr

theorem multiplicativeRHContract_implies_psi_error_bound (hRH : MultiplicativeRHContract) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      |chebyshevPsiR m - (m : ℝ)| ≤ C * (m : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  intro ε hε
  set R : ℕ := max 3 (Nat.ceil (1 / ε) + 1)
  have hR3 : 3 ≤ R := le_max_left 3 _
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by linarith : 0 < R)
  have h1R_lt_eps : 1 / (R : ℝ) < ε := by
    have hle : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast le_max_right 3 _
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have hgt : 1 / ε < (R : ℝ) := by linarith
    exact (div_lt_iff₀ hR_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hgt)
  obtain ⟨d, C_num, C_den, m₀, hd1, hCd1, hbound⟩ := hRH R hR3
  set C_rat : ℝ := (C_num : ℝ) / (C_den : ℝ)
  set C : ℝ := max 1 (2 * C_rat)
  set K : ℕ := Nat.ceil (2 * C_rat) + 1
  set m₁ : ℕ := max (max m₀ 2) (K ^ 6)
  refine ⟨C, by positivity, m₁, fun m hm => ?_⟩
  have hm_m0 : m₀ ≤ m := le_trans (le_trans (le_max_left m₀ 2) (le_max_left _ _)) hm
  have hm2 : 2 ≤ m := le_trans (le_trans (le_max_right m₀ 2) (le_max_left _ _)) hm
  have hmK6 : K ^ 6 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by linarith : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by linarith : 1 ≤ m)
  set α : ℝ := (1 / 2 : ℝ) + 1 / (R : ℝ)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ (5 / 6 : ℝ) := by
    have hR3r : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
    have : 1 / (R : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by positivity) hR3r
    dsimp only [α]; linarith
  have hpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow hm_ge1 hα_pos.le
  set E_m : ℕ := Nat.ceil ((m : ℝ) ^ α)
  have hEm_ge1 : 1 ≤ E_m := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
  have hEm_pow : m ^ (R + 2) ≤ E_m ^ (2 * R) := by
    have hrpow : (m : ℝ) ^ ((R : ℝ) + 2) ≤ ((E_m : ℝ)) ^ (2 * (R : ℝ)) := by
      have hceil : (m : ℝ) ^ α ≤ (E_m : ℝ) := Nat.le_ceil _
      have h2R : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
      calc (m : ℝ) ^ ((R : ℝ) + 2)
          = (m : ℝ) ^ (α * (2 * (R : ℝ))) := by
              congr 1; dsimp only [α]; field_simp
        _ = ((m : ℝ) ^ α) ^ (2 * (R : ℝ)) := Real.rpow_mul hm_pos.le α (2 * (R : ℝ))
        _ ≤ ((E_m : ℝ)) ^ (2 * (R : ℝ)) := Real.rpow_le_rpow (by positivity) hceil h2R
    have hpow_nat : ((m ^ (R + 2) : ℕ) : ℝ) ≤ ((E_m ^ (2 * R) : ℕ) : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast (m : ℝ) (R + 2), ← Real.rpow_natCast (E_m : ℝ) (2 * R)]
      push_cast
      exact hrpow
    exact_mod_cast hpow_nat
  have hEm_lt : (E_m : ℝ) ≤ 2 * (m : ℝ) ^ α := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (m : ℝ) ^ α)
    linarith
  have hguard_r : (C_num : ℝ) * (E_m : ℝ) ≤ (C_den : ℝ) * (m : ℝ) := by
    have hCd_pos : (0 : ℝ) < (C_den : ℝ) := by exact_mod_cast hCd1
    have hKr : (2 : ℝ) * C_rat < (K : ℝ) := by
      have := Nat.le_ceil (2 * C_rat)
      push_cast [K]; linarith
    have hm_16 : (K : ℝ) ≤ (m : ℝ) ^ (1 / 6 : ℝ) := by
      have hpow6 : ((K : ℝ)) ^ (6 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hmK6
      calc (K : ℝ) = (((K : ℝ)) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
        _ ≤ (m : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hpow6 (by norm_num)
    have h16_mul : (m : ℝ) ^ (1 / 6 : ℝ) * (m : ℝ) ^ α ≤ (m : ℝ) := by
      rw [← Real.rpow_add hm_pos]
      calc (m : ℝ) ^ ((1 / 6 : ℝ) + α) ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
        _ = (m : ℝ) := Real.rpow_one _
    have hc1 : C_rat * (E_m : ℝ) ≤ (m : ℝ) := by
      calc C_rat * (E_m : ℝ) ≤ C_rat * (2 * (m : ℝ) ^ α) := by
              apply mul_le_mul_of_nonneg_left hEm_lt (by positivity)
        _ = (2 * C_rat) * (m : ℝ) ^ α := by ring
        _ ≤ (K : ℝ) * (m : ℝ) ^ α := by
              apply mul_le_mul_of_nonneg_right hKr.le (by positivity)
        _ ≤ (m : ℝ) ^ (1 / 6 : ℝ) * (m : ℝ) ^ α := by
              apply mul_le_mul_of_nonneg_right hm_16 (by positivity)
        _ ≤ (m : ℝ) := h16_mul
    have := mul_le_mul_of_nonneg_left hc1 hCd_pos.le
    dsimp only [C_rat] at this
    rw [← mul_assoc, mul_div_cancel₀ _ hCd_pos.ne'] at this
    exact this
  have hguard : C_num * E_m ≤ C_den * m := by exact_mod_cast hguard_r
  have hbr := logFreeBracket_lcmAnchor_sound d (C_den * m - C_num * E_m) (C_den * m + C_num * E_m)
    C_den m hd1 hCd1 (hbound m E_m hm_m0 hEm_pow hguard)
  have hsub_cast : ((C_den * m - C_num * E_m : ℕ) : ℝ) = (C_den : ℝ) * (m : ℝ) - (C_num : ℝ) * (E_m : ℝ) := by
    rw [Nat.cast_sub hguard]; push_cast; rfl
  have hCd_pos : (0 : ℝ) < (C_den : ℝ) := by exact_mod_cast hCd1
  have hlo_psi : (m : ℝ) - C_rat * (E_m : ℝ) < chebyshevPsiR m := by
    have h1 := hbr.1
    rw [hsub_cast, sub_div, mul_div_cancel_left₀ _ hCd_pos.ne'] at h1
    dsimp only [C_rat]
    have hrew : (C_num : ℝ) * (E_m : ℝ) / (C_den : ℝ) = (C_num : ℝ) / (C_den : ℝ) * (E_m : ℝ) := by ring
    linarith
  have hhi_psi : chebyshevPsiR m < (m : ℝ) + C_rat * (E_m : ℝ) := by
    have h2 := hbr.2
    push_cast at h2
    rw [add_div, mul_div_cancel_left₀ _ hCd_pos.ne'] at h2
    dsimp only [C_rat]
    have hrew : (C_num : ℝ) * (E_m : ℝ) / (C_den : ℝ) = (C_num : ℝ) / (C_den : ℝ) * (E_m : ℝ) := by ring
    linarith
  have habs : |chebyshevPsiR m - (m : ℝ)| ≤ C_rat * (E_m : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hα_lt_eps : α ≤ (1 / 2 : ℝ) + ε := by dsimp only [α]; linarith
  calc |chebyshevPsiR m - (m : ℝ)| ≤ C_rat * (E_m : ℝ) := habs
    _ ≤ C_rat * (2 * (m : ℝ) ^ α) := mul_le_mul_of_nonneg_left hEm_lt (by positivity)
    _ = (2 * C_rat) * (m : ℝ) ^ α := by ring
    _ ≤ C * (m : ℝ) ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ C * (m : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 hα_lt_eps) (by positivity)

end

end


end ExactFlickerTheorem.RiemannHypothesis.Research.MultiplicativeChebyshevRealBridge
