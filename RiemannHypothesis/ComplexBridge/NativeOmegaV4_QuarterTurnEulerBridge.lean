module

public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import Topologies.ComplexExtensionTopology
public import RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (GaussInt gaussI)
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
  (gaussIntToComplex)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (bigOmega5UP omegaQuarterTurnRotor omegaQuarterTurnRotor_mul_mag
   omegaQuarterTurnRotor_sq_eq_liouville_and_mod4)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber
  (bilateral_completed_pair_even_of_unit_root_number)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge
  (grh_absorber_three_regime_classification)

-- ============================================================================
-- SECTION 1: COMPLEX PUSHFORWARD OF THE OMEGA QUARTER-TURN ROTOR & `V4-G01`
-- ============================================================================

/-- Complex pushforward of `omegaQuarterTurnRotor m` via `#015` `gaussIntToComplex`:
    lands exactly on `Complex.I ^ m`, preserves unit norm, and squares to Liouville `(-1)^m`. -/
theorem gaussIntToComplex_omegaQuarterTurnRotor (m : Nat) :
    gaussIntToComplex (omegaQuarterTurnRotor m) = Complex.I ^ m /\
    Complex.normSq (gaussIntToComplex (omegaQuarterTurnRotor m)) = 1 /\
    (gaussIntToComplex (omegaQuarterTurnRotor m)) ^ 2 = (-1 : Complex) ^ m := by
  have hiC : gaussIntToComplex gaussI = Complex.I := by
    unfold gaussIntToComplex gaussI
    simp
  have hval : gaussIntToComplex (omegaQuarterTurnRotor m) = Complex.I ^ m := by
    unfold omegaQuarterTurnRotor
    rw [map_pow, hiC]
  have hns : Complex.normSq (Complex.I ^ m) = 1 := by
    rw [map_pow, Complex.normSq_I, one_pow]
  have hsq : (Complex.I ^ m) ^ 2 = (-1 : Complex) ^ m := by
    rw [<- pow_mul, mul_comm m 2, pow_mul, Complex.I_sq]
  rw [hval]
  exact And.intro rfl (And.intro hns hsq)

/-- Complete multiplicativity of the complex quarter-turn character `n |-> i^(bigOmega5UP n)`
    for all positive integers `m, n >= 1`. -/
theorem complex_quarter_turn_completely_multiplicative {m n : Nat} (hm : 1 <= m) (hn : 1 <= n) :
    gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP (m * n))) =
      gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP m)) *
      gaussIntToComplex (omegaQuarterTurnRotor (bigOmega5UP n)) := by
  rw [omegaQuarterTurnRotor_mul_mag hm hn, map_mul]

/-- **`V4-G01` (Quarter-Turn Euler Factor Identity for `G_i(s, chi)`):**
    For every `zp : Complex` with `norm zp < 1` (e.g. `zp = chi(p) * p^(-s)` on `Re(s) > 0`):
    1. `1 - I * zp != 0` and `1 + zp * zp != 0`;
    2. `1 / (1 - I * zp) = (1 + I * zp) / (1 + zp * zp)`
       (two 90-degree turns flip the square factor `1 - zp^2` into `1 + zp^2`!). -/
theorem quarter_turn_euler_factor_identity (zp : Complex) (hz : norm zp < 1) :
    Ne (1 - Complex.I * zp) 0 /\
    Ne (1 + zp * zp) 0 /\
    1 / (1 - Complex.I * zp) = (1 + Complex.I * zp) / (1 + zp * zp) := by
  have hI_norm : norm (Complex.I * zp) < 1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hz
  have hsq_norm : norm (zp * zp) < 1 := by
    rw [norm_mul]
    have hnn : 0 <= norm zp := norm_nonneg zp
    nlinarith
  have h1_ne : Ne (1 - Complex.I * zp) 0 := by
    intro h0
    have heq : Complex.I * zp = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hI_norm
    exact lt_irrefl 1 hI_norm
  have h2_ne : Ne (1 + zp * zp) 0 := by
    intro h0
    have heq : zp * zp = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hsq_norm
    exact lt_irrefl 1 hsq_norm
  have hprod : (1 - Complex.I * zp) * (1 + Complex.I * zp) = 1 + zp * zp := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(zp * zp) * hI2
  refine And.intro h1_ne (And.intro h2_ne ?_)
  rw [div_eq_div_iff h1_ne h2_ne, one_mul, mul_comm (1 + Complex.I * zp)]
  exact hprod.symm

-- ============================================================================
-- SECTION 2: JESSE'S BISECTED-ANCHOR ZERO-PHASE-LEAKAGE DFT ORTHOGONALITY
--            & BILATERAL `#144`/`#145` GRH ABSORBER LINK
-- ============================================================================

/-- **Jesse's Bisected-Anchor Zero-Phase-Leakage Theorem (DFT Orthogonality on `d | A`):**
    On a local anchor window of length `A >= 1` (e.g. Primorial `30`/`30030`, Factorial `6! = 720`,
    or Squarorial `30^2 = 900`), for EVERY divisor `d >= 2` with `Dvd.dvd d A`, the local-`A`
    frequency `A / d` is an exact integer and the complex exponential sum over `[0, A)` cancels
    identically to `0` (zero spectral boundary leakage!). -/
theorem bisected_anchor_dft_orthogonality {A d : Nat} (hd2 : 2 <= d) (hdvd : Dvd.dvd d A) :
    let w : Complex := Complex.exp (2 * (Real.pi : Complex) * Complex.I / (d : Complex))
    w ^ A = 1 /\
    Ne w 1 /\
    Finset.sum (Finset.range A) (fun m => w ^ m) = 0 := by
  dsimp only
  set w : Complex := Complex.exp (2 * (Real.pi : Complex) * Complex.I / (d : Complex))
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_two hd2
  have hdC : Ne (d : Complex) 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hwd : w ^ d = 1 := by
    unfold w
    rw [<- Complex.exp_natCast_mul]
    have harg : (d : Complex) * (2 * (Real.pi : Complex) * Complex.I / (d : Complex)) =
        2 * (Real.pi : Complex) * Complex.I := by
      field_simp [hdC]
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hwA : w ^ A = 1 := by
    have hmul : d * (A / d) = A := Nat.mul_div_cancel' hdvd
    rw [<- hmul, pow_mul, hwd, one_pow]
  have hw_ne1 : Ne w 1 := by
    intro hw1
    have harg_eq : 2 * (Real.pi : Complex) * Complex.I / (d : Complex) =
        ((2 * Real.pi / (d : Real) : Real) : Complex) * Complex.I := by
      push_cast; ring
    have hre_eq := congrArg Complex.re hw1
    unfold w at hre_eq
    rw [harg_eq, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre_eq
    have hdR_ge2 : (2 : Real) <= (d : Real) := by exact_mod_cast hd2
    have hpos : 0 < 2 * Real.pi / (d : Real) := div_pos (by positivity [Real.pi_pos]) (by linarith)
    have hle_pi : 2 * Real.pi / (d : Real) <= Real.pi := by
      calc
        2 * Real.pi / (d : Real) <= 2 * Real.pi / 2 :=
          div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) two_pos hdR_ge2
        _ = Real.pi := by ring
    have hstrict := Real.strictAntiOn_cos
      (Set.mem_Icc.mpr (And.intro le_rfl Real.pi_pos.le))
      (Set.mem_Icc.mpr (And.intro hpos.le hle_pi))
      hpos
    rw [Real.cos_zero] at hstrict
    linarith
  have hsum : Finset.sum (Finset.range A) (fun m => w ^ m) = 0 := by
    have hgeom : forall M : Nat, (w - 1) * Finset.sum (Finset.range M) (fun m => w ^ m) = w ^ M - 1 := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hgeomA := hgeom A
    have hwsub : Ne (w - 1) 0 := sub_ne_zero.mpr hw_ne1
    rw [hwA, sub_self] at hgeomA
    exact (mul_eq_zero.mp hgeomA).resolve_left hwsub
  exact And.intro hwA (And.intro hw_ne1 hsum)

/-- Combined `#144`/`#145` Bilateral GRH Absorber & Quarter-Turn Euler Compatibility Bridge:
    Links `gaussIntToComplex (omegaQuarterTurnRotor m)`, `#144` evenness under `W * Wbar = 1`,
    and `#145` critical-line Negative PseudoPrime Ray characterization. -/
theorem native_omega_v4_grh_bilateral_bridge
    (LambdaChi LambdaBar : Complex -> Complex) (W Wbar z : Complex)
    (h_unit : W * Wbar = 1)
    (h_fe_chi : forall s : Complex, LambdaChi (-s) = W * LambdaBar s)
    (h_fe_bar : forall s : Complex, LambdaBar (-s) = Wbar * LambdaChi s) :
    LambdaChi (-z) * LambdaBar (-z) = LambdaChi z * LambdaBar z /\
    ((z.re = 0 /\ Ne z.im 0) <-> ((z * z).im = 0 /\ (z * z).re < 0)) /\
    Complex.normSq (gaussIntToComplex (omegaQuarterTurnRotor 1)) = 1 := by
  refine And.intro (bilateral_completed_pair_even_of_unit_root_number LambdaChi LambdaBar W Wbar h_unit h_fe_chi h_fe_bar z)
    (And.intro (grh_absorber_three_regime_classification z).1
      (gaussIntToComplex_omegaQuarterTurnRotor 1).2.1)

end

#print axioms gaussIntToComplex_omegaQuarterTurnRotor
#print axioms complex_quarter_turn_completely_multiplicative
#print axioms quarter_turn_euler_factor_identity
#print axioms bisected_anchor_dft_orthogonality
#print axioms native_omega_v4_grh_bilateral_bridge

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
