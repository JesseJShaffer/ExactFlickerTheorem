module

public import RiemannHypothesis.Research.LaguerreIBPCriticalAddressPrelims
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OffsetAwareLaguerreIBPAndGuard40Bridge

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open LaguerreIBPCriticalAddressPrelims

@[expose] public section

/-!
# Offset-Aware Associated-Laguerre IBP Split & `RH-GUARD-40` Bridge (`GRH61b`)

Decomposes `assocLaguerreQ_critical_point_ibp` around a baseline slope `R₀` into an offset
channel `(R₀ - 1 / (4 * s)) * ∫ u^{2n+2} Φ(u) Q(u^2/(4s)) du` and an excess channel
`∫ u^{2n+2} Φ(u) (R(u) - R₀) Q(u^2/(4s)) du` where `R(u) := -Φ'(u) / (2 * u * Φ(u))`,
proves positivity of `R(u) - 1 / (4 * s)` on a no-crossing block `1 / (4 * s) < R₀ ≤ R(u)`,
and records `RH-GUARD-40` (constructive `Set.Ioi 0` gamma-moment sign-reversal witness plus
Pass-2 `probe_research_pass2_sec51.json` arithmetic receipts for `B_{3,1}` and `B_{3,2}`).
-/

/-- **Offset+Excess Critical-Point IBP Split (`assocLaguerreQ_critical_point_ibp_offset_excess_split`):**
    Under the hypotheses of `assocLaguerreQ_critical_point_ibp`, nonvanishing `Φ u ≠ 0` on `Ioi 0`,
    and integrability of the offset and excess channels relative to `R(u) := -Φ'(u) / (2 * u * Φ(u))`
    and baseline `R₀`, the critical-point IBP ratio equals
    `(R₀ - 1 / (4 * s)) * ∫ u^{2n+2} Φ(u) Q_{m-1}^{(n+1/2)}(u^2/(4s)) du + ∫ u^{2n+2} Φ(u) (R(u) - R₀) Q_{m-1}^{(n+1/2)}(u^2/(4s)) du`. -/
theorem assocLaguerreQ_critical_point_ibp_offset_excess_split {Φ Φ' : ℝ → ℝ}
    (hcont : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint0 : ∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k) * Φ u) (Set.Ioi 0))
    (hint1 : ∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0))
    (htop : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0))
    (hΦ_ne : ∀ u ∈ Set.Ioi (0 : ℝ), Φ u ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {s : ℝ} (hs : 0 < s)
    (hcrit : (recipJensenPoly (fun k => polyaEvenWeight k * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u)
      (m - 1) n).eval (-s) = 0)
    (R₀ : ℝ)
    (hint_offset : IntegrableOn
      (fun u => u ^ (2 * n + 2) * Φ u * assocLaguerreQ (m - 1) n (u ^ 2 / (4 * s))) (Set.Ioi 0))
    (hint_excess : IntegrableOn
      (fun u => u ^ (2 * n + 2) * Φ u * (-Φ' u / (2 * u * Φ u) - R₀) *
        assocLaguerreQ (m - 1) n (u ^ 2 / (4 * s))) (Set.Ioi 0)) :
    let γ : ℕ → ℝ := fun k => polyaEvenWeight k * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    let R : ℝ → ℝ := fun u => -Φ' u / (2 * u * Φ u)
    ((m : ℝ) + (n : ℝ) - 1 / 2) * (recipJensenPoly γ m n).eval (-s) / (polyaEvenWeight n * (-s) ^ m) =
    (R₀ - 1 / (4 * s)) *
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n + 2) * Φ u * assocLaguerreQ (m - 1) n (u ^ 2 / (4 * s))) +
      ∫ u in Set.Ioi (0 : ℝ),
        u ^ (2 * n + 2) * Φ u * (R u - R₀) * assocLaguerreQ (m - 1) n (u ^ 2 / (4 * s)) := by
  intro γ R
  have hibp := assocLaguerreQ_critical_point_ibp hcont hderiv hint0 hint1 htop hm n hs hcrit
  dsimp only at hibp
  dsimp only [γ, R]
  rw [hibp, ← integral_neg, ← MeasureTheory.integral_const_mul,
    ← integral_add (hint_offset.const_mul (R₀ - 1 / (4 * s))) hint_excess]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu_pos : (0 : ℝ) < u := hu
  have hu0 : u ≠ 0 := hu_pos.ne'
  have hΦ0 : Φ u ≠ 0 := hΦ_ne u hu
  have hs0 : s ≠ 0 := hs.ne'
  have hu_pow : u ^ (2 * n + 2) = u ^ (2 * n) * u ^ 2 := by rw [pow_add]
  rw [hu_pow]
  field_simp [hu0, hΦ0, hs0]
  ring

/-- **No-Crossing Slope Factor Positivity (`noCrossingBlock_slope_factor_pos`):**
    On a no-crossing critical index (`1 / (4 * s) < R₀`), if `R₀ ≤ R u` for all `u ∈ Set.Ioi 0`,
    then the combined slope factor `R u - 1 / (4 * s)` is strictly positive on `Set.Ioi 0`. -/
theorem noCrossingBlock_slope_factor_pos {R : ℝ → ℝ} {R₀ s : ℝ}
    (hno : 1 / (4 * s) < R₀) (hR : ∀ u ∈ Set.Ioi (0 : ℝ), R₀ ≤ R u) :
    ∀ u ∈ Set.Ioi (0 : ℝ), 0 < R u - 1 / (4 * s) := fun u hu => by
  linarith [hR u hu]

private lemma pow_mul_exp_neg_half_le (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ d * Real.exp (-(x / 2)) ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
  have h1 : (x / 2) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (x / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith) (d + 1)
    exact (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans hsum
  have h2 : x ^ d ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (x / 2) := by
    have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by positivity
    have hpow : x ^ d / (2 : ℝ) ^ d ≤ Real.exp (x / 2) * (Nat.factorial d : ℝ) := by
      rw [← div_pow]; exact (div_le_iff₀ hfac).mp h1
    calc x ^ d ≤ (Real.exp (x / 2) * (Nat.factorial d : ℝ)) * (2 : ℝ) ^ d :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp hpow
      _ = (2 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (x / 2) := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos (x / 2))).mpr h2

private lemma pow_mul_exp_neg_integrableOn (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u)) (Set.Ioi 0) := by
  let C : ℝ := (2 : ℝ) ^ k * (Nat.factorial k : ℝ)
  have hdom : IntegrableOn (fun u : ℝ => C * Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) (0 : ℝ)).const_mul C
  refine hdom.mono'
    ((continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
  have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
  have hnn : 0 ≤ u ^ k * Real.exp (-u) := mul_nonneg (pow_nonneg hu0 k) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hexp : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(1 / 2 : ℝ) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_mul_exp_neg_half_le k hu0) (Real.exp_pos _).le

private lemma pow_mul_exp_neg_tendsto_zero (k : ℕ) :
    Tendsto (fun u : ℝ => u ^ k * Real.exp (-u)) atTop (𝓝 0) := by
  have hpow : ∀ u : ℝ, 0 ≤ u → u ^ (k + 1) * Real.exp (-u) ≤ (Nat.factorial (k + 1) : ℝ) := by
    intro u hu
    have hterm : u ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp u :=
      (Finset.single_le_sum (fun _ _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans
        (Real.sum_le_exp_of_nonneg hu (k + 2))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
    have hkpos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by positivity
    calc u ^ (k + 1) = (Nat.factorial (k + 1) : ℝ) * (u ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by
          field_simp [hkpos.ne']
      _ ≤ (Nat.factorial (k + 1) : ℝ) * Real.exp u := mul_le_mul_of_nonneg_left hterm hkpos.le
  refine squeeze_zero'
    ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => mul_nonneg (pow_nonneg hu k) (Real.exp_pos _).le)
    ((eventually_gt_atTop (0 : ℝ)).mono fun u hu => ?_)
    (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun u : ℝ => (Nat.factorial (k + 1) : ℝ) / u) atTop (𝓝 0))
  rw [le_div_iff₀ hu]
  calc (u ^ k * Real.exp (-u)) * u = u ^ (k + 1) * Real.exp (-u) := by rw [pow_succ]; ring
    _ ≤ (Nat.factorial (k + 1) : ℝ) := hpow u hu.le

private lemma integral_pow_mul_exp_neg_Ioi :
    ∀ k : ℕ, ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u) = (Nat.factorial k : ℝ)
  | 0 => by
    have h0 : (fun u : ℝ => u ^ 0 * Real.exp (-u)) = fun u : ℝ => Real.exp ((-1 : ℝ) * u) := by
      ext u; simp
    rw [h0, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (0 : ℝ)]
    norm_num [Nat.factorial_zero]
  | k + 1 => by
    have ih := integral_pow_mul_exp_neg_Ioi k
    let F : ℝ → ℝ := fun u => u ^ (k + 1) * Real.exp (-u)
    let F' : ℝ → ℝ := fun u =>
      ((k + 1 : ℕ) : ℝ) * (u ^ k * Real.exp (-u)) - u ^ (k + 1) * Real.exp (-u)
    have hcont : ContinuousWithinAt F (Set.Ici 0) 0 :=
      ((continuous_pow (k + 1)).mul (Real.continuous_exp.comp continuous_neg)).continuousAt.continuousWithinAt
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' u) u := fun u _ => by
      refine ((hasDerivAt_pow (k + 1) u).mul (hasDerivAt_neg u).exp).congr_deriv ?_
      dsimp only [F']
      simp only [Nat.add_sub_cancel]
      ring
    have hintF' : IntegrableOn F' (Set.Ioi 0) :=
      ((pow_mul_exp_neg_integrableOn k).const_mul ((k + 1 : ℕ) : ℝ)).sub
        (pow_mul_exp_neg_integrableOn (k + 1))
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hintF'
      (pow_mul_exp_neg_tendsto_zero (k + 1))
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hF'_eq : ∫ u in Set.Ioi (0 : ℝ), F' u =
        ((k + 1 : ℕ) : ℝ) * (∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u)) -
          ∫ u in Set.Ioi (0 : ℝ), u ^ (k + 1) * Real.exp (-u) := by
      have hsub := integral_sub ((pow_mul_exp_neg_integrableOn k).const_mul ((k + 1 : ℕ) : ℝ))
        (pow_mul_exp_neg_integrableOn (k + 1))
      dsimp only [F']
      rw [hsub, MeasureTheory.integral_const_mul]
    rw [hF'_eq, ih] at hftc
    rw [Nat.factorial_succ, Nat.cast_mul]
    linarith

/-- **`RH-GUARD-40` Offset+Excess Cancellation & Pass-2 Arithmetic Witness:**
    (a) Constructive `Set.Ioi 0` gamma-moment witness `(w, R, Q, R₀, inv4s)` with
        `w u = Real.exp (-u) > 0`, strictly increasing positive slope `R u = 2 + u ^ 2`
        above `inv4s = 1` (`R₀ = 2 > inv4s`, `0 < R u - inv4s` on `Ioi 0`), and oscillating
        polynomial `Q u = 3 - u ^ 2`: the offset channel `(R₀ - inv4s) * ∫ w Q = 1 > 0`
        is strictly positive, yet the excess channel `∫ w (R - R₀) Q = -18 < 0` overwhelms
        it so `∫ w (R - inv4s) Q = -17 < 0`.
    (b) Exact Pass-2 rational receipts (`probe_research_pass2_sec51.json`) for `B_{3,1}`
        (`d = 16, i = 14`, no-crossing flip) and `B_{3,2}` (`d = 16, i = 12`, crossing flip). -/
theorem rh_guard_40_offset_excess_cancellation_and_witness :
    (let w : ℝ → ℝ := fun u => Real.exp (-u)
     let R : ℝ → ℝ := fun u => 2 + u ^ 2
     let R₀ : ℝ := 2
     let inv4s : ℝ := 1
     let Q : ℝ → ℝ := fun u => 3 - u ^ 2
     (∀ u : ℝ, 0 < w u) ∧
     StrictMonoOn R (Set.Ioi (0 : ℝ)) ∧
     (∀ u ∈ Set.Ioi (0 : ℝ), R₀ < R u) ∧
     (∀ u ∈ Set.Ioi (0 : ℝ), 0 < R u - inv4s) ∧
     IntegrableOn (fun u => w u * Q u) (Set.Ioi 0) ∧
     IntegrableOn (fun u => w u * (R u - R₀) * Q u) (Set.Ioi 0) ∧
     IntegrableOn (fun u => w u * (R u - inv4s) * Q u) (Set.Ioi 0) ∧
     0 < (R₀ - inv4s) * (∫ u in Set.Ioi (0 : ℝ), w u * Q u) ∧
     (R₀ - inv4s) * (∫ u in Set.Ioi (0 : ℝ), w u * Q u) +
       (∫ u in Set.Ioi (0 : ℝ), w u * (R u - R₀) * Q u) =
       (∫ u in Set.Ioi (0 : ℝ), w u * (R u - inv4s) * Q u) ∧
     (∫ u in Set.Ioi (0 : ℝ), w u * (R u - inv4s) * Q u) < 0) ∧
    (((687794 : ℚ) / 10 ^ 9) + (-795385 / 10 ^ 9) = -107591 / 10 ^ 9 ∧
     ((687794 : ℚ) / 10 ^ 9) + (-795385 / 10 ^ 9) < 0) ∧
    (((-162611 : ℚ) / 10 ^ 9) + (-8056 / 10 ^ 9) = -170667 / 10 ^ 9 ∧
     ((-162611 : ℚ) / 10 ^ 9) + (-8056 / 10 ^ 9) < 0) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  dsimp only
  have h0 := pow_mul_exp_neg_integrableOn 0
  have h2 := pow_mul_exp_neg_integrableOn 2
  have h4 := pow_mul_exp_neg_integrableOn 4
  have hwQ : IntegrableOn (fun u : ℝ => Real.exp (-u) * (3 - u ^ 2)) (Set.Ioi 0) :=
    ((h0.const_mul 3).sub h2).congr
      (Eventually.of_forall fun u => by simp only [Pi.sub_apply, pow_zero, one_mul]; ring)
  have hwRQ : IntegrableOn (fun u : ℝ => Real.exp (-u) * (2 + u ^ 2 - 2) * (3 - u ^ 2)) (Set.Ioi 0) :=
    ((h2.const_mul 3).sub h4).congr
      (Eventually.of_forall fun u => by simp only [Pi.sub_apply]; ring)
  have hwAll : IntegrableOn (fun u : ℝ => Real.exp (-u) * (2 + u ^ 2 - 1) * (3 - u ^ 2)) (Set.Ioi 0) :=
    (hwQ.add hwRQ).congr
      (Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring)
  have hI_off : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (3 - u ^ 2) = 1 := by
    have heq : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (3 - u ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), (3 * (u ^ 0 * Real.exp (-u)) - u ^ 2 * Real.exp (-u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    rw [heq, integral_sub (h0.const_mul 3) h2, MeasureTheory.integral_const_mul,
      integral_pow_mul_exp_neg_Ioi 0, integral_pow_mul_exp_neg_Ioi 2]
    norm_num [Nat.factorial_succ, Nat.factorial_zero]
  have hI_exc : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (2 + u ^ 2 - 2) * (3 - u ^ 2) = -18 := by
    have heq : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (2 + u ^ 2 - 2) * (3 - u ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), (3 * (u ^ 2 * Real.exp (-u)) - u ^ 4 * Real.exp (-u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    rw [heq, integral_sub (h2.const_mul 3) h4, MeasureTheory.integral_const_mul,
      integral_pow_mul_exp_neg_Ioi 2, integral_pow_mul_exp_neg_Ioi 4]
    norm_num [Nat.factorial_succ, Nat.factorial_zero]
  have hsplit : (2 - 1 : ℝ) * (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (3 - u ^ 2)) +
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (2 + u ^ 2 - 2) * (3 - u ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (2 + u ^ 2 - 1) * (3 - u ^ 2) := by
    rw [← MeasureTheory.integral_const_mul, ← integral_add (hwQ.const_mul (2 - 1 : ℝ)) hwRQ]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  refine ⟨fun u => Real.exp_pos (-u), ?_, ?_, ?_, hwQ, hwRQ, hwAll, ?_, hsplit, ?_⟩
  · intro x hx y hy hxy
    have hx0 : 0 < x := hx
    nlinarith
  · intro u hu
    have hu0 : 0 < u := hu
    nlinarith
  · intro u hu
    have hu0 : 0 < u := hu
    nlinarith
  · rw [hI_off]; norm_num
  · rw [← hsplit, hI_off, hI_exc]; norm_num

end

#print axioms assocLaguerreQ_critical_point_ibp_offset_excess_split
#print axioms noCrossingBlock_slope_factor_pos
#print axioms rh_guard_40_offset_excess_cancellation_and_witness

end ExactFlickerTheorem.RiemannHypothesis.Research.OffsetAwareLaguerreIBPAndGuard40Bridge
