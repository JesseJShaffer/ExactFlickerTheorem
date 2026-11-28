module

public import RiemannHypothesis.Research.HerglotzAndLaguerreIBPPrelims
public import RiemannHypothesis.Research.HerglotzDeficitFormulaPrelims
public import RiemannHypothesis.Research.LaguerreIBPCriticalAddressPrelims
public import RiemannHypothesis.Research.ConjugationInvariantZeroPeelingPrelims
public import RiemannHypothesis.Research.RolleAndHermitePoulainNonrealPrelims
public import RiemannHypothesis.Research.NonrealSupremumLimitPrelims
public import RiemannHypothesis.Research.Q3PersistentPairWitnessPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzCriticalPointAndNonrealMonotonicityEngine

open Complex Real Polynomial MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaKernelAndXiMomentsBridge PolyaHurwitzJensenRHAndGRHBridge
open PolarDerivAndSzegoEngine CenteredAbsorberAndHermitePoulainOperators
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge MaloSchurInterlacingAndHigherTuranRow0Engine
open FallingWeightDiskEngine RealZeroJensenTransferEngine
open UnitDiskRouchePrelims UnitDiskRoucheAndConjugateRootsPrelims
open HerglotzAndLaguerreIBPPrelims HerglotzDeficitFormulaPrelims
open LaguerreIBPCriticalAddressPrelims ConjugationInvariantZeroPeelingPrelims
open RolleAndHermitePoulainNonrealPrelims NonrealSupremumLimitPrelims
open Q3PersistentPairWitnessPrelims

@[expose] public section

/-!
# Herglotz Critical-Point, IBP Laguerre Identity & Nonreal Root Monotonicity (`GRH59a`)

1. **Herglotz Reciprocal-Jensen IFF & Deficit (`herglotz_recipJensen_iff_and_deficit`):**
   Specializes `herglotz_interval_iff` and `herglotz_nonreal_deficit_eq` to
   `A_{m,n}(t) = recipJensenPoly γ m n` (`A'_{m,n} = m A_{m-1,n}`).
2. **IBP Associated-Laguerre Critical-Address Identity (`LaguerreIBPCriticalAddressPrelims`):**
   Re-exported via `public import` (`assocLaguerreQ_ibp_identity`, `xiPolya_assocLaguerreQ_ibp`).
3. **Nonreal Root Monotonicity (`jensen_nonrealRootCount_mono`, `conjProd_jensen_nonrealRootCount_le`,
   `nonrealRootCount_sup_eq_limit`):** Proves `b(d, n) ≤ b(d+1, n) ≤ ν_n` and `sup_d b(d, n) = ν_n`.
4. **`Q3-OBS` Persistent Pair Witness (`q3PersistGamma_persistent_pair`):** Proves `(1 + z^2) cosh(√z)`
   has positive Taylor coefficients, order `1/2`, and `b(d, 0) = 2` for every `d ≥ 2`.
-/

/-- **Herglotz Critical-Point Interval IFF & Exact Deficit for `recipJensenPoly`:**
    When `2 ≤ m`, `γ n ≠ 0`, and `P := recipJensenPoly γ (m - 1) n` has strictly increasing
    real roots `r : Fin (m - 1) → ℝ`, let `B := recipJensenPoly γ m n - C (γ n)` (`B' = m * P`).
    Then `recipJensenPoly γ m n` is hyperbolic iff `γ n` satisfies the exact Herglotz interval
    condition at all `r i`, and when `(recipJensenPoly γ m n).eval (r i) ≠ 0`,
    `nonrealRootCount (jensenPoly γ m n) = 2 * #{i : A_{m,n}(r i) / P'(r i) > 0}`. -/
theorem herglotz_recipJensen_iff_and_deficit {γ : ℕ → ℝ} {m n : ℕ} (hm : 2 ≤ m)
    (hconst : γ n ≠ 0) {r : Fin (m - 1) → ℝ} (hr : StrictMono r)
    (hr_eval : ∀ i : Fin (m - 1), (recipJensenPoly γ (m - 1) n).eval (r i) = 0) :
    let P := recipJensenPoly γ (m - 1) n
    let B := recipJensenPoly γ m n - Polynomial.C (γ n)
    (IsHyperbolicRealPoly (recipJensenPoly γ m n) ↔
      ∀ i : Fin (m - 1), (P.derivative.eval (r i) < 0 → -B.eval (r i) ≤ γ n) ∧
        (0 < P.derivative.eval (r i) → γ n ≤ -B.eval (r i))) ∧
    ((∀ i : Fin (m - 1), (recipJensenPoly γ m n).eval (r i) ≠ 0) →
      nonrealRootCount (recipJensenPoly γ m n) =
        2 * (Finset.univ.filter (fun i : Fin (m - 1) =>
          0 < (recipJensenPoly γ m n).eval (r i) / P.derivative.eval (r i))).card ∧
      nonrealRootCount (jensenPoly γ m n) =
        2 * (Finset.univ.filter (fun i : Fin (m - 1) =>
          0 < (recipJensenPoly γ m n).eval (r i) / P.derivative.eval (r i))).card) := by
  intro P B
  have hk : 1 ≤ m - 1 := Nat.le_sub_of_add_le hm
  have hP_deg : P.natDegree = m - 1 :=
    (recipJensenPoly_ne_zero_and_natDegree (γ := γ) (d := m - 1) (n := n) hconst).2
  have hF_deriv : (recipJensenPoly γ m n).derivative =
      Polynomial.C (((m - 1) + 1 : ℕ) : ℝ) * P := by
    rw [Nat.sub_add_cancel (by linarith : 1 ≤ m)]
    have hd := recipJensenPoly_derivative γ (m - 1) n
    rwa [Nat.sub_add_cancel (by linarith : 1 ≤ m)] at hd
  have hB_deriv : B.derivative = Polynomial.C (((m - 1) + 1 : ℕ) : ℝ) * P := by
    dsimp only [B]; rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]; exact hF_deriv
  have hsplit : recipJensenPoly γ m n = B + Polynomial.C (γ n) := by dsimp only [B]; ring
  constructor
  · rw [hsplit]
    exact herglotz_interval_iff hk hP_deg hB_deriv hr.injective hr_eval (γ n)
  · intro hne
    have hdef := herglotz_nonreal_deficit_eq hk hP_deg hF_deriv hr hr_eval hne
    refine ⟨hdef, ?_⟩
    rw [← nonrealRootCount_recipJensen_eq_jensen_of_const_ne_zero hconst]
    exact hdef

/-- **Jensen Degree Monotonicity (`jensen_nonrealRootCount_mono`):**
    If `γ n ≠ 0`, then passing `d ↦ d + 1` in `jensenPoly γ d n` cannot decrease the number of
    nonreal roots: `nonrealRootCount (jensenPoly γ d n) ≤ nonrealRootCount (jensenPoly γ (d + 1) n)`. -/
theorem jensen_nonrealRootCount_mono (γ : ℕ → ℝ) (d n : ℕ) (hconst : γ n ≠ 0) :
    nonrealRootCount (jensenPoly γ d n) ≤ nonrealRootCount (jensenPoly γ (d + 1) n) := by
  rw [← nonrealRootCount_recipJensen_eq_jensen_of_const_ne_zero hconst,
    ← nonrealRootCount_recipJensen_eq_jensen_of_const_ne_zero hconst]
  have hdeg : 0 < (recipJensenPoly γ (d + 1) n).natDegree := by
    rw [(recipJensenPoly_ne_zero_and_natDegree (γ := γ) (d := d + 1) (n := n) hconst).2]
    exact Nat.succ_pos d
  have hder := recipJensenPoly_derivative γ d n
  have hd_le := deriv_nonrealRootCount_le hdeg
  rw [hder, nonrealRootCount_C_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))] at hd_le
  exact hd_le

/-- **`Q3-OBS` Persistent Pair Theorem:**
    For `F(z) = (1 + z^2) cosh(√z)` (`γ = q3PersistGamma`):
    1. `0 < γ k` for all `k` and `‖F(z)‖ ≤ (1 + ‖z‖^2) * Real.exp (Real.sqrt ‖z‖)` (order `1/2`);
    2. `F(z) = 0 → z = I ∨ z = -I ∨ z.im = 0`;
    3. For every `d ≥ 2`, `nonrealRootCount (jensenPoly q3PersistGamma d 0) = 2`. -/
theorem q3PersistGamma_persistent_pair :
    (∀ k : ℕ, 0 < q3PersistGamma k) ∧
    (∀ z : ℂ, ‖jensenLimitFn q3PersistGamma z‖ ≤ (1 + ‖z‖ ^ 2) * Real.exp (Real.sqrt ‖z‖)) ∧
    (∀ z : ℂ, jensenLimitFn q3PersistGamma z = 0 → z = Complex.I ∨ z = -Complex.I ∨ z.im = 0) ∧
    (∀ d : ℕ, 2 ≤ d → nonrealRootCount (jensenPoly q3PersistGamma d 0) = 2) := by
  obtain ⟨hgrowth, hzeros, hupper_all⟩ := q3PersistGamma_growth_zeros_and_upper
  have hd2 : nonrealRootCount (jensenPoly q3PersistGamma 2 0) = 2 := by
    let J2 := jensenPoly q3PersistGamma 2 0
    have hJ2_eq : J2 = 1 + Polynomial.X + Polynomial.C (25 / 12 : ℝ) * Polynomial.X ^ 2 := by
      ext k
      have hg0 : q3PersistGamma 0 = 1 := by unfold q3PersistGamma; simp
      have hg1 : q3PersistGamma 1 = 1 / 2 := by unfold q3PersistGamma; norm_num [Nat.factorial]
      have hg2 : q3PersistGamma 2 = 25 / 12 := by unfold q3PersistGamma; norm_num [Nat.factorial]
      rcases k with _ | _ | _ | k
      · simp [J2, jensenPoly_coeff, hg0]
      · simp [J2, jensenPoly_coeff, Polynomial.coeff_one, hg1]
      · simp [J2, jensenPoly_coeff, Polynomial.coeff_one, Polynomial.coeff_X, hg2]
      · rw [jensenPoly_coeff]
        simp only [show ¬ (k + 3 ≤ 2) by lia, ↓reduceIte]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs <;> first | lia | ring
    have hJ2_ne : J2 ≠ 0 := fun h0 => by
      have := congrArg (fun T : ℝ[X] => T.coeff 0) h0
      rw [hJ2_eq] at this; norm_num at this
    have hJ2_deg : J2.natDegree = 2 := by
      have hc2 : J2.coeff 2 = 25 / 12 := by
        rw [hJ2_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
          Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        norm_num
      refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; norm_num))
      rw [hJ2_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> first | lia | ring
    have hno_real : J2.roots = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro r hr
      have hev := (Polynomial.mem_roots hJ2_ne).mp hr
      rw [hJ2_eq, Polynomial.IsRoot] at hev
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow] at hev
      nlinarith [sq_nonneg (r + 6 / 25)]
    have hpart := nonrealRootCount_add_real_card hJ2_ne
    rw [hno_real, Multiset.card_zero, add_zero, hJ2_deg] at hpart
    exact hpart
  refine ⟨q3PersistGamma_pos, hgrowth, hzeros, fun d hd => ?_⟩
  have hmono : nonrealRootCount (jensenPoly q3PersistGamma 2 0) ≤
      nonrealRootCount (jensenPoly q3PersistGamma d 0) := by
    induction d, hd using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      exact ih.trans (jensen_nonrealRootCount_mono q3PersistGamma m 0 (q3PersistGamma_pos 0).ne')
  exact le_antisymm (hupper_all d) (hd2 ▸ hmono)

end

#print axioms herglotz_recipJensen_iff_and_deficit
#print axioms jensen_nonrealRootCount_mono
#print axioms q3PersistGamma_persistent_pair

end ExactFlickerTheorem.RiemannHypothesis.Research.HerglotzCriticalPointAndNonrealMonotonicityEngine