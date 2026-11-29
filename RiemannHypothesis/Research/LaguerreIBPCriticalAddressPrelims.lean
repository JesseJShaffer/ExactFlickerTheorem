module

public import RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
public import RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LaguerreIBPCriticalAddressPrelims

open Complex Real Polynomial MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research
open PolyaKernelAndXiMomentsBridge
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge

@[expose] public section

/-!
# IBP Associated-Laguerre Critical-Address Integral Identity (`GRH59a`)

Proves the exact integration-by-parts identity relating `A_{m,n}(-s)` and `A_{m-1,n}(-s)`
(`recipJensenPoly γ m n`) to `-∫₀^∞ u^{2n} (y Φ(u) + (u/2) Φ'(u)) Q_{m-1}^{(n+1/2)}(y) du`
with `y = u^2 / (4s)`, and specializes unconditionally to `(polyaKernelPhi, polyaKernelPhiDeriv)`.
-/

/-- Normalization weight `a_k = k! / (2k)!`. -/
noncomputable def polyaEvenWeight (k : ℕ) : ℝ :=
  (Nat.factorial k : ℝ) / (Nat.factorial (2 * k) : ℝ)

/-- Associated-Laguerre critical-address polynomial `Q_{m-1}^{(n + 1/2)}(y)` in descending-factorial
    form: `∑_{j=0}^{m-1} (-1)^j C(m-1, j) (4^j a_{n+j} / a_n) y^j`. -/
noncomputable def assocLaguerreQ (m_minus_1 n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m_minus_1 + 1),
    (-1 : ℝ) ^ j * (Nat.choose m_minus_1 j : ℝ) *
      ((4 : ℝ) ^ j * (polyaEvenWeight (n + j) / polyaEvenWeight n)) * y ^ j

private lemma polyaEvenWeight_pos (k : ℕ) : 0 < polyaEvenWeight k := by
  unfold polyaEvenWeight; positivity

private lemma polyaEvenWeight_recurrence (k : ℕ) :
    polyaEvenWeight k = 4 * ((k : ℝ) + 1 / 2) * polyaEvenWeight (k + 1) := by
  unfold polyaEvenWeight
  rw [Nat.mul_add, mul_one, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k),
    Nat.factorial_succ k]
  push_cast
  have h1 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : (Nat.factorial (2 * k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  field_simp [h1, h2]
  ring

private lemma ibp_pow_deriv_identity {Φ Φ' : ℝ → ℝ} (k : ℕ)
    (hcont : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint0 : IntegrableOn (fun u => u ^ (2 * k) * Φ u) (Set.Ioi 0))
    (hint1 : IntegrableOn (fun u => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0))
    (htop : Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0)) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k + 1) * Φ' u =
      -(((2 * k + 1 : ℕ) : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u) := by
  let g : ℝ → ℝ := fun u => u ^ (2 * k + 1) * Φ u
  let g' : ℝ → ℝ := fun u => ((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * Φ u + u ^ (2 * k + 1) * Φ' u
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 :=
    ((continuous_pow (2 * k + 1)).continuousAt.continuousWithinAt).mul hcont
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' u) u := fun u hu => by
    refine ((hasDerivAt_pow (2 * k + 1) u).mul (hderiv u hu)).congr_deriv ?_
    dsimp only [g']; simp
  have hg'_int : IntegrableOn g' (Set.Ioi 0) :=
    ((hint0.const_mul ((2 * k + 1 : ℕ) : ℝ)).congr (Filter.Eventually.of_forall fun u => by ring)).add hint1
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int htop
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hg'_eq : g' = (fun u => ((2 * k + 1 : ℕ) : ℝ) * (u ^ (2 * k) * Φ u)) + (fun u => u ^ (2 * k + 1) * Φ' u) := by
    ext u; dsimp only [g', Pi.add_apply]; ring
  have hadd : ∫ u in Set.Ioi (0 : ℝ), g' u =
      (∫ u in Set.Ioi (0 : ℝ), ((2 * k + 1 : ℕ) : ℝ) * (u ^ (2 * k) * Φ u)) +
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k + 1) * Φ' u) := by
    rw [hg'_eq]
    exact integral_add (hint0.const_mul _) hint1
  rw [hadd, MeasureTheory.integral_const_mul] at hftc
  linarith

private lemma laguerre_ibp_binom_sum (m n : ℕ) (hm : 1 ≤ m) (c : ℕ → ℝ) :
    ((m : ℝ) + (n : ℝ) - 1 / 2) * (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * c k) -
      ((m - 1 : ℕ) : ℝ) * (∑ k ∈ Finset.range m, (Nat.choose (m - 1) k : ℝ) * c k) =
      ∑ j ∈ Finset.range m, (Nat.choose (m - 1) j : ℝ) * ((n : ℝ) + (j : ℝ) + 1 / 2) * (c j + c (j + 1)) := by
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hrhs_split :
      ∑ j ∈ Finset.range m, (Nat.choose (m - 1) j : ℝ) * ((n : ℝ) + (j : ℝ) + 1 / 2) * (c j + c (j + 1)) =
      (∑ k ∈ Finset.range m, (Nat.choose (m - 1) k : ℝ) * ((n : ℝ) + (k : ℝ) + 1 / 2) * c k) +
      (∑ j ∈ Finset.range m, (Nat.choose (m - 1) j : ℝ) * ((n : ℝ) + (j : ℝ) + 1 / 2) * c (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  let lhsTerm : ℕ → ℝ := fun k =>
    (((m : ℝ) + (n : ℝ) - 1 / 2) * (Nat.choose m k : ℝ) -
      ((m - 1 : ℕ) : ℝ) * (Nat.choose (m - 1) k : ℝ)) * c k
  have hlhs_eq :
      ((m : ℝ) + (n : ℝ) - 1 / 2) * (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * c k) -
        ((m - 1 : ℕ) : ℝ) * (∑ k ∈ Finset.range m, (Nat.choose (m - 1) k : ℝ) * c k) =
      ∑ k ∈ Finset.range (m + 1), lhsTerm k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hpad : ∑ k ∈ Finset.range m, ((m - 1 : ℕ) : ℝ) * ((Nat.choose (m - 1) k : ℝ) * c k) =
        ∑ k ∈ Finset.range (m + 1), ((m - 1 : ℕ) : ℝ) * ((Nat.choose (m - 1) k : ℝ) * c k) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.sub_lt hm one_pos), Nat.cast_zero,
        zero_mul, mul_zero, add_zero]
    rw [hpad, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [lhsTerm]; ring
  rw [hlhs_eq, hrhs_split]
  have h1_pad : ∑ k ∈ Finset.range m, (Nat.choose (m - 1) k : ℝ) * ((n : ℝ) + (k : ℝ) + 1 / 2) * c k =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (m - 1) k : ℝ) * ((n : ℝ) + (k : ℝ) + 1 / 2) * c k := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.sub_lt hm one_pos), Nat.cast_zero,
      zero_mul, zero_mul, add_zero]
  have h2_pad : ∑ j ∈ Finset.range m, (Nat.choose (m - 1) j : ℝ) * ((n : ℝ) + (j : ℝ) + 1 / 2) * c (j + 1) =
      ∑ k ∈ Finset.range (m + 1),
        (if k = 0 then (0 : ℝ) else (Nat.choose (m - 1) (k - 1) : ℝ) * ((n : ℝ) + ((k - 1 : ℕ) : ℝ) + 1 / 2) * c k) := by
    have h0 : (if (0 : ℕ) = 0 then (0 : ℝ) else
        (Nat.choose (m - 1) (0 - 1) : ℝ) * ((n : ℝ) + ((0 - 1 : ℕ) : ℝ) + 1 / 2) * c 0) = 0 := rfl
    rw [Finset.sum_range_succ' _ m, h0, add_zero]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [h1_pad, h2_pad, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [lhsTerm, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_sub hm, Nat.cast_zero,
      add_zero, ↓reduceIte]
    ring
  · simp only [hk_pos.ne', ↓reduceIte]
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
    have hpas : (Nat.choose m k : ℝ) = (Nat.choose (m - 1) k : ℝ) + (Nat.choose (m - 1) (k - 1) : ℝ) := by
      have hid : Nat.choose m k = Nat.choose (m - 1) (k - 1) + Nat.choose (m - 1) k := by
        simpa [Nat.succ_eq_add_one, hm_eq, Nat.sub_add_cancel hk_pos] using
          Nat.choose_succ_succ (m - 1) (k - 1)
      exact_mod_cast (by linarith : Nat.choose m k = Nat.choose (m - 1) k + Nat.choose (m - 1) (k - 1))
    have hident : k * Nat.choose (m - 1) k = (m - k) * Nat.choose (m - 1) (k - 1) := by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · have hr := Nat.choose_succ_right_eq (m - 1) (k - 1)
        rw [Nat.sub_add_cancel hk_pos] at hr
        have hsub : m - 1 - (k - 1) = m - k := by lia
        rw [hsub] at hr
        linarith
      · simp [Nat.choose_eq_zero_of_lt (Nat.sub_lt hm one_pos)]
    have hidentR : (k : ℝ) * (Nat.choose (m - 1) k : ℝ) =
        ((m : ℝ) - (k : ℝ)) * (Nat.choose (m - 1) (k - 1) : ℝ) := by
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hident
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkm] at hcast
      exact hcast
    dsimp only [lhsTerm]
    rw [hm_sub, hk_sub, hpas]
    linear_combination -c k * hidentR

/-- **All-`(m, n)` IBP Associated-Laguerre Identity (`assocLaguerreQ_ibp_identity`):**
    For any kernel `(Φ, Φ')` with `ContinuousWithinAt Φ (Ici 0) 0`, `HasDerivAt Φ (Φ' u) u` on `Ioi 0`,
    moment integrability `IntegrableOn (u^{2k} Φ u) (Ioi 0)` and `IntegrableOn (u^{2k+1} Φ' u) (Ioi 0)`,
    and boundary decay `u^{2k+1} Φ(u) → 0` at `+∞`, setting `γ k := a_k * ∫_0^∞ u^{2k} Φ(u) du`,
    for every `1 ≤ m`, `n : ℕ`, and `0 < s`:
    `(m + n - 1/2) A_{m,n}(-s) / (a_n (-s)^m) - (m - 1) A_{m-1,n}(-s) / (a_n (-s)^{m-1})`
    `= - ∫_0^∞ u^{2n} ((u^2/(4s)) Φ(u) + (u/2) Φ'(u)) Q_{m-1}^{(n+1/2)}(u^2/(4s)) du`. -/
theorem assocLaguerreQ_ibp_identity {Φ Φ' : ℝ → ℝ}
    (hcont : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint0 : ∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k) * Φ u) (Set.Ioi 0))
    (hint1 : ∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0))
    (htop : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0))
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    let γ : ℕ → ℝ := fun k => polyaEvenWeight k * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    ((m : ℝ) + (n : ℝ) - 1 / 2) * (recipJensenPoly γ m n).eval (-s) / (polyaEvenWeight n * (-s) ^ m) -
      ((m - 1 : ℕ) : ℝ) * (recipJensenPoly γ (m - 1) n).eval (-s) / (polyaEvenWeight n * (-s) ^ (m - 1)) =
    - ∫ u in Set.Ioi (0 : ℝ),
        u ^ (2 * n) * ((u ^ 2 / (4 * s)) * Φ u + (u / 2) * Φ' u) *
          assocLaguerreQ (m - 1) n (u ^ 2 / (4 * s)) := by
  intro γ
  let M : ℕ → ℝ := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
  let c : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * (γ (n + k) / polyaEvenWeight n) / s ^ k
  have hrecip_c : ∀ d : ℕ, (recipJensenPoly γ d n).eval (-s) / (polyaEvenWeight n * (-s) ^ d) =
      ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * c k := fun d => by
    rw [recipJensenPoly_eval_eq, Finset.sum_div]
    rw [← Finset.sum_range_reflect (fun k => (Nat.choose d k : ℝ) * γ (n + d - k) * (-s) ^ k / (polyaEvenWeight n * (-s) ^ d)) (d + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_sub : d + 1 - 1 - k = d - k := by lia
    rw [hk_sub, Nat.choose_symm hkd, show n + d - (d - k) = n + k by lia]
    dsimp only [c]
    have hpow : (-s) ^ (d - k) / (-s) ^ d = (-1 : ℝ) ^ k / s ^ k := by
      have hs0 : s ≠ 0 := hs.ne'
      have hsplit : (-s) ^ d = (-s) ^ k * (-s) ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkd]
      have hneg_inv : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k :=
        inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)
      rw [hsplit, div_mul_cancel_right₀ (pow_ne_zero _ (neg_ne_zero.mpr hs0)), neg_eq_neg_one_mul,
        mul_pow, div_eq_mul_inv, mul_inv, hneg_inv]
    have han0 : polyaEvenWeight n ≠ 0 := (polyaEvenWeight_pos n).ne'
    calc (Nat.choose d k : ℝ) * γ (n + k) * (-s) ^ (d - k) / (polyaEvenWeight n * (-s) ^ d)
        = (Nat.choose d k : ℝ) * (γ (n + k) / polyaEvenWeight n) * ((-s) ^ (d - k) / (-s) ^ d) := by ring
      _ = (Nat.choose d k : ℝ) * ((-1 : ℝ) ^ k * (γ (n + k) / polyaEvenWeight n) / s ^ k) := by
          rw [hpow]; ring
  have hlhs_sum :
      ((m : ℝ) + (n : ℝ) - 1 / 2) * (recipJensenPoly γ m n).eval (-s) / (polyaEvenWeight n * (-s) ^ m) -
        ((m - 1 : ℕ) : ℝ) * (recipJensenPoly γ (m - 1) n).eval (-s) / (polyaEvenWeight n * (-s) ^ (m - 1)) =
      ∑ j ∈ Finset.range m, (Nat.choose (m - 1) j : ℝ) * ((n : ℝ) + (j : ℝ) + 1 / 2) * (c j + c (j + 1)) := by
    have h1 := hrecip_c m
    have h2 := hrecip_c (m - 1)
    rw [Nat.sub_add_cancel hm] at h2
    rw [mul_div_assoc, h1, mul_div_assoc, h2]
    exact laguerre_ibp_binom_sum m n hm c
  have hterm_int : ∀ j : ℕ,
      let wj : ℝ := (-1 : ℝ) ^ j * (Nat.choose (m - 1) j : ℝ) *
        (polyaEvenWeight (n + j) / polyaEvenWeight n) / s ^ j
      IntegrableOn (fun u : ℝ => wj * (u ^ (2 * (n + j) + 2) / (4 * s) * Φ u +
          u ^ (2 * (n + j) + 1) / 2 * Φ' u)) (Set.Ioi 0) ∧
      - ∫ u in Set.Ioi (0 : ℝ), wj * (u ^ (2 * (n + j) + 2) / (4 * s) * Φ u +
          u ^ (2 * (n + j) + 1) / 2 * Φ' u) =
        (Nat.choose (m - 1) j : ℝ) * ((n : ℝ) + (j : ℝ) + 1 / 2) * (c j + c (j + 1)) := by
    intro j wj
    have hiA : IntegrableOn (fun u : ℝ => (1 / (4 * s)) * (u ^ (2 * (n + j + 1)) * Φ u)) (Set.Ioi 0) :=
      (hint0 (n + j + 1)).const_mul _
    have hiB : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * (u ^ (2 * (n + j) + 1) * Φ' u)) (Set.Ioi 0) :=
      (hint1 (n + j)).const_mul _
    have hi_sum : IntegrableOn (fun u : ℝ => u ^ (2 * (n + j) + 2) / (4 * s) * Φ u +
        u ^ (2 * (n + j) + 1) / 2 * Φ' u) (Set.Ioi 0) :=
      (hiA.add hiB).congr_fun (fun u _ => by
        dsimp only [Pi.add_apply]
        rw [show 2 * (n + j + 1) = 2 * (n + j) + 2 by ring]; ring) measurableSet_Ioi
    refine ⟨hi_sum.const_mul wj, ?_⟩
    rw [MeasureTheory.integral_const_mul]
    have hsplit_int : ∫ u in Set.Ioi (0 : ℝ),
        (u ^ (2 * (n + j) + 2) / (4 * s) * Φ u + u ^ (2 * (n + j) + 1) / 2 * Φ' u) =
        (1 / (4 * s)) * M (n + j + 1) + (1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + j) + 1) * Φ' u := by
      have heq : (fun u : ℝ => u ^ (2 * (n + j) + 2) / (4 * s) * Φ u + u ^ (2 * (n + j) + 1) / 2 * Φ' u) =
          (fun u : ℝ => (1 / (4 * s)) * (u ^ (2 * (n + j + 1)) * Φ u) +
            (1 / 2 : ℝ) * (u ^ (2 * (n + j) + 1) * Φ' u)) := by
        ext u; rw [show 2 * (n + j + 1) = 2 * (n + j) + 2 by ring]; ring
      rw [heq, integral_add hiA hiB, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hsplit_int, ibp_pow_deriv_identity (n + j) hcont hderiv (hint0 (n + j)) (hint1 (n + j)) (htop (n + j))]
    have hrec : polyaEvenWeight (n + j) = 4 * (((n + j : ℕ) : ℝ) + 1 / 2) * polyaEvenWeight (n + j + 1) :=
      polyaEvenWeight_recurrence (n + j)
    have han0 : polyaEvenWeight n ≠ 0 := (polyaEvenWeight_pos n).ne'
    have hanz : polyaEvenWeight (n + j + 1) ≠ 0 := (polyaEvenWeight_pos (n + j + 1)).ne'
    have hM0 : γ (n + j) = polyaEvenWeight (n + j) * M (n + j) := rfl
    have hM1 : γ (n + (j + 1)) = polyaEvenWeight (n + j + 1) * M (n + j + 1) := by
      rw [← add_assoc]
    dsimp only [wj, c]
    rw [hM0, hM1, hrec, pow_succ s j, pow_succ (-1 : ℝ) j]
    push_cast
    have hs0 : s ≠ 0 := hs.ne'
    have hM_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + j)) * Φ u) = M (n + j) := rfl
    rw [hM_eq]
    field_simp [han0, hanz, hs0]
    ring
  have hsum_eq :
      (fun u : ℝ => u ^ (2 * n) * ((u ^ 2 / (4 * s)) * Φ u + (u / 2) * Φ' u) *
          assocLaguerreQ (m - 1) n (u ^ 2 / (4 * s))) =
      fun u : ℝ => ∑ j ∈ Finset.range m,
        ((-1 : ℝ) ^ j * (Nat.choose (m - 1) j : ℝ) * (polyaEvenWeight (n + j) / polyaEvenWeight n) / s ^ j) *
          (u ^ (2 * (n + j) + 2) / (4 * s) * Φ u + u ^ (2 * (n + j) + 1) / 2 * Φ' u) := by
    ext u
    unfold assocLaguerreQ
    rw [Nat.sub_add_cancel hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow4 : (4 : ℝ) ^ j * (u ^ 2 / (4 * s)) ^ j = u ^ (2 * j) / s ^ j := by
      rw [div_pow, mul_pow, ← pow_mul]
      have h40 : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h40, hs.ne']
    have hu_exp1 : u ^ (2 * n) * u ^ (2 * j) * u ^ 2 = u ^ (2 * (n + j) + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hu_exp2 : u ^ (2 * n) * u ^ (2 * j) * u = u ^ (2 * (n + j) + 1) := by
      conv_lhs => rhs; rw [← pow_one u]
      rw [← pow_add, ← pow_add]; congr 1; ring
    calc u ^ (2 * n) * ((u ^ 2 / (4 * s)) * Φ u + (u / 2) * Φ' u) *
          ((-1 : ℝ) ^ j * (Nat.choose (m - 1) j : ℝ) *
            ((4 : ℝ) ^ j * (polyaEvenWeight (n + j) / polyaEvenWeight n)) * (u ^ 2 / (4 * s)) ^ j)
        = ((-1 : ℝ) ^ j * (Nat.choose (m - 1) j : ℝ) * (polyaEvenWeight (n + j) / polyaEvenWeight n)) *
            ((4 : ℝ) ^ j * (u ^ 2 / (4 * s)) ^ j) * u ^ (2 * n) * ((u ^ 2 / (4 * s)) * Φ u + (u / 2) * Φ' u) := by ring
      _ = ((-1 : ℝ) ^ j * (Nat.choose (m - 1) j : ℝ) * (polyaEvenWeight (n + j) / polyaEvenWeight n) / s ^ j) *
            ((u ^ (2 * n) * u ^ (2 * j) * u ^ 2) / (4 * s) * Φ u + (u ^ (2 * n) * u ^ (2 * j) * u) / 2 * Φ' u) := by
          rw [hpow4]; ring
      _ = _ := by rw [hu_exp1, hu_exp2]
  have hsum_int : ∀ (S : Finset ℕ) (F : ℕ → ℝ → ℝ),
      (∀ j ∈ S, IntegrableOn (F j) (Set.Ioi 0)) →
      IntegrableOn (fun u => ∑ j ∈ S, F j u) (Set.Ioi 0) := by
    intro S F hF
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hFa : IntegrableOn (F a) (Set.Ioi 0) := hF a (Finset.mem_insert_self _ _)
      have hFs : IntegrableOn (fun u => ∑ j ∈ s, F j u) (Set.Ioi 0) :=
        ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      exact (hFa.add hFs).congr_fun
        (fun u _ => by change F a u + ∑ j ∈ s, F j u = ∑ j ∈ insert a s, F j u; exact (Finset.sum_insert (f := fun j => F j u) ha).symm)
        measurableSet_Ioi
  have hint_finset : ∀ (S : Finset ℕ) (F : ℕ → ℝ → ℝ),
      (∀ j ∈ S, IntegrableOn (F j) (Set.Ioi 0)) →
      ∫ u in Set.Ioi (0 : ℝ), (∑ j ∈ S, F j u) = ∑ j ∈ S, ∫ u in Set.Ioi (0 : ℝ), F j u := by
    intro S F hF
    induction S using Finset.induction_on with
    | empty => simp [MeasureTheory.integral_zero]
    | @insert a s ha ih =>
      have hFa : IntegrableOn (F a) (Set.Ioi 0) := hF a (Finset.mem_insert_self _ _)
      have hFs : IntegrableOn (fun u => ∑ j ∈ s, F j u) (Set.Ioi 0) :=
        hsum_int s F (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      have hcongr : ∫ u in Set.Ioi (0 : ℝ), (∑ j ∈ insert a s, F j u) =
          ∫ u in Set.Ioi (0 : ℝ), (F a u + ∑ j ∈ s, F j u) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ => Finset.sum_insert ha
      rw [hcongr, integral_add hFa hFs, Finset.sum_insert ha, ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))]
  rw [hlhs_sum, hsum_eq, hint_finset _ _ (fun j _ => (hterm_int j).1), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => (hterm_int j).2.symm

/-- **Critical-Point Specialization (`assocLaguerreQ_critical_point_ibp`):**
    At a critical point `-s` (`0 < s`, `A_{m-1, n}(-s) = 0`), the `(m - 1)` term vanishes. -/
theorem assocLaguerreQ_critical_point_ibp {Φ Φ' : ℝ → ℝ}
    (hcont : ContinuousWithinAt Φ (Set.Ici 0) 0)
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt Φ (Φ' u) u)
    (hint0 : ∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k) * Φ u) (Set.Ioi 0))
    (hint1 : ∀ k : ℕ, IntegrableOn (fun u => u ^ (2 * k + 1) * Φ' u) (Set.Ioi 0))
    (htop : ∀ k : ℕ, Tendsto (fun u : ℝ => u ^ (2 * k + 1) * Φ u) atTop (𝓝 0))
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {s : ℝ} (hs : 0 < s)
    (hcrit : (recipJensenPoly (fun k => polyaEvenWeight k * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u)
      (m - 1) n).eval (-s) = 0) :
    let γ : ℕ → ℝ := fun k => polyaEvenWeight k * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Φ u
    ((m : ℝ) + (n : ℝ) - 1 / 2) * (recipJensenPoly γ m n).eval (-s) / (polyaEvenWeight n * (-s) ^ m) =
    - ∫ u in Set.Ioi (0 : ℝ),
        u ^ (2 * n) * ((u ^ 2 / (4 * s)) * Φ u + (u / 2) * Φ' u) *
          assocLaguerreQ (m - 1) n (u ^ 2 / (4 * s)) := by
  have hid := assocLaguerreQ_ibp_identity hcont hderiv hint0 hint1 htop hm n hs
  dsimp only at hid
  rw [hcrit, mul_zero, zero_div, sub_zero] at hid
  exact hid

private lemma pow_mul_exp_neg_half_le_local (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ d * Real.exp (-(x / 2)) ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
  have h1 : (x / 2) ^ d / (Nat.factorial d : ℝ) ≤ Real.exp (x / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 2 by linarith) (d + 1)
    exact (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))).trans hsum
  have h2 : x ^ d ≤ (2 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (x / 2) := by
    have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by positivity
    have hpow : x ^ d / (2 : ℝ) ^ d ≤ Real.exp (x / 2) * (Nat.factorial d : ℝ) := by
      rw [← div_pow]; exact (div_le_iff₀ hfac).mp h1
    calc x ^ d ≤ (Real.exp (x / 2) * (Nat.factorial d : ℝ)) * (2 : ℝ) ^ d :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp hpow
      _ = (2 : ℝ) ^ d * (Nat.factorial d : ℝ) * Real.exp (x / 2) := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos (x / 2))).mpr h2

private lemma summable_exp_neg_sq_succ_local {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℕ => Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
  have hgeo : Summable (fun m : ℕ => (Real.exp (-c)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_) hgeo
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  nlinarith

private lemma hasDerivAt_polyaKernelPhi_local (u₀ : ℝ) :
    HasDerivAt polyaKernelPhi (polyaKernelPhiDeriv u₀) u₀ := by
  let P : ℝ → ℝ := fun x => 4 * x ^ 2 - 6 * x
  let P' : ℝ → ℝ := fun x => 8 * x - 6
  let Q : ℝ → ℝ := fun x => (1 / 2 : ℝ) * P x + 2 * x * (P' x - P x)
  have hbd_pt : ∀ (C : ℝ) (d : ℕ) (F : ℝ → ℝ), 0 ≤ C → (∀ x, 0 ≤ x → |F x| ≤ C * (1 + x ^ d)) →
      ∀ (m : ℕ) (u : ℝ),
        ‖2 * Real.exp (u / 2) * F (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
          (2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
            Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro C d F hC hF m u
    set x := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)
    have hx : 0 ≤ x := by dsimp only [x]; positivity
    have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : (1 + x ^ d) * Real.exp (-(x / 2)) ≤ 1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ) := by
      rw [add_mul, one_mul]
      linarith [Real.exp_le_one_iff.mpr (show -(x / 2) ≤ 0 by linarith), pow_mul_exp_neg_half_le_local d hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (u / 2) * |F x| * Real.exp (-x)
        ≤ 2 * Real.exp (u / 2) * (C * (1 + x ^ d)) * Real.exp (-x) := by gcongr; exact hF x hx
      _ = 2 * Real.exp (u / 2) * C * ((1 + x ^ d) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
          rw [hsplit]; ring
      _ ≤ 2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ)) * Real.exp (-(x / 2)) := by gcongr
      _ = (2 * Real.exp (u / 2) * C * (1 + (2 : ℝ) ^ d * (Nat.factorial d : ℝ))) *
            Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
          dsimp only [x]; congr 2; ring
  have hP_bd : ∀ x, 0 ≤ x → |P x| ≤ 10 * (1 + x ^ 2) := fun x hx => by
    dsimp only [P]; rw [abs_le]; constructor <;> nlinarith
  have hQ_bd : ∀ x, 0 ≤ x → |Q x| ≤ 60 * (1 + x ^ 3) := fun x hx => by
    have h1 : Q x = -8 * x ^ 3 + 30 * x ^ 2 - 15 * x := by dsimp only [Q, P, P']; ring
    rw [h1, abs_le]
    have hx2 : x ^ 2 ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
    have hx1 : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1)]
    constructor <;> nlinarith
  have hS_P : Summable (fun m : ℕ => polyaTerm m u₀) :=
    Summable.of_norm_bounded
      ((summable_exp_neg_sq_succ_local (c := Real.pi * Real.exp (2 * u₀) / 2) (by positivity)).mul_left _)
      (fun m => hbd_pt 10 2 P (by norm_num) hP_bd m u₀)
  let c₀ : ℝ := Real.pi * Real.exp (2 * (u₀ - 1)) / 2
  let M : ℝ := 2 * Real.exp ((u₀ + 1) / 2) * 60 * (1 + (2 : ℝ) ^ 3 * (Nat.factorial 3 : ℝ))
  have hbd_unif : ∀ (m : ℕ) (u : ℝ), u ∈ Metric.ball u₀ 1 →
      ‖2 * Real.exp (u / 2) * Q (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
        Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))‖ ≤
        M * Real.exp (-c₀ * ((m + 1 : ℕ) : ℝ) ^ 2) := fun m u hu => by
    have hdist : |u - u₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    have hu_lo : u₀ - 1 ≤ u := by linarith [(abs_lt.mp hdist).1]
    have hu_hi : u ≤ u₀ + 1 := by linarith [(abs_lt.mp hdist).2]
    refine (hbd_pt 60 3 Q (by norm_num) hQ_bd m u).trans ?_
    have he1 : Real.exp (u / 2) ≤ Real.exp ((u₀ + 1) / 2) := Real.exp_le_exp.mpr (by linarith)
    have he2 : Real.exp (2 * (u₀ - 1)) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
    have hc_le : Real.pi * Real.exp (2 * (u₀ - 1)) / 2 ≤ Real.pi * Real.exp (2 * u) / 2 := by
      nlinarith [Real.pi_pos]
    have he3 : Real.exp (-(Real.pi * Real.exp (2 * u) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-(Real.pi * Real.exp (2 * (u₀ - 1)) / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    dsimp only [M]
    gcongr
  have hterm : ∀ (m : ℕ) (u : ℝ),
      HasDerivAt (fun t => polyaTerm m t)
        (2 * Real.exp (u / 2) * Q (Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)) *
          Real.exp (-(Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * u)))) u := fun m u => by
    set a : ℝ := Real.pi * ((m + 1 : ℕ) : ℝ) ^ 2
    have hx : HasDerivAt (fun t : ℝ => a * Real.exp (2 * t)) (2 * (a * Real.exp (2 * u))) u := by
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 u := ((hasDerivAt_id u).const_mul 2).congr_deriv (by simp)
      refine (h2t.exp.const_mul a).congr_deriv ?_; ring
    have he1 : HasDerivAt (fun t : ℝ => 2 * Real.exp (t / 2)) (Real.exp (u / 2)) u := by
      have ht2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) u := ((hasDerivAt_id u).div_const 2).congr_deriv (by simp)
      refine (ht2.exp.const_mul 2).congr_deriv ?_; ring
    have hP_d : ∀ x : ℝ, HasDerivAt P (P' x) x := fun x =>
      (((hasDerivAt_pow 2 x).const_mul 4).sub ((hasDerivAt_id x).const_mul 6)).congr_deriv (by simp [P']; ring)
    have hPx : HasDerivAt (fun t : ℝ => P (a * Real.exp (2 * t))) (P' (a * Real.exp (2 * u)) * (2 * (a * Real.exp (2 * u)))) u :=
      (hP_d _).comp u hx
    have hex : HasDerivAt (fun t : ℝ => Real.exp (-(a * Real.exp (2 * t))))
        (Real.exp (-(a * Real.exp (2 * u))) * -(2 * (a * Real.exp (2 * u)))) u := hx.neg.exp
    refine ((he1.mul hPx).mul hex).congr_deriv ?_
    dsimp only [Q, a, Pi.mul_apply]; ring
  have hder := hasDerivAt_tsum_of_isPreconnected ((summable_exp_neg_sq_succ_local (by positivity)).mul_left M)
    Metric.isOpen_ball (convex_ball u₀ 1).isPreconnected
    (fun m u _ => hterm m u) hbd_unif (Metric.mem_ball_self zero_lt_one) hS_P (Metric.mem_ball_self zero_lt_one)
  refine hder.congr_deriv ?_
  unfold polyaKernelPhiDeriv
  refine tsum_congr fun m => ?_
  dsimp only [Q, P, P']; ring

/-- **Native `ξ` Pólya-Kernel IBP Critical-Address Identity (`xiPolya_assocLaguerreQ_ibp`):**
    Specializes `assocLaguerreQ_ibp_identity` unconditionally to `(polyaKernelPhi, polyaKernelPhiDeriv, xiPolyaJensenGamma)`. -/
theorem xiPolya_assocLaguerreQ_ibp {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ((m : ℝ) + (n : ℝ) - 1 / 2) * (recipJensenPoly xiPolyaJensenGamma m n).eval (-s) /
        (polyaEvenWeight n * (-s) ^ m) -
      ((m - 1 : ℕ) : ℝ) * (recipJensenPoly xiPolyaJensenGamma (m - 1) n).eval (-s) /
        (polyaEvenWeight n * (-s) ^ (m - 1)) =
    - ∫ u in Set.Ioi (0 : ℝ),
        u ^ (2 * n) * ((u ^ 2 / (4 * s)) * polyaKernelPhi u + (u / 2) * polyaKernelPhiDeriv u) *
          assocLaguerreQ (m - 1) n (u ^ 2 / (4 * s)) := by
  have hγ : (fun k => polyaEvenWeight k * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * polyaKernelPhi u) =
      xiPolyaJensenGamma := by
    ext k; rfl
  have hid := assocLaguerreQ_ibp_identity
    (hasDerivAt_polyaKernelPhi_local 0).continuousAt.continuousWithinAt
    (fun u _ => hasDerivAt_polyaKernelPhi_local u)
    (fun k => (polyaKernelPhi_integrable_and_tendsto (2 * k)).1)
    (fun k => (polyaKernelPhi_integrable_and_tendsto (2 * k + 1)).2.1)
    (fun k => (polyaKernelPhi_integrable_and_tendsto (2 * k + 1)).2.2.1)
    hm n hs
  dsimp only at hid
  simpa only [hγ] using hid

end

#print axioms assocLaguerreQ_ibp_identity
#print axioms assocLaguerreQ_critical_point_ibp
#print axioms xiPolya_assocLaguerreQ_ibp

end ExactFlickerTheorem.RiemannHypothesis.Research.LaguerreIBPCriticalAddressPrelims