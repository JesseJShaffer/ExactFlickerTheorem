import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

/-!
# Peg Board Point #81 — Erdős Problem 802 (Ajtai–Komlós–Szemerédi / Shearer Triangle-Free Bound)

Unconditional Lean 4.36 proof of `Erdos802.erdos_802.variants.r_eq_three` from
`FormalConjectures/ErdosProblems/802.lean`:

  `theorem erdos_802.variants.r_eq_three : ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),`
  `    G.CliqueFree 3 → c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum`

The helper `SimpleGraph.averageDegree` is inlined verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`.

Proof outline (Shearer 1983 via the singularity-free integral representation):
1. Define `shearerF d := if d ≤ 0 then 1 else ∫ t in (0:ℝ)..1, (1 - t) / ((1 - t) + d * t)` and
   `shearerF' d := - ∫ t in (0:ℝ)..1, t * (1 - t) / ((1 - t) + d * t) ^ 2`.
2. For all `d > 0`, prove directly from the integral:
   - `shearerF' d ≤ 0`,
   - tangent-line convexity `shearerF y ≥ shearerF d + shearerF' d * (y - d)` for all `y ≥ 0`
     (from a pointwise algebraic square),
   - Shearer's ODE `(d + 1) * shearerF d + (d ^ 2 - d) * shearerF' d = 1` via the fundamental
     theorem of calculus on `t ↦ t + d * t * (1 - t) / ((1 - t) + d * t)`,
   - lower bound `shearerF d ≥ (1 / 4) * (log d / d)` for all `d > 1`.
3. By strong induction on `|V|`, prove `|V| * shearerF (G.averageDegree) ≤ G.indepNum` for every
   finite triangle-free graph `G`, deleting `{v} ∪ N(v)` for each `v`, summing over `v`, and
   applying Cauchy–Schwarz `∑ deg(u)^2 ≥ |V| * d^2`.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The average degree of `G`. -/
noncomputable def averageDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

end SimpleGraph

open Real

namespace Erdos802

section Analytic

private noncomputable def shearerF (d : ℝ) : ℝ :=
  if d ≤ 0 then 1 else ∫ t in (0 : ℝ)..1, (1 - t) / ((1 - t) + d * t)

private noncomputable def shearerF' (d : ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..1, t * (1 - t) / ((1 - t) + d * t) ^ 2)

private lemma denom_pos {d t : ℝ} (hd : 0 < d) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    0 < (1 - t) + d * t := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  rcases ht with ⟨ht0, ht1⟩
  by_cases h0 : t = 0
  · subst h0; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
    nlinarith

private lemma denom_ne_zero {d t : ℝ} (hd : 0 < d) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    (1 - t) + d * t ≠ 0 :=
  ne_of_gt (denom_pos hd ht)

private lemma shearer_integrable_f {d : ℝ} (hd : 0 < d) :
    IntervalIntegrable (fun t : ℝ => (1 - t) / ((1 - t) + d * t)) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  exact (continuousOn_const.sub continuousOn_id).div
    ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id))
    (fun t ht => denom_ne_zero hd ht)

private lemma shearer_integrable_f' {d : ℝ} (hd : 0 < d) :
    IntervalIntegrable (fun t : ℝ => t * (1 - t) / ((1 - t) + d * t) ^ 2)
      MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  exact (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
    (((continuousOn_const.sub continuousOn_id).add
      (continuousOn_const.mul continuousOn_id)).pow 2)
    (fun t ht => pow_ne_zero 2 (denom_ne_zero hd ht))

private lemma shearerF'_nonpos {d : ℝ} (hd : 0 < d) : shearerF' d ≤ 0 := by
  unfold shearerF'
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, t * (1 - t) / ((1 - t) + d * t) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
    have hpos : 0 < ((1 - t) + d * t) ^ 2 :=
      sq_pos_of_pos (denom_pos hd (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]))
    exact div_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (le_of_lt hpos)
  linarith

private lemma shearerF_tangent {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) :
    shearerF d + shearerF' d * (y - d) ≤ shearerF y := by
  have hd_not : ¬ d ≤ 0 := not_le.mpr hd
  simp only [shearerF, shearerF', hd_not, ↓reduceIte]
  by_cases hy0 : y ≤ 0
  · have hyeq : y = 0 := le_antisymm hy0 hy
    subst hyeq
    simp only [le_refl, ↓reduceIte, zero_sub, mul_neg, neg_mul, neg_neg]
    calc (∫ t in (0 : ℝ)..1, (1 - t) / ((1 - t) + d * t)) +
            (∫ t in (0 : ℝ)..1, t * (1 - t) / ((1 - t) + d * t) ^ 2) * d
        = ∫ t in (0 : ℝ)..1, ((1 - t) / ((1 - t) + d * t) +
            t * (1 - t) / ((1 - t) + d * t) ^ 2 * d) := by
            rw [← intervalIntegral.integral_mul_const,
              ← intervalIntegral.integral_add (shearer_integrable_f hd)
                ((shearer_integrable_f' hd).mul_const d)]
      _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              ((shearer_integrable_f hd).add ((shearer_integrable_f' hd).mul_const d))
              intervalIntegrable_const fun t ht => ?_
            set D : ℝ := (1 - t) + d * t
            have hD : 0 < D :=
              denom_pos hd (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])
            have hDne : D ≠ 0 := ne_of_gt hD
            have hdiff : 1 - ((1 - t) / D + t * (1 - t) / D ^ 2 * d) = (d * t) ^ 2 / D ^ 2 := by
              have hDdef : D = (1 - t) + d * t := rfl
              field_simp [hDne]
              rw [hDdef]; ring
            have hnn : 0 ≤ (d * t) ^ 2 / D ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith
      _ = 1 := by simp
  · have hy_pos : 0 < y := not_le.mp hy0
    simp only [hy0, ↓reduceIte]
    have hrew : (∫ t in (0 : ℝ)..1, (1 - t) / ((1 - t) + d * t)) +
        -(∫ t in (0 : ℝ)..1, t * (1 - t) / ((1 - t) + d * t) ^ 2) * (y - d) =
        ∫ t in (0 : ℝ)..1, ((1 - t) / ((1 - t) + d * t) -
          t * (1 - t) / ((1 - t) + d * t) ^ 2 * (y - d)) := by
      rw [neg_mul, ← sub_eq_add_neg, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_sub (shearer_integrable_f hd)
          ((shearer_integrable_f' hd).mul_const (y - d))]
    rw [hrew]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((shearer_integrable_f hd).sub ((shearer_integrable_f' hd).mul_const (y - d)))
      (shearer_integrable_f hy_pos) fun t ht => ?_
    have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    set D : ℝ := (1 - t) + d * t
    set A : ℝ := (1 - t) + y * t
    have hD : 0 < D := denom_pos hd ht_u
    have hA : 0 < A := denom_pos hy_pos ht_u
    have hDne : D ≠ 0 := ne_of_gt hD
    have hAne : A ≠ 0 := ne_of_gt hA
    have hdiff : (1 - t) / A - ((1 - t) / D - t * (1 - t) / D ^ 2 * (y - d)) =
        (1 - t) * (t * (y - d)) ^ 2 / (A * D ^ 2) := by
      have hAD : A - D = t * (y - d) := by dsimp [A, D]; ring
      field_simp [hDne, hAne]
      linear_combination (1 - t) * (A - D + t * (y - d)) * hAD
    have hnn : 0 ≤ (1 - t) * (t * (y - d)) ^ 2 / (A * D ^ 2) :=
      div_nonneg (mul_nonneg (by linarith [ht.2]) (sq_nonneg _))
        (mul_nonneg (le_of_lt hA) (sq_nonneg _))
    linarith

private lemma shearer_ode {d : ℝ} (hd : 0 < d) :
    (d + 1) * shearerF d + (d ^ 2 - d) * shearerF' d = 1 := by
  have hd_not : ¬ d ≤ 0 := not_le.mpr hd
  simp only [shearerF, shearerF', hd_not, ↓reduceIte]
  rw [mul_neg, ← sub_eq_add_neg,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((shearer_integrable_f hd).const_mul (d + 1))
      ((shearer_integrable_f' hd).const_mul (d ^ 2 - d))]
  let F : ℝ → ℝ := fun t => t + d * t * (1 - t) / ((1 - t) + d * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((d + 1) * ((1 - t) / ((1 - t) + d * t)) -
        (d ^ 2 - d) * (t * (1 - t) / ((1 - t) + d * t) ^ 2)) t := by
    intro t ht
    have hDne : (1 - t) + d * t ≠ 0 := denom_ne_zero hd ht
    have hnum : HasDerivAt (fun x => d * x * (1 - x))
        (d * 1 * (1 - t) + d * t * (0 - 1)) t :=
      ((hasDerivAt_id t).const_mul d).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have hden : HasDerivAt (fun x => (1 - x) + d * x) ((0 - 1) + d * 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add ((hasDerivAt_id t).const_mul d)
    have hfull : HasDerivAt F
        (1 + ((d * 1 * (1 - t) + d * t * (0 - 1)) * ((1 - t) + d * t) -
          d * t * (1 - t) * ((0 - 1) + d * 1)) / ((1 - t) + d * t) ^ 2) t :=
      (hasDerivAt_id t).add (hnum.div hden hDne)
    refine hfull.congr_deriv ?_
    set D : ℝ := (1 - t) + d * t
    have hDdef : D = (1 - t) + d * t := rfl
    field_simp [hDne]
    rw [hDdef]
    ring
  have hint : IntervalIntegrable
      (fun t => (d + 1) * ((1 - t) / ((1 - t) + d * t)) -
        (d ^ 2 - d) * (t * (1 - t) / ((1 - t) + d * t) ^ 2))
      MeasureTheory.volume 0 1 :=
    ((shearer_integrable_f hd).const_mul (d + 1)).sub
      ((shearer_integrable_f' hd).const_mul (d ^ 2 - d))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma shearerF_ge_log_div {d : ℝ} (hd : 1 < d) :
    (1 / 4 : ℝ) * (Real.log d / d) ≤ shearerF d := by
  have hd_pos : 0 < d := by linarith
  have hd_not : ¬ d ≤ 0 := not_le.mpr hd_pos
  simp only [shearerF, hd_not, ↓reduceIte]
  have hint1 : IntervalIntegrable (fun t : ℝ => (1 - t) / ((1 - t) + d * t))
      MeasureTheory.volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.sub continuousOn_id).div
      ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id))
      (fun t ht => denom_ne_zero hd_pos ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hint2 : IntervalIntegrable (fun t : ℝ => (1 - t) / ((1 - t) + d * t))
      MeasureTheory.volume (1 / 2) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.sub continuousOn_id).div
      ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id))
      (fun t ht => denom_ne_zero hd_pos ?_)
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨by linarith [ht.1], ht.2⟩
  have hsplit : (∫ t in (0 : ℝ)..1, (1 - t) / ((1 - t) + d * t)) =
      (∫ t in (0 : ℝ)..(1 / 2), (1 - t) / ((1 - t) + d * t)) +
      (∫ t in (1 / 2 : ℝ)..1, (1 - t) / ((1 - t) + d * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have htail_nn : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, (1 - t) / ((1 - t) + d * t) := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht => ?_
    have hD : 0 < (1 - t) + d * t :=
      denom_pos hd_pos (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by linarith [ht.1], ht.2⟩)
    exact div_nonneg (by linarith [ht.2]) (le_of_lt hD)
  have hint_low : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) / ((1 - t) + d * t))
      MeasureTheory.volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div
      ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id))
      (fun t ht => denom_ne_zero hd_pos ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hlow_le : (∫ t in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ) / ((1 - t) + d * t)) ≤
      ∫ t in (0 : ℝ)..(1 / 2), (1 - t) / ((1 - t) + d * t) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hint_low hint1 fun t ht => ?_
    have hD : 0 < (1 - t) + d * t :=
      denom_pos hd_pos (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht.1, by linarith [ht.2]⟩)
    exact div_le_div_of_nonneg_right (by linarith [ht.2]) (le_of_lt hD)
  -- Evaluate ∫_0^{1/2} (1/2) / ((1 - t) + d * t) dt = log ((d + 1) / 2) / (2 * (d - 1))
  let G : ℝ → ℝ := fun t => Real.log ((1 - t) + d * t) / (2 * (d - 1))
  have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt G ((1 / 2 : ℝ) / ((1 - t) + d * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    have hDne : (1 - t) + d * t ≠ 0 :=
      denom_ne_zero hd_pos (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ht.1, by linarith [ht.2]⟩)
    have hlin : HasDerivAt (fun x : ℝ => (1 - x) + d * x) ((0 - 1) + d * 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add ((hasDerivAt_id t).const_mul d)
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 - x) + d * x))
        (((0 - 1) + d * 1) / ((1 - t) + d * t)) t :=
      hlin.log hDne
    have hdiv : HasDerivAt G (((0 - 1) + d * 1) / ((1 - t) + d * t) / (2 * (d - 1))) t :=
      hlog.div_const (2 * (d - 1))
    refine hdiv.congr_deriv ?_
    have hd1 : d - 1 ≠ 0 := by linarith
    set D : ℝ := (1 - t) + d * t
    field_simp [hDne, hd1]
    ring
  have heval : (∫ t in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ) / ((1 - t) + d * t)) =
      Real.log ((d + 1) / 2) / (2 * (d - 1)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_low]
    simp only [G]
    have harg1 : (1 - (1 / 2 : ℝ)) + d * (1 / 2) = (d + 1) / 2 := by ring
    have harg0 : (1 - (0 : ℝ)) + d * 0 = 1 := by ring
    rw [harg1, harg0, Real.log_one, zero_div, sub_zero]
  -- Show log ((d + 1) / 2) ≥ (1 / 2) * log d and 1 / (d - 1) ≥ 1 / d
  have hlog_half : (1 / 2 : ℝ) * Real.log d ≤ Real.log ((d + 1) / 2) := by
    have hsq : d ≤ ((d + 1) / 2) ^ 2 := by nlinarith
    have hlog_sq := Real.log_le_log hd_pos hsq
    rw [Real.log_pow] at hlog_sq
    push_cast at hlog_sq
    linarith
  have hlog_nn : 0 ≤ Real.log d := Real.log_nonneg (le_of_lt hd)
  have hfrac : (1 / 4 : ℝ) * (Real.log d / d) ≤ Real.log ((d + 1) / 2) / (2 * (d - 1)) := by
    have hd1_pos : 0 < d - 1 := by linarith
    calc (1 / 4 : ℝ) * (Real.log d / d)
        = ((1 / 2 : ℝ) * Real.log d) / (2 * d) := by ring
      _ ≤ Real.log ((d + 1) / 2) / (2 * d) :=
          div_le_div_of_nonneg_right hlog_half (by linarith)
      _ ≤ Real.log ((d + 1) / 2) / (2 * (d - 1)) := by
          refine div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  linarith

end Analytic

section GraphInduction

private lemma triangle_free_adj {α : Type*} {G : SimpleGraph α} (hG : G.CliqueFree 3)
    {u v w : α} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : False := by
  classical
  have hne1 : u ≠ v := huv.ne
  have hne2 : v ≠ w := hvw.ne
  have hne3 : u ≠ w := huw.ne
  have hcl : G.IsNClique 3 {u, v, w} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact huv
      · exact huw
      · exact huv.symm
      · exact absurd rfl hxy
      · exact hvw
      · exact huw.symm
      · exact hvw.symm
      · exact absurd rfl hxy
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne2]
      · simp [hne1, hne3]
  exact hG {u, v, w} hcl

private lemma degree_sum_delete_closed_nbr {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.CliqueFree 3) (v : α) :
    let S : Finset α := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
    let Gv : SimpleGraph {w : α // w ∈ S} := G.induce (S : Set α)
    (∑ w : α, G.degree w) =
      (∑ x : {w : α // w ∈ S}, Gv.degree x) +
        2 * ∑ u ∈ G.neighborFinset v, G.degree u := by
  intro S Gv
  classical
  let E := (Finset.univ : Finset (α × α)).filter (fun p => G.Adj p.1 p.2)
  let E_CC := E.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)
  let E_B1 := E.filter (fun p => G.Adj v p.1)
  let E_B2 := E.filter (fun p => G.Adj v p.2)
  have hE_card : E.card = ∑ w : α, G.degree w := by
    have hbi : E = Finset.univ.biUnion (fun a => (G.neighborFinset a).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h; exact ⟨a, b, h, rfl⟩
      · rintro ⟨a', b', h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      exact G.card_neighborFinset_eq_degree a
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hB1_card : E_B1.card = ∑ u ∈ G.neighborFinset v, G.degree u := by
    have hbi : E_B1 = (G.neighborFinset v).biUnion
        (fun a => (G.neighborFinset a).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [E_B1, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hab, hva⟩; exact ⟨a, hva, b, hab, rfl⟩
      · rintro ⟨a', hva', b', hab', heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hab', hva'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      exact G.card_neighborFinset_eq_degree a
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hB2_card : E_B2.card = E_B1.card := by
    have himg : E_B2 = E_B1.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [E_B2, E_B1, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hvb⟩; exact ⟨b, a, ⟨hab.symm, hvb⟩, rfl, rfl⟩
      · rintro ⟨x, y, ⟨hxy, hvx⟩, rfl, rfl⟩; exact ⟨hxy.symm, hvx⟩
    rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]
  have hCC_card : E_CC.card = ∑ x : {w : α // w ∈ S}, Gv.degree x := by
    let emb : {w : α // w ∈ S} × {w : α // w ∈ S} → α × α := fun p => (p.1.1, p.2.1)
    have hemb_inj : Function.Injective emb := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    let Ev := (Finset.univ : Finset ({w : α // w ∈ S} × {w : α // w ∈ S})).filter
      (fun p => Gv.Adj p.1 p.2)
    have himg : E_CC = Ev.image emb := by
      ext ⟨a, b⟩
      simp only [E_CC, E, Ev, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.mk.injEq, Gv, SimpleGraph.induce_adj]
      constructor
      · rintro ⟨hab, ha, hb⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩
      · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩, hab', rfl, rfl⟩; exact ⟨hab', ha', hb'⟩
    rw [himg, Finset.card_image_of_injective _ hemb_inj]
    have hbi : Ev = Finset.univ.biUnion
        (fun a : {w : α // w ∈ S} => (Gv.neighborFinset a).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h; exact ⟨a, b, h, rfl⟩
      · rintro ⟨a', b', h, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      exact Gv.card_neighborFinset_eq_degree a
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hpart : E = E_CC ∪ (E_B1 ∪ E_B2) := by
    ext ⟨a, b⟩
    simp only [E, E_CC, E_B1, E_B2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hab
      by_cases hva : G.Adj v a
      · exact Or.inr (Or.inl ⟨hab, hva⟩)
      · by_cases hvb : G.Adj v b
        · exact Or.inr (Or.inr ⟨hab, hvb⟩)
        · have hav : a ≠ v := fun h => hvb (h ▸ hab)
          have hbv : b ≠ v := fun h => hva (h ▸ hab.symm)
          exact Or.inl ⟨hab, ⟨hav, hva⟩, ⟨hbv, hvb⟩⟩
    · rintro (⟨hab, _⟩ | ⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
  have hd12 : Disjoint E_B1 E_B2 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [E_B1, E_B2, E, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact triangle_free_adj hG h1.2 h1.1 h2.2
  have hdC : Disjoint E_CC (E_B1 ∪ E_B2) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hC hB
    simp only [E_CC, E_B1, E_B2, E, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hC hB
    rcases hB with ⟨_, hva⟩ | ⟨_, hvb⟩
    · exact hC.2.1.2 hva
    · exact hC.2.2.2 hvb
  rw [← hE_card, hpart, Finset.card_union_of_disjoint hdC, Finset.card_union_of_disjoint hd12,
    hCC_card, hB2_card, hB1_card, two_mul]

private lemma shearer_graph_bound :
    ∀ k : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      Fintype.card α = k → G.CliqueFree 3 →
      (Fintype.card α : ℝ) * shearerF (G.averageDegree : ℝ) ≤ (G.indepNum : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α _ _ G _ hcard hG
    classical
    by_cases hk0 : k = 0
    · rw [hcard, hk0]; simp
    have hn_pos : 0 < Fintype.card α := by rw [hcard]; exact Nat.pos_of_ne_zero hk0
    have hn_posR : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr hn_pos
    set d : ℝ := (G.averageDegree : ℝ) with hd_def
    have hd_eq : d = (∑ v : α, (G.degree v : ℝ)) / (Fintype.card α : ℝ) := by
      simp only [hd_def, SimpleGraph.averageDegree]
      push_cast
      rfl
    have hnd : (Fintype.card α : ℝ) * d = ∑ v : α, (G.degree v : ℝ) := by
      rw [hd_eq, mul_div_cancel₀ _ (ne_of_gt hn_posR)]
    have hd_nn : 0 ≤ d := by
      rw [hd_eq]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hn_posR)
    by_cases hd0 : d ≤ 0
    · have hdeq0 : d = 0 := le_antisymm hd0 hd_nn
      have hsum0 : ∑ v : α, G.degree v = 0 := by
        have hR : (∑ v : α, (G.degree v : ℝ)) = 0 := by rw [← hnd, hdeq0, mul_zero]
        exact_mod_cast hR
      have hdeg0 : ∀ v : α, G.degree v = 0 :=
        fun v => (Finset.sum_eq_zero_iff.mp hsum0) v (Finset.mem_univ v)
      have hindep : G.IsIndepSet ((Finset.univ : Finset α) : Set α) := by
        intro u _ w _ _ hadj
        have hmem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
        have hpos : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, hmem⟩
        rw [hdeg0 u] at hpos
        exact Nat.lt_irrefl 0 hpos
      have hle : Fintype.card α ≤ G.indepNum := by
        simpa using hindep.card_le_indepNum
      simp only [shearerF, hd0, ↓reduceIte, mul_one]
      exact_mod_cast hle
    -- Main inductive step: d > 0
    have hd_pos : 0 < d := not_le.mp hd0
    have hvertex : ∀ v : α,
        1 + ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * shearerF d +
          shearerF' d * (((∑ w : α, (G.degree w : ℝ)) -
              2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) -
            ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * d) ≤ (G.indepNum : ℝ) := by
      intro v
      let S : Finset α := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
      let Gv : SimpleGraph {w : α // w ∈ S} := G.induce (S : Set α)
      have hcard_S : S.card + G.degree v + 1 = Fintype.card α := by
        have huniv : (Finset.univ : Finset α) = insert v (S ∪ G.neighborFinset v) := by
          ext w
          simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
            SimpleGraph.mem_neighborFinset, true_and, true_iff]
          by_cases hwv : w = v
          · exact Or.inl hwv
          · by_cases hadj : G.Adj v w
            · exact Or.inr (Or.inr hadj)
            · exact Or.inr (Or.inl ⟨hwv, hadj⟩)
        have hdisj : Disjoint S (G.neighborFinset v) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact (Finset.mem_filter.mp hw1).2.2 ((G.mem_neighborFinset v w).mp hw2)
        have hv_not : v ∉ S ∪ G.neighborFinset v := by
          simp only [S, Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          rintro (⟨_, hne, _⟩ | hadj)
          · exact hne rfl
          · exact G.loopless.irrefl v hadj
        have hc : (Finset.univ : Finset α).card = (insert v (S ∪ G.neighborFinset v)).card :=
          congrArg Finset.card huniv
        rw [Finset.card_univ, Finset.card_insert_of_notMem hv_not,
          Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree] at hc
        exact hc.symm
      have hcard_V : Fintype.card {w : α // w ∈ S} = S.card := Fintype.card_coe S
      have hV_lt : Fintype.card {w : α // w ∈ S} < k := by
        rw [hcard_V, ← hcard, ← hcard_S]
        exact Nat.lt_of_le_of_lt (Nat.le_add_right S.card (G.degree v)) (Nat.lt_succ_self _)
      have hGv_cf : Gv.CliqueFree 3 := by
        intro t ht
        let t' : Finset α := t.map ⟨Subtype.val, Subtype.val_injective⟩
        have ht' : G.IsNClique 3 t' := by
          refine ⟨?_, by rw [Finset.card_map]; exact ht.2⟩
          intro a ha b hb hab
          simp only [t', Finset.coe_map, Set.mem_image, Finset.mem_coe,
            Function.Embedding.coeFn_mk] at ha hb
          rcases ha with ⟨a', ha', rfl⟩
          rcases hb with ⟨b', hb', rfl⟩
          exact ht.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
        exact hG t' ht'
      have hind_step : 1 + Gv.indepNum ≤ G.indepNum := by
        obtain ⟨I, hI⟩ := Gv.exists_isNIndepSet_indepNum
        let I' : Finset α := insert v (I.map ⟨Subtype.val, Subtype.val_injective⟩)
        have hv_notI : v ∉ I.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro x _ hxv
          exact (Finset.mem_filter.mp x.2).2.1 hxv
        have hI'_ind : G.IsIndepSet (I' : Set α) := by
          intro a ha b hb hab
          simp only [I', Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff, Set.mem_image,
            Finset.mem_coe, Function.Embedding.coeFn_mk] at ha hb
          rcases ha with rfl | ⟨a', ha', rfl⟩
          · rcases hb with rfl | ⟨b', _, rfl⟩
            · exact absurd rfl hab
            · exact (Finset.mem_filter.mp b'.2).2.2
          · rcases hb with rfl | ⟨b', hb', rfl⟩
            · intro hba; exact (Finset.mem_filter.mp a'.2).2.2 hba.symm
            · exact hI.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
        have hcI : I'.card = 1 + Gv.indepNum := by
          rw [Finset.card_insert_of_notMem hv_notI, Finset.card_map, hI.2, Nat.add_comm]
        rw [← hcI]
        exact hI'_ind.card_le_indepNum
      have hih := ih (Fintype.card {w : α // w ∈ S}) hV_lt Gv rfl hGv_cf
      set dv : ℝ := (Gv.averageDegree : ℝ)
      have hdv_nn : 0 ≤ dv := by
        simp only [dv, SimpleGraph.averageDegree]
        push_cast
        exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hnv_dv : (Fintype.card {w : α // w ∈ S} : ℝ) * dv =
          ∑ x : {w : α // w ∈ S}, (Gv.degree x : ℝ) := by
        by_cases hV0 : Fintype.card {w : α // w ∈ S} = 0
        · have : IsEmpty {w : α // w ∈ S} := Fintype.card_eq_zero_iff.mp hV0
          simp
        · have hVpos : (Fintype.card {w : α // w ∈ S} : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV0
          simp only [dv, SimpleGraph.averageDegree]
          push_cast
          exact mul_div_cancel₀ _ hVpos
      have hdeg_del := degree_sum_delete_closed_nbr G hG v
      have hdeg_delR : (∑ w : α, (G.degree w : ℝ)) =
          (∑ x : {w : α // w ∈ S}, (Gv.degree x : ℝ)) +
            2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by
        exact_mod_cast hdeg_del
      have hnv_eq : (Fintype.card {w : α // w ∈ S} : ℝ) =
          (Fintype.card α : ℝ) - 1 - (G.degree v : ℝ) := by
        have hS_R : (S.card : ℝ) + (G.degree v : ℝ) + 1 = (Fintype.card α : ℝ) := by
          exact_mod_cast hcard_S
        rw [hcard_V]
        linarith
      have htan := shearerF_tangent hd_pos hdv_nn
      have hmul_tan : (Fintype.card {w : α // w ∈ S} : ℝ) *
            (shearerF d + shearerF' d * (dv - d)) ≤
          (Fintype.card {w : α // w ∈ S} : ℝ) * shearerF dv :=
        mul_le_mul_of_nonneg_left htan (Nat.cast_nonneg _)
      have hind_R : 1 + (Gv.indepNum : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hind_step
      have hlin : (Fintype.card {w : α // w ∈ S} : ℝ) *
            (shearerF d + shearerF' d * (dv - d)) =
          (Fintype.card {w : α // w ∈ S} : ℝ) * shearerF d +
            shearerF' d * ((Fintype.card {w : α // w ∈ S} : ℝ) * dv -
              (Fintype.card {w : α // w ∈ S} : ℝ) * d) := by ring
      rw [hlin, hnv_dv] at hmul_tan
      have hsum_Gv : (∑ x : {w : α // w ∈ S}, (Gv.degree x : ℝ)) =
          (∑ w : α, (G.degree w : ℝ)) -
            2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) := by linarith
      rw [hsum_Gv, hnv_eq] at hmul_tan
      rw [hnv_eq] at hih
      linarith
    -- Sum hvertex over all v : α
    have hsum_le : ∑ v : α, (1 + ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * shearerF d +
          shearerF' d * (((∑ w : α, (G.degree w : ℝ)) -
              2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) -
            ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * d)) ≤
        ∑ _v : α, (G.indepNum : ℝ) :=
      Finset.sum_le_sum fun v _ => hvertex v
    have hdouble : (∑ v : α, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) =
        ∑ u : α, (G.degree u : ℝ) ^ 2 := by
      calc (∑ v : α, ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ))
          = ∑ v : α, ∑ u : α, if G.Adj v u then (G.degree u : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext u; simp [SimpleGraph.mem_neighborFinset]
        _ = ∑ u : α, ∑ v : α, if G.Adj v u then (G.degree u : ℝ) else 0 := Finset.sum_comm
        _ = ∑ u : α, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext v; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        _ = ∑ u : α, (G.degree u : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, sq]
    have hcs : (Fintype.card α : ℝ) * d ^ 2 ≤ ∑ u : α, (G.degree u : ℝ) ^ 2 := by
      have hsq_nn : 0 ≤ ∑ u : α, ((G.degree u : ℝ) - d) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ u : α, ((G.degree u : ℝ) - d) ^ 2) =
          (∑ u : α, (G.degree u : ℝ) ^ 2) - 2 * d * (∑ u : α, (G.degree u : ℝ)) +
            (Fintype.card α : ℝ) * d ^ 2 := by
        have h1 : ∀ u : α, ((G.degree u : ℝ) - d) ^ 2 =
            (G.degree u : ℝ) ^ 2 - 2 * d * (G.degree u : ℝ) + d ^ 2 := fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hnd] at hexp
      linarith
    have hsum_nv : (∑ v : α, ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ))) =
        (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1 - d) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hnd]
      ring
    have hsum_inner : (∑ v : α, (((∑ w : α, (G.degree w : ℝ)) -
          2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) -
        ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * d)) ≤
        (Fintype.card α : ℝ) * (d - d ^ 2) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hdouble, hsum_nv, ← hnd]
      nlinarith
    have hfp_le : shearerF' d ≤ 0 := shearerF'_nonpos hd_pos
    have hmul_inner : shearerF' d * ((Fintype.card α : ℝ) * (d - d ^ 2)) ≤
        shearerF' d * ∑ v : α, (((∑ w : α, (G.degree w : ℝ)) -
          2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) -
        ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * d) :=
      mul_le_mul_of_nonpos_left hsum_inner hfp_le
    have hlhs_eval : (∑ v : α, (1 + ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * shearerF d +
          shearerF' d * (((∑ w : α, (G.degree w : ℝ)) -
              2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) -
            ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * d))) =
        (Fintype.card α : ℝ) +
          (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1 - d) * shearerF d +
          shearerF' d * ∑ v : α, (((∑ w : α, (G.degree w : ℝ)) -
              2 * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) -
            ((Fintype.card α : ℝ) - 1 - (G.degree v : ℝ)) * d) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsum_nv]
    have hrhs_eval : (∑ _v : α, (G.indepNum : ℝ)) = (Fintype.card α : ℝ) * (G.indepNum : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hode := shearer_ode hd_pos
    have hcomb : (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * shearerF d) ≤
        (Fintype.card α : ℝ) * (G.indepNum : ℝ) := by
      have hid : (Fintype.card α : ℝ) +
            (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1 - d) * shearerF d +
            shearerF' d * ((Fintype.card α : ℝ) * (d - d ^ 2)) =
          (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * shearerF d) +
            (Fintype.card α : ℝ) * (1 - ((d + 1) * shearerF d + (d ^ 2 - d) * shearerF' d)) := by
        ring
      rw [hode, sub_self, mul_zero, add_zero] at hid
      linarith
    exact le_of_mul_le_mul_left hcomb hn_posR

end GraphInduction

open scoped Classical in
/--
Ajtai, Komlós, and Szemerédi [AKS80] proved the conjectured bound when $r = 3$: any
triangle-free graph on $n$ vertices with average degree $t$ contains an independent set on
$$\gg \frac{\log t}{t}n$$
many vertices.
-/
theorem erdos_802.variants.r_eq_three : ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.CliqueFree 3 →
      c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum := by
  refine ⟨1 / 4, by norm_num, fun n G hG => ?_⟩
  set d : ℝ := (G.averageDegree : ℝ)
  have hd_nn : 0 ≤ d := by
    simp only [d, SimpleGraph.averageDegree]
    push_cast
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases hd1 : d ≤ 1
  · have hlog_le : Real.log d ≤ 0 := by
      by_cases hd0 : d = 0
      · rw [hd0, Real.log_zero]
      · exact Real.log_nonpos hd_nn hd1
    have hdiv_le : Real.log d / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_le hd_nn
    have hlhs : (1 / 4 : ℝ) * (Real.log d / d) * (n : ℝ) ≤ 0 := by
      have h1 : (1 / 4 : ℝ) * (Real.log d / d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hdiv_le
      exact mul_nonpos_of_nonpos_of_nonneg h1 (Nat.cast_nonneg n)
    exact le_trans hlhs (Nat.cast_nonneg _)
  · have hd_gt : 1 < d := not_le.mp hd1
    have hsh := shearer_graph_bound n G (Fintype.card_fin n) hG
    rw [Fintype.card_fin] at hsh
    have hlow := shearerF_ge_log_div hd_gt
    have hmul : (n : ℝ) * ((1 / 4 : ℝ) * (Real.log d / d)) ≤ (n : ℝ) * shearerF d :=
      mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg n)
    linarith

end Erdos802
