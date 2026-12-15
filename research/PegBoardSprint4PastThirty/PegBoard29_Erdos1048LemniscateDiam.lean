import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Peg Board Point #29 — Erdős Problem 1048 (Lemniscate DiameterSharpness)

Unconditional Lean 4.36 proof of `Erdos1048.erdos_1048.variants.diam_ge_two_is_best`
from `FormalConjectures/ErdosProblems/1048.lean` (with `Erdos1043.levelSet` verbatim from
`FormalConjectures/ErdosProblems/1043.lean`):

  `theorem erdos_1048.variants.diam_ge_two_is_best (n : ℕ) (hn : 1 ≤ n) :`
  `    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2`

Proof:
For `n ≥ 1`, `‖((X : ℂ[X]) ^ n).eval z‖ = ‖z‖ ^ n ≤ 1 ↔ ‖z‖ ≤ 1`, so
`levelSet ((X : ℂ[X]) ^ n) = Metric.closedBall (0 : ℂ) 1`. Since the closed unit ball in `ℂ`
is convex (hence preconnected) and contains `0`, its connected component containing `0` is the
entire closed unit ball, whose extended diameter equals `2` (upper bound by the triangle
inequality `edist x y ≤ edist x 0 + edist 0 y ≤ 1 + 1`, lower bound via `1` and `-1`).
-/

namespace Erdos1043

open Polynomial

/-- The set $\{ z \in \mathbb{C} : \lvert f(z)\rvert\leq 1\}$ -/
def levelSet (f : Polynomial ℂ) : Set ℂ :=
  {z : ℂ | ‖f.eval z‖ ≤ 1}

end Erdos1043

namespace Erdos1048

open Polynomial Erdos1043

section LemniscateHelpers

private lemma levelSet_X_pow (n : ℕ) (hn : 1 ≤ n) :
    levelSet ((X : ℂ[X]) ^ n) = Metric.closedBall (0 : ℂ) 1 := by
  ext z
  simp only [levelSet, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
    Polynomial.eval_pow, Polynomial.eval_X, norm_pow]
  constructor
  · intro h
    by_contra hnot
    have hlt : 1 < ‖z‖ := not_le.mp hnot
    have hpow : 1 < ‖z‖ ^ n := one_lt_pow₀ hlt (Nat.ne_of_gt hn)
    exact not_lt_of_ge h hpow
  · intro h
    exact pow_le_one₀ (norm_nonneg z) h

private lemma ediam_closedBall_zero_one :
    Metric.ediam (Metric.closedBall (0 : ℂ) 1) = 2 := by
  apply le_antisymm
  · refine Metric.ediam_le fun x hx y hy ↦ ?_
    have hx' : edist x 0 ≤ 1 := by
      simpa [Metric.mem_closedBall, edist_dist] using ENNReal.ofReal_le_ofReal hx
    have hy' : edist y 0 ≤ 1 := by
      simpa [Metric.mem_closedBall, edist_dist] using ENNReal.ofReal_le_ofReal hy
    calc
      edist x y ≤ edist x 0 + edist 0 y := edist_triangle x 0 y
      _ = edist x 0 + edist y 0 := by rw [edist_comm 0 y]
      _ ≤ 1 + 1 := add_le_add hx' hy'
      _ = 2 := one_add_one_eq_two
  · have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall]
    have hm1 : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall]
    have hle : edist (1 : ℂ) (-1) ≤ Metric.ediam (Metric.closedBall (0 : ℂ) 1) :=
      Metric.edist_le_ediam_of_mem h1 hm1
    have hdist : edist (1 : ℂ) (-1) = 2 := by
      rw [edist_dist, dist_eq_norm]
      have hsub : (1 : ℂ) - (-1 : ℂ) = (2 : ℂ) := by ring
      rw [hsub]
      simp [ENNReal.ofReal_ofNat]
    rwa [hdist] at hle

end LemniscateHelpers

/--
If $0\leq r\leq 1/2$ then the component which contains $0$ must have diameter $\geq 2$, which
$f(z)=z^n$ shows is best possible.
-/
theorem erdos_1048.variants.diam_ge_two_is_best (n : ℕ) (hn : 1 ≤ n) :
    Metric.ediam (connectedComponentIn (levelSet ((X : ℂ[X]) ^ n)) 0) = 2 := by
  rw [levelSet_X_pow n hn]
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have hpre : IsPreconnected (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hcomp : connectedComponentIn (Metric.closedBall (0 : ℂ) 1) 0 = Metric.closedBall (0 : ℂ) 1 :=
    le_antisymm (connectedComponentIn_subset _ _) (hpre.subset_connectedComponentIn h0 le_rfl)
  rw [hcomp]
  exact ediam_closedBall_zero_one

end Erdos1048
