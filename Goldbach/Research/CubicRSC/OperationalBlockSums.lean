module

public import Topologies.PureBaseN
public import Topologies.GeometricTopologies
public import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar

@[expose] public section

open Finset Topologies.PureBaseN

def x2HalfSum (X : ℕ) : ℕ := ∑ k ∈ range X, k
def x3SumAlt0 (X : ℕ) : ℕ := ∑ k ∈ Ico (2 * x2HalfSum X) (X * X), k
def yTrimSum (X y : ℕ) : ℕ := ∑ k ∈ Icc y (X - y), k
def trapezoidSum (y M : ℕ) : ℕ := 2 * (∑ k ∈ Ico y M, k) + (M - y)

theorem two_mul_x2HalfSum_add_self (X : ℕ) : 2 * x2HalfSum X + X = X * X := by
  unfold x2HalfSum
  induction X with
  | zero => simp
  | succ X ih => rw [sum_range_succ]; nlinarith

theorem trapezoidSum_eq_sq_diff {y M : ℕ} (h : y ≤ M) :
    trapezoidSum y M + y * y = M * M := by
  have hs : x2HalfSum y + (∑ k ∈ Ico y M, k) = x2HalfSum M :=
    sum_range_add_sum_Ico (fun k => k) h
  unfold trapezoidSum
  linarith [two_mul_x2HalfSum_add_self y, two_mul_x2HalfSum_add_self M, Nat.sub_add_cancel h]

theorem trapezoidSum_eq_wave {y M : ℕ} (h : y < M) :
    trapezoidSum y M = trapezoidWaveSum y M := by
  rw [← (diff_sq_eq_endpoints_add_two_mul_interiorGapSum h).2,
    ← trapezoidSum_eq_sq_diff h.le, Nat.add_sub_cancel]

theorem x3SumAlt0_add_x2HalfSum_add_self (X : ℕ) :
    x3SumAlt0 X + x2HalfSum X + X = X ^ 3 := by
  have he := two_mul_x2HalfSum_add_self X
  have ht := trapezoidSum_eq_sq_diff (show 2 * x2HalfSum X ≤ X * X by linarith)
  unfold trapezoidSum at ht
  rw [Nat.sub_eq_of_eq_add (he.symm.trans (add_comm _ _))] at ht
  unfold x3SumAlt0
  linarith [congrArg (fun a : ℕ => a * a) he, congrArg (fun a : ℕ => a * X) he]

theorem cRail_step_identity (K C : ℕ) :
    K * (C + 1) ^ 3 - K * C ^ 3 = K * (6 * x2HalfSum (C + 1) + 1) := by
  apply Nat.sub_eq_of_eq_add
  have h := two_mul_x2HalfSum_add_self (C+1)
  linarith [congrArg (fun a : ℕ => K * a) h]

theorem six_dvd_x3SumAlt0_add_x2HalfSum (X : ℕ) : 6 ∣ x3SumAlt0 X + x2HalfSum X := by
  induction X with
  | zero => exact ⟨0, by linarith [x3SumAlt0_add_x2HalfSum_add_self 0]⟩
  | succ X ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + x2HalfSum (X+1), ?_⟩
    linarith [x3SumAlt0_add_x2HalfSum_add_self X, x3SumAlt0_add_x2HalfSum_add_self (X+1),
      two_mul_x2HalfSum_add_self (X+1)]

theorem yTrim_identity {X y : ℕ} (h : 2 * y ≤ X + 1) :
    2 * yTrimSum X y + 2 * y * X = X * X + X := by
  have hy : y ≤ X := by linarith
  have eh := Nat.sub_add_cancel hy
  have ht := trapezoidSum_eq_sq_diff (show y ≤ X - y + 1 by linarith)
  rw [trapezoidSum, Ico_add_one_right_eq_Icc] at ht
  unfold yTrimSum
  linarith [Nat.sub_add_cancel (show y ≤ X - y + 1 by linarith),
    congrArg (fun a : ℕ => a * a) eh, congrArg (fun a : ℕ => a * y) eh]

theorem odd_mul_eq_trapezoidSum {q u : ℕ} (hq : Odd q) (hu : Odd u) (hqu : q ≤ u) :
    let y := (u - q) / 2
    let M := (u + q) / 2
    q * u = trapezoidSum y M ∧ M - y = q ∧ M + y = u := by
  obtain ⟨i, rfl⟩ := hq
  obtain ⟨j, rfl⟩ := hu
  have h := Nat.sub_add_cancel (show i ≤ j by linarith)
  dsimp only
  rw [Nat.div_eq_of_eq_mul_right (k := j-i) (by norm_num : 0 < 2)
        (Nat.sub_eq_of_eq_add (by linarith)),
      Nat.div_eq_of_eq_mul_right (k := i+j+1) (by norm_num : 0 < 2) (by ring)]
  refine ⟨?_, Nat.sub_eq_of_eq_add (by linarith), by linarith⟩
  linarith [trapezoidSum_eq_sq_diff (show j-i ≤ i+j+1 by linarith),
    congrArg (fun a : ℕ => a * a) h, congrArg (fun a : ℕ => a * i) h]

open Topologies.GeometricTopologies

/-- In the prime cube chart the half-gap is precisely the lower half-sum. -/
theorem prime_cube_block_chart {p : ℕ} (hp : p.Prime) :
    squaresProcessionChart (p^3) = (p^3,p,p^2) ∧
    trapezoidSum (x2HalfSum p) (x2HalfSum p+p) = x3SumAlt0 p + x2HalfSum p + p ∧
    (x2HalfSum p+p) + x2HalfSum p = p^2 := by
  obtain ⟨hy,hz⟩ := t9_primePower_squaresProcession_ladder hp (show 1 ≤ 3 by norm_num)
  have he := two_mul_x2HalfSum_add_self p
  refine ⟨?_,?_,by linarith⟩
  · rw [squaresProcessionChart,hy,hz]
    norm_num
  · rw [x3SumAlt0_add_x2HalfSum_add_self]
    linarith [trapezoidSum_eq_sq_diff (Nat.le_add_right (x2HalfSum p) p),
      congrArg (fun k => k*p) he]

end

end ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
