module

public import PhaseTwoSpecies
public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

open ComplexOMCAndRational3DInversionBridge (inv3D normSq3D inv3D_divisorHyperbola_to_lemniscate)
open FourQuadrantToroidalGridAndEightOctantFactorBridge
open Topologies.SignedCoordinateGridTopology (toSignedGridCoord)
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)

set_option autoImplicit false
@[expose] public section

def shellForwardDiff (f : ℕ → ℚ) (k : ℕ) : ℚ := f (k+1)-f k

private theorem sum_range_fwdDiff_Q (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range n, shellForwardDiff f k = f n-f 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; unfold shellForwardDiff; ring

/-- The rational Abel identity from the discrete calculus, reproduced beside the shell carrier. -/
theorem shell_abel_summation_by_parts_Q (a b : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k*b k =
      (∑ k ∈ Finset.range n, a k)*b n -
        ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k+1), a i)*shellForwardDiff b k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun k => a k*b k), ih,
      Finset.sum_range_succ (f := fun k => a k),
      Finset.sum_range_succ (f := fun k => (∑ i ∈ Finset.range (k+1), a i)*shellForwardDiff b k),
      Finset.sum_range_succ (f := fun k => a k)]
    unfold shellForwardDiff
    ring

/-- Half 1 parametrization of an exact quotient first strike. -/
theorem rational_lemniscate_parametrization {x j q R : ℚ} (hj : 0 < j) (fact : j*q=x) :
    inv3D R (j,q,0) = (R*j^3/(j^4+x*x), R*x*j/(j^4+x*x), 0) := by
  have hpos : 0 < j^2+q^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hj) (sq_nonneg q)
  rw [← fact]
  have hd : 0 < j^4+(j*q)*(j*q) := by
    rw [show j^4+(j*q)*(j*q) = j^2*(j^2+q^2) by ring]
    exact mul_pos (sq_pos_of_pos hj) hpos
  simp only [inv3D,normSq3D,Prod.mk.injEq,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    add_zero,mul_zero,zero_div,and_true]
  constructor <;> field_simp [hj.ne',hpos.ne',hd.ne']

/-- The inner and outer factor coordinates straddle the shell midpoint after inversion. -/
theorem shell_lemniscate_placement {N j q : ℕ} {R : ℚ} (hR : 0 < R)
    (ordered : j ≤ q) (row : j*q ∈ shellIoc N) :
    let P := inv3D R ((j : ℚ),(q : ℚ),0)
    j ≤ N ∧ N < q ∧ P.1 < P.2.1 ∧
      (P.1^2+P.2.1^2)^2 = (R^2/(j*q : ℕ))*P.1*P.2.1 := by
  intro P
  obtain ⟨hj,hq⟩ := shell_pair_straddles_midpoint ordered row
  have qpos : (0 : ℚ) < q := by exact_mod_cast (Nat.zero_le N).trans_lt hq
  have jpos : (0 : ℚ) < j := by
    have lo := (Finset.mem_Ioc.mp row).1
    have pos : 0 < j := Nat.pos_of_ne_zero (fun h => by simp [h] at lo)
    exact_mod_cast pos
  have ord : (j : ℚ) < q := by exact_mod_cast hj.trans_lt hq
  refine ⟨hj,hq,?_,?_⟩
  · change R*j/normSq3D ((j : ℚ),(q : ℚ),0) < R*q/normSq3D ((j : ℚ),(q : ℚ),0)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ord hR)
      (by unfold normSq3D; dsimp; nlinarith [sq_pos_of_pos qpos])
  · exact inv3D_divisorHyperbola_to_lemniscate R _ j q
      (by push_cast; exact mul_ne_zero jpos.ne' qpos.ne') (by push_cast; rfl)

/-- A rational radius comparison detects a nontrivial divisor pair without a square root. -/
theorem rational_outer_radius_iff {R d q : ℚ} (hR : 0 < R) (hd : 1 ≤ d) (hq : 1 ≤ q) :
    R^2/(1+(d*q)^2) < R^2/(d^2+q^2) ↔ 1 < d ∧ 1 < q := by
  have dp : 0 < d := by linarith
  have qp : 0 < q := by linarith
  have a : 0 < 1+(d*q)^2 := by positivity
  have b : 0 < d^2+q^2 := by positivity
  rw [div_lt_div_iff_of_pos_left (sq_pos_of_pos hR) a b]
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne hd (fun eq => by rw [← eq] at h; nlinarith),
      lt_of_le_of_ne hq (fun eq => by rw [← eq] at h; nlinarith)⟩
  · rintro ⟨dg,qg⟩
    have factor := mul_pos (show 0 < d^2-1 by nlinarith) (show 0 < q^2-1 by nlinarith)
    calc
      d^2+q^2 < d^2+q^2+(d^2-1)*(q^2-1) := by linarith
      _ = _ := by ring

/-- The first strike supplies the canonical rational outer-lobe witness. -/
theorem rational_prime_outer_void_iff {x : ℕ} (hx : 2 ≤ x) {R : ℚ} (hR : 0 < R) :
    x.Prime ↔ ¬ ∃ d q : ℕ, 1 ≤ d ∧ 1 ≤ q ∧ x=d*q ∧
      R^2/(1+(d*q : ℚ)^2) < R^2/((d : ℚ)^2+(q : ℚ)^2) := by
  constructor
  · rintro prime ⟨d,q,hd,hq,eq,outer⟩
    have ⟨dl,ql⟩ := (rational_outer_radius_iff hR
      (by exact_mod_cast hd) (by exact_mod_cast hq)).mp outer
    have dn : 1 < d := by exact_mod_cast dl
    have qn : 1 < q := by exact_mod_cast ql
    rcases prime.eq_one_or_self_of_dvd d (eq.symm ▸ dvd_mul_right d q) with one | same
    · exact (ne_of_gt dn) one
    · subst d
      have lt := Nat.mul_lt_mul_of_pos_left qn (show 0 < x by linarith)
      exact (ne_of_lt (by simpa only [Nat.mul_one] using lt)) eq
  · intro void
    by_contra composite
    let d := x.minFac
    let q := x/d
    have prime : d.Prime := Nat.minFac_prime (by linarith)
    have eq : d*q=x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    have dSq : d*d ≤ x := by
      simpa only [d,pow_two] using (Nat.minFac_sq_le_self (by linarith) composite)
    have hq : d ≤ q := Nat.le_div_iff_mul_le prime.pos |>.mpr dSq
    have dl : 1 < d := prime.two_le
    have ql : 1 < q := dl.trans_le hq
    exact void ⟨d,q,dl.le,ql.le,eq.symm,(rational_outer_radius_iff hR
      (by exact_mod_cast dl.le) (by exact_mod_cast ql.le)).mpr
      ⟨by exact_mod_cast dl,by exact_mod_cast ql⟩⟩

/-- Reflect both coordinates through bang zero and retain the same physical product. -/
theorem factor_grid_reflection {A j q : ℕ} (hA : 1 ≤ A) :
    let J := ofSignedGridCoordToFourQuad (toSignedGridCoord A j)
    let Q := ofSignedGridCoordToFourQuad (toSignedGridCoord A q)
    fourQuadRecon J * fourQuadRecon Q = (j : ℤ)*q ∧
    fourQuadRecon (fourQuadFlip J) * fourQuadRecon (fourQuadFlip Q) = (j : ℤ)*q ∧
    fourQuadRecon (fourQuadFlip J) * fourQuadRecon Q = -((j : ℤ)*q) := by
  intro J Q
  have hj := ((fourQuad_toroidal_seam_duality hA).2.2.1 (j : ℤ)).1
  have hq := ((fourQuad_toroidal_seam_duality hA).2.2.1 (q : ℤ)).1
  have fj := (fourQuad_diagonal_bangZero_flip_involutive J).2.2.2.1
  have fq := (fourQuad_diagonal_bangZero_flip_involutive Q).2.2.2.1
  change fourQuadRecon J = j at hj
  change fourQuadRecon Q = q at hq
  rw [fj,fq,hj,hq,neg_mul_neg,neg_mul]
  exact ⟨rfl,rfl,rfl⟩

/-- A complete crest period has zero endpoint term in exact rational Abel summation. -/
theorem complete_wave_abel (w g : ℕ → ℚ) {W : ℕ} (period : w W = w 0) :
    ∑ k ∈ Finset.range W, shellForwardDiff w k * g k =
      ∑ k ∈ Finset.range W, (w (k+1)-w 0)*(g k-g (k+1)) := by
  rw [shell_abel_summation_by_parts_Q]
  simp only [sum_range_fwdDiff_Q,period,sub_self,zero_mul,zero_sub,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold shellForwardDiff
  ring

theorem complete_wave_abs_bound (w g : ℕ → ℚ) {W : ℕ} {V : ℚ} (period : w W = w 0)
    (height : ∀ k ≤ W, |w k-w 0| ≤ V) (down : ∀ k < W, g (k+1) ≤ g k) :
    |∑ k ∈ Finset.range W, shellForwardDiff w k*g k| ≤ V*(g 0-g W) := by
  rw [complete_wave_abel w g period]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range W, V*(g k-g (k+1)) := by
      apply Finset.sum_le_sum
      intro k hk
      have lt := Finset.mem_range.mp hk
      have nn := sub_nonneg.mpr (down k lt)
      rw [abs_mul,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_right (height _ (Nat.succ_le_of_lt lt)) nn
    _ = _ := by
      have eq : ∑ k ∈ Finset.range W, (g k-g (k+1)) = g 0-g W := by
        calc
          _ = -(∑ k ∈ Finset.range W, shellForwardDiff g k) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro k _
            unfold shellForwardDiff
            ring
          _ = _ := by rw [sum_range_fwdDiff_Q]; ring
      rw [← Finset.mul_sum,eq]

/-- Exact endpoint and prefix terms for the difference from a proposed smooth reference. -/
theorem shell_abel_discrete_residual (a model b : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k*b k) - (∑ k ∈ Finset.range n, model k*b k) =
      (∑ k ∈ Finset.range n, (a k-model k))*b n -
        ∑ k ∈ Finset.range n,
          (∑ i ∈ Finset.range (k+1), (a i-model i))*shellForwardDiff b k := by
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  exact shell_abel_summation_by_parts_Q (fun k => a k-model k) b n

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
