module

public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge

open LegendrePhaseTwoSpeciesAndUnitaryMomentBridge (shell_pair_straddles_midpoint)
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)
open ComplexOMCAndRational3DInversionBridge (inv3D normSq3D inv3D_divisorHyperbola_to_lemniscate)
open FourQuadrantToroidalGridAndEightOctantFactorBridge
open Topologies.SignedCoordinateGridTopology (toSignedGridCoord)

@[expose] public section

/-!
# `26-M3b` — Legendre Phase-Two Lemniscate Geometry, Rational Abel & Joint Prefix Dual Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`), directly promoted from
`research/LegendreLMT/PhaseTwoGeometry.lean`, `research/LegendreLMT/JointPrefixEnvelope.lean`,
and Saito's signed upper dual certificate & sharp one-block LP criterion:
1. Rational Abel summation (`shellForwardDiff`, `shell_abel_summation_by_parts_Q`,
   `complete_wave_abel`, `complete_wave_abs_bound`, `shell_abel_discrete_residual`);
2. Lemniscate 3D-inversion geometry & `!0` reflection (`rational_lemniscate_parametrization`,
   `shell_lemniscate_placement`, `rational_outer_radius_iff`, `rational_prime_outer_void_iff`,
   `factor_grid_reflection`);
3. Joint prefix lower/upper duals, two-slot transfer & sharp one-block LP criterion
   (`cellPrefix`, `joint_prefix_price_identity`, `joint_prefix_capacity_dual_lower`,
   `joint_prefix_two_slot_transfer`, `joint_prefix_capacity_dual_upper`,
   `sharp_one_block_signed_upper_criterion`, `sharp_one_block_ceiling_attained`).
-/

/-- Forward finite difference on rational sequences along shell or quotient steps. -/
def shellForwardDiff (f : ℕ → ℚ) (k : ℕ) : ℚ := f (k + 1) - f k

private theorem sum_range_fwdDiff_Q (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range n, shellForwardDiff f k = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; unfold shellForwardDiff; ring

/-- The rational Abel identity from discrete calculus, reproduced beside the shell carrier. -/
theorem shell_abel_summation_by_parts_Q (a b : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k * b k =
      (∑ k ∈ Finset.range n, a k) * b n -
        ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range (k + 1), a i) * shellForwardDiff b k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun k => a k * b k), ih,
      Finset.sum_range_succ (f := fun k => a k),
      Finset.sum_range_succ (f := fun k => (∑ i ∈ Finset.range (k + 1), a i) * shellForwardDiff b k),
      Finset.sum_range_succ (f := fun k => a k)]
    unfold shellForwardDiff
    ring

/-- Half 1 parametrization of an exact quotient first strike on the rational lemniscate. -/
theorem rational_lemniscate_parametrization {x j q R : ℚ} (hj : 0 < j) (fact : j * q = x) :
    inv3D R (j, q, 0) = (R * j ^ 3 / (j ^ 4 + x * x), R * x * j / (j ^ 4 + x * x), 0) := by
  have hpos : 0 < j ^ 2 + q ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hj) (sq_nonneg q)
  rw [← fact]
  have hd : 0 < j ^ 4 + (j * q) * (j * q) := by
    rw [show j ^ 4 + (j * q) * (j * q) = j ^ 2 * (j ^ 2 + q ^ 2) by ring]
    exact mul_pos (sq_pos_of_pos hj) hpos
  simp only [inv3D, normSq3D, Prod.mk.injEq, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    add_zero, mul_zero, zero_div, and_true]
  constructor <;> field_simp [hj.ne', hpos.ne', hd.ne']

/-- The inner and outer factor coordinates straddle the shell midpoint after 3D inversion. -/
theorem shell_lemniscate_placement {N j q : ℕ} {R : ℚ} (hR : 0 < R)
    (ordered : j ≤ q) (row : j * q ∈ shellIoc N) :
    let P := inv3D R ((j : ℚ), (q : ℚ), 0)
    j ≤ N ∧ N < q ∧ P.1 < P.2.1 ∧
      (P.1 ^ 2 + P.2.1 ^ 2) ^ 2 = (R ^ 2 / (j * q : ℕ)) * P.1 * P.2.1 := by
  intro P
  obtain ⟨hj, hq⟩ := shell_pair_straddles_midpoint ordered row
  have qpos : (0 : ℚ) < q := by exact_mod_cast (Nat.zero_le N).trans_lt hq
  have jpos : (0 : ℚ) < j := by
    have lo := (Finset.mem_Ioc.mp row).1
    have pos : 0 < j := Nat.pos_of_ne_zero (fun h => by simp [h] at lo)
    exact_mod_cast pos
  have ord : (j : ℚ) < q := by exact_mod_cast hj.trans_lt hq
  refine ⟨hj, hq, ?_, ?_⟩
  · change R * j / normSq3D ((j : ℚ), (q : ℚ), 0) < R * q / normSq3D ((j : ℚ), (q : ℚ), 0)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ord hR)
      (by unfold normSq3D; dsimp; nlinarith [sq_pos_of_pos qpos])
  · exact inv3D_divisorHyperbola_to_lemniscate R _ j q
      (by push_cast; exact mul_ne_zero jpos.ne' qpos.ne') (by push_cast; rfl)

/-- A rational radius comparison detects a nontrivial divisor pair without a square root. -/
theorem rational_outer_radius_iff {R d q : ℚ} (hR : 0 < R) (hd : 1 ≤ d) (hq : 1 ≤ q) :
    R ^ 2 / (1 + (d * q) ^ 2) < R ^ 2 / (d ^ 2 + q ^ 2) ↔ 1 < d ∧ 1 < q := by
  have dp : 0 < d := by linarith
  have qp : 0 < q := by linarith
  have a : 0 < 1 + (d * q) ^ 2 := by positivity
  have b : 0 < d ^ 2 + q ^ 2 := by positivity
  rw [div_lt_div_iff_of_pos_left (sq_pos_of_pos hR) a b]
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne hd (fun eq => by rw [← eq] at h; nlinarith),
      lt_of_le_of_ne hq (fun eq => by rw [← eq] at h; nlinarith)⟩
  · rintro ⟨dg, qg⟩
    have factor := mul_pos (show 0 < d ^ 2 - 1 by nlinarith) (show 0 < q ^ 2 - 1 by nlinarith)
    calc
      d ^ 2 + q ^ 2 < d ^ 2 + q ^ 2 + (d ^ 2 - 1) * (q ^ 2 - 1) := by linarith
      _ = _ := by ring

/-- The first strike supplies the canonical rational outer-lobe witness for compositeness. -/
theorem rational_prime_outer_void_iff {x : ℕ} (hx : 2 ≤ x) {R : ℚ} (hR : 0 < R) :
    x.Prime ↔ ¬ ∃ d q : ℕ, 1 ≤ d ∧ 1 ≤ q ∧ x = d * q ∧
      R ^ 2 / (1 + (d * q : ℚ) ^ 2) < R ^ 2 / ((d : ℚ) ^ 2 + (q : ℚ) ^ 2) := by
  constructor
  · rintro prime ⟨d, q, hd, hq, eq, outer⟩
    have ⟨dl, ql⟩ := (rational_outer_radius_iff hR
      (by exact_mod_cast hd) (by exact_mod_cast hq)).mp outer
    have dn : 1 < d := by exact_mod_cast dl
    have qn : 1 < q := by exact_mod_cast ql
    rcases prime.eq_one_or_self_of_dvd d (eq.symm ▸ dvd_mul_right d q) with one | same
    · exact (ne_of_gt dn) one
    · subst d
      have lt := Nat.mul_lt_mul_of_pos_left qn (show 0 < x by linarith)
      exact (ne_of_lt (by simpa only [Nat.mul_one] using lt)) eq
  · intro void
    by_cases prime : x.Prime
    · exact prime
    · exfalso
      let d := x.minFac
      let q := x / d
      have dprime : d.Prime := Nat.minFac_prime (by linarith)
      have eq : d * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
      have dSq : d * d ≤ x := by
        simpa only [d, pow_two] using (Nat.minFac_sq_le_self (by linarith) prime)
      have hq : d ≤ q := Nat.le_div_iff_mul_le dprime.pos |>.mpr dSq
      have dl : 1 < d := dprime.two_le
      have ql : 1 < q := dl.trans_le hq
      exact void ⟨d, q, dl.le, ql.le, eq.symm, (rational_outer_radius_iff hR
        (by exact_mod_cast dl.le) (by exact_mod_cast ql.le)).mpr
        ⟨by exact_mod_cast dl, by exact_mod_cast ql⟩⟩

/-- Reflect both factor coordinates through bang zero and retain the same physical product. -/
theorem factor_grid_reflection {A j q : ℕ} (hA : 1 ≤ A) :
    let J := ofSignedGridCoordToFourQuad (toSignedGridCoord A j)
    let Q := ofSignedGridCoordToFourQuad (toSignedGridCoord A q)
    fourQuadRecon J * fourQuadRecon Q = (j : ℤ) * q ∧
    fourQuadRecon (fourQuadFlip J) * fourQuadRecon (fourQuadFlip Q) = (j : ℤ) * q ∧
    fourQuadRecon (fourQuadFlip J) * fourQuadRecon Q = -((j : ℤ) * q) := by
  intro J Q
  have hj := ((fourQuad_toroidal_seam_duality hA).2.2.1 (j : ℤ)).1
  have hq := ((fourQuad_toroidal_seam_duality hA).2.2.1 (q : ℤ)).1
  have fj := (fourQuad_diagonal_bangZero_flip_involutive J).2.2.2.1
  have fq := (fourQuad_diagonal_bangZero_flip_involutive Q).2.2.2.1
  change fourQuadRecon J = j at hj
  change fourQuadRecon Q = q at hq
  rw [fj, fq, hj, hq, neg_mul_neg, neg_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- A complete crest period has zero endpoint term in exact rational Abel summation. -/
theorem complete_wave_abel (w g : ℕ → ℚ) {W : ℕ} (period : w W = w 0) :
    ∑ k ∈ Finset.range W, shellForwardDiff w k * g k =
      ∑ k ∈ Finset.range W, (w (k + 1) - w 0) * (g k - g (k + 1)) := by
  rw [shell_abel_summation_by_parts_Q]
  simp only [sum_range_fwdDiff_Q, period, sub_self, zero_mul, zero_sub, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k _; unfold shellForwardDiff; ring

/-- Complete-wave Abel absolute bound against uniform crest height `V` and total descent. -/
theorem complete_wave_abs_bound (w g : ℕ → ℚ) {W : ℕ} {V : ℚ} (period : w W = w 0)
    (height : ∀ k ≤ W, |w k - w 0| ≤ V) (down : ∀ k < W, g (k + 1) ≤ g k) :
    |∑ k ∈ Finset.range W, shellForwardDiff w k * g k| ≤ V * (g 0 - g W) := by
  rw [complete_wave_abel w g period]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range W, V * (g k - g (k + 1)) := by
      apply Finset.sum_le_sum; intro k hk
      have lt := Finset.mem_range.mp hk
      have nn := sub_nonneg.mpr (down k lt)
      rw [abs_mul, abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_right (height _ (Nat.succ_le_of_lt lt)) nn
    _ = _ := by
      have eq : ∑ k ∈ Finset.range W, (g k - g (k + 1)) = g 0 - g W := by
        calc
          _ = -(∑ k ∈ Finset.range W, shellForwardDiff g k) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro k _; unfold shellForwardDiff; ring
          _ = _ := by rw [sum_range_fwdDiff_Q]; ring
      rw [← Finset.mul_sum, eq]

/-- Exact endpoint and prefix terms for the difference from a proposed smooth reference. -/
theorem shell_abel_discrete_residual (a model b : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * b k) - (∑ k ∈ Finset.range n, model k * b k) =
      (∑ k ∈ Finset.range n, (a k - model k)) * b n -
        ∑ k ∈ Finset.range n,
          (∑ i ∈ Finset.range (k + 1), (a i - model i)) * shellForwardDiff b k := by
  rw [← Finset.sum_sub_distrib]; simp only [← sub_mul]
  exact shell_abel_summation_by_parts_Q (fun k => a k - model k) b n

/-- Cumulative cell prefix mass through index `i`. -/
def cellPrefix (mass : ℕ → ℚ) (i : ℕ) : ℚ := ∑ j ∈ Finset.range (i + 1), mass j

/-- The common physical prefix connects all disjoint quotient cells of the two endpoints. -/
theorem joint_prefix_price_identity (mass weight price : ℕ → ℚ) (n : ℕ)
    (last : price n = 0) :
    ∑ i ∈ Finset.range n,
        ((weight i - price i) * mass i + (price i - price (i + 1)) * cellPrefix mass i) =
      ∑ i ∈ Finset.range n, weight i * mass i := by
  have cash :
      (∑ i ∈ Finset.range n, (price i - price (i + 1)) * cellPrefix mass i) =
        ∑ i ∈ Finset.range n, price i * mass i := by
    calc
      _ = -(∑ i ∈ Finset.range n, cellPrefix mass i * shellForwardDiff price i) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _; unfold shellForwardDiff; ring
      _ = ∑ i ∈ Finset.range n, mass i * price i := by
        have h := shell_abel_summation_by_parts_Q mass price n
        rw [last, mul_zero, zero_sub] at h; exact h.symm
      _ = _ := Finset.sum_congr rfl fun i _ => mul_comm (mass i) (price i)
  rw [Finset.sum_add_distrib, cash, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

/-- Any rational prices certify the lower envelope from segment capacity and prefix limits. -/
theorem joint_prefix_capacity_dual_lower (mass weight price capacity lower upper : ℕ → ℚ)
    (n : ℕ) (last : price n = 0)
    (cell : ∀ i < n, 0 ≤ mass i ∧ mass i ≤ capacity i)
    (limits : ∀ i < n, lower i ≤ cellPrefix mass i ∧ cellPrefix mass i ≤ upper i) :
    (∑ i ∈ Finset.range n,
        (min 0 (weight i - price i) * capacity i +
          min ((price i - price (i + 1)) * lower i) ((price i - price (i + 1)) * upper i))) ≤
      ∑ i ∈ Finset.range n, weight i * mass i := by
  rw [← joint_prefix_price_identity mass weight price n last]
  apply Finset.sum_le_sum; intro i hi
  have idx := Finset.mem_range.mp hi
  have hm := cell i idx; have hp := limits i idx
  apply add_le_add
  · rcases le_total (weight i - price i) 0 with neg | pos
    · rw [min_eq_right neg]; exact mul_le_mul_of_nonpos_left hm.2 neg
    · rw [min_eq_left pos, zero_mul]; exact mul_nonneg pos hm.1
  · rcases le_total (price i - price (i + 1)) 0 with neg | pos
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hp.2 neg)
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hp.1 pos)

/-- Transferring a shared capacity between two slots preserves total mass while changing
    the exact signed cofactor weight. -/
theorem joint_prefix_two_slot_transfer (a b m n : ℚ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    let shift := min m n
    (0 ≤ m + shift ∧ m + shift ≤ 2 * m) ∧ (0 ≤ n - shift ∧ n - shift ≤ 2 * n) ∧
    (m + shift) + (n - shift) = m + n ∧
    a * (m + shift) + b * (n - shift) - (a * m + b * n) = (a - b) * shift := by
  intro shift
  have pos : 0 ≤ shift := le_min hm hn
  have ml : shift ≤ m := min_le_left _ _
  have nl : shift ≤ n := min_le_right _ _
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by ring, by ring⟩

/-- Any rational prices certify the signed upper envelope from segment capacity and prefix limits. -/
theorem joint_prefix_capacity_dual_upper (mass weight price capacity lower upper : ℕ → ℚ)
    (n : ℕ) (last : price n = 0)
    (cell : ∀ i < n, 0 ≤ mass i ∧ mass i ≤ capacity i)
    (limits : ∀ i < n, lower i ≤ cellPrefix mass i ∧ cellPrefix mass i ≤ upper i) :
    ∑ i ∈ Finset.range n, weight i * mass i ≤
      ∑ i ∈ Finset.range n,
        (max 0 (weight i - price i) * capacity i +
          max ((price i - price (i + 1)) * lower i) ((price i - price (i + 1)) * upper i)) := by
  rw [← joint_prefix_price_identity mass weight price n last]
  apply Finset.sum_le_sum; intro i hi
  have idx := Finset.mem_range.mp hi
  have hm := cell i idx; have hp := limits i idx
  apply add_le_add
  · rcases le_total (weight i - price i) 0 with neg | pos
    · rw [max_eq_left neg, zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg neg hm.1
    · rw [max_eq_right pos]; exact mul_le_mul_of_nonneg_left hm.2 pos
  · rcases le_total (price i - price (i + 1)) 0 with neg | pos
    · exact (mul_le_mul_of_nonpos_left hp.1 neg).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonneg_left hp.2 pos).trans (le_max_right _ _)

/-- Sharp one-block LP upper bound for aggregated positive, zero, and negative cells
    under individual capacities and a joint total prefix enclosure `[L₀, U₀]`. -/
theorem sharp_one_block_signed_upper_criterion
    {C_pos C_zero C_neg L₀ U₀ m_pos m_zero m_neg : ℚ}
    (_hmp0 : 0 ≤ m_pos) (hmp : m_pos ≤ C_pos) (hmz0 : 0 ≤ m_zero) (hmz : m_zero ≤ C_zero)
    (hmn0 : 0 ≤ m_neg) (_hmn : m_neg ≤ C_neg)
    (hL : L₀ ≤ m_pos + m_zero + m_neg) (hU : m_pos + m_zero + m_neg ≤ U₀) :
    let p_star := min C_pos U₀
    m_pos - m_neg ≤ p_star - max 0 (L₀ - p_star - C_zero) := by
  intro p_star
  have hmp_star : m_pos ≤ p_star := le_min hmp (by linarith)
  rcases le_total (L₀ - p_star - C_zero) 0 with hle | hge
  · rw [max_eq_left hle]; linarith
  · rw [max_eq_right hge]; linarith

/-- Saturation obstruction: whenever `C_pos ≤ U₀`, `L₀ ≤ C_pos + C_zero`, and `L₀ ≤ U₀`,
    the sharp one-block upper bound equals the cap-only ceiling `C_pos` and is attained
    by an explicit feasible rational allocation. -/
theorem sharp_one_block_ceiling_attained {C_pos C_zero C_neg L₀ U₀ : ℚ}
    (hCp : 0 ≤ C_pos) (hCz : 0 ≤ C_zero) (hCn : 0 ≤ C_neg)
    (hCU : C_pos ≤ U₀) (hL : L₀ ≤ C_pos + C_zero) (hLU : L₀ ≤ U₀) :
    min C_pos U₀ - max 0 (L₀ - min C_pos U₀ - C_zero) = C_pos ∧
    ∃ m_pos m_zero m_neg : ℚ,
      0 ≤ m_pos ∧ m_pos ≤ C_pos ∧ 0 ≤ m_zero ∧ m_zero ≤ C_zero ∧
      0 ≤ m_neg ∧ m_neg ≤ C_neg ∧
      L₀ ≤ m_pos + m_zero + m_neg ∧ m_pos + m_zero + m_neg ≤ U₀ ∧
      m_pos - m_neg = C_pos := by
  have hmin : min C_pos U₀ = C_pos := min_eq_left hCU
  have hmax : max (0 : ℚ) (L₀ - C_pos - C_zero) = 0 := max_eq_left (by linarith)
  refine ⟨by rw [hmin, hmax, sub_zero], C_pos, max 0 (L₀ - C_pos), 0,
    hCp, le_rfl, le_max_left 0 _, max_le hCz (by linarith), le_rfl, hCn,
    by linarith [le_max_right (0 : ℚ) (L₀ - C_pos)], ?_, sub_zero C_pos⟩
  rcases le_total (L₀ - C_pos) 0 with hle | hge
  · rw [max_eq_left hle]; linarith
  · rw [max_eq_right hge]; linarith

/-- Combined Phase-Two Lemniscate Geometry, `!0` Factor Grid Reflection, Rational Abel
    Summation, Two-Sided Joint Prefix Capacity Dual, and Sharp One-Block LP Bundle. -/
theorem legendre_phase_two_lemniscate_abel_dual_prefix_bundle
    {N A : ℕ} (hA : 1 ≤ A) {R : ℚ} (hR : 0 < R)
    (mass weight price capacity lower upper : ℕ → ℚ) (n : ℕ) (last : price n = 0)
    (cell : ∀ i < n, 0 ≤ mass i ∧ mass i ≤ capacity i)
    (limits : ∀ i < n, lower i ≤ cellPrefix mass i ∧ cellPrefix mass i ≤ upper i) :
    (∀ j q : ℕ, j ≤ q → j * q ∈ shellIoc N →
      let P := inv3D R ((j : ℚ), (q : ℚ), 0)
      j ≤ N ∧ N < q ∧ P.1 < P.2.1 ∧
        (P.1 ^ 2 + P.2.1 ^ 2) ^ 2 = (R ^ 2 / (j * q : ℕ)) * P.1 * P.2.1) ∧
    (∀ x : ℕ, 2 ≤ x →
      (x.Prime ↔ ¬ ∃ d q : ℕ, 1 ≤ d ∧ 1 ≤ q ∧ x = d * q ∧
        R ^ 2 / (1 + (d * q : ℚ) ^ 2) < R ^ 2 / ((d : ℚ) ^ 2 + (q : ℚ) ^ 2))) ∧
    (∀ j q : ℕ,
      let J := ofSignedGridCoordToFourQuad (toSignedGridCoord A j)
      let Q := ofSignedGridCoordToFourQuad (toSignedGridCoord A q)
      fourQuadRecon J * fourQuadRecon Q = (j : ℤ) * q ∧
      fourQuadRecon (fourQuadFlip J) * fourQuadRecon (fourQuadFlip Q) = (j : ℤ) * q ∧
      fourQuadRecon (fourQuadFlip J) * fourQuadRecon Q = -((j : ℤ) * q)) ∧
    (∀ (w g : ℕ → ℚ) (W : ℕ) (V : ℚ),
      w W = w 0 → (∀ k ≤ W, |w k - w 0| ≤ V) → (∀ k < W, g (k + 1) ≤ g k) →
      |∑ k ∈ Finset.range W, shellForwardDiff w k * g k| ≤ V * (g 0 - g W)) ∧
    ((∑ i ∈ Finset.range n,
        (min 0 (weight i - price i) * capacity i +
          min ((price i - price (i + 1)) * lower i) ((price i - price (i + 1)) * upper i))) ≤
      ∑ i ∈ Finset.range n, weight i * mass i ∧
     ∑ i ∈ Finset.range n, weight i * mass i ≤
      ∑ i ∈ Finset.range n,
        (max 0 (weight i - price i) * capacity i +
          max ((price i - price (i + 1)) * lower i) ((price i - price (i + 1)) * upper i))) ∧
    (∀ (C_pos C_zero C_neg L₀ U₀ m_pos m_zero m_neg : ℚ),
      0 ≤ m_pos → m_pos ≤ C_pos → 0 ≤ m_zero → m_zero ≤ C_zero →
      0 ≤ m_neg → m_neg ≤ C_neg →
      L₀ ≤ m_pos + m_zero + m_neg → m_pos + m_zero + m_neg ≤ U₀ →
      let p_star := min C_pos U₀
      m_pos - m_neg ≤ p_star - max 0 (L₀ - p_star - C_zero)) ∧
    (∀ (C_pos C_zero C_neg L₀ U₀ : ℚ),
      0 ≤ C_pos → 0 ≤ C_zero → 0 ≤ C_neg →
      C_pos ≤ U₀ → L₀ ≤ C_pos + C_zero → L₀ ≤ U₀ →
      min C_pos U₀ - max 0 (L₀ - min C_pos U₀ - C_zero) = C_pos ∧
      ∃ m_pos m_zero m_neg : ℚ,
        0 ≤ m_pos ∧ m_pos ≤ C_pos ∧ 0 ≤ m_zero ∧ m_zero ≤ C_zero ∧
        0 ≤ m_neg ∧ m_neg ≤ C_neg ∧
        L₀ ≤ m_pos + m_zero + m_neg ∧ m_pos + m_zero + m_neg ≤ U₀ ∧
        m_pos - m_neg = C_pos) :=
  ⟨fun _ _ ord row => shell_lemniscate_placement hR ord row,
   fun _ hx => rational_prime_outer_void_iff hx hR,
   fun _ _ => factor_grid_reflection hA,
   fun w g _ _ hper hht hdn => complete_wave_abs_bound w g hper hht hdn,
   ⟨joint_prefix_capacity_dual_lower mass weight price capacity lower upper n last cell limits,
    joint_prefix_capacity_dual_upper mass weight price capacity lower upper n last cell limits⟩,
   fun _ _ _ _ _ _ _ _ hmp0 hmp hmz0 hmz hmn0 hmn hL hU =>
     sharp_one_block_signed_upper_criterion hmp0 hmp hmz0 hmz hmn0 hmn hL hU,
   fun _ _ _ _ _ hCp hCz hCn hCU hL hLU =>
     sharp_one_block_ceiling_attained hCp hCz hCn hCU hL hLU⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
