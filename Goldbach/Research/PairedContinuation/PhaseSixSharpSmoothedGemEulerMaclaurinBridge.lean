module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseSixSharpSmoothedGemEulerMaclaurinBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-!
# `30-M1a` — Phase 6 Sharp `C₁ = 1/4` Smoothed-Gem Euler–Maclaurin Bridge (`Pillar 22`)
Pure discrete `ℕ / ℤ / ℚ` promotion (`LAW-4` / `LAW-5`, zero analytic/classical imports) of Astra's
`PhaseSixSmoothedGemEulerMaclaurin.lean` + `PhaseSixHandoff.md:27–73`:
(1) `w₁(N, u) = u * (2*N - u)` & corrected mass `6 * W₁(N) = 2*N*(4*N^2 - 1)` (repairing the brief's `3 * W₁` factor-of-2 error);
(2) exact progression sum, signed endpoint polynomial `6*(D*S - W₁) = F(2*N, D, a, b)`, & physical `ℕ` endpoint partition;
(3) complete sharp all-phase bound `-H*(D^2 - 1) ≤ F(H, D, a, b) ≤ H*(D^2 - 1)` via discrete integer order;
(4) pure-`ℚ` sharp `C₁ = 1/4` transfer `|S / W₁ - 1 / D| ≤ (D^2 - 1)/(D*((2*N)^2 - 1)) ≤ D/(4*N^2)`,
    joint attainment at `N = 1, D = 2, a ∈ {1, 2}` (all three equal `1/2`), & midpoint ratio `3*N/(4*N^2 - 1) > 3/(4*N)` (`LMT-GUARD-18`).
-/

-- SECTION 1: QUADRATIC GEM WEIGHT & CORRECTED MASS `6 * W₁(N) = 2 * N * (4 * N^2 - 1)`

/-- Quadratic smoothed-Gem weight `w₁(N, u) = u * (2*N - u)` and total mass `W₁(N)` on `[0, 2*N]`. -/
def phaseSixGemWeight (N u : ℕ) : ℕ := u * (2 * N - u)
def phaseSixGemMass (N : ℕ) : ℕ := ∑ u ∈ Finset.range (2 * N + 1), phaseSixGemWeight N u

private theorem phaseSix_sum_range_z (k : ℕ) :
    2 * (∑ u ∈ Finset.range k, (u : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]; ring
  | succ _ ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private theorem phaseSix_sum_range_zsq (k : ℕ) :
    6 * (∑ u ∈ Finset.range k, (u : ℤ) ^ 2) = (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) := by
  induction k with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]; ring
  | succ _ ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Endpoint vanishing `w₁(N, 0) = w₁(N, 2*N) = 0` and midpoint value `w₁(N, N) = N^2`. -/
theorem phaseSix_gem_weight_endpoints (N : ℕ) :
    phaseSixGemWeight N 0 = 0 ∧ phaseSixGemWeight N (2 * N) = 0 := by
  unfold phaseSixGemWeight; exact ⟨Nat.zero_mul _, by rw [Nat.sub_self, Nat.mul_zero]⟩

theorem phaseSix_gem_weight_mid (N : ℕ) : phaseSixGemWeight N N = N ^ 2 := by
  unfold phaseSixGemWeight; rw [Nat.two_mul, Nat.add_sub_cancel, sq]

/-- Exact integer mass identity `6 * W₁(N) = 2*N * ((2*N)^2 - 1)` (repairing the brief's `3 * W₁`). -/
theorem phaseSix_gem_mass_int (N : ℕ) :
    (6 : ℤ) * (phaseSixGemMass N : ℤ) = 2 * (N : ℤ) * ((2 * (N : ℤ)) ^ 2 - 1) := by
  have hu : ∀ u ∈ Finset.range (2 * N + 1),
      ((phaseSixGemWeight N u : ℕ) : ℤ) = (u : ℤ) * (2 * (N : ℤ) - (u : ℤ)) := fun u hmem => by
    unfold phaseSixGemWeight
    rw [Nat.cast_mul, Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)), Nat.cast_mul, Nat.cast_ofNat]
  have hsum : (phaseSixGemMass N : ℤ) = ∑ u ∈ Finset.range (2 * N + 1), (u : ℤ) * (2 * (N : ℤ) - (u : ℤ)) := by
    unfold phaseSixGemMass; rw [Nat.cast_sum]; exact Finset.sum_congr rfl hu
  have expand : (∑ u ∈ Finset.range (2 * N + 1), (u : ℤ) * (2 * (N : ℤ) - (u : ℤ))) =
      2 * (N : ℤ) * (∑ u ∈ Finset.range (2 * N + 1), (u : ℤ)) - ∑ u ∈ Finset.range (2 * N + 1), (u : ℤ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun _ _ => by ring : ∀ u ∈ Finset.range (2 * N + 1),
      (u : ℤ) * (2 * (N : ℤ) - (u : ℤ)) = 2 * (N : ℤ) * (u : ℤ) - (u : ℤ) ^ 2),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlin := phaseSix_sum_range_z (2 * N + 1); have hsq := phaseSix_sum_range_zsq (2 * N + 1)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hlin hsq
  rw [show (6 : ℤ) * (phaseSixGemMass N : ℤ) =
    3 * (2 * (N : ℤ)) * (2 * ∑ u ∈ Finset.range (2 * N + 1), (u : ℤ)) -
    6 * ∑ u ∈ Finset.range (2 * N + 1), (u : ℤ) ^ 2 by rw [hsum, expand]; ring, hlin, hsq]; ring

/-- Verified natural-number corrected mass `6 * W₁(N) = 2 * N * (4 * N^2 - 1)` and rational lift. -/
theorem phaseSix_gem_mass_nat (N : ℕ) : 6 * phaseSixGemMass N = 2 * N * (4 * N ^ 2 - 1) := by
  cases N with
  | zero => unfold phaseSixGemMass phaseSixGemWeight; rw [show 2 * 0 + 1 = 1 by norm_num, Finset.sum_range_one]; norm_num
  | succ n =>
    have h := phaseSix_gem_mass_int (n + 1)
    have hpos : 1 ≤ 4 * (n + 1) ^ 2 := by
      rw [show 4 * (n + 1) ^ 2 = (4 * n ^ 2 + 8 * n + 3) + 1 by ring]; exact Nat.le_add_left 1 _
    have hZ : ((6 * phaseSixGemMass (n + 1) : ℕ) : ℤ) = ((2 * (n + 1) * (4 * (n + 1) ^ 2 - 1) : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; rw [h]; ring
    exact_mod_cast hZ

theorem phaseSix_gem_mass_rat (N : ℕ) :
    (6 : ℚ) * (phaseSixGemMass N : ℚ) = 2 * (N : ℚ) * (4 * (N : ℚ) ^ 2 - 1) := by
  have hZ := congrArg (Int.cast (R := ℚ)) (phaseSix_gem_mass_int N)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hZ
  rw [hZ]; ring

theorem phaseSix_gem_mass_pos {N : ℕ} (hN : 1 ≤ N) : 0 < phaseSixGemMass N := by
  have h6 := phaseSix_gem_mass_nat N
  have hsq : 1 ≤ N ^ 2 := (by rw [sq]; have := Nat.mul_le_mul hN hN; linarith)
  have hfac : 3 ≤ 4 * N ^ 2 - 1 := (by have := Nat.sub_add_cancel (show 1 ≤ 4 * N ^ 2 by linarith); linarith)
  have hprod := Nat.mul_le_mul (show 2 ≤ 2 * N by linarith) hfac; linarith

/-- Base mass `W₁(1) = 1` and explicit record of Astra's factor-of-2 repair (`6*W₁` vs `3*W₁`). -/
theorem phaseSix_gem_mass_one : phaseSixGemMass 1 = 1 := by
  have h := phaseSix_gem_mass_nat 1; norm_num at h; linarith

theorem phaseSix_gem_mass_factor_six_repair :
    phaseSixGemMass 1 = 1 ∧ 6 * phaseSixGemMass 1 = 2 * 1 * (4 * 1 ^ 2 - 1) ∧
    3 * phaseSixGemMass 1 ≠ 2 * 1 * (4 * 1 ^ 2 - 1) := by
  rw [phaseSix_gem_mass_one]; exact ⟨rfl, by norm_num, by norm_num⟩

-- SECTION 2: EXACT PROGRESSION SUM & SIGNED TWO-ENDPOINT POLYNOMIAL

/-- Weighted progression sum `S(N, D, a, L)` and signed endpoint error polynomial `F(H, D, a, b)`. -/
def phaseSixGemProgression (N D a L : ℕ) : ℤ :=
  ∑ j ∈ Finset.range L, ((a + j * D : ℕ) : ℤ) * (2 * (N : ℤ) - ((a + j * D : ℕ) : ℤ))

def phaseSixGemErrorPoly (H D a b : ℤ) : ℤ :=
  H * (1 - D ^ 2 + 3 * D * (a + b) - 3 * (a ^ 2 + b ^ 2)) +
    D ^ 2 * (a + b) - 3 * D * (a ^ 2 + b ^ 2) + 2 * (a ^ 3 + b ^ 3)

/-- Exact finite progression closed form and signed two-endpoint identity `6*(D*S - W₁) = F(2*N, D, a, b)`. -/
theorem phaseSix_gem_progression_closed (N D a L : ℕ) :
    6 * phaseSixGemProgression N D a L =
      6 * (L : ℤ) * (a : ℤ) * (2 * (N : ℤ) - (a : ℤ)) +
      3 * (D : ℤ) * (L : ℤ) * ((L : ℤ) - 1) * (2 * (N : ℤ) - 2 * (a : ℤ)) -
      (D : ℤ) ^ 2 * (L : ℤ) * ((L : ℤ) - 1) * (2 * (L : ℤ) - 1) := by
  have hlin := phaseSix_sum_range_z L; have hsq := phaseSix_sum_range_zsq L
  have hform : phaseSixGemProgression N D a L =
      (L : ℤ) * ((a : ℤ) * (2 * (N : ℤ) - (a : ℤ))) +
      (D : ℤ) * (2 * (N : ℤ) - 2 * (a : ℤ)) * (∑ j ∈ Finset.range L, (j : ℤ)) -
      (D : ℤ) ^ 2 * (∑ j ∈ Finset.range L, (j : ℤ) ^ 2) := by
    unfold phaseSixGemProgression
    rw [Finset.sum_congr rfl (fun _ _ => by rw [Nat.cast_add, Nat.cast_mul]; ring :
      ∀ j ∈ Finset.range L, ((a + j * D : ℕ) : ℤ) * (2 * (N : ℤ) - ((a + j * D : ℕ) : ℤ)) =
        (a : ℤ) * (2 * (N : ℤ) - (a : ℤ)) + (D : ℤ) * (2 * (N : ℤ) - 2 * (a : ℤ)) * (j : ℤ) - (D : ℤ) ^ 2 * (j : ℤ) ^ 2),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [show 6 * phaseSixGemProgression N D a L =
    6 * (L : ℤ) * (a : ℤ) * (2 * (N : ℤ) - (a : ℤ)) +
    3 * (D : ℤ) * (2 * (N : ℤ) - 2 * (a : ℤ)) * (2 * ∑ j ∈ Finset.range L, (j : ℤ)) -
    (D : ℤ) ^ 2 * (6 * ∑ j ∈ Finset.range L, (j : ℤ) ^ 2) by rw [hform]; ring, hlin, hsq]; ring

theorem phaseSix_gem_error_exact (N D a b L : ℕ)
    (hend : 2 * (N : ℤ) = (a : ℤ) + ((L : ℤ) - 1) * (D : ℤ) + (b : ℤ)) :
    6 * (D : ℤ) * phaseSixGemProgression N D a L - 6 * (phaseSixGemMass N : ℤ) =
      phaseSixGemErrorPoly (2 * (N : ℤ)) (D : ℤ) (a : ℤ) (b : ℤ) := by
  rw [show 6 * (D : ℤ) * phaseSixGemProgression N D a L = (D : ℤ) * (6 * phaseSixGemProgression N D a L) by ring,
    phaseSix_gem_progression_closed, phaseSix_gem_mass_int]; unfold phaseSixGemErrorPoly; rw [hend]; ring

/-- Physical `ℕ` progression length `L = (2*N - a) / D + 1`, right gap `b = (2*N - a) % D`, and partition. -/
def phaseSixGemProgLen (N D a : ℕ) : ℕ := (2 * N - a) / D + 1
def phaseSixGemRightGap (N D a : ℕ) : ℕ := (2 * N - a) % D

theorem phaseSix_gem_physical_endpoints (N D a : ℕ)
    (hD : 1 ≤ D) (hDH : D ≤ 2 * N) (haD : a ≤ D) :
    phaseSixGemRightGap N D a < D ∧ a + phaseSixGemRightGap N D a ≤ 2 * N ∧
    2 * (N : ℤ) = (a : ℤ) + ((phaseSixGemProgLen N D a : ℤ) - 1) * (D : ℤ) +
      (phaseSixGemRightGap N D a : ℤ) := by
  have hdiv := Nat.div_add_mod (2 * N - a) D; have hsub := Nat.add_sub_of_le (le_trans haD hDH)
  have hnat : a + ((2 * N - a) / D) * D + (2 * N - a) % D = 2 * N := by linarith [Nat.mul_comm D ((2 * N - a) / D)]
  refine ⟨Nat.mod_lt (2 * N - a) (lt_of_lt_of_le Nat.zero_lt_one hD), by unfold phaseSixGemRightGap; linarith [Nat.zero_le (((2 * N - a) / D) * D)], ?_⟩
  have hnatZ := congrArg (Nat.cast (R := ℤ)) hnat
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hnatZ
  unfold phaseSixGemProgLen phaseSixGemRightGap; rw [Nat.cast_add, Nat.cast_one, ← hnatZ]; ring

-- SECTION 3: COMPLETE SHARP ALL-PHASE INTEGER POLYNOMIAL BOUND

/-- Sharp all-phase integer endpoint bound `-H * (D^2 - 1) ≤ F(H, D, a, b) ≤ H * (D^2 - 1)`. -/
theorem phaseSix_gem_error_poly_bound (H D a b : ℤ)
    (hH : 2 ≤ H) (hD : 1 ≤ D) (hDH : D ≤ H)
    (ha : 1 ≤ a) (haD : a ≤ D) (hb : 0 ≤ b) (hbD : b < D) (hcH : a + b ≤ H) :
    -H * (D ^ 2 - 1) ≤ phaseSixGemErrorPoly H D a b ∧
      phaseSixGemErrorPoly H D a b ≤ H * (D ^ 2 - 1) := by
  let c := a + b
  have hc : 1 ≤ c := (by dsimp only [c]; linarith); have hcD : c ≤ 2 * D := (by dsimp only [c]; linarith)
  have hcH' : c ≤ H := hcH; have hcoef : 0 ≤ H + D - c := (by linarith)
  by_cases hD1 : D = 1
  · have ha1 : a = 1 := le_antisymm (hD1 ▸ haD) ha
    have hb0 : b = 0 := le_antisymm (Int.le_of_lt_add_one (show b < (0 : ℤ) + 1 by linarith)) hb
    rw [show phaseSixGemErrorPoly H D a b = 0 by rw [hD1, ha1, hb0]; unfold phaseSixGemErrorPoly; ring,
      show H * (D ^ 2 - 1) = 0 by rw [hD1]; ring, show -H * (D ^ 2 - 1) = 0 by rw [hD1]; ring]
    exact ⟨le_rfl, le_rfl⟩
  have hD2 : 2 ≤ D := (by have := Int.add_one_le_of_lt (lt_of_le_of_ne hD (Ne.symm hD1)); linarith)
  have hDsq : 0 ≤ D ^ 2 - 4 := (by rw [show D ^ 2 - 4 = (D - 2) * (D + 2) by ring]; exact mul_nonneg (by linarith) (by linarith))
  have hdiff : 0 ≤ c ^ 2 - 4 * a * b := (by rw [show c ^ 2 - 4 * a * b = (a - b) ^ 2 by dsimp only [c]; ring]; exact sq_nonneg (a - b))
  have hG : 0 ≤ H * (4 * D ^ 2 - 6 * D * c + 3 * c ^ 2 - 4) - 2 * D ^ 2 * c + 3 * D * c ^ 2 - c ^ 3 := by
    by_cases hhigh : D ≤ c
    · rw [show H * (4 * D ^ 2 - 6 * D * c + 3 * c ^ 2 - 4) - 2 * D ^ 2 * c + 3 * D * c ^ 2 - c ^ 3 =
        H * (D ^ 2 - 4 + 3 * (c - D) ^ 2) + c * (c - D) * (2 * D - c) by ring]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith [sq_nonneg (c - D)]))
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    · have hlow : c ≤ D := le_of_lt (lt_of_not_ge hhigh); let x := D - c
      have hx : 0 ≤ x := (by dsimp only [x]; linarith)
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x; have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
      have hterm : 0 ≤ (H - D) * (D ^ 2 - 4 + 3 * x ^ 2) := mul_nonneg (by linarith) (by linarith)
      have hbase : 0 ≤ D ^ 2 * c - 4 * D + 3 * D * x ^ 2 + x ^ 3 := by
        by_cases hc2 : 2 ≤ c
        · have h2 : 0 ≤ 2 * D ^ 2 - 4 * D := (by rw [show 2 * D ^ 2 - 4 * D = 2 * D * (D - 2) by ring]; exact mul_nonneg (by linarith) (by linarith))
          have h3 : 0 ≤ D ^ 2 * (c - 2) := mul_nonneg (sq_nonneg D) (by linarith)
          have h4 : 0 ≤ 3 * D * x ^ 2 := mul_nonneg (by linarith) hx2
          have heq : D ^ 2 * c - 4 * D + 3 * D * x ^ 2 + x ^ 3 = (2 * D ^ 2 - 4 * D) + D ^ 2 * (c - 2) + 3 * D * x ^ 2 + x ^ 3 := (by ring)
          linarith
        · have hc1 : c = 1 := le_antisymm (Int.le_of_lt_add_one (show c < (1 : ℤ) + 1 by linarith [lt_of_not_ge hc2])) hc
          have hshift : 0 ≤ D - 2 := (by linarith)
          have hs2 : 0 ≤ (D - 2) ^ 2 := sq_nonneg (D - 2); have hs3 : 0 ≤ (D - 2) ^ 3 := pow_nonneg hshift 3
          have eqpoly : D ^ 2 * c - 4 * D + 3 * D * x ^ 2 + x ^ 3 = 4 * (D - 2) ^ 3 + 16 * (D - 2) ^ 2 + 18 * (D - 2) + 3 := (by dsimp only [x]; rw [hc1]; ring)
          linarith
      rw [show H * (4 * D ^ 2 - 6 * D * c + 3 * c ^ 2 - 4) - 2 * D ^ 2 * c + 3 * D * c ^ 2 - c ^ 3 =
        (H - D) * (D ^ 2 - 4 + 3 * x ^ 2) + (D ^ 2 * c - 4 * D + 3 * D * x ^ 2 + x ^ 3) by dsimp only [x]; ring]
      exact add_nonneg hterm hbase
  have hupperId : 2 * (H * (D ^ 2 - 1) - phaseSixGemErrorPoly H D a b) =
      (H * (4 * D ^ 2 - 6 * D * c + 3 * c ^ 2 - 4) - 2 * D ^ 2 * c + 3 * D * c ^ 2 - c ^ 3) +
      3 * (c ^ 2 - 4 * a * b) * (H + D - c) := (by dsimp only [phaseSixGemErrorPoly, c]; ring)
  have hprod_u : 0 ≤ 3 * (c ^ 2 - 4 * a * b) * (H + D - c) := mul_nonneg (by linarith) hcoef
  refine ⟨?_, by linarith⟩
  rw [show -H * (D ^ 2 - 1) = -(H * (D ^ 2 - 1)) by ring]
  by_cases hlow : c ≤ D
  · have hprod : 0 ≤ c * (D - c) * (D + 3 * H - 2 * c) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have ht : 0 ≤ 6 * a * b * (H + D - c) := mul_nonneg (mul_nonneg (by linarith) hb) hcoef
    have hid : phaseSixGemErrorPoly H D a b + H * (D ^ 2 - 1) = c * (D - c) * (D + 3 * H - 2 * c) + 6 * a * b * (H + D - c) := (by dsimp only [phaseSixGemErrorPoly, c]; ring)
    linarith
  · have hhigh : D ≤ c := le_of_lt (lt_of_not_ge hlow)
    have htmin : 0 ≤ a * b - D * (c - D) := (by
      have hmul : 0 ≤ (D - a) * (D - b) := mul_nonneg (by linarith) (by linarith)
      have heq : (D - a) * (D - b) = a * b - D * (c - D) := (by dsimp only [c]; ring)
      linarith)
    have hprod : 0 ≤ (2 * D - c) * (c - D) * (3 * D + 3 * H - 2 * c) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have ht : 0 ≤ 6 * (a * b - D * (c - D)) * (H + D - c) := mul_nonneg (by linarith) hcoef
    have hid : phaseSixGemErrorPoly H D a b + H * (D ^ 2 - 1) =
        (2 * D - c) * (c - D) * (3 * D + 3 * H - 2 * c) + 6 * (a * b - D * (c - D)) * (H + D - c) := (by dsimp only [phaseSixGemErrorPoly, c]; ring)
    linarith

-- SECTION 4: PURE-ℚ SHARP `C₁ = 1/4` TRANSFER, JOINT ATTAINMENT & MIDPOINT RATIO

/-- Exact sharp-constant criterion `H^2*(D^2 - 1) ≤ D^2*(H^2 - 1) ↔ D ≤ H` and `C₁ = 1/4` bound. -/
theorem phaseSix_gem_sharp_constant_iff (H D : ℚ) (hH : 0 < H) (hD : 0 < D) :
    H ^ 2 * (D ^ 2 - 1) ≤ D ^ 2 * (H ^ 2 - 1) ↔ D ≤ H := by
  have hdiff : D ^ 2 * (H ^ 2 - 1) - H ^ 2 * (D ^ 2 - 1) = (H - D) * (H + D) := (by ring)
  refine ⟨fun hle => ?_, fun hDH => by have := mul_nonneg (show 0 ≤ H - D by linarith) (show 0 ≤ H + D by linarith); linarith⟩
  by_contra hnot
  have hHD : H < D := lt_of_not_ge hnot
  have hpos : 0 < (D - H) * (H + D) := mul_pos (by linarith) (by linarith)
  have hneg : (D - H) * (H + D) = -((H - D) * (H + D)) := (by ring)
  linarith

theorem phaseSix_gem_sharp_constant_le (N D : ℕ) (hN : 1 ≤ N) (hD : 1 ≤ D) (hDH : D ≤ 2 * N) :
    ((D : ℚ) ^ 2 - 1) / ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) ≤ (D : ℚ) / (4 * (N : ℚ) ^ 2) := by
  have hNq : (1 : ℚ) ≤ (N : ℚ) := (by exact_mod_cast hN); have hDq : (1 : ℚ) ≤ (D : ℚ) := (by exact_mod_cast hD)
  have hDHq : (D : ℚ) ≤ 2 * (N : ℚ) := (by exact_mod_cast hDH)
  have hNsq : (1 : ℚ) ≤ (N : ℚ) ^ 2 := by nlinarith
  have h4N2 : (2 * (N : ℚ)) ^ 2 = 4 * (N : ℚ) ^ 2 := (by ring)
  rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith : (0 : ℚ) < (2 * (N : ℚ)) ^ 2 - 1)) (by linarith)]
  have hgap : (D : ℚ) * ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) - ((D : ℚ) ^ 2 - 1) * (4 * (N : ℚ) ^ 2) =
      (2 * (N : ℚ) - (D : ℚ)) * (2 * (N : ℚ) + (D : ℚ)) := (by ring)
  have hnn : (0 : ℚ) ≤ (2 * (N : ℚ) - (D : ℚ)) * (2 * (N : ℚ) + (D : ℚ)) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Pure-`ℚ` sharp two-step Euler–Maclaurin transfer (`C₁ = 1/4`):
    `|S / W₁ - 1 / D| ≤ (D^2 - 1) / (D * ((2*N)^2 - 1)) ≤ D / (4 * N^2)`. -/
theorem phaseSix_gem_sharp_rat_bound (N D a b L : ℕ)
    (hN : 1 ≤ N) (hD : 1 ≤ D) (hDH : D ≤ 2 * N)
    (ha : 1 ≤ a) (haD : a ≤ D) (hbD : b < D) (hcH : a + b ≤ 2 * N)
    (hend : 2 * (N : ℤ) = (a : ℤ) + ((L : ℤ) - 1) * (D : ℤ) + (b : ℤ)) :
    |(phaseSixGemProgression N D a L : ℚ) / (phaseSixGemMass N : ℚ) - 1 / (D : ℚ)| ≤
      ((D : ℚ) ^ 2 - 1) / ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) ∧
    ((D : ℚ) ^ 2 - 1) / ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) ≤ (D : ℚ) / (4 * (N : ℚ) ^ 2) := by
  refine ⟨?_, phaseSix_gem_sharp_constant_le N D hN hD hDH⟩
  have hNZ : (1 : ℤ) ≤ (N : ℤ) := (by exact_mod_cast hN)
  obtain ⟨hloZ, hhiZ⟩ := phaseSix_gem_error_poly_bound (2 * (N : ℤ)) (D : ℤ) (a : ℤ) (b : ℤ)
    (by linarith) (by exact_mod_cast hD) (by exact_mod_cast hDH) (by exact_mod_cast ha)
    (by exact_mod_cast haD) (Nat.cast_nonneg (α := ℤ) b) (by exact_mod_cast hbD) (by exact_mod_cast hcH)
  rw [← phaseSix_gem_error_exact N D a b L hend] at hloZ hhiZ
  set S : ℚ := (phaseSixGemProgression N D a L : ℚ); set W : ℚ := (phaseSixGemMass N : ℚ)
  have hloQ : -(2 * (N : ℚ)) * ((D : ℚ) ^ 2 - 1) ≤ 6 * (D : ℚ) * S - 6 * W := by
    have h := (Int.cast_le (R := ℚ)).mpr hloZ
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h; exact h
  have hhiQ : 6 * (D : ℚ) * S - 6 * W ≤ 2 * (N : ℚ) * ((D : ℚ) ^ 2 - 1) := by
    have h := (Int.cast_le (R := ℚ)).mpr hhiZ
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at h; exact h
  have hNq : (1 : ℚ) ≤ (N : ℚ) := (by exact_mod_cast hN); have hDq : (1 : ℚ) ≤ (D : ℚ) := (by exact_mod_cast hD)
  have hNsq : (1 : ℚ) ≤ (N : ℚ) ^ 2 := by nlinarith
  have h4N2 : (2 * (N : ℚ)) ^ 2 = 4 * (N : ℚ) ^ 2 := (by ring)
  have hDpos : (0 : ℚ) < (D : ℚ) := (by linarith); have hH2pos : (0 : ℚ) < (2 * (N : ℚ)) ^ 2 - 1 := (by linarith)
  have hmassQ : 6 * W = 2 * (N : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1) := (by dsimp only [W]; rw [phaseSix_gem_mass_rat N]; ring)
  have hWpos : 0 < W := (by have := mul_pos (by linarith : (0 : ℚ) < 2 * (N : ℚ)) hH2pos; linarith)
  have hdenPos : (0 : ℚ) < (D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1) := mul_pos hDpos hH2pos
  have h6DWpos : 0 < 6 * (D : ℚ) * W := mul_pos (mul_pos (by norm_num) hDpos) hWpos
  have hLHS : 6 * (D : ℚ) * W * (S / W - 1 / (D : ℚ)) = 6 * (D : ℚ) * S - 6 * W := by
    rw [mul_sub, mul_assoc (6 * (D : ℚ)) W (S / W), mul_div_cancel₀ _ (ne_of_gt hWpos),
      show 6 * (D : ℚ) * W * (1 / (D : ℚ)) = 6 * W * ((D : ℚ) * (1 / (D : ℚ))) by ring,
      mul_div_cancel₀ _ (ne_of_gt hDpos), mul_one]
  have hRHS : 6 * (D : ℚ) * W * (((D : ℚ) ^ 2 - 1) / ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1))) = 2 * (N : ℚ) * ((D : ℚ) ^ 2 - 1) := by
    rw [show 6 * (D : ℚ) * W = 2 * (N : ℚ) * ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) by
      rw [show 6 * (D : ℚ) * W = (D : ℚ) * (6 * W) by ring, hmassQ]; ring,
      mul_assoc (2 * (N : ℚ)), mul_div_cancel₀ _ (ne_of_gt hdenPos)]
  refine abs_le.mpr ⟨?_, le_of_mul_le_mul_left (by rw [hLHS, hRHS]; exact hhiQ) h6DWpos⟩
  exact le_of_mul_le_mul_left (by rw [mul_neg, hRHS, hLHS, show -(2 * (N : ℚ) * ((D : ℚ) ^ 2 - 1)) =
    -(2 * (N : ℚ)) * ((D : ℚ) ^ 2 - 1) by ring]; exact hloQ) h6DWpos

/-- All-`ℕ` physical sharp `C₁ = 1/4` Euler–Maclaurin bound for `1 ≤ N, 1 ≤ D ≤ 2*N, 1 ≤ a ≤ D`. -/
theorem phaseSix_gem_physical_sharp_rat_bound (N D a : ℕ)
    (hN : 1 ≤ N) (hD : 1 ≤ D) (hDH : D ≤ 2 * N) (ha : 1 ≤ a) (haD : a ≤ D) :
    |(phaseSixGemProgression N D a (phaseSixGemProgLen N D a) : ℚ) / (phaseSixGemMass N : ℚ) -
      1 / (D : ℚ)| ≤ ((D : ℚ) ^ 2 - 1) / ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) ∧
    ((D : ℚ) ^ 2 - 1) / ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) ≤ (D : ℚ) / (4 * (N : ℚ) ^ 2) := by
  obtain ⟨hbD, hcH, hend⟩ := phaseSix_gem_physical_endpoints N D a hD hDH haD
  exact phaseSix_gem_sharp_rat_bound N D a (phaseSixGemRightGap N D a) (phaseSixGemProgLen N D a)
    hN hD hDH ha haD hbD hcH hend

/-- Concrete progression values and joint attainment witnesses at `N = 1, D = 2, a ∈ {1, 2}` (all `1/2`). -/
theorem phaseSix_gem_prog_1_2_1_1 : phaseSixGemProgression 1 2 1 1 = 1 := by
  unfold phaseSixGemProgression; rw [Finset.sum_range_one, Nat.zero_mul, Nat.add_zero, Nat.cast_one]; norm_num

theorem phaseSix_gem_prog_1_2_2_1 : phaseSixGemProgression 1 2 2 1 = 0 := by
  unfold phaseSixGemProgression; rw [Finset.sum_range_one, Nat.zero_mul, Nat.add_zero, Nat.cast_ofNat, Nat.cast_one]; norm_num

theorem phaseSix_gem_sharp_attainment_witness :
    (phaseSixGemProgLen 1 2 1 = 1 ∧ phaseSixGemRightGap 1 2 1 = 1 ∧
      |(phaseSixGemProgression 1 2 1 1 : ℚ) / (phaseSixGemMass 1 : ℚ) - 1 / (2 : ℚ)| = (1 / 2 : ℚ)) ∧
    (phaseSixGemProgLen 1 2 2 = 1 ∧ phaseSixGemRightGap 1 2 2 = 0 ∧
      |(phaseSixGemProgression 1 2 2 1 : ℚ) / (phaseSixGemMass 1 : ℚ) - 1 / (2 : ℚ)| = (1 / 2 : ℚ)) ∧
    ((2 : ℚ) ^ 2 - 1) / ((2 : ℚ) * ((2 * (1 : ℚ)) ^ 2 - 1)) = (1 / 2 : ℚ) ∧
    (2 : ℚ) / (4 * (1 : ℚ) ^ 2) = (1 / 2 : ℚ) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, by norm_num, by norm_num⟩
  · rw [phaseSix_gem_prog_1_2_1_1, phaseSix_gem_mass_one, Int.cast_one, Nat.cast_one,
      abs_of_nonneg (by norm_num : (0 : ℚ) ≤ (1 : ℚ) / 1 - 1 / 2)]; norm_num
  · rw [phaseSix_gem_prog_1_2_2_1, phaseSix_gem_mass_one, Int.cast_zero, Nat.cast_one,
      abs_of_nonpos (by norm_num : (0 : ℚ) / 1 - 1 / 2 ≤ 0)]; norm_num

/-- Corrected midpoint ratio `w₁(N, N) / W₁(N) = 3*N/(4*N^2 - 1) > 3/(4*N) = (3/2)*(1/(2*N))` (`LMT-GUARD-18`). -/
theorem phaseSix_gem_midpoint_ratio_sharp (N : ℕ) (hN : 1 ≤ N) :
    (phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) = 3 * (N : ℚ) / (4 * (N : ℚ) ^ 2 - 1) ∧
    3 / (4 * (N : ℚ)) < (phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) ∧
    (3 / 2 : ℚ) * (1 / (2 * (N : ℚ))) = 3 / (4 * (N : ℚ)) := by
  have hNq : (1 : ℚ) ≤ (N : ℚ) := (by exact_mod_cast hN)
  have hNsq : (1 : ℚ) ≤ (N : ℚ) ^ 2 := by nlinarith
  have h4pos : (0 : ℚ) < 4 * (N : ℚ) ^ 2 - 1 := (by linarith); have hmass := phaseSix_gem_mass_rat N
  have hWpos : (0 : ℚ) < (phaseSixGemMass N : ℚ) := (by have := mul_pos (by linarith : (0 : ℚ) < 2 * (N : ℚ)) h4pos; linarith)
  have heq : (phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) = 3 * (N : ℚ) / (4 * (N : ℚ) ^ 2 - 1) := by
    rw [phaseSix_gem_weight_mid, Nat.cast_pow, div_eq_div_iff (ne_of_gt hWpos) (ne_of_gt h4pos)]
    have h6 : 6 * ((N : ℚ) ^ 2 * (4 * (N : ℚ) ^ 2 - 1)) = 6 * (3 * (N : ℚ) * (phaseSixGemMass N : ℚ)) := (by
      rw [show 6 * ((N : ℚ) ^ 2 * (4 * (N : ℚ) ^ 2 - 1)) = 3 * (N : ℚ) * (2 * (N : ℚ) * (4 * (N : ℚ) ^ 2 - 1)) by ring, ← hmass]; ring)
    linarith
  have hgt : 3 / (4 * (N : ℚ)) < (phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) := by
    rw [heq, div_lt_div_iff₀ (by linarith : (0 : ℚ) < 4 * (N : ℚ)) h4pos]
    have hgap : 3 * (N : ℚ) * (4 * (N : ℚ)) - 3 * (4 * (N : ℚ) ^ 2 - 1) = 3 := (by ring)
    linarith
  have hfactor : (3 / 2 : ℚ) * (1 / (2 * (N : ℚ))) = 3 / (4 * (N : ℚ)) := by
    rw [eq_div_iff (by linarith : 4 * (N : ℚ) ≠ 0),
      show (3 / 2 : ℚ) * (1 / (2 * (N : ℚ))) * (4 * (N : ℚ)) = 3 * ((2 * (N : ℚ)) * (1 / (2 * (N : ℚ)))) by ring,
      mul_div_cancel₀ _ (by linarith : 2 * (N : ℚ) ≠ 0), mul_one]
  exact ⟨heq, hgt, hfactor⟩

/-- Corrected `D > 2*N` midpoint guardrail (`LMT-GUARD-18`): excess `> 1/(4*N)` & scaled excess `> 1/2`. -/
theorem phaseSix_gem_midpoint_gt_twoN_excess (N D : ℕ) (hN : 1 ≤ N) (hD : 2 * N < D) :
    1 / (4 * (N : ℚ)) < (phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) - 1 / (D : ℚ) ∧
    (1 / 2 : ℚ) < (2 * (N : ℚ)) * ((phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) - 1 / (D : ℚ)) := by
  have hNq : (1 : ℚ) ≤ (N : ℚ) := (by exact_mod_cast hN); have h2Npos : (0 : ℚ) < 2 * (N : ℚ) := (by linarith)
  have h2NltD : 2 * (N : ℚ) < (D : ℚ) := (by have h := (Nat.cast_lt (α := ℚ)).mpr hD; rw [Nat.cast_mul, Nat.cast_ofNat] at h; exact h)
  have hmid := (phaseSix_gem_midpoint_ratio_sharp N hN).2.1
  have hinv : 1 / (D : ℚ) < 1 / (2 * (N : ℚ)) := (by rw [div_lt_div_iff₀ (lt_trans h2Npos h2NltD) h2Npos]; linarith)
  have hdiff : 3 / (4 * (N : ℚ)) - 1 / (2 * (N : ℚ)) = 1 / (4 * (N : ℚ)) := by
    rw [eq_div_iff (by linarith : 4 * (N : ℚ) ≠ 0),
      show (3 / (4 * (N : ℚ)) - 1 / (2 * (N : ℚ))) * (4 * (N : ℚ)) =
        (4 * (N : ℚ)) * (3 / (4 * (N : ℚ))) - 2 * ((2 * (N : ℚ)) * (1 / (2 * (N : ℚ)))) by ring,
      mul_div_cancel₀ _ (by linarith : 4 * (N : ℚ) ≠ 0), mul_div_cancel₀ _ (by linarith : 2 * (N : ℚ) ≠ 0)]; norm_num
  have hgap : 1 / (4 * (N : ℚ)) < (phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) - 1 / (D : ℚ) := (by linarith)
  have hhalf : (2 * (N : ℚ)) * (1 / (4 * (N : ℚ))) = (1 / 2 : ℚ) := (by
    rw [show (2 * (N : ℚ)) * (1 / (4 * (N : ℚ))) = (1 / 2 : ℚ) * ((4 * (N : ℚ)) * (1 / (4 * (N : ℚ)))) by ring,
      mul_div_cancel₀ _ (by linarith : 4 * (N : ℚ) ≠ 0), mul_one])
  have hmul := mul_lt_mul_of_pos_left hgap h2Npos; rw [hhalf] at hmul; exact ⟨hgap, hmul⟩

-- SECTION 5: MASTER SUMMARY BUNDLE (`def`, NOT `abbrev`, FOR `30-M4` WIRING)

/-- Compact `30-M1a` master summary bundle (`def`, not `abbrev`, for Pillar 22 / Capstone wiring). -/
def PhaseSixSharpSmoothedGemBundle : Prop :=
  (∀ N : ℕ, 6 * phaseSixGemMass N = 2 * N * (4 * N ^ 2 - 1)) ∧
  (phaseSixGemMass 1 = 1 ∧ 3 * phaseSixGemMass 1 ≠ 2 * 1 * (4 * 1 ^ 2 - 1)) ∧
  (∀ N D a b L : ℕ, 2 * (N : ℤ) = (a : ℤ) + ((L : ℤ) - 1) * (D : ℤ) + (b : ℤ) →
    6 * (D : ℤ) * phaseSixGemProgression N D a L - 6 * (phaseSixGemMass N : ℤ) =
      phaseSixGemErrorPoly (2 * (N : ℤ)) (D : ℤ) (a : ℤ) (b : ℤ)) ∧
  (∀ H D a b : ℤ, 2 ≤ H → 1 ≤ D → D ≤ H → 1 ≤ a → a ≤ D → 0 ≤ b → b < D → a + b ≤ H →
    -H * (D ^ 2 - 1) ≤ phaseSixGemErrorPoly H D a b ∧ phaseSixGemErrorPoly H D a b ≤ H * (D ^ 2 - 1)) ∧
  (∀ H D : ℚ, 0 < H → 0 < D → (H ^ 2 * (D ^ 2 - 1) ≤ D ^ 2 * (H ^ 2 - 1) ↔ D ≤ H)) ∧
  (∀ N D a : ℕ, 1 ≤ N → 1 ≤ D → D ≤ 2 * N → 1 ≤ a → a ≤ D →
    |(phaseSixGemProgression N D a (phaseSixGemProgLen N D a) : ℚ) / (phaseSixGemMass N : ℚ) -
      1 / (D : ℚ)| ≤ ((D : ℚ) ^ 2 - 1) / ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) ∧
    ((D : ℚ) ^ 2 - 1) / ((D : ℚ) * ((2 * (N : ℚ)) ^ 2 - 1)) ≤ (D : ℚ) / (4 * (N : ℚ) ^ 2)) ∧
  (|(phaseSixGemProgression 1 2 1 1 : ℚ) / (phaseSixGemMass 1 : ℚ) - 1 / (2 : ℚ)| = (1 / 2 : ℚ) ∧
    |(phaseSixGemProgression 1 2 2 1 : ℚ) / (phaseSixGemMass 1 : ℚ) - 1 / (2 : ℚ)| = (1 / 2 : ℚ) ∧
    ((2 : ℚ) ^ 2 - 1) / ((2 : ℚ) * ((2 * (1 : ℚ)) ^ 2 - 1)) = (1 / 2 : ℚ) ∧
    (2 : ℚ) / (4 * (1 : ℚ) ^ 2) = (1 / 2 : ℚ)) ∧
  (∀ N : ℕ, 1 ≤ N →
    (phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) = 3 * (N : ℚ) / (4 * (N : ℚ) ^ 2 - 1) ∧
    3 / (4 * (N : ℚ)) < (phaseSixGemWeight N N : ℚ) / (phaseSixGemMass N : ℚ) ∧
    (3 / 2 : ℚ) * (1 / (2 * (N : ℚ))) = 3 / (4 * (N : ℚ)))

theorem phase_six_sharp_smoothed_gem_bundle : PhaseSixSharpSmoothedGemBundle := by
  obtain ⟨⟨_, _, ha1⟩, ⟨_, _, ha2⟩, hmid, hrhs⟩ := phaseSix_gem_sharp_attainment_witness
  obtain ⟨hm1, _, hne3⟩ := phaseSix_gem_mass_factor_six_repair
  exact ⟨phaseSix_gem_mass_nat, ⟨hm1, hne3⟩, phaseSix_gem_error_exact,
    phaseSix_gem_error_poly_bound, phaseSix_gem_sharp_constant_iff,
    phaseSix_gem_physical_sharp_rat_bound, ⟨ha1, ha2, hmid, hrhs⟩,
    phaseSix_gem_midpoint_ratio_sharp⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PhaseSixSharpSmoothedGemEulerMaclaurinBridge
