module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FlatTopSplineEulerMaclaurinAndSmoothedGemsBridge
open scoped BigOperators
@[expose] public section

/-!
# `29-M2a` — Flat-Top Spline Euler–Maclaurin & Smoothed-Gems Bridge (`Saito v12` W1)
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`, zero real/complex imports), promoting
`Saito v12` `FlatTopSplineEulerMaclaurinBridge.lean` and W1 smoothed-gem results:
(1) all `12` spline, Newton-row, Pascal-prefix, residue-enclosure & finite summation-by-parts theorems + Hermite complements;
(2) exact `6 W₁(N) = 2 N (4 N² - 1)` quadratic mass identity, endpoint invariance & exact `FT1`/`FT2` masses;
(3) unconditional all-phase iterated summation-by-parts order-`s` envelope `|E_D| ≤ D^{s-1} ∑ |Δ^s w|`
    & normalized fixed-head `O(N⁻¹)..O(N⁻⁴)` decay structure in pure `ℤ`/`ℚ`;
(4) certified exact rational `N = 10,000` `G3` (`p ≤ 53`) `W1` vs `W0` ratio inequalities (`0.009940` vs `0.077129`) & bundle.
-/

-- SECTION 1: PORTED SPLINE, NEWTON-ROW, RESIDUE ENCLOSURE & FINITE PARTS IDENTITIES
/-- Cubic (`C¹`) & quintic (`C²`) Hermite ramps, quadratic `beta1`, flat-top `gem`, Newton row & residue masses. -/
def ramp1 (R u : ℤ) : ℤ := 3 * R * u ^ 2 - 2 * u ^ 3
def ramp2 (R u : ℤ) : ℤ := 10 * R ^ 2 * u ^ 3 - 15 * R * u ^ 4 + 6 * u ^ 5
def beta1 (N u : ℤ) : ℤ := u * (2 * N - u)
def gem (ramp : ℤ → ℤ → ℤ) (height : ℤ) (N R u : ℤ) : ℤ := if u ≤ R then ramp R u else if 2 * N - R < u then ramp R (2 * N - u) else height
def diff (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n + 1) - f n
def newtonRow (coeff : ℕ → ℤ) (degree x : ℕ) : ℤ := ∑ j ∈ Finset.range (degree + 1), coeff j * (Nat.choose x j : ℤ)
def residueMass (N W D : ℕ) (weight : ℕ → ℤ) : ℤ := ∑ u ∈ Finset.Icc 1 W, if (N ^ 2 + u) % D = 0 then weight u else 0
def windowMass (W : ℕ) (weight : ℕ → ℤ) : ℤ := ∑ u ∈ Finset.Icc 1 W, weight u
def scaledBound (N D : ℕ) (weight : ℕ → ℤ) : ℤ := |(D : ℤ) * residueMass N (2 * N) D weight - windowMass (2 * N) weight|
private theorem int_abs_bounds (x : ℤ) : -|x| ≤ x ∧ x ≤ |x| := abs_le.mp (le_refl |x|)

theorem ramp1_end (R : ℤ) : ramp1 R R = R ^ 3 := by unfold ramp1; ring
theorem ramp2_end (R : ℤ) : ramp2 R R = R ^ 5 := by unfold ramp2; ring
theorem ramp1_start (R : ℤ) : ramp1 R 0 = 0 := by unfold ramp1; ring
theorem ramp2_start (R : ℤ) : ramp2 R 0 = 0 := by unfold ramp2; ring
theorem beta1_reflect (N u : ℤ) : beta1 N (2 * N - u) = beta1 N u := by unfold beta1; ring
theorem ramp1_complement (R u : ℤ) : ramp1 R (R - u) + ramp1 R u = R ^ 3 := by unfold ramp1; ring
theorem ramp2_complement (R u : ℤ) : ramp2 R (R - u) + ramp2 R u = R ^ 5 := by unfold ramp2; ring
theorem ramp1_nonneg {R u : ℤ} (hR : 0 ≤ R) (huR : u ≤ R) : 0 ≤ ramp1 R u := by
  rw [show ramp1 R u = u ^ 2 * (R + 2 * (R - u)) by unfold ramp1; ring]; exact mul_nonneg (sq_nonneg u) (by linarith)
theorem ramp2_nonneg {R u : ℤ} (hu0 : 0 ≤ u) (huR : u ≤ R) : 0 ≤ ramp2 R u := by
  have hin : 0 ≤ R ^ 2 + 3 * R * (R - u) + 6 * (R - u) ^ 2 := by nlinarith [sq_nonneg R, sq_nonneg (R - u), mul_nonneg (le_trans hu0 huR) (sub_nonneg.mpr huR)]
  rw [show ramp2 R u = u * (u ^ 2 * (R ^ 2 + 3 * R * (R - u) + 6 * (R - u) ^ 2)) by unfold ramp2; ring]; exact mul_nonneg hu0 (mul_nonneg (sq_nonneg u) hin)
theorem gem_reflect (ramp : ℤ → ℤ → ℤ) (height N R u : ℤ) (hRR : ramp R R = height) (hRN : R ≤ N) :
    gem ramp height N R (2 * N - u) = gem ramp height N R u := by
  unfold gem; by_cases h1 : u ≤ R
  · rw [ite_eq_left h1]; rcases lt_or_eq_of_le h1 with hlt | hEq
    · rw [ite_eq_right (by linarith : ¬ (2 * N - u ≤ R)), ite_eq_left (by linarith : 2 * N - R < 2 * N - u), show 2 * N - (2 * N - u) = u by ring]
    · rw [hEq]; exact (Decidable.em (2 * N - R ≤ R)).elim (fun heq => by rw [ite_eq_left heq, show 2 * N - R = R by linarith]) (fun heq => by rw [ite_eq_right heq, ite_eq_right (lt_irrefl _), hRR])
  · rw [ite_eq_right h1]; by_cases h2 : 2 * N - R < u
    · rw [ite_eq_left h2, ite_eq_left (by linarith : 2 * N - u ≤ R)]
    · rw [ite_eq_right h2]; rcases lt_or_eq_of_le (not_lt.mp h2) with hlt | hEq
      · rw [ite_eq_right (by linarith : ¬ (2 * N - u ≤ R)), ite_eq_right (by linarith : ¬ (2 * N - R < 2 * N - u))]
      · rw [ite_eq_left (by linarith : 2 * N - u ≤ R), show 2 * N - u = R by linarith, hRR]
theorem telescope (f : ℕ → ℤ) (count : ℕ) : ∑ i ∈ Finset.range count, diff f i = f count - f 0 := by
  induction count with | zero => rw [Finset.range_zero, Finset.sum_empty, sub_self] | succ _ ih => rw [Finset.sum_range_succ, ih]; unfold diff; ring
theorem binomial_prefix (h n : ℕ) : ∑ i ∈ Finset.range n, (Nat.choose i h : ℤ) = (Nat.choose n (h + 1) : ℤ) := by
  induction n with | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.choose_zero_succ, Nat.cast_zero] | succ _ ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]; ring
theorem newtonRow_sum (coeff : ℕ → ℤ) (degree count : ℕ) :
    ∑ i ∈ Finset.range count, newtonRow coeff degree i = ∑ j ∈ Finset.range (degree + 1), coeff j * (Nat.choose count (j + 1) : ℤ) := by
  simp only [newtonRow]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, binomial_prefix]
theorem lower_residue (N D : ℕ) (weight : ℕ → ℤ) :
    windowMass (2 * N) weight - scaledBound N D weight ≤ (D : ℤ) * residueMass N (2 * N) D weight := by
  unfold scaledBound; linarith [(int_abs_bounds ((D : ℤ) * residueMass N (2 * N) D weight - windowMass (2 * N) weight)).1]
theorem upper_residue (N D : ℕ) (weight : ℕ → ℤ) :
    (D : ℤ) * residueMass N (2 * N) D weight ≤ windowMass (2 * N) weight + scaledBound N D weight := by
  unfold scaledBound; linarith [(int_abs_bounds ((D : ℤ) * residueMass N (2 * N) D weight - windowMass (2 * N) weight)).2]
theorem difference_product (f g : ℕ → ℤ) (i : ℕ) :
    f (i + 1) * g (i + 1) - f i * g i = f i * (g (i + 1) - g i) + (f (i + 1) - f i) * g (i + 1) := by ring
theorem finite_parts (f g : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i * (g (i + 1) - g i) + (f (i + 1) - f i) * g (i + 1))) = f n * g n - f 0 * g 0 := by
  induction n with | zero => rw [Finset.range_zero, Finset.sum_empty, sub_self] | succ _ ih => rw [Finset.sum_range_succ, ih, ← difference_product]; ring

-- SECTION 2: EXACT `6 W₁(N) = 2 N (4 N² - 1)` MASS & FLAT-TOP WINDOW MASSES
private theorem Icc_one_zero : Finset.Icc 1 0 = ∅ := by
  ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; intro ⟨h1, h2⟩; linarith
private theorem sum_Icc_one_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ u ∈ Finset.Icc 1 (n + 1), f u = (∑ u ∈ Finset.Icc 1 n, f u) + f (n + 1) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl fun hlt => Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩,
      fun h => h.elim (fun hm => hm.symm ▸ ⟨Nat.succ_pos n, le_rfl⟩) fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩⟩
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; intro _; exact Nat.lt_succ_self n), add_comm]
private theorem sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M : ℕ) :
    ∑ u ∈ Finset.Icc 1 M, f u = ∑ k ∈ Finset.range M, f (k + 1) := by
  induction M with | zero => rw [Icc_one_zero, Finset.range_zero, Finset.sum_empty, Finset.sum_empty] | succ _ ih => rw [sum_Icc_one_succ, ih, Finset.sum_range_succ]
private theorem two_mul_sum_Icc_one (L : ℕ) : 2 * ∑ u ∈ Finset.Icc 1 L, (u : ℤ) = (L : ℤ) * ((L : ℤ) + 1) := by
  induction L with | zero => rw [Icc_one_zero, Finset.sum_empty, Nat.cast_zero]; ring | succ _ ih => rw [sum_Icc_one_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring
private theorem six_mul_sum_Icc_beta (L : ℕ) : 6 * ∑ u ∈ Finset.Icc 1 L, (u : ℤ) * ((L : ℤ) - (u : ℤ)) = (L : ℤ) ^ 3 - (L : ℤ) := by
  induction L with
  | zero => rw [Icc_one_zero, Finset.sum_empty, Nat.cast_zero]; ring
  | succ k ih =>
    rw [sum_Icc_one_succ, show ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) = 0 by ring, add_zero]
    have hsplit : ∑ u ∈ Finset.Icc 1 k, (u : ℤ) * (((k + 1 : ℕ) : ℤ) - (u : ℤ)) = (∑ u ∈ Finset.Icc 1 k, (u : ℤ) * ((k : ℤ) - (u : ℤ))) + ∑ u ∈ Finset.Icc 1 k, (u : ℤ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_add, Nat.cast_one]; ring
    have h6 : 6 * ∑ u ∈ Finset.Icc 1 k, (u : ℤ) = 3 * ((k : ℤ) * ((k : ℤ) + 1)) := by rw [← two_mul_sum_Icc_one k]; ring
    rw [hsplit, mul_add, ih, h6, Nat.cast_add, Nat.cast_one]; ring

/-- Exact quadratic window mass identity `6 W₁(N) = 2 N (4 N² - 1)` on `[1, 2N]`, plus endpoint invariance. -/
theorem six_mul_W1_mass (N : ℕ) :
    6 * windowMass (2 * N) (fun u => beta1 (N : ℤ) (u : ℤ)) = 2 * (N : ℤ) * (4 * (N : ℤ) ^ 2 - 1) := by
  have h2N : 2 * (N : ℤ) = ((2 * N : ℕ) : ℤ) := by rw [Nat.two_mul, Nat.cast_add]; ring
  unfold windowMass beta1; rw [h2N, six_mul_sum_Icc_beta (2 * N), ← h2N]; ring

theorem W1_mass_endpoint_invariance (N : ℕ) :
    (∑ u ∈ Finset.Icc 0 (2 * N), beta1 (N : ℤ) (u : ℤ) = windowMass (2 * N) (fun u => beta1 (N : ℤ) (u : ℤ))) ∧
    (1 ≤ N → ∑ u ∈ Finset.Icc 1 (2 * N - 1), beta1 (N : ℤ) (u : ℤ) = windowMass (2 * N) (fun u => beta1 (N : ℤ) (u : ℤ))) := by
  refine ⟨?_, fun hN => ?_⟩
  · have hIcc : Finset.Icc 0 (2 * N) = insert 0 (Finset.Icc 1 (2 * N)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨_, h2⟩ => (Nat.eq_zero_or_pos m).elim Or.inl fun hpos => Or.inr ⟨hpos, h2⟩, fun h => h.elim (fun hm => hm.symm ▸ ⟨le_rfl, Nat.zero_le _⟩) fun ⟨_, h2⟩ => ⟨Nat.zero_le _, h2⟩⟩
    unfold windowMass; rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and]; intro h1; exact False.elim (Nat.not_succ_le_zero 0 h1)),
      show beta1 (N : ℤ) ((0 : ℕ) : ℤ) = 0 by unfold beta1; rw [Nat.cast_zero]; ring, zero_add]
  · have h2N : (2 * N - 1) + 1 = 2 * N := Nat.sub_add_cancel (by linarith)
    have hstep := sum_Icc_one_succ (fun u => beta1 (N : ℤ) (u : ℤ)) (2 * N - 1); rw [h2N] at hstep
    unfold windowMass; rw [hstep, show beta1 (N : ℤ) ((2 * N : ℕ) : ℤ) = 0 by unfold beta1; rw [Nat.two_mul, Nat.cast_add]; ring, add_zero]

/-- Exact flat-top window mass `(2N - R) * height` for any complementary ramp (`FT1`: `R³`, `FT2`: `R⁵`). -/
theorem windowMass_gem_exact (ramp : ℤ → ℤ → ℤ) (height : ℤ) (N R : ℕ) (hRN : R ≤ N)
    (hcomp : ∀ u : ℤ, ramp (R : ℤ) ((R : ℤ) - u) + ramp (R : ℤ) u = height) :
    windowMass (2 * N) (fun u => gem ramp height (N : ℤ) (R : ℤ) (u : ℤ)) = (2 * (N : ℤ) - (R : ℤ)) * height := by
  unfold windowMass; rw [sum_Icc_one_eq_sum_range]; set P : ℕ := 2 * N - 2 * R
  have hP : 2 * R + P = 2 * N := Nat.add_sub_of_le (Nat.mul_le_mul_left 2 hRN)
  have h2N : R + P + R = 2 * N := by rw [← hP]; ring
  have hPZ : (P : ℤ) = 2 * (N : ℤ) - 2 * (R : ℤ) := by
    have hPZ' := congrArg (fun n : ℕ => (n : ℤ)) hP; rw [Nat.cast_add, Nat.two_mul, Nat.two_mul, Nat.cast_add, Nat.cast_add] at hPZ'; linarith
  rw [← h2N, Finset.sum_range_add, Finset.sum_range_add]
  have hleft : ∑ k ∈ Finset.range R, gem ramp height (N : ℤ) (R : ℤ) ((k + 1 : ℕ) : ℤ) = ∑ k ∈ Finset.range R, ramp (R : ℤ) ((k + 1 : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun _ hk => by unfold gem; rw [ite_eq_left (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))]
  have hmid : ∑ k ∈ Finset.range P, gem ramp height (N : ℤ) (R : ℤ) ((R + k + 1 : ℕ) : ℤ) = (P : ℤ) * height := by
    have hpt : ∀ k ∈ Finset.range P, gem ramp height (N : ℤ) (R : ℤ) ((R + k + 1 : ℕ) : ℤ) = height := fun k hk => by
      unfold gem; have hkP : ((k + 1 : ℕ) : ℤ) ≤ (P : ℤ) := Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk)); rw [Nat.cast_add, Nat.cast_one] at hkP
      rw [ite_eq_right (by rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℤ) k]), ite_eq_right (by rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith [hPZ, hkP])]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hright : ∑ k ∈ Finset.range R, gem ramp height (N : ℤ) (R : ℤ) ((R + P + k + 1 : ℕ) : ℤ) = ∑ k ∈ Finset.range R, ramp (R : ℤ) ((R : ℤ) - ((k + 1 : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun k _ => by
      unfold gem; have hRNZ : (R : ℤ) ≤ (N : ℤ) := Nat.cast_le.mpr hRN
      have hRPZ : ((R + P + k + 1 : ℕ) : ℤ) = 2 * (N : ℤ) - (R : ℤ) + ((k + 1 : ℕ) : ℤ) := by rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith [hPZ]
      rw [ite_eq_right (by rw [hRPZ, Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℤ) k]), ite_eq_left (by rw [hRPZ, Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℤ) k]),
        hRPZ, show 2 * (N : ℤ) - (2 * (N : ℤ) - (R : ℤ) + ((k + 1 : ℕ) : ℤ)) = (R : ℤ) - ((k + 1 : ℕ) : ℤ) by ring]
  have hpair : (∑ k ∈ Finset.range R, ramp (R : ℤ) ((k + 1 : ℕ) : ℤ)) + (∑ k ∈ Finset.range R, ramp (R : ℤ) ((R : ℤ) - ((k + 1 : ℕ) : ℤ))) = (R : ℤ) * height := by
    have hpt : ∀ k ∈ Finset.range R, ramp (R : ℤ) ((k + 1 : ℕ) : ℤ) + ramp (R : ℤ) ((R : ℤ) - ((k + 1 : ℕ) : ℤ)) = height := fun _ _ => (add_comm _ _).trans (hcomp _)
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hleft, hmid, hright]; linarith [hpair, show (R : ℤ) * height + (P : ℤ) * height = (2 * (N : ℤ) - (R : ℤ)) * height by rw [hPZ]; ring]

-- SECTION 3: ALL-PHASE ITERATED SUMMATION-BY-PARTS ORDER-`s` ENVELOPE & FIXED-HEAD DECAY
/-- Iterated forward difference `Δ^s w`, centered `D`-periodic primitives, all-phase discrepancy & `s`-padded window. -/
def iterDiffQ : ℕ → (ℕ → ℚ) → ℕ → ℚ | 0, f, n => f n | k + 1, f, n => iterDiffQ k f (n + 1) - iterDiffQ k f n
def residueKernelQ (D phase n : ℕ) : ℚ := (if (n + phase) % D = 0 then (1 : ℚ) else 0) - 1 / (D : ℚ)
def partialSumQ (a : ℕ → ℚ) (n : ℕ) : ℚ := ∑ j ∈ Finset.range n, a j
def centeredPrimQ (D : ℕ) (a : ℕ → ℚ) (n : ℕ) : ℚ := partialSumQ a n - (∑ j ∈ Finset.range D, partialSumQ a j) / (D : ℚ)
def iterPrimQ (D : ℕ) (a : ℕ → ℚ) : ℕ → ℕ → ℚ | 0 => a | k + 1 => centeredPrimQ D (iterPrimQ D a k)
def phaseDiscrepancyQ (D phase M : ℕ) (w : ℕ → ℚ) : ℚ := (∑ i ∈ Finset.range M, if (i + phase) % D = 0 then w i else 0) - (∑ i ∈ Finset.range M, w i) / (D : ℚ)
def padWindowQ (s W : ℕ) (weight : ℕ → ℤ) (i : ℕ) : ℚ := if s ≤ i ∧ i < s + W then (weight (i - s + 1) : ℚ) else 0

private theorem rat_abs_mul (x y : ℚ) : |x * y| = |x| * |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos (by nlinarith)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by nlinarith)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg (by nlinarith)]; ring
private theorem int_cast_abs (x : ℤ) : ((|x| : ℤ) : ℚ) = |(x : ℚ)| :=
  (le_total 0 x).elim (fun hx => by rw [abs_of_nonneg hx, abs_of_nonneg (by exact_mod_cast hx : (0 : ℚ) ≤ (x : ℚ))])
    (fun hx => by rw [abs_of_nonpos hx, abs_of_nonpos (by exact_mod_cast hx : (x : ℚ) ≤ 0), Int.cast_neg])
private theorem abs_neg_one_pow (m : ℕ) : |(-1 : ℚ) ^ m| = 1 := by
  induction m with | zero => norm_num | succ _ ih => rw [pow_succ, rat_abs_mul, ih]; norm_num
private theorem periodic_mod {D : ℕ} {f : ℕ → ℚ} (hper : ∀ n, f (n + D) = f n) (n : ℕ) : f n = f (n % D) := by
  have hmul : ∀ k, f (n % D + k * D) = f (n % D) := fun k => by
    induction k with | zero => rw [Nat.zero_mul, Nat.add_zero] | succ m ih => rw [show n % D + (m + 1) * D = (n % D + m * D) + D by ring, hper, ih]
  have hstep := hmul (n / D); rw [show n % D + (n / D) * D = n by rw [Nat.mul_comm]; exact Nat.mod_add_div n D] at hstep; exact hstep
private theorem iterDiffQ_succ_eq (k : ℕ) (f : ℕ → ℚ) (n : ℕ) : iterDiffQ (k + 1) f n = iterDiffQ k (fun i => f (i + 1) - f i) n := by
  induction k generalizing n with | zero => rfl | succ m ih => change iterDiffQ (m + 1) f (n + 1) - iterDiffQ (m + 1) f n = iterDiffQ m (fun i => f (i + 1) - f i) (n + 1) - iterDiffQ m (fun i => f (i + 1) - f i) n; rw [ih (n + 1), ih n]
private theorem sbp_step_Q (G w : ℕ → ℚ) (M : ℕ) (hw0 : w 0 = 0) (hwM : w M = 0) :
    ∑ i ∈ Finset.range M, (G (i + 1) - G i) * w i = -(∑ i ∈ Finset.range M, G (i + 1) * (w (i + 1) - w i)) := by
  have htel : ∀ n, ∑ i ∈ Finset.range n, ((G (i + 1) - G i) * w i + G (i + 1) * (w (i + 1) - w i)) = G n * w n - G 0 * w 0 :=
    fun n => by induction n with | zero => rw [Finset.range_zero, Finset.sum_empty, sub_self] | succ _ ih => rw [Finset.sum_range_succ, ih]; ring
  have hM := htel M; rw [Finset.sum_add_distrib, hw0, hwM, mul_zero, mul_zero, sub_self] at hM; linarith

/-- Exact `s`-fold rational summation by parts for zero-boundary discrete windows. -/
theorem iterated_sbp_Q (G : ℕ → ℕ → ℚ) (s M t : ℕ) (w : ℕ → ℚ)
    (hstep : ∀ j < s, ∀ i, G (j + 1) (i + 1) - G (j + 1) i = G j i) (hlo : ∀ i < s, w i = 0) (hhi : ∀ i, M ≤ i → w i = 0) :
    ∑ i ∈ Finset.range M, G 0 (i + t) * w i = (-1 : ℚ) ^ s * ∑ i ∈ Finset.range M, G s (i + t + s) * iterDiffQ s w i := by
  induction s generalizing G t w with
  | zero => simp only [pow_zero, one_mul, Nat.add_zero, iterDiffQ]
  | succ k ih =>
    have hrew : ∀ i ∈ Finset.range M, G 0 (i + t) * w i = (G 1 ((i + 1) + t) - G 1 (i + t)) * w i := fun i _ => by rw [← hstep 0 (Nat.succ_pos k) (i + t), show (i + t) + 1 = (i + 1) + t by ring]
    have h1 : ∑ i ∈ Finset.range M, G 0 (i + t) * w i = -(∑ i ∈ Finset.range M, G 1 (i + (t + 1)) * (w (i + 1) - w i)) := by
      rw [Finset.sum_congr rfl hrew, sbp_step_Q (fun i => G 1 (i + t)) w M (hlo 0 (Nat.succ_pos k)) (hhi M le_rfl)]; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [show (i + 1) + t = i + (t + 1) by ring]
    have hih := ih (fun j => G (j + 1)) (t + 1) (fun i => w (i + 1) - w i) (fun j hj i => hstep (j + 1) (Nat.succ_lt_succ hj) i)
      (fun i hi => by rw [hlo (i + 1) (Nat.succ_lt_succ hi), hlo i (Nat.lt_succ_of_lt hi), sub_self]) (fun i hi => by rw [hhi (i + 1) (Nat.le_succ_of_le hi), hhi i hi, sub_self])
    have hcongr : ∑ i ∈ Finset.range M, G (k + 1) (i + (t + 1) + k) * iterDiffQ k (fun i => w (i + 1) - w i) i = ∑ i ∈ Finset.range M, G (k + 1) (i + t + (k + 1)) * iterDiffQ (k + 1) w i :=
      Finset.sum_congr rfl fun i _ => by rw [← iterDiffQ_succ_eq k w i, show i + (t + 1) + k = i + t + (k + 1) by ring]
    rw [h1, hih, hcongr, pow_succ]; ring

private theorem mod_add_eq_zero_iff {D a u : ℕ} (hD : 0 < D) : (u + a) % D = 0 ↔ u % D = (D - a % D) % D := by
  have ha := Nat.mod_lt a hD; have hu := Nat.mod_lt u hD; rw [Nat.add_comm u a, Nat.add_mod]
  by_cases ha0 : a % D = 0
  · rw [ha0, Nat.zero_add, Nat.sub_zero, Nat.mod_self, Nat.mod_mod]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt hD (Nat.pos_of_ne_zero ha0))]
    refine ⟨fun h0 => ?_, fun heq => by rw [heq, Nat.add_sub_of_le ha.le, Nat.mod_self]⟩
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    have hq1 : q = 1 := by
      rcases q with _ | _ | q''
      · rw [Nat.mul_zero] at hq; exact False.elim (ha0 (Nat.eq_zero_of_add_eq_zero_right hq))
      · rfl
      · have : 2 * D ≤ D * (q'' + 1 + 1) := by rw [show 2 * D = D * 2 by ring]; exact Nat.mul_le_mul_left D (by linarith)
        linarith
    exact Nat.add_left_cancel ((show a % D + u % D = D by rw [hq, hq1, Nat.mul_one]).trans (Nat.add_sub_of_le ha.le).symm)

private theorem centeredPrimQ_core {D : ℕ} (hD : 0 < D) (a : ℕ → ℚ) (hper : ∀ n, a (n + D) = a n) (hmean : ∑ j ∈ Finset.range D, a j = 0) :
    (∀ n, centeredPrimQ D a (n + 1) - centeredPrimQ D a n = a n) ∧ (∀ n, centeredPrimQ D a (n + D) = centeredPrimQ D a n) ∧
    (∑ j ∈ Finset.range D, centeredPrimQ D a j = 0) ∧ (∀ B : ℚ, (∀ n < D, ∀ j < D, |partialSumQ a n - partialSumQ a j| ≤ B) → ∀ n, |centeredPrimQ D a n| ≤ B) := by
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD; have hDne : (D : ℚ) ≠ 0 := ne_of_gt hDpos
  have hPper : ∀ n, partialSumQ a (n + D) = partialSumQ a n := fun n => by
    induction n with | zero => unfold partialSumQ; rw [Nat.zero_add, Finset.range_zero, Finset.sum_empty, hmean] | succ k ih => unfold partialSumQ at ih ⊢; rw [show k + 1 + D = (k + D) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, hper k]
  have hperG : ∀ n, centeredPrimQ D a (n + D) = centeredPrimQ D a n := fun n => by unfold centeredPrimQ; rw [hPper n]
  refine ⟨fun _ => by unfold centeredPrimQ partialSumQ; rw [Finset.sum_range_succ]; ring, hperG,
    by unfold centeredPrimQ; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hDne, sub_self], fun B hB n => ?_⟩
  rw [periodic_mod hperG n]; set r := n % D
  have hmul : (D : ℚ) * centeredPrimQ D a r = ∑ j ∈ Finset.range D, (partialSumQ a r - partialSumQ a j) := by
    unfold centeredPrimQ; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hDne]
  exact le_of_mul_le_mul_left (by calc (D : ℚ) * |centeredPrimQ D a r| = |(D : ℚ) * centeredPrimQ D a r| := by rw [rat_abs_mul, abs_of_nonneg hDpos.le]
    _ = |∑ j ∈ Finset.range D, (partialSumQ a r - partialSumQ a j)| := by rw [hmul]
    _ ≤ ∑ j ∈ Finset.range D, |partialSumQ a r - partialSumQ a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range D, B := Finset.sum_le_sum fun j hj => hB r (Nat.mod_lt n hD) j (Finset.mem_range.mp hj)
    _ = (D : ℚ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]) hDpos

private theorem partialSumQ_residueKernel_le {D phase n : ℕ} (hD : 0 < D) (hn : n ≤ D) :
    partialSumQ (residueKernelQ D phase) n = (if (D - phase % D) % D < n then (1 : ℚ) else 0) - (n : ℚ) / (D : ℚ) := by
  unfold partialSumQ residueKernelQ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, show (n : ℚ) * (1 / (D : ℚ)) = (n : ℚ) / (D : ℚ) by ring]; congr 1
  have hcongr : ∀ j ∈ Finset.range n, (if (j + phase) % D = 0 then (1 : ℚ) else 0) = if j = (D - phase % D) % D then (1 : ℚ) else 0 := fun j hj => by
    have hiff : (j + phase) % D = 0 ↔ j = (D - phase % D) % D := by rw [mod_add_eq_zero_iff hD, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hn)]
    exact (Decidable.em ((j + phase) % D = 0)).elim (fun h => by rw [ite_eq_left h, ite_eq_left (hiff.mp h)]) (fun h => by rw [ite_eq_right h, ite_eq_right (fun heq => h (hiff.mpr heq))])
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.range n) ((D - phase % D) % D) (fun _ => (1 : ℚ))]
  exact (Decidable.em ((D - phase % D) % D < n)).elim (fun hlt => by rw [ite_eq_left (Finset.mem_range.mpr hlt), ite_eq_left hlt]) (fun hlt => by rw [ite_eq_right (fun hm => hlt (Finset.mem_range.mp hm)), ite_eq_right hlt])

private theorem iterPrimQ_residueKernel_props {D : ℕ} (hD : 0 < D) (phase k : ℕ) :
    (∀ j ≤ k, ∀ n, iterPrimQ D (residueKernelQ D phase) (j + 1) (n + 1) - iterPrimQ D (residueKernelQ D phase) (j + 1) n = iterPrimQ D (residueKernelQ D phase) j n) ∧
    (∀ n, iterPrimQ D (residueKernelQ D phase) (k + 1) (n + D) = iterPrimQ D (residueKernelQ D phase) (k + 1) n) ∧
    (∑ j ∈ Finset.range D, iterPrimQ D (residueKernelQ D phase) (k + 1) j = 0) ∧ (∀ n, |iterPrimQ D (residueKernelQ D phase) (k + 1) n| ≤ (D : ℚ) ^ k) := by
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  induction k with
  | zero =>
    let j₀ : ℕ := (D - phase % D) % D; have hj₀ : (D - phase % D) % D = j₀ := rfl
    have hmean0 : ∑ j ∈ Finset.range D, residueKernelQ D phase j = 0 := by
      change partialSumQ (residueKernelQ D phase) D = 0; rw [partialSumQ_residueKernel_le hD le_rfl, ite_eq_left (Nat.mod_lt _ hD), div_self (ne_of_gt hDpos), sub_self]
    have hc := centeredPrimQ_core hD (residueKernelQ D phase) (fun n => by unfold residueKernelQ; rw [Nat.add_right_comm n D phase, Nat.add_mod_right]) hmean0
    have hbox : ∀ m < D, -((j₀ : ℚ) / (D : ℚ)) ≤ partialSumQ (residueKernelQ D phase) m ∧ partialSumQ (residueKernelQ D phase) m ≤ 1 - (j₀ : ℚ) / (D : ℚ) := fun m hm => by
      rw [partialSumQ_residueKernel_le hD hm.le, hj₀]
      have hm1 : (m : ℚ) / (D : ℚ) ≤ 1 := (div_le_iff₀ hDpos).mpr (by rw [one_mul]; exact Nat.cast_le.mpr hm.le); have hj1 : (j₀ : ℚ) / (D : ℚ) ≤ 1 := (div_le_iff₀ hDpos).mpr (by rw [one_mul]; exact Nat.cast_le.mpr (Nat.mod_lt (D - phase % D) hD).le)
      have hm0 : 0 ≤ (m : ℚ) / (D : ℚ) := div_nonneg (Nat.cast_nonneg _) hDpos.le; have hj0 : 0 ≤ (j₀ : ℚ) / (D : ℚ) := div_nonneg (Nat.cast_nonneg _) hDpos.le
      exact (Decidable.em (j₀ < m)).elim (fun hlt => by rw [ite_eq_left hlt]; have := div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le : (j₀ : ℚ) ≤ (m : ℚ)) hDpos.le; exact ⟨by linarith, by linarith⟩)
        (fun hlt => by rw [ite_eq_right hlt]; have := div_le_div_of_nonneg_right (Nat.cast_le.mpr (not_lt.mp hlt) : (m : ℚ) ≤ (j₀ : ℚ)) hDpos.le; exact ⟨by linarith, by linarith⟩)
    refine ⟨fun j hj => by rw [Nat.le_zero.mp hj]; exact hc.1, hc.2.1, hc.2.2.1, fun n => by
      rw [pow_zero]; exact hc.2.2.2 1 (fun a ha b hb => by obtain ⟨a1, a2⟩ := hbox a ha; obtain ⟨b1, b2⟩ := hbox b hb; exact abs_le.mpr ⟨by linarith, by linarith⟩) n⟩
  | succ m ih =>
    let f : ℕ → ℚ := iterPrimQ D (residueKernelQ D phase) (m + 1); have hc := centeredPrimQ_core hD f ih.2.1 ih.2.2.1
    have hseg : ∀ p q : ℕ, p ≤ q → q < D → |partialSumQ f q - partialSumQ f p| ≤ (D : ℚ) * (D : ℚ) ^ m := fun p q hpq hqD => by
      have hsplit := Finset.sum_range_add f p (q - p); rw [Nat.add_sub_of_le hpq] at hsplit
      rw [show partialSumQ f q - partialSumQ f p = ∑ t ∈ Finset.range (q - p), f (p + t) by unfold partialSumQ; linarith [hsplit]]
      calc |∑ t ∈ Finset.range (q - p), f (p + t)| ≤ ∑ t ∈ Finset.range (q - p), |f (p + t)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range (q - p), (D : ℚ) ^ m := Finset.sum_le_sum fun t _ => ih.2.2.2 (p + t)
        _ = ((q - p : ℕ) : ℚ) * (D : ℚ) ^ m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (D : ℚ) * (D : ℚ) ^ m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans (Nat.sub_le q p) hqD.le)) (pow_nonneg hDpos.le m)
    refine ⟨fun j hj => (eq_or_lt_of_le hj).elim (fun hje => by rw [hje]; exact hc.1) (fun hlt => ih.1 j (Nat.le_of_lt_succ hlt)), hc.2.1, hc.2.2.1, fun n => ?_⟩
    rw [show (D : ℚ) ^ (m + 1) = (D : ℚ) * (D : ℚ) ^ m by rw [pow_succ]; ring]
    exact hc.2.2.2 ((D : ℚ) * (D : ℚ) ^ m) (fun a ha b hb => (le_total b a).elim (fun hba => hseg b a hba ha) fun hab => by
      rw [← abs_neg, show -(partialSumQ f a - partialSumQ f b) = partialSumQ f b - partialSumQ f a by ring]; exact hseg a b hab hb) n

/-- **All-Phase Order-`s` Iterated Summation-by-Parts Envelope (`|E_D| ≤ D^{s-1} ∑ |Δ^s w|`):** -/
theorem iterated_sbp_all_phase_envelope {D s : ℕ} (hD : 0 < D) (hs : 1 ≤ s) (phase M : ℕ) (w : ℕ → ℚ)
    (hlo : ∀ i < s, w i = 0) (hhi : ∀ i, M ≤ i → w i = 0) :
    |phaseDiscrepancyQ D phase M w| ≤ (D : ℚ) ^ (s - 1) * ∑ i ∈ Finset.range M, |iterDiffQ s w i| := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  have hdisc : phaseDiscrepancyQ D phase M w = ∑ i ∈ Finset.range M, iterPrimQ D (residueKernelQ D phase) 0 (i + 0) * w i := by
    unfold phaseDiscrepancyQ
    have hterm : ∀ i ∈ Finset.range M, iterPrimQ D (residueKernelQ D phase) 0 (i + 0) * w i = (if (i + phase) % D = 0 then w i else 0) - (1 / (D : ℚ)) * w i := fun i _ => by
      rw [Nat.add_zero]; unfold iterPrimQ residueKernelQ
      exact (Decidable.em ((i + phase) % D = 0)).elim (fun h => by rw [ite_eq_left h, ite_eq_left h]; ring) (fun h => by rw [ite_eq_right h, ite_eq_right h]; ring)
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hprops := iterPrimQ_residueKernel_props hD phase k
  rw [hdisc, iterated_sbp_Q (iterPrimQ D (residueKernelQ D phase)) (k + 1) M 0 w (fun j hj => hprops.1 j (Nat.le_of_lt_succ hj)) hlo hhi, rat_abs_mul, abs_neg_one_pow, one_mul, Nat.add_sub_cancel]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by rw [rat_abs_mul]; exact mul_le_mul_of_nonneg_right (hprops.2.2.2 _) (abs_nonneg _))).trans_eq (Finset.mul_sum _ _ _).symm

/-- Direct lift of the order-`s` envelope to the integer numerator `scaledBound N D weight`. -/
theorem scaledBound_le_iterDiff_envelope {N D s : ℕ} (hD : 0 < D) (hs : 1 ≤ s) (weight : ℕ → ℤ) :
    (scaledBound N D weight : ℚ) ≤ (D : ℚ) ^ s * ∑ i ∈ Finset.range (s + 2 * N), |iterDiffQ s (padWindowQ s (2 * N) weight) i| := by
  set phase : ℕ := N ^ 2 + (D - (s - 1) % D); set w : ℕ → ℚ := padWindowQ s (2 * N) weight; have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hlo : ∀ i < s, w i = 0 := fun _ hi => by unfold w padWindowQ; rw [ite_eq_right (by intro ⟨h1, _⟩; linarith)]
  have hhi : ∀ i, s + 2 * N ≤ i → w i = 0 := fun _ hi => by unfold w padWindowQ; rw [ite_eq_right (by intro ⟨_, h2⟩; linarith)]
  have hwin : (windowMass (2 * N) weight : ℚ) = ∑ i ∈ Finset.range (s + 2 * N), w i := by
    unfold windowMass; rw [Int.cast_sum, sum_Icc_one_eq_sum_range, Finset.sum_range_add, Finset.sum_eq_zero (fun i hi => hlo i (Finset.mem_range.mp hi)), zero_add]
    exact Finset.sum_congr rfl fun k hk => by unfold w padWindowQ; rw [ite_eq_left ⟨Nat.le_add_right s k, Nat.add_lt_add_left (Finset.mem_range.mp hk) s⟩, Nat.add_sub_cancel_left]
  have hres : (residueMass N (2 * N) D weight : ℚ) = ∑ i ∈ Finset.range (s + 2 * N), if (i + phase) % D = 0 then w i else 0 := by
    have hz : ∑ i ∈ Finset.range s, (if (i + phase) % D = 0 then w i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hlo i (Finset.mem_range.mp hi)]; exact (Decidable.em ((i + phase) % D = 0)).elim (fun h => ite_eq_left h) (fun h => ite_eq_right h)
    unfold residueMass; rw [Int.cast_sum, sum_Icc_one_eq_sum_range, Finset.sum_range_add, hz, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hwk : w (s + k) = (weight (k + 1) : ℚ) := by unfold w padWindowQ; rw [ite_eq_left ⟨Nat.le_add_right s k, Nat.add_lt_add_left (Finset.mem_range.mp hk) s⟩, Nat.add_sub_cancel_left]
    have hmod_eq : (s + k + phase) % D = (N ^ 2 + (k + 1)) % D := by
      have hmult : (s - 1) + (D - (s - 1) % D) = D * ((s - 1) / D + 1) := by have hdm := Nat.mod_add_div (s - 1) D; have hsub := Nat.add_sub_of_le (Nat.mod_lt (s - 1) hD).le; rw [Nat.mul_add, Nat.mul_one]; linarith
      have hsum : s + k + phase = (N ^ 2 + (k + 1)) + D * ((s - 1) / D + 1) := by have hs1 := Nat.sub_add_cancel hs; dsimp only [phase]; linarith
      rw [hsum, Nat.add_mul_mod_self_left]
    rw [hmod_eq]; exact (Decidable.em ((N ^ 2 + (k + 1)) % D = 0)).elim (fun h => by rw [ite_eq_left h, ite_eq_left h, hwk]) (fun h => by rw [ite_eq_right h, Int.cast_zero, ite_eq_right h])
  have hmul : (scaledBound N D weight : ℚ) = (D : ℚ) * |phaseDiscrepancyQ D phase (s + 2 * N) w| := by
    calc (scaledBound N D weight : ℚ) = |(D : ℚ) * (residueMass N (2 * N) D weight : ℚ) - (windowMass (2 * N) weight : ℚ)| := by unfold scaledBound; rw [int_cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      _ = |(D : ℚ) * phaseDiscrepancyQ D phase (s + 2 * N) w| := by congr 1; unfold phaseDiscrepancyQ; rw [hres, hwin, mul_sub, mul_div_cancel₀ _ (ne_of_gt hDpos)]
      _ = (D : ℚ) * |phaseDiscrepancyQ D phase (s + 2 * N) w| := by rw [rat_abs_mul, abs_of_nonneg hDpos.le]
  have hpow : (D : ℚ) * (D : ℚ) ^ (s - 1) = (D : ℚ) ^ s := by have h1 : (D : ℚ) * (D : ℚ) ^ (s - 1) = (D : ℚ) ^ ((s - 1) + 1) := (by rw [pow_succ]; ring); rw [Nat.sub_add_cancel hs] at h1; exact h1
  rw [hmul, ← hpow, mul_assoc]; exact mul_le_mul_of_nonneg_left (iterated_sbp_all_phase_envelope hD hs phase (s + 2 * N) w hlo hhi) hDpos.le

/-- **Normalized Fixed-Head `O(N⁻¹)..O(N⁻⁴)` Decay Structure (`W0`, `W1`, `W2`, `FT1`, `FT2`):** -/
theorem fixed_head_decay_envelope {N D R : ℕ} (hN : 1 ≤ N) (hD : 1 ≤ D) (hR1 : 1 ≤ R) (hRN : R ≤ N)
    {c₁ W₁ W₂ E₀ E₁ E₂ E_ft1 E_ft2 : ℚ} (hc₁ : 0 < c₁) (hRc : c₁ * (N : ℚ) ≤ (R : ℚ))
    (hW1 : 6 * W₁ = 2 * (N : ℚ) * (4 * (N : ℚ) ^ 2 - 1)) (hW2 : 30 * W₂ = (2 * (N : ℚ)) ^ 5 - 2 * (N : ℚ))
    (hE0 : |E₀| ≤ 2) (hE1 : |E₁| ≤ (D : ℚ) * (8 * (N : ℚ))) (hE2 : |E₂| ≤ (D : ℚ) ^ 2 * (40 * (N : ℚ) ^ 2))
    (hEft1 : |E_ft1| ≤ (D : ℚ) ^ 2 * (48 * (R : ℚ))) (hEft2 : |E_ft2| ≤ (D : ℚ) ^ 3 * (600 * (R : ℚ) ^ 2)) :
    (|E₀| / (2 * (N : ℚ)) ≤ 1 / (N : ℚ)) ∧ (|E₁| / W₁ ≤ 8 * (D : ℚ) / (N : ℚ) ^ 2) ∧ (|E₂| / W₂ ≤ 40 * (D : ℚ) ^ 2 / (N : ℚ) ^ 3) ∧
    (|E_ft1| / ((2 * (N : ℚ) - (R : ℚ)) * (R : ℚ) ^ 3) ≤ 48 * (D : ℚ) ^ 2 / ((2 * (N : ℚ) - (R : ℚ)) * (R : ℚ) ^ 2) ∧
      48 * (D : ℚ) ^ 2 / ((2 * (N : ℚ) - (R : ℚ)) * (R : ℚ) ^ 2) ≤ 48 * (D : ℚ) ^ 2 / (c₁ ^ 2 * (N : ℚ) ^ 3)) ∧
    (|E_ft2| / ((2 * (N : ℚ) - (R : ℚ)) * (R : ℚ) ^ 5) ≤ 600 * (D : ℚ) ^ 3 / ((2 * (N : ℚ) - (R : ℚ)) * (R : ℚ) ^ 3) ∧
      600 * (D : ℚ) ^ 3 / ((2 * (N : ℚ) - (R : ℚ)) * (R : ℚ) ^ 3) ≤ 600 * (D : ℚ) ^ 3 / (c₁ ^ 3 * (N : ℚ) ^ 4)) := by
  have hx1 : (1 : ℚ) ≤ (N : ℚ) := by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hN : ((1 : ℕ) : ℚ) ≤ (N : ℚ))
  have hd1 : (1 : ℚ) ≤ (D : ℚ) := by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hD : ((1 : ℕ) : ℚ) ≤ (D : ℚ))
  have hr1 : (1 : ℚ) ≤ (R : ℚ) := by simpa only [Nat.cast_one] using (Nat.cast_le.mpr hR1 : ((1 : ℕ) : ℚ) ≤ (R : ℚ))
  have hrx : (R : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hRN; set x : ℚ := (N : ℚ); set d : ℚ := (D : ℚ); set r : ℚ := (R : ℚ)
  have hx0 : 0 < x := (by linarith); have hd0 : 0 < d := (by linarith); have hr0 : 0 < r := (by linarith)
  have h2xr : x ≤ 2 * x - r := (by linarith); have h2xr0 : 0 < 2 * x - r := (by linarith)
  have hx2 : 1 ≤ x ^ 2 := (by nlinarith); have hx4 : 1 ≤ x ^ 4 := (by rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]; nlinarith)
  have hW1_ge : x ^ 3 ≤ W₁ := by
    have : 6 * (W₁ - x ^ 3) = 2 * x * (x ^ 2 - 1) := by linarith [hW1, show 2 * x * (4 * x ^ 2 - 1) - 6 * x ^ 3 = 2 * x * (x ^ 2 - 1) by ring]
    linarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * x) (sub_nonneg.mpr hx2)]
  have hW2_ge : x ^ 5 ≤ W₂ := by
    have : 30 * (W₂ - x ^ 5) = 2 * x * (x ^ 4 - 1) := by linarith [hW2, show (2 * x) ^ 5 - 2 * x - 30 * x ^ 5 = 2 * x * (x ^ 4 - 1) by ring]
    linarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * x) (sub_nonneg.mpr hx4)]
  have hr2 : (c₁ * x) ^ 2 ≤ r ^ 2 := by rw [sq, sq]; exact mul_le_mul hRc hRc (mul_pos hc₁ hx0).le hr0.le
  have hr3 : (c₁ * x) ^ 3 ≤ r ^ 3 := by rw [show (c₁ * x) ^ 3 = (c₁ * x) * (c₁ * x) ^ 2 by ring, show r ^ 3 = r * r ^ 2 by ring]; exact mul_le_mul hRc hr2 (pow_nonneg (mul_pos hc₁ hx0).le 2) hr0.le
  have hden1 : c₁ ^ 2 * x ^ 3 ≤ (2 * x - r) * r ^ 2 := by rw [show c₁ ^ 2 * x ^ 3 = x * (c₁ * x) ^ 2 by ring]; exact mul_le_mul h2xr hr2 (pow_nonneg (mul_pos hc₁ hx0).le 2) h2xr0.le
  have hden2 : c₁ ^ 3 * x ^ 4 ≤ (2 * x - r) * r ^ 3 := by rw [show c₁ ^ 3 * x ^ 4 = x * (c₁ * x) ^ 3 by ring]; exact mul_le_mul h2xr hr3 (pow_nonneg (mul_pos hc₁ hx0).le 3) h2xr0.le
  exact ⟨(div_le_div_iff₀ (by linarith) hx0).mpr ((mul_le_mul_of_nonneg_right hE0 hx0.le).trans_eq (by ring)),
    (div_le_div_iff₀ (lt_of_lt_of_le (pow_pos hx0 3) hW1_ge) (pow_pos hx0 2)).mpr (((mul_le_mul_of_nonneg_right hE1 (pow_nonneg hx0.le 2)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hW1_ge (by linarith))),
    (div_le_div_iff₀ (lt_of_lt_of_le (pow_pos hx0 5) hW2_ge) (pow_pos hx0 3)).mpr (((mul_le_mul_of_nonneg_right hE2 (pow_nonneg hx0.le 3)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hW2_ge (mul_nonneg (by norm_num) (pow_nonneg hd0.le 2)))),
    ⟨(div_le_div_iff₀ (mul_pos h2xr0 (pow_pos hr0 3)) (mul_pos h2xr0 (pow_pos hr0 2))).mpr ((mul_le_mul_of_nonneg_right hEft1 (mul_pos h2xr0 (pow_pos hr0 2)).le).trans_eq (by ring)),
     (div_le_div_iff₀ (mul_pos h2xr0 (pow_pos hr0 2)) (mul_pos (pow_pos hc₁ 2) (pow_pos hx0 3))).mpr (mul_le_mul_of_nonneg_left hden1 (mul_nonneg (by norm_num) (pow_nonneg hd0.le 2)))⟩,
    ⟨(div_le_div_iff₀ (mul_pos h2xr0 (pow_pos hr0 5)) (mul_pos h2xr0 (pow_pos hr0 3))).mpr ((mul_le_mul_of_nonneg_right hEft2 (mul_pos h2xr0 (pow_pos hr0 3)).le).trans_eq (by ring)),
     (div_le_div_iff₀ (mul_pos h2xr0 (pow_pos hr0 3)) (mul_pos (pow_pos hc₁ 3) (pow_pos hx0 4))).mpr (mul_le_mul_of_nonneg_left hden2 (mul_nonneg (by norm_num) (pow_nonneg hd0.le 3)))⟩⟩

-- SECTION 4: CERTIFIED EXACT RATIONAL `N = 10,000` `W1` VS `W0` RATIO INEQUALITIES (`SAITO V12` W1)
/-- Exact certified `small_L1_over_main` rational fractions at `N = 10,000`, cubic `G3`, head `p ≤ 53`. -/
def w0SmallL1OverMain10k : ℚ := 2206088251280698385849 / 28602413237584020060000
def w1SmallL1OverMain10k : ℚ := 150422482154258616753928247 / 15133551939723802627534365000
def ft1SmallL1OverMain10k : ℚ := 120351130207115821473762607738 / 6367556795540050571645997693045
def ft2SmallL1OverMain10k : ℚ := 1053751342787999672831509151298769661 / 43643819027075225921630859375000000000

/-- Exact rational `N = 10,000` brackets (`0.009940` vs `0.077129`), strict hierarchy & exact window masses. -/
theorem saito_v12_W1_10k_certified_ratios :
    (77129 / 1000000 < w0SmallL1OverMain10k ∧ w0SmallL1OverMain10k < 77130 / 1000000) ∧
    (9939 / 1000000 < w1SmallL1OverMain10k ∧ w1SmallL1OverMain10k < 9940 / 1000000) ∧
    (18900 / 1000000 < ft1SmallL1OverMain10k ∧ ft1SmallL1OverMain10k < 18901 / 1000000) ∧
    (24144 / 1000000 < ft2SmallL1OverMain10k ∧ ft2SmallL1OverMain10k < 24145 / 1000000) ∧
    w1SmallL1OverMain10k < ft1SmallL1OverMain10k ∧ ft1SmallL1OverMain10k < ft2SmallL1OverMain10k ∧
    ft2SmallL1OverMain10k < w0SmallL1OverMain10k ∧ w1SmallL1OverMain10k < 1 / 100 ∧
    (31 / 4 : ℚ) * w1SmallL1OverMain10k < w0SmallL1OverMain10k ∧
    (4 : ℚ) * ft1SmallL1OverMain10k < w0SmallL1OverMain10k ∧ (3 : ℚ) * ft2SmallL1OverMain10k < w0SmallL1OverMain10k ∧
    windowMass (2 * 10000) (fun u => beta1 (10000 : ℤ) (u : ℤ)) = 1333333330000 ∧
    windowMass (2 * 10000) (fun u => gem ramp1 ((3333 : ℤ) ^ 3) (10000 : ℤ) (3333 : ℤ) (u : ℤ)) = 617111125925679 ∧
    windowMass (2 * 10000) (fun u => gem ramp2 ((2500 : ℤ) ^ 5) (10000 : ℤ) (2500 : ℤ) (u : ℤ)) = 1708984375000000000000 := by
  unfold w0SmallL1OverMain10k w1SmallL1OverMain10k ft1SmallL1OverMain10k ft2SmallL1OverMain10k
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have h := six_mul_W1_mass 10000; simp only [Nat.cast_ofNat] at h
    have hrhs : (2 : ℤ) * 10000 * (4 * 10000 ^ 2 - 1) = 6 * 1333333330000 := by norm_num
    linarith
  · have h := windowMass_gem_exact ramp1 (((3333 : ℕ) : ℤ) ^ 3) 10000 3333 (by norm_num) (ramp1_complement _); simp only [Nat.cast_ofNat] at h; rw [h]; norm_num
  · have h := windowMass_gem_exact ramp2 (((2500 : ℕ) : ℤ) ^ 5) 10000 2500 (by norm_num) (ramp2_complement _); simp only [Nat.cast_ofNat] at h; rw [h]; norm_num

-- SECTION 5: MASTER SUMMARY BUNDLE (`def`, NOT `abbrev`)
/-- Compact `29-M2a` master summary bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def FlatTopSplineEulerMaclaurinBundle : Prop :=
  (∀ R u : ℤ, ramp1 R R = R ^ 3 ∧ ramp2 R R = R ^ 5 ∧ ramp1 R 0 = 0 ∧ ramp2 R 0 = 0 ∧ ramp1 R (R - u) + ramp1 R u = R ^ 3 ∧ ramp2 R (R - u) + ramp2 R u = R ^ 5) ∧
  (∀ N u : ℤ, beta1 N (2 * N - u) = beta1 N u) ∧ (∀ f : ℕ → ℤ, ∀ n : ℕ, ∑ i ∈ Finset.range n, diff f i = f n - f 0) ∧
  (∀ coeff : ℕ → ℤ, ∀ d n : ℕ, ∑ i ∈ Finset.range n, newtonRow coeff d i = ∑ j ∈ Finset.range (d + 1), coeff j * (Nat.choose n (j + 1) : ℤ)) ∧
  (∀ N D : ℕ, ∀ weight : ℕ → ℤ, windowMass (2 * N) weight - scaledBound N D weight ≤ (D : ℤ) * residueMass N (2 * N) D weight ∧
    (D : ℤ) * residueMass N (2 * N) D weight ≤ windowMass (2 * N) weight + scaledBound N D weight) ∧
  (∀ f g : ℕ → ℤ, ∀ n : ℕ, (∑ i ∈ Finset.range n, (f i * (g (i + 1) - g i) + (f (i + 1) - f i) * g (i + 1))) = f n * g n - f 0 * g 0) ∧
  (∀ N : ℕ, 6 * windowMass (2 * N) (fun u => beta1 (N : ℤ) (u : ℤ)) = 2 * (N : ℤ) * (4 * (N : ℤ) ^ 2 - 1)) ∧
  (∀ {D s : ℕ}, 0 < D → 1 ≤ s → ∀ phase M : ℕ, ∀ w : ℕ → ℚ, (∀ i < s, w i = 0) → (∀ i, M ≤ i → w i = 0) →
    |phaseDiscrepancyQ D phase M w| ≤ (D : ℚ) ^ (s - 1) * ∑ i ∈ Finset.range M, |iterDiffQ s w i|) ∧
  (∀ {N D s : ℕ}, 0 < D → 1 ≤ s → ∀ weight : ℕ → ℤ,
    (scaledBound N D weight : ℚ) ≤ (D : ℚ) ^ s * ∑ i ∈ Finset.range (s + 2 * N), |iterDiffQ s (padWindowQ s (2 * N) weight) i|) ∧
  (w1SmallL1OverMain10k < 9940 / 1000000 ∧ 77129 / 1000000 < w0SmallL1OverMain10k ∧ (31 / 4 : ℚ) * w1SmallL1OverMain10k < w0SmallL1OverMain10k)

theorem flat_top_spline_euler_maclaurin_bundle : FlatTopSplineEulerMaclaurinBundle := by
  obtain ⟨⟨hw0_lo, _⟩, ⟨_, hw1_hi⟩, _, _, _, _, _, _, hratio, _⟩ := saito_v12_W1_10k_certified_ratios
  exact ⟨fun R u => ⟨ramp1_end R, ramp2_end R, ramp1_start R, ramp2_start R, ramp1_complement R u, ramp2_complement R u⟩,
    beta1_reflect, telescope, newtonRow_sum, fun N D w => ⟨lower_residue N D w, upper_residue N D w⟩,
    finite_parts, six_mul_W1_mass, fun hD hs phase M w hlo hhi => iterated_sbp_all_phase_envelope hD hs phase M w hlo hhi,
    fun hD hs weight => scaledBound_le_iterDiff_envelope hD hs weight, ⟨hw1_hi, hw0_lo, hratio⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FlatTopSplineEulerMaclaurinAndSmoothedGemsBridge
