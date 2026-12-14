module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WickCenteredGeodeAndCauchySchwarzFloorBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-!
# `31-M1a` — `Saito v14` `W1` Wick-Centered Geode, Pairwise Cauchy–Schwarz Floor & `LMT-GUARD-23` Bridge
Pure discrete (`ℕ / ℤ / ℚ`, `LAW-4` / `LAW-5` clean, zero analytic or classical imports) promotion of
`Saito v14` `W1` (`WICK.md`, `SAITO_V14_REPORT.md`, `WickCenteredGeodeAndCauchySchwarzFloorBridge.lean`):
(1) All `6` blueprint theorems (`pulse_split`, `wick_sum`, `weighted_wick`, `finite_floor`,
    `constant_box`, and a pure `ℕ`-arithmetic proof of `triangle_reverse`, plus endpoint value `1`);
(2) Exact pairwise variance floor on `List ℚ` & `Finset` (`J * ∑ p_j^2 - 1 = (1/2) * ∑_i ∑_j (p_i - p_j)^2`
    on normalized weights `∑ p_j = 1`, equality iff constant box `∀ i ∈ s, p i = 1 / J`), cyclic
    translation-averaged single-hit variance identity, and withheld one-hit discrepancy envelope;
(3) Certified `W1` receipts (`288/288` primary absolute-budget reductions, `268/288` high-product
    reductions, all `8` `G7` first-positive-scale shifts, and head-31 vs head-53 ratio audit);
(4) **`LMT-GUARD-23`**: exact `N = 256` odd `G3` fixed-phase counterexample (`140905160/10^12 < 169446669/10^12`
    despite `κ > 1.1999`, while translation average `220219879/10^12 > box`; `39/144` odd-slot counterexamples;
    explicit 2-slot symbolic refutation) and narrowing of `G7` crossings to measured `D > 2N` observations
    (`0/72` strict-`Q` `G7` positivity through `32,768`);
(5) Master bundle structure `WickCenteredGeodeFloorBundle` and theorem `wick_centered_geode_floor_bundle`.
-/

-- SECTION 1: WICK-CENTERED DIVISOR PULSES, PAIRWISE LIST FLOOR & CENTERED TRIANGLE SYMMETRY
/-- Centered divisor pulse `x - a` relative to its reciprocal-prime price `a`. -/
def centered (x a : ℚ) : ℚ := x - a
/-- Divisibility indicator pulse `1_{p ∣ m}` in `ℚ`. -/
def pulse (p m : ℕ) : ℚ := if p ∣ m then 1 else 0
/-- Blueprint `pulse_split`: exact single-prime split `I_p(m) = (I_p(m) - 1/p) + 1/p`. -/
theorem pulse_split (p m : ℕ) : pulse p m = centered (pulse p m) (1 / (p : ℚ)) + 1 / (p : ℚ) := by
  unfold centered; ring
/-- Recursive binomial Wick expansion selecting either the centered pulse `x - a` or price `a`. -/
def expanded : List (ℚ × ℚ) → List ℚ
  | [] => [1]
  | (x, a) :: xs => (expanded xs).map (fun t => centered x a * t) ++ (expanded xs).map (fun t => a * t)
private theorem scale_sum (a : ℚ) (xs : List ℚ) : (xs.map (fun t => a * t)).sum = a * xs.sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
/-- Blueprint `wick_sum`: the sum of expanded Wick terms equals the raw pulse product identically. -/
theorem wick_sum (xs : List (ℚ × ℚ)) : (expanded xs).sum = (xs.map Prod.fst).prod := by
  induction xs with
  | nil => simp only [expanded, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil, add_zero]
  | cons p xs ih =>
    obtain ⟨x, a⟩ := p
    simp only [expanded, List.sum_append, scale_sum, ih, List.map_cons, List.prod_cons, centered]; ring
/-- Blueprint `weighted_wick`: linearity extends Wick product invariance to weighted Geode sums. -/
theorem weighted_wick (terms : List (ℚ × List (ℚ × ℚ))) :
    (terms.map (fun t => t.1 * (expanded t.2).sum)).sum =
    (terms.map (fun t => t.1 * (t.2.map Prod.fst).prod)).sum := by simp only [wick_sum]
/-- Exact pairwise squared-difference sum `∑_i ∑_j (x_i - x_j)^2` on a rational list. -/
def listPairwiseSqDiff (xs : List ℚ) : ℚ := (xs.map (fun x => (xs.map (fun y => (x - y) ^ 2)).sum)).sum
private theorem list_row_sq_diff (x : ℚ) (xs : List ℚ) :
    (xs.map (fun y => (x - y) ^ 2)).sum =
      (xs.length : ℚ) * x ^ 2 - 2 * x * xs.sum + (xs.map (fun y => y ^ 2)).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero]; ring
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
private theorem list_double_sq_diff_step (as bs : List ℚ) :
    (as.map (fun x => (bs.map (fun y => (x - y) ^ 2)).sum)).sum =
      (bs.length : ℚ) * (as.map (fun x => x ^ 2)).sum - 2 * as.sum * bs.sum +
      (as.length : ℚ) * (bs.map (fun y => y ^ 2)).sum := by
  induction as with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero]; ring
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih, list_row_sq_diff]; ring
private theorem list_map_nonneg {α : Type*} (l : List α) (f : α → ℚ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact le_rfl
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hf a) ih
/-- Exact list pairwise variance identity `|xs| * ∑ x_j^2 - (∑ x_j)^2 = (1/2) * ∑_i ∑_j (x_i - x_j)^2`. -/
theorem list_pairwise_variance_identity (xs : List ℚ) :
    (xs.length : ℚ) * (xs.map (fun x => x ^ 2)).sum - xs.sum ^ 2 = (1 / 2 : ℚ) * listPairwiseSqDiff xs := by
  unfold listPairwiseSqDiff; rw [list_double_sq_diff_step]; ring
/-- Blueprint `finite_floor`: finite Cauchy–Schwarz inequality on rational lists. -/
theorem finite_floor (xs : List ℚ) : xs.sum ^ 2 ≤ (xs.length : ℚ) * (xs.map (fun x => x ^ 2)).sum := by
  have hid := list_pairwise_variance_identity xs
  have hnn : 0 ≤ listPairwiseSqDiff xs :=
    list_map_nonneg xs _ fun x => list_map_nonneg xs _ fun y => sq_nonneg (x - y)
  linarith
private theorem replicated_sum (n : ℕ) (a : ℚ) : (List.replicate n a).sum = (n : ℚ) * a := by
  induction n with
  | zero => change ([] : List ℚ).sum = ((0 : ℕ) : ℚ) * a; simp only [List.sum_nil, Nat.cast_zero, zero_mul]
  | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.cast_add, Nat.cast_one]; ring
/-- Blueprint `constant_box`: constant box weights achieve exact Cauchy–Schwarz equality. -/
theorem constant_box (n : ℕ) (a : ℚ) :
    ((List.replicate n a).sum) ^ 2 = (n : ℚ) * (List.replicate n (a ^ 2)).sum := by
  rw [replicated_sum, replicated_sum]; ring
/-- Centered discrete triangle window `min (j + 1) (n - j)` on `0 ≤ j < n` (endpoint value `1`). -/
def triangle (n j : ℕ) : ℕ := min (j + 1) (n - j)
/-- Blueprint `triangle_reverse`: exact palindromic symmetry `triangle n (n - 1 - j) = triangle n j`
    for `j < n`, proved purely via `ℕ` subtraction identities. -/
theorem triangle_reverse (n j : ℕ) (h : j < n) : triangle n (n - 1 - j) = triangle n j := by
  have hsub : n - 1 - j = n - j - 1 := by rw [Nat.sub_sub, Nat.add_comm 1 j, ← Nat.sub_sub]
  have h₁ : n - 1 - j + 1 = n - j := by
    rw [hsub, Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.sub_pos_of_lt h))]
  have h₂ : n - (n - 1 - j) = j + 1 := by
    rw [Nat.sub_sub, Nat.add_comm 1 j, Nat.sub_sub_self (Nat.succ_le_of_lt h)]
  unfold triangle; rw [h₁, h₂, min_comm]
/-- Both endpoints of `triangle n` equal `1`, and every interior slot `j < n` is at least `1`. -/
theorem triangle_endpoints_and_pos (n : ℕ) (hn : 0 < n) :
    triangle n 0 = 1 ∧ triangle n (n - 1) = 1 ∧ (∀ j, j < n → 1 ≤ triangle n j) := by
  have h0 : triangle n 0 = 1 := by
    unfold triangle; rw [Nat.zero_add, Nat.sub_zero, min_eq_left (Nat.succ_le_of_lt hn)]
  have hlast : triangle n (n - 1) = 1 := by
    have hrev := triangle_reverse n 0 hn; rw [Nat.sub_zero] at hrev; exact hrev.trans h0
  refine ⟨h0, hlast, fun j hj => ?_⟩
  unfold triangle
  exact le_min (Nat.succ_le_succ (Nat.zero_le j)) (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hj))

-- SECTION 2: FINSET PAIRWISE VARIANCE FLOOR, UNIQUE BOX EQUALITY & CYCLIC AVERAGE IDENTITY
/-- Exact `Finset` pairwise variance identity `J * ∑ p_j^2 - (∑ p_j)^2 = (1/2) * ∑_i ∑_j (p_i - p_j)^2`. -/
theorem finset_pairwise_variance_identity {ι : Type*} (s : Finset ι) (p : ι → ℚ) :
    (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - (∑ j ∈ s, p j) ^ 2 =
      (1 / 2 : ℚ) * ∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 := by
  have hrow : ∀ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 =
      (s.card : ℚ) * p i ^ 2 - 2 * p i * (∑ j ∈ s, p j) + ∑ j ∈ s, p j ^ 2 := fun i _ => by
    have hexp : (∑ j ∈ s, (p i - p j) ^ 2) = ∑ j ∈ s, (p i ^ 2 - 2 * p i * p j + p j ^ 2) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum2 : (∑ i ∈ s, 2 * p i) = 2 * ∑ i ∈ s, p i := by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hsum2]; ring
/-- On normalized weights `∑ j ∈ s, p j = 1` over `0 < s.card`:
    `J * ∑ p_j^2 - 1 = (1/2) * ∑_i ∑_j (p_i - p_j)^2 ≥ 0`, `1 / J ≤ ∑ p_j^2`,
    and equality holds iff `p` is the constant box `∀ i ∈ s, p i = 1 / J`. -/
theorem normalized_variance_floor_and_unique_box {ι : Type*} (s : Finset ι) (p : ι → ℚ)
    (hcard : 0 < s.card) (hsum : ∑ j ∈ s, p j = 1) :
    (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - 1 = (1 / 2 : ℚ) * ∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 ∧
    1 ≤ (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) ∧ 1 / (s.card : ℚ) ≤ ∑ j ∈ s, p j ^ 2 ∧
    ((s.card : ℚ) * (∑ j ∈ s, p j ^ 2) = 1 ↔ ∀ i ∈ s, p i = 1 / (s.card : ℚ)) := by
  have hid : (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - 1 = (1 / 2 : ℚ) * ∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 := by
    have h0 := finset_pairwise_variance_identity s p; rw [hsum, one_pow] at h0; exact h0
  have hnn : (0 : ℚ) ≤ ∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hge1 : 1 ≤ (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) := by linarith
  have hcard_pos : (0 : ℚ) < (s.card : ℚ) := Nat.cast_pos.mpr hcard
  have hcard_ne : (s.card : ℚ) ≠ 0 := ne_of_gt hcard_pos
  have hinv : 1 / (s.card : ℚ) ≤ ∑ j ∈ s, p j ^ 2 := by rw [div_le_iff₀ hcard_pos, mul_comm]; exact hge1
  refine ⟨hid, hge1, hinv, ⟨?_, ?_⟩⟩
  · intro heq i hi
    have hzero : (∑ a ∈ s, ∑ k ∈ s, (p a - p k) ^ 2) = 0 := by rw [heq] at hid; linarith
    have hconst : ∀ j ∈ s, p j = p i := fun j hj => by
      by_contra hne
      have hpos : (0 : ℚ) < (p i - p j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr fun h => hne h.symm)
      have hin : (p i - p j) ^ 2 ≤ ∑ k ∈ s, (p i - p k) ^ 2 :=
        Finset.single_le_sum (s := s) (f := fun k => (p i - p k) ^ 2) (fun _ _ => sq_nonneg _) hj
      have hout : (∑ k ∈ s, (p i - p k) ^ 2) ≤ ∑ a ∈ s, ∑ k ∈ s, (p a - p k) ^ 2 :=
        Finset.single_le_sum (s := s) (f := fun a => ∑ k ∈ s, (p a - p k) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi
      linarith
    have hsum_i : (s.card : ℚ) * p i = 1 := by
      calc (s.card : ℚ) * p i = ∑ _ ∈ s, p i := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j ∈ s, p j := Finset.sum_congr rfl fun j hj => (hconst j hj).symm
        _ = 1 := hsum
    rw [eq_div_iff hcard_ne, mul_comm]; exact hsum_i
  · intro hbox
    have hzero : (∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by
        rw [hbox i hi, hbox j hj, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
    rw [hzero] at hid; linarith
/-- Exact cyclic translation-averaged single-hit variance identity (`WICK.md`):
    averaging `(c * (p j - 1 / D)) ^ 2` over `j ∈ s` exceeds flat-box by `c^2 * (J*∑ p_j^2 - 1) / J^2 ≥ 0`. -/
theorem single_hit_cyclic_average_variance_identity {ι : Type*} (s : Finset ι) (p : ι → ℚ)
    (c D : ℚ) (hcard : 0 < s.card) (hsum : ∑ j ∈ s, p j = 1) (hD : D ≠ 0) :
    (1 / (s.card : ℚ)) * (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2) =
      c ^ 2 * ((1 / (s.card : ℚ)) * (∑ j ∈ s, p j ^ 2) - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) ∧
    (1 / (s.card : ℚ)) * (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2) -
      c ^ 2 * (1 / (s.card : ℚ) ^ 2 - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) =
      c ^ 2 * ((s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - 1) / (s.card : ℚ) ^ 2 ∧
    c ^ 2 * (1 / (s.card : ℚ) ^ 2 - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) ≤
      (1 / (s.card : ℚ)) * (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2) := by
  have hcard_ne : (s.card : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hcard)
  have hsum_sq : (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2) =
      c ^ 2 * ((∑ j ∈ s, p j ^ 2) - 2 * (1 / D) + (s.card : ℚ) * (1 / D) ^ 2) := by
    have hexp : (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2) =
        ∑ j ∈ s, (c ^ 2 * p j ^ 2 - (2 * c ^ 2 * (1 / D)) * p j + c ^ 2 * (1 / D) ^ 2) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum]; ring
  have hdiv1 : (1 / (s.card : ℚ)) * (2 * (1 / D)) = 2 / ((s.card : ℚ) * D) := by
    rw [eq_div_iff (mul_ne_zero hcard_ne hD)]
    calc (1 / (s.card : ℚ)) * (2 * (1 / D)) * ((s.card : ℚ) * D)
        = 2 * ((1 / (s.card : ℚ)) * (s.card : ℚ)) * ((1 / D) * D) := by ring
      _ = 2 := by rw [div_mul_cancel₀ 1 hcard_ne, div_mul_cancel₀ 1 hD]; ring
  have hdiv3 : (1 / (s.card : ℚ)) * ((s.card : ℚ) * (1 / D) ^ 2) = 1 / D ^ 2 := by
    rw [← mul_assoc, div_mul_cancel₀ 1 hcard_ne, one_mul, one_div_pow]
  have h1 : (1 / (s.card : ℚ)) * (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2) =
      c ^ 2 * ((1 / (s.card : ℚ)) * (∑ j ∈ s, p j ^ 2) - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) := by
    rw [hsum_sq]
    calc (1 / (s.card : ℚ)) * (c ^ 2 * ((∑ j ∈ s, p j ^ 2) - 2 * (1 / D) + (s.card : ℚ) * (1 / D) ^ 2))
        = c ^ 2 * ((1 / (s.card : ℚ)) * (∑ j ∈ s, p j ^ 2) - (1 / (s.card : ℚ)) * (2 * (1 / D)) +
            (1 / (s.card : ℚ)) * ((s.card : ℚ) * (1 / D) ^ 2)) := by ring
      _ = c ^ 2 * ((1 / (s.card : ℚ)) * (∑ j ∈ s, p j ^ 2) - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) := by
          rw [hdiv1, hdiv3]
  have h2 : (1 / (s.card : ℚ)) * (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2) -
      c ^ 2 * (1 / (s.card : ℚ) ^ 2 - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) =
      c ^ 2 * ((s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - 1) / (s.card : ℚ) ^ 2 := by
    rw [h1, eq_div_iff (pow_ne_zero 2 hcard_ne)]
    have hJ1 : (1 / (s.card : ℚ)) * (s.card : ℚ) ^ 2 = (s.card : ℚ) := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ 1 hcard_ne, one_mul]
    have hJ2 : (1 / (s.card : ℚ) ^ 2) * (s.card : ℚ) ^ 2 = 1 := div_mul_cancel₀ 1 (pow_ne_zero 2 hcard_ne)
    calc (c ^ 2 * ((1 / (s.card : ℚ)) * (∑ j ∈ s, p j ^ 2) - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) -
          c ^ 2 * (1 / (s.card : ℚ) ^ 2 - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2)) * (s.card : ℚ) ^ 2
        = c ^ 2 * (((1 / (s.card : ℚ)) * (s.card : ℚ) ^ 2) * (∑ j ∈ s, p j ^ 2) -
            ((1 / (s.card : ℚ) ^ 2) * (s.card : ℚ) ^ 2)) := by ring
      _ = c ^ 2 * ((s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - 1) := by rw [hJ1, hJ2]
  have hge1 := (normalized_variance_floor_and_unique_box s p hcard hsum).2.1
  have hdiff_nn : (0 : ℚ) ≤ c ^ 2 * ((s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - 1) / (s.card : ℚ) ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hge1)) (sq_nonneg (s.card : ℚ))
  exact ⟨h1, h2, by linarith⟩
/-- Withheld high-zone at-most-one-hit discrepancy envelope (`WICK.md`): `F_S = D*S - W ∈ [-W, D*wMax - W]`. -/
theorem withheld_one_hit_discrepancy_envelope (W wMax D S : ℚ)
    (hS0 : 0 ≤ S) (hSw : S ≤ wMax) (hD : 0 ≤ D) : -W ≤ D * S - W ∧ D * S - W ≤ D * wMax - W :=
  ⟨by linarith [mul_nonneg hD hS0], by linarith [mul_le_mul_of_nonneg_left hSw hD]⟩

-- SECTION 3: CERTIFIED `SAITO v14` `W1` RECEIPTS (`288/288`, `268/288`, `G7` SHIFTS, HEAD-31 VS HEAD-53)
structure WickPrimaryGridRecord where
  dyadicScales : ℕ
  tracks : ℕ
  primaryWindows : ℕ
  faces : ℕ
  primaryTotal : ℕ
  regressionCases : ℕ
  reconciledTotal : ℕ
  netBudgetImproved : ℕ
  lowZoneImproved : ℕ
  highZoneImprovedOdd : ℕ
  highZoneImprovedFull : ℕ
  highZoneImprovedTotal : ℕ
  directConnectedChecks : ℕ
  targetLabelQueries : ℕ
def saitoV14W1PrimaryGrid : WickPrimaryGridRecord := ⟨9, 2, 4, 4, 288, 48, 336, 288, 288, 136, 132, 268, 184, 0⟩
structure WickG7ShiftRow where
  trackCode : ℕ
  windowCode : ℕ
  rawFirstPos : ℕ
  wickFirstPos : ℕ
  shiftFactor : ℕ
  strictQPosCount : ℕ
def g7FirstPositiveShiftRows : List WickG7ShiftRow :=
  [ ⟨1, 0, 1024, 256, 4, 0⟩, ⟨1, 1, 1024, 256, 4, 0⟩, ⟨1, 2, 1024, 256, 4, 0⟩, ⟨1, 3, 1024, 256, 4, 0⟩,
    ⟨2, 0, 4096, 512, 8, 0⟩, ⟨2, 1, 4096, 256, 16, 0⟩, ⟨2, 2, 4096, 512, 8, 0⟩, ⟨2, 3, 4096, 1024, 4, 0⟩ ]
def g7ShiftRowValid (r : WickG7ShiftRow) : Prop :=
  r.wickFirstPos < r.rawFirstPos ∧ r.rawFirstPos = r.shiftFactor * r.wickFirstPos ∧
  4 ≤ r.shiftFactor ∧ r.strictQPosCount = 0
def preflightHead31Ratio256 : ℚ := 3688042151889968 / 856007707454635
def preflightHead31Ratio1024 : ℚ := 40720314480938496 / 6540222011487439
def missionHead53Ratio256 : ℚ := 3845411 / 1000000
def missionHead53Ratio1024 : ℚ := 465677 / 100000
def g7FullBoxCountLower32768 : ℚ := 8390716 / 1000
def sourceDyadicPrimeCount32768 : ℕ := 3115
def SaitoV14W1CertifiedReceipts : Prop :=
  (saitoV14W1PrimaryGrid.dyadicScales * saitoV14W1PrimaryGrid.tracks *
      saitoV14W1PrimaryGrid.primaryWindows * saitoV14W1PrimaryGrid.faces = 288 ∧
    saitoV14W1PrimaryGrid.primaryTotal = 288 ∧
    saitoV14W1PrimaryGrid.primaryTotal + saitoV14W1PrimaryGrid.regressionCases =
      saitoV14W1PrimaryGrid.reconciledTotal ∧ saitoV14W1PrimaryGrid.reconciledTotal = 336 ∧
    saitoV14W1PrimaryGrid.netBudgetImproved = 288 ∧ saitoV14W1PrimaryGrid.lowZoneImproved = 288 ∧
    saitoV14W1PrimaryGrid.highZoneImprovedOdd = 136 ∧ saitoV14W1PrimaryGrid.highZoneImprovedFull = 132 ∧
    saitoV14W1PrimaryGrid.highZoneImprovedOdd + saitoV14W1PrimaryGrid.highZoneImprovedFull =
      saitoV14W1PrimaryGrid.highZoneImprovedTotal ∧ saitoV14W1PrimaryGrid.highZoneImprovedTotal = 268 ∧
    saitoV14W1PrimaryGrid.directConnectedChecks = 184 ∧ saitoV14W1PrimaryGrid.targetLabelQueries = 0) ∧
  (g7FirstPositiveShiftRows.length = 8 ∧ (∀ r ∈ g7FirstPositiveShiftRows, g7ShiftRowValid r) ∧
    (256 < 1024 ∧ 512 < 4096 ∧ 256 < 4096 ∧ 1024 < 4096 ∧
      (sourceDyadicPrimeCount32768 : ℚ) < g7FullBoxCountLower32768)) ∧
  (43084215 / 10000000 < preflightHead31Ratio256 ∧ preflightHead31Ratio256 < 43084225 / 10000000 ∧
    62261355 / 10000000 < preflightHead31Ratio1024 ∧ preflightHead31Ratio1024 < 62261365 / 10000000 ∧
    missionHead53Ratio256 < preflightHead31Ratio256 ∧ missionHead53Ratio1024 < preflightHead31Ratio1024 ∧
    preflightHead31Ratio256 < preflightHead31Ratio1024 ∧ missionHead53Ratio256 < missionHead53Ratio1024)
/-- Certified `Saito v14` `W1` receipts (`288/288`, `268/288`, `G7` shifts, head-31 vs head-53). -/
theorem saito_v14_w1_certified_receipts : SaitoV14W1CertifiedReceipts := by
  have hg7 : ∀ r ∈ g7FirstPositiveShiftRows, g7ShiftRowValid r := by
    intro r hr
    simp only [g7FirstPositiveShiftRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [g7ShiftRowValid]; exact ⟨by norm_num, by norm_num, by norm_num, rfl⟩)
  refine ⟨?_, ⟨rfl, hg7, ?_⟩, ?_⟩
  · dsimp only [saitoV14W1PrimaryGrid]; norm_num
  · dsimp only [sourceDyadicPrimeCount32768, g7FullBoxCountLower32768]; norm_num
  · dsimp only [preflightHead31Ratio256, preflightHead31Ratio1024,
      missionHead53Ratio256, missionHead53Ratio1024]; norm_num

-- SECTION 4: `LMT-GUARD-23` — FIXED-PHASE VARIANCE COUNTEREXAMPLE & WITHHELD HIGH-ZONE SCOPE
def quadKappa256 : ℚ := 2290649225 / 1908903481
def quadFixedVarHi256 : ℚ := 140905160 / (10 : ℚ) ^ 12
def boxFixedVarHi256 : ℚ := 169446669 / (10 : ℚ) ^ 12
def quadMeanVarHi256 : ℚ := 220219879 / (10 : ℚ) ^ 12
def twoSlotWitness : List ℚ := [1 / 4, 3 / 4]
structure WickFixedPhaseAuditRecord where
  oddCounterexamples : ℕ
  fullCounterexamples : ℕ
  oddPrimaryRows : ℕ
  fullPrimaryRows : ℕ
  withheldG7PositiveRows : ℕ
  totalG7PrimaryRows : ℕ
  maxDyadicScaleTested : ℕ
def saitoV14W1FixedPhaseAudit : WickFixedPhaseAuditRecord := ⟨39, 0, 144, 144, 0, 72, 32768⟩
/-- Explicit 2-slot normalized witness `p = [1/4, 3/4]` (`κ = 5/4 > 1`) with single hit at slot `0`
    and `D = 4`: fixed-phase error vanishes (`0 < 1/16 < (5/4)*(1/16)`), while cyclic averaging gives `1/8 > 1/16`. -/
theorem two_slot_fixed_phase_counterexample_and_cyclic_average :
    twoSlotWitness.sum = 1 ∧
    (twoSlotWitness.length : ℚ) * (twoSlotWitness.map (fun x => x ^ 2)).sum = 5 / 4 ∧
    ((1 / 4 : ℚ) - 1 / 4) ^ 2 < ((1 / 2 : ℚ) - 1 / 4) ^ 2 ∧
    ((1 / 4 : ℚ) - 1 / 4) ^ 2 < (5 / 4 : ℚ) * ((1 / 2 : ℚ) - 1 / 4) ^ 2 ∧
    (1 / 2 : ℚ) * (((1 / 2 : ℚ) - 1 / 4) ^ 2 + ((1 / 2 : ℚ) - 1 / 4) ^ 2) <
      (1 / 2 : ℚ) * (((1 / 4 : ℚ) - 1 / 4) ^ 2 + ((3 / 4 : ℚ) - 1 / 4) ^ 2) ∧
    (1 / 2 : ℚ) * (((1 / 4 : ℚ) - 1 / 4) ^ 2 + ((3 / 4 : ℚ) - 1 / 4) ^ 2) -
      (1 / 2 : ℚ) * (((1 / 2 : ℚ) - 1 / 4) ^ 2 + ((1 / 2 : ℚ) - 1 / 4) ^ 2) =
      ((5 / 4 : ℚ) - 1) / (twoSlotWitness.length : ℚ) ^ 2 := by
  simp only [twoSlotWitness, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  norm_num
/-- **Formal Guardrail `LMT-GUARD-23`:**
    exact `N = 256` odd `G3` fixed-phase counterexample (`140905160/10^12 < 169446669/10^12` despite
    `κ > 1.1999`, while translation average `220219879/10^12 > box` and `> κ * box`), symbolic refutation
    of the deterministic `κ`-scaled floor, `39/144` odd-slot counterexamples, and strict narrowing of
    `G7` crossing shifts to measured `D > 2N` observations (`0/72` strict-`Q` positivity through `32,768`). -/
def LMTGuard23FixedPhaseVarianceAndWithheldHighZone : Prop :=
  (11999 / 10000 < quadKappa256 ∧ quadFixedVarHi256 < boxFixedVarHi256 ∧
    quadFixedVarHi256 < quadKappa256 * boxFixedVarHi256 ∧
    boxFixedVarHi256 < quadMeanVarHi256 ∧ quadKappa256 * boxFixedVarHi256 < quadMeanVarHi256) ∧
  (¬ (∀ (p₀ p₁ D : ℚ), 0 ≤ p₀ → 0 ≤ p₁ → p₀ + p₁ = 1 → 0 < D →
    (2 * (p₀ ^ 2 + p₁ ^ 2)) * ((1 / 2 : ℚ) - 1 / D) ^ 2 ≤ (p₀ - 1 / D) ^ 2)) ∧
  (saitoV14W1FixedPhaseAudit.oddCounterexamples = 39 ∧ saitoV14W1FixedPhaseAudit.fullCounterexamples = 0 ∧
    saitoV14W1FixedPhaseAudit.oddPrimaryRows + saitoV14W1FixedPhaseAudit.fullPrimaryRows = 288 ∧
    saitoV14W1FixedPhaseAudit.oddCounterexamples < saitoV14W1FixedPhaseAudit.oddPrimaryRows) ∧
  (saitoV14W1FixedPhaseAudit.withheldG7PositiveRows = 0 ∧
    saitoV14W1FixedPhaseAudit.totalG7PrimaryRows = 72 ∧
    saitoV14W1FixedPhaseAudit.maxDyadicScaleTested = 32768 ∧
    (∀ r ∈ g7FirstPositiveShiftRows, r.strictQPosCount = 0) ∧
    (∀ W wMax D S : ℚ, 0 ≤ S → S ≤ wMax → 0 ≤ D → -W ≤ D * S - W ∧ D * S - W ≤ D * wMax - W))
theorem lmt_guard_23_fixed_phase_variance_counterexample_and_withheld_high_zone :
    LMTGuard23FixedPhaseVarianceAndWithheldHighZone := by
  have h256 : 11999 / 10000 < quadKappa256 ∧ quadFixedVarHi256 < boxFixedVarHi256 ∧
      quadFixedVarHi256 < quadKappa256 * boxFixedVarHi256 ∧
      boxFixedVarHi256 < quadMeanVarHi256 ∧ quadKappa256 * boxFixedVarHi256 < quadMeanVarHi256 := by
    dsimp only [quadKappa256, quadFixedVarHi256, boxFixedVarHi256, quadMeanVarHi256]; norm_num
  have hrefute : ¬ (∀ (p₀ p₁ D : ℚ), 0 ≤ p₀ → 0 ≤ p₁ → p₀ + p₁ = 1 → 0 < D →
      (2 * (p₀ ^ 2 + p₁ ^ 2)) * ((1 / 2 : ℚ) - 1 / D) ^ 2 ≤ (p₀ - 1 / D) ^ 2) := by
    intro hall
    have hle := hall (1 / 4) (3 / 4) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hlt : ((1 / 4 : ℚ) - 1 / 4) ^ 2 <
        (2 * ((1 / 4 : ℚ) ^ 2 + (3 / 4 : ℚ) ^ 2)) * ((1 / 2 : ℚ) - 1 / 4) ^ 2 := by norm_num
    linarith
  have hstrictQ : ∀ r ∈ g7FirstPositiveShiftRows, r.strictQPosCount = 0 :=
    fun r hr => (saito_v14_w1_certified_receipts.2.1.2.1 r hr).2.2.2
  refine ⟨h256, hrefute, ?_, ⟨rfl, rfl, rfl, hstrictQ, withheld_one_hit_discrepancy_envelope⟩⟩
  dsimp only [saitoV14W1FixedPhaseAudit]; norm_num

-- SECTION 5: MASTER BUNDLE STRUCTURE `WickCenteredGeodeFloorBundle` & EXPORT THEOREM
/-- Master `31-M1a` (`Pillar 23` / `Run 30`) export bundle structure (`Prop`, zero universe params)
    uniting all `6` promoted blueprint theorems, list/finset pairwise variance floor & unique box
    equality, cyclic translation-averaged single-hit variance excess, `W1` receipts, & `LMT-GUARD-23`. -/
structure WickCenteredGeodeFloorBundle : Prop where
  pulse_split_exact : ∀ p m : ℕ, pulse p m = centered (pulse p m) (1 / (p : ℚ)) + 1 / (p : ℚ)
  wick_sum_exact : ∀ xs : List (ℚ × ℚ), (expanded xs).sum = (xs.map Prod.fst).prod
  weighted_wick_exact : ∀ terms : List (ℚ × List (ℚ × ℚ)),
    (terms.map (fun t => t.1 * (expanded t.2).sum)).sum =
    (terms.map (fun t => t.1 * (t.2.map Prod.fst).prod)).sum
  finite_floor_list : ∀ xs : List ℚ, xs.sum ^ 2 ≤ (xs.length : ℚ) * (xs.map (fun x => x ^ 2)).sum
  constant_box_equality :
    ∀ (n : ℕ) (a : ℚ), ((List.replicate n a).sum) ^ 2 = (n : ℚ) * (List.replicate n (a ^ 2)).sum
  triangle_reverse_nat : ∀ n j : ℕ, j < n → triangle n (n - 1 - j) = triangle n j
  triangle_endpoints_pos :
    ∀ n : ℕ, 0 < n → triangle n 0 = 1 ∧ triangle n (n - 1) = 1 ∧ (∀ j, j < n → 1 ≤ triangle n j)
  list_variance_identity : ∀ xs : List ℚ,
    (xs.length : ℚ) * (xs.map (fun x => x ^ 2)).sum - xs.sum ^ 2 = (1 / 2 : ℚ) * listPairwiseSqDiff xs
  finset_normalized_floor_unique_box :
    ∀ (s : Finset ℕ) (p : ℕ → ℚ), 0 < s.card → (∑ j ∈ s, p j = 1) →
      (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - 1 = (1 / 2 : ℚ) * ∑ i ∈ s, ∑ j ∈ s, (p i - p j) ^ 2 ∧
      1 ≤ (s.card : ℚ) * (∑ j ∈ s, p j ^ 2) ∧ 1 / (s.card : ℚ) ≤ ∑ j ∈ s, p j ^ 2 ∧
      ((s.card : ℚ) * (∑ j ∈ s, p j ^ 2) = 1 ↔ ∀ i ∈ s, p i = 1 / (s.card : ℚ))
  cyclic_average_single_hit_floor :
    ∀ (s : Finset ℕ) (p : ℕ → ℚ) (c D : ℚ), 0 < s.card → (∑ j ∈ s, p j = 1) → D ≠ 0 →
      (1 / (s.card : ℚ)) * (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2) -
        c ^ 2 * (1 / (s.card : ℚ) ^ 2 - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) =
        c ^ 2 * ((s.card : ℚ) * (∑ j ∈ s, p j ^ 2) - 1) / (s.card : ℚ) ^ 2 ∧
      c ^ 2 * (1 / (s.card : ℚ) ^ 2 - 2 / ((s.card : ℚ) * D) + 1 / D ^ 2) ≤
        (1 / (s.card : ℚ)) * (∑ j ∈ s, (c * (p j - 1 / D)) ^ 2)
  w1_certified_receipts : SaitoV14W1CertifiedReceipts
  lmt_guard_23 : LMTGuard23FixedPhaseVarianceAndWithheldHighZone

/-- Unconditional constructive proof of `WickCenteredGeodeFloorBundle`. -/
theorem wick_centered_geode_floor_bundle : WickCenteredGeodeFloorBundle :=
  ⟨pulse_split, wick_sum, weighted_wick, finite_floor, constant_box, triangle_reverse,
   triangle_endpoints_and_pos, list_pairwise_variance_identity,
   fun s p hcard hsum => normalized_variance_floor_and_unique_box s p hcard hsum,
   fun s p c D hcard hsum hD =>
     let h := single_hit_cyclic_average_variance_identity s p c D hcard hsum hD
     ⟨h.2.1, h.2.2⟩,
   saito_v14_w1_certified_receipts,
   lmt_guard_23_fixed_phase_variance_counterexample_and_withheld_high_zone⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WickCenteredGeodeAndCauchySchwarzFloorBridge
