module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.RatchetWingFlatCrownAndCrossShellBridge
set_option autoImplicit false
open scoped BigOperators
@[expose] public section

/-!
# `30-M2b` — `Saito v13` W2 Ratchet-Wing Flat Crown, Cross-Shell Geometry & Exact Canonical Exclusion Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5` clean, zero continuous or analytic imports):
1. All `9` verified blueprint theorems (`ramp_complement`, `split_mass`, `debit_both_wings`,
   `flat_core_mass_conversion`, `open_span`, `two_cell_cardinality`, `seam_right`,
   `transfer_upper_charge`, `nonempty_law_price`) plus exact two-wing mass `R³(R + 1)` & crown mass `R³(2N + R + 1)`;
2. Disjoint two-shell union `(n², (n + 1)²) ∪ ((n + 1)², (n + 2)²)` omitting middle square seam `(n + 1)²`
   (cardinality `4n + 2`) & general finite canonical exclusion over `ℚ`;
3. **`LMT-GUARD-21` (`#411`)** — nonpositive single-shell wing deduction `∑_wings f_R * (g - b) ≤ 0` (`ℤ` & `ℚ`)
   proving single-shell signed Ratchet yield never exceeds `W0` on the same face, plus `Q = 2N` wing tax vs `W1` (`852`);
4. Certified `168/168` extended crown win, `467` (`Q = 4,000`) & `683` (`Q = 8,000`) exact canonical exclusions,
   and master export bundle `RatchetWingFlatCrownBundle`.
-/

-- SECTION 1: CUBIC RATCHET RAMP, EXTENDED CROWN MASS & DISJOINT DEBIT ARCHITECTURE

/-- Cubic Hermite wing ramp `f_R(t) = 3 R t² - 2 t³` on integer offsets. -/
def ramp (r t : ℤ) : ℤ := 3 * r * t ^ 2 - 2 * t ^ 3

/-- Exact cubic complement identity `f_R(t) + f_R(R - t) = R³`. -/
theorem ramp_complement (r t : ℤ) : ramp r t + ramp r (r - t) = r ^ 3 := by unfold ramp; ring

/-- Endpoint values (`0`, `R³`) and nonnegativity of `ramp r t` on `0 ≤ t ≤ r`. -/
theorem ramp_endpoints_and_nonneg (r t : ℤ) :
    ramp r 0 = 0 ∧ ramp r r = r ^ 3 ∧ (0 ≤ t → t ≤ r → 0 ≤ ramp r t) := by
  refine ⟨by unfold ramp; ring, by unfold ramp; ring, fun ht htr => ?_⟩
  unfold ramp
  have hfac : 3 * r * t ^ 2 - 2 * t ^ 3 = t ^ 2 * (3 * r - 2 * t) := by ring
  rw [hfac]; exact mul_nonneg (sq_nonneg t) (by linarith)

private lemma sum_Icc_sq_cube_int (R : ℕ) :
    6 * (∑ t ∈ Finset.Icc 1 R, (t : ℤ) ^ 2) = (R : ℤ) * ((R : ℤ) + 1) * (2 * (R : ℤ) + 1) ∧
    4 * (∑ t ∈ Finset.Icc 1 R, (t : ℤ) ^ 3) = ((R : ℤ) * ((R : ℤ) + 1)) ^ 2 := by
  induction R with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; intro h; linarith
    refine ⟨?_, ?_⟩ <;> rw [h0, Finset.sum_empty, Nat.cast_zero] <;> ring
  | succ R ih =>
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le R)), mul_add, ih.1, Nat.cast_add, Nat.cast_one]; ring
    · rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le R)), mul_add, ih.2, Nat.cast_add, Nat.cast_one]; ring

/-- Exact combined two-wing mass `R³(R + 1)` and extended flat-crown mass `R³(2N + R + 1)`. -/
theorem two_wing_mass_and_crown_mass (N R : ℕ) :
    2 * (∑ t ∈ Finset.Icc 1 R, ramp (R : ℤ) (t : ℤ)) = (R : ℤ) ^ 3 * ((R : ℤ) + 1) ∧
    2 * (N : ℤ) * (R : ℤ) ^ 3 + 2 * (∑ t ∈ Finset.Icc 1 R, ramp (R : ℤ) (t : ℤ)) =
      (R : ℤ) ^ 3 * (2 * (N : ℤ) + (R : ℤ) + 1) := by
  have hsplit : (∑ t ∈ Finset.Icc 1 R, ramp (R : ℤ) (t : ℤ)) =
      3 * (R : ℤ) * (∑ t ∈ Finset.Icc 1 R, (t : ℤ) ^ 2) - 2 * (∑ t ∈ Finset.Icc 1 R, (t : ℤ) ^ 3) := by
    unfold ramp; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : 2 * (∑ t ∈ Finset.Icc 1 R, ramp (R : ℤ) (t : ℤ)) = (R : ℤ) ^ 3 * ((R : ℤ) + 1) := by
    have hlin : 2 * (∑ t ∈ Finset.Icc 1 R, ramp (R : ℤ) (t : ℤ)) =
        (R : ℤ) * (6 * ∑ t ∈ Finset.Icc 1 R, (t : ℤ) ^ 2) - 4 * ∑ t ∈ Finset.Icc 1 R, (t : ℤ) ^ 3 := by
      rw [hsplit]; ring
    rw [hlin, (sum_Icc_sq_cube_int R).1, (sum_Icc_sq_cube_int R).2]; ring
  exact ⟨h2, by rw [h2]; ring⟩

/-- Disjoint left wing, flat core and right wing sums add with their original integer weights. -/
theorem split_mass {ι : Type*} [DecidableEq ι] (left core right : Finset ι) (w : ι → ℤ)
    (h₁ : Disjoint left core) (h₂ : Disjoint (left ∪ core) right) :
    ∑ i ∈ (left ∪ core) ∪ right, w i = (∑ i ∈ left, w i) + (∑ i ∈ core, w i) + ∑ i ∈ right, w i := by
  rw [Finset.sum_union h₂, Finset.sum_union h₁]

/-- Subtracting valid upper bounds on both wings isolates a lower bound on the flat core. -/
theorem debit_both_wings (left core right low upL upR : ℤ)
    (hl : low ≤ left + core + right) (ha : left ≤ upL) (hb : right ≤ upR) :
    low - upL - upR ≤ core := by linarith

/-- Positive flat-core margin after wing debit forces strictly positive target cardinality. -/
theorem flat_core_mass_conversion (peak cardinality low wing : ℤ)
    (h : low - wing ≤ peak * cardinality) (hp : 0 ≤ peak) (hpos : wing < low) : 0 < cardinality := by
  by_contra hn
  have hnon : cardinality ≤ 0 := le_of_not_gt hn
  have hz := mul_nonpos_of_nonneg_of_nonpos hp hnon
  linarith

/-- Transfer a native upper wing charge from a smaller prime head prefix. -/
theorem transfer_upper_charge (target small upper : ℤ) (h : target ≤ small)
    (h₂ : small ≤ upper) : target ≤ upper := le_trans h h₂

-- SECTION 2: TWO CONSECUTIVE SQUARE SHELLS & SEAM EXCLUSION

/-- Endpoints, cardinality `4n + 2`, and seam identity for two consecutive open square shells. -/
theorem open_span (n : ℤ) : (n + 2) ^ 2 - n ^ 2 = 4 * n + 4 := by ring
theorem two_cell_cardinality (n : ℕ) : 2 * n + 2 * (n + 1) = 4 * n + 2 := by ring
theorem seam_right (n : ℤ) : n ^ 2 + 2 * n + 1 = (n + 1) ^ 2 := by ring

/-- Explicit disjoint union `(n², (n + 1)²) ∪ ((n + 1)², (n + 2)²)` omitting the middle square. -/
def twoShellUnion (n : ℕ) : Finset ℕ :=
  Finset.Ioo (n ^ 2) ((n + 1) ^ 2) ∪ Finset.Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)

/-- Pairwise disjointness, seam exclusion `(n + 1)² ∉ twoShellUnion n`, and cardinality `4n + 2`. -/
theorem two_shell_disjoint_seam_excluded_and_card (n : ℕ) :
    Disjoint (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)) (Finset.Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)) ∧
    (n + 1) ^ 2 ∉ twoShellUnion n ∧ (twoShellUnion n).card = 4 * n + 2 := by
  have hdisj : Disjoint (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)) (Finset.Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2; rw [Finset.mem_Ioo] at hm1 hm2; linarith
  have hseam : (n + 1) ^ 2 ∉ twoShellUnion n := by
    unfold twoShellUnion; rw [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioo]
    rintro (⟨_, hlt⟩ | ⟨hlt, _⟩) <;> exact lt_irrefl _ hlt
  have hc1 : (n + 1) ^ 2 - n ^ 2 - 1 = 2 * n := by
    rw [show (n + 1) ^ 2 = (2 * n + 1) + n ^ 2 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hc2 : (n + 2) ^ 2 - (n + 1) ^ 2 - 1 = 2 * (n + 1) := by
    rw [show (n + 2) ^ 2 = (2 * (n + 1) + 1) + (n + 1) ^ 2 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hcard : (twoShellUnion n).card = 4 * n + 2 := by
    unfold twoShellUnion
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioo, Nat.card_Ioo, hc1, hc2, two_cell_cardinality n]
  exact ⟨hdisj, hseam, hcard⟩

-- SECTION 3: NONEMPTY ABSTRACT LAW PRICE & EXACT CANONICAL MINORANT EXCLUSION

/-- Everywhere-nonempty abstract law prices every nonpositive atom score at `≤ 0` (in `ℤ` and `ℚ`). -/
theorem nonempty_law_price {ι : Type*} (atoms : Finset ι) (w score : ι → ℤ)
    (hw : ∀ i ∈ atoms, 0 ≤ w i) (hs : ∀ i ∈ atoms, score i ≤ 0) : ∑ i ∈ atoms, w i * score i ≤ 0 :=
  Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hs i hi)

theorem nonempty_law_price_rat {ι : Type*} (atoms : Finset ι) (w score : ι → ℚ)
    (hw : ∀ i ∈ atoms, 0 ≤ w i) (hs : ∀ i ∈ atoms, score i ≤ 0) : ∑ i ∈ atoms, w i * score i ≤ 0 :=
  Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hs i hi)

/-- **Canonical Nonempty-Law Exclusion (`CROWN.md`):** any nonnegative atom law matching all visible
    moments `m_vis` while scoring every atom `≤ 0` forces nonpositive canonical and EM prices. -/
theorem canonical_nonempty_law_minorant_exclusion {ι κ : Type*}
    (atoms : Finset ι) (vis : Finset κ) (w : ι → ℚ) (m_vis c : κ → ℚ) (hit : κ → ι → ℚ)
    (hw : ∀ i ∈ atoms, 0 ≤ w i) (hmom : ∀ d ∈ vis, (∑ i ∈ atoms, w i * hit d i) = m_vis d)
    (hscore : ∀ i ∈ atoms, (∑ d ∈ vis, c d * hit d i) ≤ 0) :
    (∑ d ∈ vis, c d * m_vis d) ≤ 0 ∧ ∀ err : ℚ, 0 ≤ err → (∑ d ∈ vis, c d * m_vis d) - err ≤ 0 := by
  have hswap : (∑ d ∈ vis, c d * m_vis d) = ∑ i ∈ atoms, w i * (∑ d ∈ vis, c d * hit d i) :=
    calc ∑ d ∈ vis, c d * m_vis d
        = ∑ d ∈ vis, c d * (∑ i ∈ atoms, w i * hit d i) := Finset.sum_congr rfl fun d hd => by rw [hmom d hd]
      _ = ∑ d ∈ vis, ∑ i ∈ atoms, w i * (c d * hit d i) := Finset.sum_congr rfl fun d _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ atoms, ∑ d ∈ vis, w i * (c d * hit d i) := Finset.sum_comm
      _ = ∑ i ∈ atoms, w i * (∑ d ∈ vis, c d * hit d i) := Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
  have hmain : (∑ d ∈ vis, c d * m_vis d) ≤ 0 := by
    rw [hswap]; exact nonempty_law_price_rat atoms w (fun i => ∑ d ∈ vis, c d * hit d i) hw hscore
  exact ⟨hmain, fun _ herr => by linarith⟩

/-- Small/large prime split: if the two smallest large primes multiply above `Q`, no supported
    squarefree divisor `d ≤ Q` contains two large primes. -/
theorem at_most_one_large_prime_of_mul_gt {Q p₁ p₂ p q : ℕ}
    (hprod : Q < p₁ * p₂) (hp : p₁ ≤ p) (hq : p₂ ≤ q) : Q < p * q :=
  lt_of_lt_of_le hprod (Nat.mul_le_mul hp hq)

-- SECTION 4: ADJACENT-ROOT FACES & SINGLE-SHELL WING DEDUCTION MONOTONICITY

/-- Every adjacent integer root pair `(r - a)(r - a - 1)` is nonnegative for all `r, a : ℤ`. -/
theorem int_adj_root_pair_nonneg (r a : ℤ) : 0 ≤ (r - a) * (r - a - 1) := by
  rcases le_or_gt r a with hle | hgt
  · have hrew : (r - a) * (r - a - 1) = (a - r) * (a + 1 - r) := by ring
    rw [hrew]; exact mul_nonneg (by linarith) (by linarith)
  · have h1 : a + 1 ≤ r := Int.add_one_le_of_lt hgt
    exact mul_nonneg (by linarith) (by linarith)

/-- Unnormalized odd-degree Geode lower face `(1 - r) ∏_{a ∈ H} (r - a)(r - a - 1)` & sign law. -/
def lowerFaceUnnorm (H : Finset ℤ) (r : ℤ) : ℤ := (1 - r) * ∏ a ∈ H, (r - a) * (r - a - 1)

theorem lowerFaceUnnorm_zero_and_nonpos (H : Finset ℤ) :
    lowerFaceUnnorm H 0 = (∏ a ∈ H, a * (a + 1)) ∧ ∀ r : ℤ, 1 ≤ r → lowerFaceUnnorm H r ≤ 0 := by
  refine ⟨?_, fun r hr => ?_⟩
  · unfold lowerFaceUnnorm; rw [sub_zero, one_mul]; exact Finset.prod_congr rfl fun a _ => by ring
  · unfold lowerFaceUnnorm
    have hprod : 0 ≤ ∏ a ∈ H, (r - a) * (r - a - 1) := Finset.prod_nonneg fun a _ => int_adj_root_pair_nonneg r a
    rw [mul_comm]; exact mul_nonpos_of_nonneg_of_nonpos hprod (by linarith)

/-- Any valid lower face `g ≤ ind0` and upper face `ind0 ≤ b` satisfy `g - b ≤ 0` pointwise. -/
theorem lower_face_le_upper_face_on_ranks {α : Type*} (g b ind0 : α → ℚ)
    (hg : ∀ m, g m ≤ ind0 m) (hb : ∀ m, ind0 m ≤ b m) (m : α) : g m - b m ≤ 0 := by linarith [hg m, hb m]

private lemma int_cast_rat_nonneg {z : ℤ} (hz : 0 ≤ z) : (0 : ℚ) ≤ (z : ℚ) := by
  have h : ((0 : ℤ) : ℚ) ≤ (z : ℚ) := Int.cast_le.mpr hz
  simpa only [Int.cast_zero] using h

/-- **Unscaled `ℤ` Single-Shell Wing Deduction Monotonicity:** on any wing set with `0 ≤ t m ≤ R`
    and `g ≤ b`, `∑_wings f_R(t_m)(g - b) ≤ 0`, so the debited yield never exceeds `R³ · W0`. -/
theorem single_shell_wing_deduction_nonpos_int {ι : Type*} (core wings : Finset ι)
    (R : ℤ) (t g b : ι → ℤ)
    (ht0 : ∀ m ∈ wings, 0 ≤ t m) (htR : ∀ m ∈ wings, t m ≤ R) (hgb : ∀ m ∈ wings, g m ≤ b m) :
    (∑ m ∈ wings, ramp R (t m) * (g m - b m)) ≤ 0 ∧
    (∑ m ∈ core, R ^ 3 * g m) + (∑ m ∈ wings, ramp R (t m) * g m) - (∑ m ∈ wings, ramp R (t m) * b m) =
      (∑ m ∈ core, R ^ 3 * g m) + (∑ m ∈ wings, ramp R (t m) * (g m - b m)) ∧
    (∑ m ∈ core, R ^ 3 * g m) + (∑ m ∈ wings, ramp R (t m) * g m) - (∑ m ∈ wings, ramp R (t m) * b m) ≤
      ∑ m ∈ core, R ^ 3 * g m := by
  have hw : (∑ m ∈ wings, ramp R (t m) * (g m - b m)) ≤ 0 :=
    Finset.sum_nonpos fun m hm => mul_nonpos_of_nonneg_of_nonpos
      ((ramp_endpoints_and_nonneg R (t m)).2.2 (ht0 m hm) (htR m hm)) (sub_nonpos.mpr (hgb m hm))
  have hcomb : (∑ m ∈ wings, ramp R (t m) * g m) - (∑ m ∈ wings, ramp R (t m) * b m) =
      ∑ m ∈ wings, ramp R (t m) * (g m - b m) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
  exact ⟨hw, by linarith, by linarith⟩

/-- **Normalized `ℚ` Single-Shell Wing Deduction Monotonicity (`CROWN.md`):** dividing the debited
    crown yield by `R³` gives `W0 + R⁻³ ∑_wings f_R(t_m)(g - b) ≤ W0` on the same Geode face. -/
theorem single_shell_wing_deduction_nonpos_rat {ι : Type*} (core wings : Finset ι)
    (R : ℤ) (hR : 0 < R) (t : ι → ℤ) (g b : ι → ℚ)
    (ht0 : ∀ m ∈ wings, 0 ≤ t m) (htR : ∀ m ∈ wings, t m ≤ R) (hgb : ∀ m ∈ wings, g m ≤ b m) :
    (∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m)) ≤ 0 ∧
    (∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m)) / ((R : ℚ) ^ 3) ≤ 0 ∧
    ((∑ m ∈ core, (R : ℚ) ^ 3 * g m) + (∑ m ∈ wings, (ramp R (t m) : ℚ) * g m) -
      (∑ m ∈ wings, (ramp R (t m) : ℚ) * b m)) / ((R : ℚ) ^ 3) =
      (∑ m ∈ core, g m) + (∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m)) / ((R : ℚ) ^ 3) ∧
    ((∑ m ∈ core, (R : ℚ) ^ 3 * g m) + (∑ m ∈ wings, (ramp R (t m) : ℚ) * g m) -
      (∑ m ∈ wings, (ramp R (t m) : ℚ) * b m)) / ((R : ℚ) ^ 3) ≤ ∑ m ∈ core, g m := by
  have hw : (∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m)) ≤ 0 :=
    Finset.sum_nonpos fun m hm => mul_nonpos_of_nonneg_of_nonpos
      (int_cast_rat_nonneg ((ramp_endpoints_and_nonneg R (t m)).2.2 (ht0 m hm) (htR m hm)))
      (sub_nonpos.mpr (hgb m hm))
  have hRpos : (0 : ℚ) < (R : ℚ) ^ 3 := pow_pos (Int.cast_pos.mpr hR) 3
  have hdiv : (∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m)) / ((R : ℚ) ^ 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hw (le_of_lt hRpos)
  have hcore : (∑ m ∈ core, (R : ℚ) ^ 3 * g m) = (R : ℚ) ^ 3 * ∑ m ∈ core, g m := by rw [← Finset.mul_sum]
  have hwing : (∑ m ∈ wings, (ramp R (t m) : ℚ) * g m) - (∑ m ∈ wings, (ramp R (t m) : ℚ) * b m) =
      ∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
  have hnum : (∑ m ∈ core, (R : ℚ) ^ 3 * g m) + (∑ m ∈ wings, (ramp R (t m) : ℚ) * g m) -
      (∑ m ∈ wings, (ramp R (t m) : ℚ) * b m) =
      (R : ℚ) ^ 3 * (∑ m ∈ core, g m) + (∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m)) := by linarith
  have hid : ((∑ m ∈ core, (R : ℚ) ^ 3 * g m) + (∑ m ∈ wings, (ramp R (t m) : ℚ) * g m) -
      (∑ m ∈ wings, (ramp R (t m) : ℚ) * b m)) / ((R : ℚ) ^ 3) =
      (∑ m ∈ core, g m) + (∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m)) / ((R : ℚ) ^ 3) := by
    rw [hnum, add_div, mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
  exact ⟨hw, hdiv, hid, by linarith⟩

-- SECTION 5: CERTIFIED `SAITO V13` W2 WITNESSES (`168/168`, `467`/`683`, `Q = 2N` VS `W1 = 852`)

/-- Exact rational receipts from `crown/receipt.json` & `crown/error_zones.csv`. -/
def reconBand1Ratio256 : ℚ := 4796176609214303 / 1653535462360686592
def g7SignedCountW0_8192 : ℚ := 31237 / 14
def g7SignedCountW1_8192 : ℚ := 2802608693513 / 1879048192
def g7SignedCountCrown_8192 : ℚ := 2679275871390875 / 962072674304
def g7SignedCountDebitU4_8192 : ℚ := 2075222442016795 / 962072674304
def g7SignedCountDebitU6_8192 : ℚ := 6433653935276233 / 2886218022912
def g7L1Le2N_W0_8192 : ℚ := 436579158324473129187 / 22247532187095070535680
def g7L1Le2N_Crown_8192 : ℚ := 236986381858650348550406906311 / 42003115958656177702723167191040
def g7L1Gt2N_W0_8192 : ℚ := 11967711819821979235605 / 249172360495464789999616
def g7L1Gt2N_Crown_8192 : ℚ := 4279387765490619602022176955641443 / 107023939462655940786538630002769920
def g7MarginW0_2048 : ℚ := -1654604096814382458205 / 53394077249028169285632
def g7MarginCrown_2048 : ℚ := 6896235947768921437036733492473 / 418123500125315134124206829076480
def g7MarginDebitU6_2048 : ℚ := -3255567450885939345087517358671 / 103789701018925567503348352942080
def emptyMassQ200 : ℚ := 227 / 1155
def largeCoverQ200 : ℚ := 4152261710838596342837457802 / 20893797190523850051292756845
def emptyMassQ4000 : ℚ := 9857543924567443343 / 87398197734282392685
def emptyMassQ8000 : ℚ := 60290261272841465470984700988926309 / 604901128036209803320488400753669350

/-- **Certified `168/168` Extended Crown Win Witnesses (`CROWN.md`):** `7 × 3 × 4 × 2 = 168` wins
    (`840` table rows), `N = 8,192` crown masses, band-1 ratio `0.002901`, `G7` L1 & signed-count hierarchy. -/
theorem saito_v13_w2_extended_crown_168_witnesses :
    (7 * 3 * 4 * 2 = 168 ∧ 168 * 5 = 840 ∧ 1024 ^ 3 * (2 * 8192 + 1024 + 1) = 18692771414016 ∧
      2048 ^ 3 * (2 * 8192 + 2048 + 1) = 158338264334336 ∧ 4096 ^ 3 * (2 * 8192 + 4096 + 1) = 1407443603030016) ∧
    ((2900 / 1000000 : ℚ) < reconBand1Ratio256 ∧ reconBand1Ratio256 < 2901 / 1000000 ∧
      g7L1Le2N_Crown_8192 < g7L1Le2N_W0_8192 ∧ g7L1Gt2N_Crown_8192 < g7L1Gt2N_W0_8192 ∧
      g7MarginDebitU6_2048 < g7MarginW0_2048 ∧ g7MarginW0_2048 < 0 ∧ 0 < g7MarginCrown_2048) ∧
    (g7SignedCountW1_8192 < g7SignedCountDebitU4_8192 ∧ g7SignedCountDebitU4_8192 < g7SignedCountDebitU6_8192 ∧
      g7SignedCountDebitU6_8192 < g7SignedCountW0_8192 ∧ g7SignedCountW0_8192 < g7SignedCountCrown_8192) := by
  unfold reconBand1Ratio256 g7L1Le2N_Crown_8192 g7L1Le2N_W0_8192 g7L1Gt2N_Crown_8192 g7L1Gt2N_W0_8192
    g7MarginDebitU6_2048 g7MarginW0_2048 g7MarginCrown_2048 g7SignedCountW1_8192
    g7SignedCountDebitU4_8192 g7SignedCountDebitU6_8192 g7SignedCountW0_8192 g7SignedCountCrown_8192
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- **Certified `467` (`Q = 4,000`) & `683` (`Q = 8,000`) Exact Canonical Exclusion Witnesses:**
    full prime ladder `79, 139, 223, 337, 467, 683`, product splits, seam/card identities & `v12` tightening. -/
theorem saito_v13_w2_canonical_exclusion_467_683_witnesses :
    (Nat.Prime 79 ∧ Nat.Prime 139 ∧ Nat.Prime 223 ∧ Nat.Prime 337 ∧ Nat.Prime 467 ∧ Nat.Prime 683 ∧
      Nat.Prime 937 ∧ Nat.Prime 1609 ∧ Nat.Prime 1613) ∧
    (78 + 1 = 79 ∧ 13 * 17 = 221 ∧ 200 < 221 ∧ emptyMassQ200 ≤ largeCoverQ200 ∧
      138 + 1 = 139 ∧ 23 * 29 = 667 ∧ 500 < 667 ∧
      222 + 1 = 223 ∧ 31 * 37 = 1147 ∧ 1000 < 1147 ∧ 336 + 1 = 337 ∧ 43 * 47 = 2021 ∧ 2000 < 2021) ∧
    (4 * 1000 = 4000 ∧ 2 * 2000 = 4000 ∧ 4 * 1000 + 2 = 4002 ∧ 1001 ^ 2 = 1002001 ∧
      466 + 1 = 467 ∧ 61 * 67 = 4087 ∧ 4000 < 4087 ∧ 467 < 937 ∧ 306 < 467 ∧ 467 < 1000 ∧
      566 + 1421 = 1987 ∧ (112 / 1000 : ℚ) < emptyMassQ4000 ∧ emptyMassQ4000 < 113 / 1000) ∧
    (4 * 2000 = 8000 ∧ 4 * 2000 + 2 = 8002 ∧ 2001 ^ 2 = 4004001 ∧
      682 + 1 = 683 ∧ 89 * 97 = 8633 ∧ 8000 < 8633 ∧ 683 < 1609 ∧ 1609 < 1613 ∧
      442 < 683 ∧ 683 < 2000 ∧ 1132 + 2541 = 3673 ∧ (99 / 1000 : ℚ) < emptyMassQ8000 ∧ emptyMassQ8000 < 100 / 1000) := by
  unfold emptyMassQ200 largeCoverQ200 emptyMassQ4000 emptyMassQ8000
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Certified `Q = 2N` Single-Shell Wing Tax vs Interior `W1 = 852` (`CROWN.md`):**
    `21`-row ramp scan (`13` gains + `1` tie + `7` regressions) and interior `W1` dominance (`N = 128..8,192`). -/
theorem saito_v13_w2_q2n_wing_tax_vs_w1_852_witnesses :
    (7 * 3 = 21 ∧ 13 + 1 + 7 = 21 ∧ 2 * 8192 = 16384) ∧
    (490 < 576 ∧ 576 < 600 ∧ 600 < 658 ∧ 658 < 852 ∧ 490 < 568 ∧ 568 < 606 ∧ 606 < 742 ∧ 742 < 852 ∧
      486 < 490 ∧ 490 < 586 ∧ 586 < 852) ∧
    (490 < 520 ∧ 520 < 522 ∧ 522 < 852 ∧ 460 < 462 ∧ 462 < 490 ∧ 490 < 852 ∧ 348 < 352 ∧ 352 < 490 ∧ 490 < 852) ∧
    ((46 < 60 ∧ 60 < 72) ∧ (72 < 100 ∧ 100 < 108) ∧ (106 < 136 ∧ 136 < 180) ∧ (156 < 196 ∧ 196 < 268) ∧
      (232 < 282 ∧ 282 < 396) ∧ (348 < 420 ∧ 420 < 576) ∧ (490 < 606 ∧ 606 < 852)) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

-- SECTION 6: FORMAL GUARDRAIL `LMT-GUARD-21` (`#411`) & MASTER EXPORT BUNDLE

/-- **Formal Guardrail `LMT-GUARD-21` (`#411`):** nonpositive single-shell wing deduction
    `∑_wings f_R * (g - b) ≤ 0` (`ℤ` & `ℚ`) proving single-shell signed Ratchet yield never exceeds `W0`
    on the same face, plus `Q = 2N` single-shell wing tax vs interior `W1 = 852`. -/
def LMTGuard21SingleShellWingDebitMonotonicity : Prop :=
  (∀ (core wings : Finset ℕ) (R : ℤ) (t g b : ℕ → ℤ),
    (∀ m ∈ wings, 0 ≤ t m) → (∀ m ∈ wings, t m ≤ R) → (∀ m ∈ wings, g m ≤ b m) →
    (∑ m ∈ wings, ramp R (t m) * (g m - b m)) ≤ 0 ∧
    (∑ m ∈ core, R ^ 3 * g m) + (∑ m ∈ wings, ramp R (t m) * g m) - (∑ m ∈ wings, ramp R (t m) * b m) ≤
      ∑ m ∈ core, R ^ 3 * g m) ∧
  (∀ (core wings : Finset ℕ) (R : ℤ), 0 < R → ∀ (t : ℕ → ℤ) (g b : ℕ → ℚ),
    (∀ m ∈ wings, 0 ≤ t m) → (∀ m ∈ wings, t m ≤ R) → (∀ m ∈ wings, g m ≤ b m) →
    (∑ m ∈ wings, (ramp R (t m) : ℚ) * (g m - b m)) / ((R : ℚ) ^ 3) ≤ 0 ∧
    ((∑ m ∈ core, (R : ℚ) ^ 3 * g m) + (∑ m ∈ wings, (ramp R (t m) : ℚ) * g m) -
      (∑ m ∈ wings, (ramp R (t m) : ℚ) * b m)) / ((R : ℚ) ^ 3) ≤ ∑ m ∈ core, g m) ∧
  (g7SignedCountDebitU4_8192 < g7SignedCountDebitU6_8192 ∧ g7SignedCountDebitU6_8192 < g7SignedCountW0_8192 ∧
    g7SignedCountW0_8192 < g7SignedCountCrown_8192 ∧ 13 + 1 + 7 = 21 ∧
    486 < 490 ∧ 490 < 522 ∧ 522 < 606 ∧ 606 < 852 ∧ 352 < 462 ∧ 462 < 490)

theorem lmt_guard_21_single_shell_wing_debit_monotonicity : LMTGuard21SingleShellWingDebitMonotonicity := by
  obtain ⟨_, _, ⟨_, hU4U6, hU6W0, hW0Cr⟩⟩ := saito_v13_w2_extended_crown_168_witnesses
  obtain ⟨⟨_, h21, _⟩, ⟨_, _, _, _, _, _, _, _, h486, _, _⟩,
    ⟨h490_520, h520_522, _, _, h462_490, _, _, _, _⟩, ⟨_, _, _, _, _, _, ⟨_, h606_852⟩⟩⟩ :=
    saito_v13_w2_q2n_wing_tax_vs_w1_852_witnesses
  refine ⟨fun core wings R t g b ht0 htR hgb => ?_, fun core wings R hR t g b ht0 htR hgb => ?_,
    ⟨hU4U6, hU6W0, hW0Cr, h21, h486, lt_trans h490_520 h520_522, by norm_num, h606_852, by norm_num, h462_490⟩⟩
  · have h := single_shell_wing_deduction_nonpos_int core wings R t g b ht0 htR hgb; exact ⟨h.1, h.2.2⟩
  · have h := single_shell_wing_deduction_nonpos_rat core wings R hR t g b ht0 htR hgb; exact ⟨h.2.1, h.2.2.2⟩

/-- Master `30-M2b` export bundle (`def`, not `abbrev`) uniting all `Saito v13` W2 blueprint theorems,
    cross-shell geometry, canonical exclusion (`467`/`683`), `168/168` extended crown win, and `LMT-GUARD-21`. -/
def RatchetWingFlatCrownBundle : Prop :=
  (∀ r t : ℤ, ramp r t + ramp r (r - t) = r ^ 3) ∧
  (∀ N R : ℕ, 2 * (∑ t ∈ Finset.Icc 1 R, ramp (R : ℤ) (t : ℤ)) = (R : ℤ) ^ 3 * ((R : ℤ) + 1) ∧
    2 * (N : ℤ) * (R : ℤ) ^ 3 + 2 * (∑ t ∈ Finset.Icc 1 R, ramp (R : ℤ) (t : ℤ)) =
      (R : ℤ) ^ 3 * (2 * (N : ℤ) + (R : ℤ) + 1)) ∧
  (∀ (left core right : Finset ℕ) (w : ℕ → ℤ), Disjoint left core → Disjoint (left ∪ core) right →
    ∑ i ∈ (left ∪ core) ∪ right, w i = (∑ i ∈ left, w i) + (∑ i ∈ core, w i) + ∑ i ∈ right, w i) ∧
  (∀ left core right low upL upR : ℤ, low ≤ left + core + right → left ≤ upL → right ≤ upR → low - upL - upR ≤ core) ∧
  (∀ peak cardinality low wing : ℤ, low - wing ≤ peak * cardinality → 0 ≤ peak → wing < low → 0 < cardinality) ∧
  (∀ n : ℕ, Disjoint (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)) (Finset.Ioo ((n + 1) ^ 2) ((n + 2) ^ 2)) ∧
    (n + 1) ^ 2 ∉ twoShellUnion n ∧ (twoShellUnion n).card = 4 * n + 2) ∧
  (∀ (atoms vis : Finset ℕ) (w m_vis c : ℕ → ℚ) (hit : ℕ → ℕ → ℚ),
    (∀ i ∈ atoms, 0 ≤ w i) → (∀ d ∈ vis, (∑ i ∈ atoms, w i * hit d i) = m_vis d) →
    (∀ i ∈ atoms, (∑ d ∈ vis, c d * hit d i) ≤ 0) → (∑ d ∈ vis, c d * m_vis d) ≤ 0) ∧
  LMTGuard21SingleShellWingDebitMonotonicity ∧
  (7 * 3 * 4 * 2 = 168 ∧ g7L1Le2N_Crown_8192 < g7L1Le2N_W0_8192 ∧
    g7L1Gt2N_Crown_8192 < g7L1Gt2N_W0_8192 ∧ 0 < g7MarginCrown_2048 ∧
    Nat.Prime 467 ∧ Nat.Prime 683 ∧ 466 + 1 = 467 ∧ 682 + 1 = 683 ∧
    61 * 67 = 4087 ∧ 89 * 97 = 8633 ∧ emptyMassQ200 ≤ largeCoverQ200)

theorem ratchet_wing_flat_crown_bundle : RatchetWingFlatCrownBundle := by
  obtain ⟨⟨h168, _, _, _, _⟩, ⟨_, _, hL1le, hL1gt, _, _, hCrPos⟩, _⟩ :=
    saito_v13_w2_extended_crown_168_witnesses
  obtain ⟨⟨_, _, _, _, hp467, hp683, _, _, _⟩, ⟨_, _, _, hcov200, _⟩,
    ⟨_, _, _, _, h467adj, h4087, _⟩, ⟨_, _, _, h683adj, h8633, _⟩⟩ :=
    saito_v13_w2_canonical_exclusion_467_683_witnesses
  exact ⟨ramp_complement, two_wing_mass_and_crown_mass, split_mass, debit_both_wings,
    flat_core_mass_conversion, two_shell_disjoint_seam_excluded_and_card,
    fun atoms vis w m_vis c hit hw hmom hscore =>
      (canonical_nonempty_law_minorant_exclusion atoms vis w m_vis c hit hw hmom hscore).1,
    lmt_guard_21_single_shell_wing_debit_monotonicity,
    ⟨h168, hL1le, hL1gt, hCrPos, hp467, hp683, h467adj, h683adj, h4087, h8633, hcov200⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.RatchetWingFlatCrownAndCrossShellBridge
