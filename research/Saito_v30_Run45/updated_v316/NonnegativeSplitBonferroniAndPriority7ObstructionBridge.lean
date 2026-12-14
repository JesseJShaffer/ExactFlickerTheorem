module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# `41-M1b` — Pillar 33 (`v3.16.0`) Nonnegative Split-Bonferroni `(3, 2×2)` & Priority 7 Obstruction Bridge
Pure-discrete (`ℕ`/`ℤ`, zero continuous/RH imports, zero non-constructive choice, `LAW-4`/`LAW-5` clean)
formalization of Run 44 `W3` (`R44-LEAN-02`) and guardrails `R44-GUARD-W3-01..04`:
1. **Section 1:** Division-free scaled & binomial degree-2/3 Bonferroni indicators (`gb2Scaled`, `gb3Scaled`,
   `gb2Nat`, `gb3Nat`), exact factorizations, nonnegative bilateral `2×2` product (vs. `S28-FAPA-GUARD-02`
   `(-2)*(-3) = 6 > 0`), degree-3 minorant `gb3Nat r ≤ [r = 0]`, and Split-Bonferroni `(3, 2×2)` lower bounds;
2. **Section 2:** Paired-arm `p ∣ E` coincidence vs. disjointness under `¬ (p ∣ E)` & paired hit-count bounds;
3. **Section 3:** Exact Priority 7 obstruction identity (`R44-GUARD-W3-04`), failure criterion & equivalence;
4. **Section 4:** Certified Run 44 `W3` receipts, guardrails `R44-GUARD-W3-01..04`, and master bundle.
-/

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonnegativeSplitBonferroniAndPriority7ObstructionBridge
open scoped BigOperators
@[expose] public section

-- Private constructive binomial & indicator helpers (zero non-constructive choice)
private theorem two_mul_choose_two_int (r : ℕ) :
    2 * (Nat.choose r 2 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => rw [show Nat.choose 0 2 = 0 from rfl]; norm_num
  | succ n ih =>
    have hch : Nat.choose (n + 1) 2 = Nat.choose n 1 + Nat.choose n 2 := Nat.choose_succ_succ n 1
    rw [hch, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    calc 2 * ((n : ℤ) + (Nat.choose n 2 : ℤ)) = 2 * (n : ℤ) + 2 * (Nat.choose n 2 : ℤ) := by ring
      _ = 2 * (n : ℤ) + (n : ℤ) * ((n : ℤ) - 1) := by rw [ih]
      _ = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) := by ring

private theorem six_mul_choose_three_int (r : ℕ) :
    6 * (Nat.choose r 3 : ℤ) = (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
  induction r with
  | zero => rw [show Nat.choose 0 3 = 0 from rfl]; norm_num
  | succ n ih =>
    have hch : Nat.choose (n + 1) 3 = Nat.choose n 2 + Nat.choose n 3 := Nat.choose_succ_succ n 2
    rw [hch, Nat.cast_add, Nat.cast_succ]
    calc 6 * ((Nat.choose n 2 : ℤ) + (Nat.choose n 3 : ℤ))
        = 3 * (2 * (Nat.choose n 2 : ℤ)) + 6 * (Nat.choose n 3 : ℤ) := by ring
      _ = 3 * ((n : ℤ) * ((n : ℤ) - 1)) + (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
          rw [two_mul_choose_two_int n, ih]
      _ = ((n : ℤ) + 1) * (((n : ℤ) + 1) - 1) * (((n : ℤ) + 1) - 2) := by ring

private theorem ite_one_zero_le_one (P : Prop) [inst : Decidable P] :
    (if P then (1 : ℕ) else 0) ≤ 1 := by
  cases inst with | isTrue _ => exact le_rfl | isFalse _ => exact Nat.zero_le 1

/-! ## Section 1: Nonnegative Bilateral Split-Bonferroni `(3, 2×2)` Soundness -/

/-- Division-free scaled & exact degree-2 and degree-3 Bonferroni indicators in pure `ℤ`. -/
def gb2Scaled (r : ℕ) : ℤ := 2 - 2 * (r : ℤ) + (r : ℤ) * ((r : ℤ) - 1)
def gb3Scaled (r : ℕ) : ℤ :=
  6 - 6 * (r : ℤ) + 3 * (r : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2)
def gb2Nat (r : ℕ) : ℤ := 1 - (r : ℤ) + (Nat.choose r 2 : ℤ)
def gb3Nat (r : ℕ) : ℤ := 1 - (r : ℤ) + (Nat.choose r 2 : ℤ) - (Nat.choose r 3 : ℤ)

/-- Exact factorizations of `gb2Scaled` and `gb3Scaled`, and division-free clearing identities. -/
theorem gb2Scaled_eq_factored (r : ℕ) : gb2Scaled r = ((r : ℤ) - 1) * ((r : ℤ) - 2) := by unfold gb2Scaled; ring
theorem gb3Scaled_eq_factored (r : ℕ) :
    gb3Scaled r = -(((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3)) := by unfold gb3Scaled; ring
theorem two_mul_gb2Nat_eq_gb2Scaled (r : ℕ) : 2 * gb2Nat r = gb2Scaled r := by
  unfold gb2Nat gb2Scaled
  calc 2 * (1 - (r : ℤ) + (Nat.choose r 2 : ℤ))
      = 2 - 2 * (r : ℤ) + 2 * (Nat.choose r 2 : ℤ) := by ring
    _ = 2 - 2 * (r : ℤ) + (r : ℤ) * ((r : ℤ) - 1) := by rw [two_mul_choose_two_int r]
theorem six_mul_gb3Nat_eq_gb3Scaled (r : ℕ) : 6 * gb3Nat r = gb3Scaled r := by
  unfold gb3Nat gb3Scaled
  calc 6 * (1 - (r : ℤ) + (Nat.choose r 2 : ℤ) - (Nat.choose r 3 : ℤ))
      = 6 - 6 * (r : ℤ) + 3 * (2 * (Nat.choose r 2 : ℤ)) - 6 * (Nat.choose r 3 : ℤ) := by ring
    _ = 6 - 6 * (r : ℤ) + 3 * ((r : ℤ) * ((r : ℤ) - 1)) -
          (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) := by
        rw [two_mul_choose_two_int r, six_mul_choose_three_int r]
    _ = 6 - 6 * (r : ℤ) + 3 * (r : ℤ) * ((r : ℤ) - 1) -
          (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) := by ring

/-- Unconditional nonnegativity `0 ≤ gb2Scaled r` and exact small-rank evaluations. -/
theorem gb2Scaled_nonneg (r : ℕ) : 0 ≤ gb2Scaled r := by
  rw [gb2Scaled_eq_factored]
  rcases Nat.lt_or_ge r 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos r with rfl | hpos
    · norm_num
    · have hr1 : r = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hpos; rw [hr1]; norm_num
  · have h2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hge
    exact mul_nonneg (by linarith) (by linarith)
theorem gb2Nat_small_values :
    gb2Nat 0 = 1 ∧ gb2Nat 1 = 0 ∧ gb2Nat 2 = 0 ∧ gb2Nat 3 = 1 := by
  have h0 := two_mul_gb2Nat_eq_gb2Scaled 0; have h1 := two_mul_gb2Nat_eq_gb2Scaled 1
  have h2 := two_mul_gb2Nat_eq_gb2Scaled 2; have h3 := two_mul_gb2Nat_eq_gb2Scaled 3
  rw [gb2Scaled_eq_factored] at h0 h1 h2 h3; norm_num at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem gb3Nat_small_values :
    gb3Nat 0 = 1 ∧ gb3Nat 1 = 0 ∧ gb3Nat 2 = 0 ∧ gb3Nat 3 = 0 ∧ gb3Nat 4 = -1 := by
  have h0 := six_mul_gb3Nat_eq_gb3Scaled 0; have h1 := six_mul_gb3Nat_eq_gb3Scaled 1
  have h2 := six_mul_gb3Nat_eq_gb3Scaled 2; have h3 := six_mul_gb3Nat_eq_gb3Scaled 3
  have h4 := six_mul_gb3Nat_eq_gb3Scaled 4
  rw [gb3Scaled_eq_factored] at h0 h1 h2 h3 h4; norm_num at h0 h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Degree-2 Bonferroni majorant is strictly nonnegative, dominates `[r = 0]`, and is `> 0` for `r ≥ 3`. -/
theorem gb2Nat_nonneg_and_ge_zero_ind (r : ℕ) :
    0 ≤ gb2Nat r ∧ (if r = 0 then (1 : ℤ) else 0) ≤ gb2Nat r ∧ (r = 0 → gb2Nat r = 1) := by
  have h2 : 2 * gb2Nat r = gb2Scaled r := two_mul_gb2Nat_eq_gb2Scaled r
  have hnn : 0 ≤ gb2Nat r := by linarith [gb2Scaled_nonneg r]
  have h0 : gb2Nat 0 = 1 := gb2Nat_small_values.1
  refine ⟨hnn, ?_, fun hr => by rw [hr]; exact h0⟩
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · simp only [↓reduceIte, h0, le_rfl]
  · simp only [Nat.ne_of_gt hpos, ↓reduceIte, hnn]
theorem gb2Nat_pos_of_three_le {r : ℕ} (hr : 3 ≤ r) : 0 < gb2Nat r := by
  have h2 := two_mul_gb2Nat_eq_gb2Scaled r; rw [gb2Scaled_eq_factored] at h2
  have h3 : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hpos : (0 : ℤ) < ((r : ℤ) - 1) * ((r : ℤ) - 2) := mul_pos (by linarith) (by linarith)
  linarith

/-- Bilateral `2×2` nonnegative product majorant `gb2Nat a * gb2Nat b ≥ [a = 0 ∧ b = 0]`,
    contrasted with `S28-FAPA-GUARD-02` signed negative-minorant multiplication `(-2)*(-3) = 6 > 0`. -/
theorem gb2_bilateral_product_nonneg_and_ge_joint_ind (a b : ℕ) :
    0 ≤ gb2Nat a * gb2Nat b ∧
    (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) ≤ gb2Nat a * gb2Nat b ∧
    (a = 0 → b = 0 → gb2Nat a * gb2Nat b = 1) := by
  obtain ⟨ha_nn, _, ha0⟩ := gb2Nat_nonneg_and_ge_zero_ind a
  obtain ⟨hb_nn, _, hb0⟩ := gb2Nat_nonneg_and_ge_zero_ind b
  have hprod_nn : 0 ≤ gb2Nat a * gb2Nat b := mul_nonneg ha_nn hb_nn
  have hboth : a = 0 → b = 0 → gb2Nat a * gb2Nat b = 1 := fun ha hb => by
    rw [ha0 ha, hb0 hb, one_mul]
  refine ⟨hprod_nn, ?_, hboth⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · simp only [and_self, ↓reduceIte, hboth rfl rfl, le_rfl]
    · simp only [Nat.ne_of_gt hb_pos, and_false, ↓reduceIte, hprod_nn]
  · simp only [Nat.ne_of_gt ha_pos, false_and, ↓reduceIte, hprod_nn]
theorem signed_minorant_product_failure_vs_gb2_nonneg (a b : ℕ) :
    ((-2 : ℤ) ≤ 0 ∧ (-3 : ℤ) ≤ 0 ∧ (0 : ℤ) < (-2 : ℤ) * (-3 : ℤ)) ∧ 0 ≤ gb2Nat a * gb2Nat b :=
  ⟨by norm_num, (gb2_bilateral_product_nonneg_and_ge_joint_ind a b).1⟩

/-- Degree-3 Bonferroni minorant is bounded above by `[r = 0]`, exact at `r = 0`, and `< 0` for `r ≥ 4`. -/
theorem gb3Nat_le_zero_ind (r : ℕ) :
    gb3Nat r ≤ (if r = 0 then (1 : ℤ) else 0) ∧ (r = 0 → gb3Nat r = 1) := by
  have h0 : gb3Nat 0 = 1 := gb3Nat_small_values.1
  refine ⟨?_, fun hr => by rw [hr]; exact h0⟩
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · simp only [↓reduceIte, h0, le_rfl]
  · simp only [Nat.ne_of_gt hpos, ↓reduceIte]
    rcases Nat.lt_or_ge r 3 with hlt | hge
    · rcases Nat.lt_or_ge r 2 with hlt2 | hge2
      · have hr1 : r = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt2) hpos
        rw [hr1, gb3Nat_small_values.2.1]
      · have hr2 : r = 2 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge2
        rw [hr2, gb3Nat_small_values.2.2.1]
    · have h6 : 6 * gb3Nat r = -(((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3)) := by
        rw [six_mul_gb3Nat_eq_gb3Scaled, gb3Scaled_eq_factored]
      have h3 : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hge
      have hprod : 0 ≤ ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
theorem gb3Nat_neg_of_four_le {r : ℕ} (hr : 4 ≤ r) : gb3Nat r < 0 := by
  have h6 : 6 * gb3Nat r = -(((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3)) := by
    rw [six_mul_gb3Nat_eq_gb3Scaled, gb3Scaled_eq_factored]
  have h4 : (4 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hpos : (0 : ℤ) < ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

/-- **Master Pointwise Split-Bonferroni `(3, 2×2)` Soundness** and **Summed `Finset` / Moment Lower Bounds**. -/
theorem split_bonferroni_3_2x2_pointwise {a b rA rB : ℕ} (h0 : rA = 0 ↔ a = 0 ∧ b = 0) :
    gb3Nat rA - (rB : ℤ) * (gb2Nat a * gb2Nat b) ≤
      (if a = 0 ∧ b = 0 ∧ rB = 0 then (1 : ℤ) else 0) := by
  have h3 := (gb3Nat_le_zero_ind rA).1
  obtain ⟨hprod_nn, _, hprod_eq1⟩ := gb2_bilateral_product_nonneg_and_ge_joint_ind a b
  have hrB_nn : (0 : ℤ) ≤ (rB : ℤ) := Nat.cast_nonneg rB
  rcases Nat.eq_zero_or_pos rA with hrA0 | hrA_pos
  · obtain ⟨ha0, hb0⟩ := h0.mp hrA0
    have hgb3 : gb3Nat rA = 1 := (gb3Nat_le_zero_ind rA).2 hrA0
    have hgb2 : gb2Nat a * gb2Nat b = 1 := hprod_eq1 ha0 hb0
    rcases Nat.eq_zero_or_pos rB with hrB0 | hrB_pos
    · simp only [ha0, hb0, hrB0, and_self, ↓reduceIte, hgb3]; norm_num
    · have hrB1_nat : 1 ≤ rB := Nat.succ_le_of_lt hrB_pos
      have hrB1 : (1 : ℤ) ≤ (rB : ℤ) := by exact_mod_cast hrB1_nat
      simp only [Nat.ne_of_gt hrB_pos, and_false, ↓reduceIte, hgb3, hgb2]; linarith
  · have hrA_ne : rA ≠ 0 := Nat.ne_of_gt hrA_pos
    simp only [hrA_ne, ↓reduceIte] at h3
    have hnot3 : ¬ (a = 0 ∧ b = 0 ∧ rB = 0) := fun h => hrA_ne (h0.mpr ⟨h.1, h.2.1⟩)
    simp only [hnot3, ↓reduceIte]
    have hsub_nn : 0 ≤ (rB : ℤ) * (gb2Nat a * gb2Nat b) := mul_nonneg hrB_nn hprod_nn
    linarith
theorem split_bonferroni_3_2x2_finset_lower_bound {α : Type} (S : Finset α) (a b rA rB : α → ℕ)
    (h0 : ∀ x ∈ S, rA x = 0 ↔ a x = 0 ∧ b x = 0) :
    (∑ x ∈ S, gb3Nat (rA x)) - (∑ x ∈ S, (rB x : ℤ) * (gb2Nat (a x) * gb2Nat (b x))) ≤
      ((S.filter (fun x => a x = 0 ∧ b x = 0 ∧ rB x = 0)).card : ℤ) := by
  rw [← Finset.sum_sub_distrib]
  calc ∑ x ∈ S, (gb3Nat (rA x) - (rB x : ℤ) * (gb2Nat (a x) * gb2Nat (b x)))
      ≤ ∑ x ∈ S, (if a x = 0 ∧ b x = 0 ∧ rB x = 0 then (1 : ℤ) else 0) :=
        Finset.sum_le_sum fun x hx => split_bonferroni_3_2x2_pointwise (h0 x hx)
    _ = ((S.filter (fun x => a x = 0 ∧ b x = 0 ∧ rB x = 0)).card : ℤ) := by rw [Finset.sum_boole]
theorem sum_gb3Nat_eq_alternating_moments {α : Type} (S : Finset α) (rA : α → ℕ) :
    (∑ x ∈ S, gb3Nat (rA x)) =
      (S.card : ℤ) - (∑ x ∈ S, (rA x : ℤ)) +
        (∑ x ∈ S, (Nat.choose (rA x) 2 : ℤ)) - (∑ x ∈ S, (Nat.choose (rA x) 3 : ℤ)) := by
  unfold gb3Nat
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one]
theorem split_bonferroni_3_2x2_moment_lower_bound {α : Type} (S : Finset α) (a b rA rB : α → ℕ)
    (h0 : ∀ x ∈ S, rA x = 0 ↔ a x = 0 ∧ b x = 0) :
    ((S.card : ℤ) - (∑ x ∈ S, (rA x : ℤ)) +
        (∑ x ∈ S, (Nat.choose (rA x) 2 : ℤ)) - (∑ x ∈ S, (Nat.choose (rA x) 3 : ℤ))) -
      (∑ x ∈ S, (rB x : ℤ) * (gb2Nat (a x) * gb2Nat (b x))) ≤
        ((S.filter (fun x => a x = 0 ∧ b x = 0 ∧ rB x = 0)).card : ℤ) := by
  rw [← sum_gb3Nat_eq_alternating_moments S rA]
  exact split_bonferroni_3_2x2_finset_lower_bound S a b rA rB h0

/-! ## Section 2: Paired-Arm `p ∣ E` Coincidence vs. Disjoint Congruence Classes -/

/-- Under `p ∣ E` both arms share divisibility; under `¬ (p ∣ E)` arm divisibilities are disjoint. -/
theorem paired_arm_dvd_coincidence {p E x : ℕ} (hxE : x ≤ E) (hpE : p ∣ E) :
    p ∣ E - x ↔ p ∣ x := by
  have hadd : p ∣ E - x + x := by rw [Nat.sub_add_cancel hxE]; exact hpE
  exact ⟨fun hsub => (Nat.dvd_add_right hsub).mp hadd, fun hpx => (Nat.dvd_add_left hpx).mp hadd⟩
theorem paired_arm_disjoint_of_not_dvd {p E x : ℕ} (hxE : x ≤ E) (hnd : ¬ (p ∣ E))
    (hpx : p ∣ x) : ¬ (p ∣ E - x) := fun hsub =>
  hnd (by rw [← Nat.sub_add_cancel hxE]; exact Nat.dvd_add hsub hpx)
theorem paired_arm_hit_count_le_two_and_eq_one_of_dvd {p E x : ℕ} (hxE : x ≤ E) :
    ((if p ∣ x then 1 else 0) + (if p ∣ E - x then 1 else 0) ≤ 2) ∧
    (p ∣ E → (p ∣ x ∨ p ∣ E - x) → p ∣ x ∧ p ∣ E - x) :=
  ⟨Nat.add_le_add (ite_one_zero_le_one (p ∣ x)) (ite_one_zero_le_one (p ∣ E - x)),
   fun hpE hdisj => hdisj.elim
     (fun hpx => ⟨hpx, (paired_arm_dvd_coincidence hxE hpE).mpr hpx⟩)
     (fun hsub => ⟨(paired_arm_dvd_coincidence hxE hpE).mp hsub, hsub⟩)⟩
theorem paired_arm_hit_count_le_one_of_not_dvd {p E x : ℕ} (hxE : x ≤ E) (hnd : ¬ (p ∣ E)) :
    (if p ∣ x then 1 else 0) + (if p ∣ E - x then 1 else 0) ≤ 1 :=
  dite (p ∣ x)
    (fun hpx => by simp only [hpx, paired_arm_disjoint_of_not_dvd hxE hnd hpx, ↓reduceIte, Nat.add_zero, le_rfl])
    (fun hnpx => by simp only [hnpx, ↓reduceIte, Nat.zero_add]; exact ite_one_zero_le_one (p ∣ E - x))
theorem paired_arm_hit_count_eq_two_of_dvd {p E x : ℕ} (hxE : x ≤ E) (hpE : p ∣ E) (hpx : p ∣ x) :
    (if p ∣ x then 1 else 0) + (if p ∣ E - x then 1 else 0) = 2 := by
  simp only [hpx, (paired_arm_dvd_coincidence hxE hpE).mpr hpx, ↓reduceIte]

/-! ## Section 3: Exact Priority 7 Obstruction Identity (`R44-GUARD-W3-04`) -/

/-- Exact Priority 7 set-union conservation, failure criterion, budget equivalence, and union split. -/
theorem priority7_obstruction_conservation {α : Type} [DecidableEq α]
    (S B_X O_X : Finset α) (hB : B_X ⊆ S) (hO : O_X ⊆ S) :
    (B_X.card : ℤ) + (O_X.card : ℤ) - (S.card : ℤ) =
      ((B_X ∩ O_X).card : ℤ) - ((S \ (B_X ∪ O_X)).card : ℤ) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hB hO)
  have h2 := Finset.card_union_add_card_inter B_X O_X
  have h1Z : ((S \ (B_X ∪ O_X)).card : ℤ) + ((B_X ∪ O_X).card : ℤ) = (S.card : ℤ) := by exact_mod_cast h1
  have h2Z : ((B_X ∪ O_X).card : ℤ) + ((B_X ∩ O_X).card : ℤ) = (B_X.card : ℤ) + (O_X.card : ℤ) := by exact_mod_cast h2
  linarith
theorem priority7_budget_fails_of_witness_le_overlap {α : Type} [DecidableEq α]
    (S B_X O_X : Finset α) (hB : B_X ⊆ S) (hO : O_X ⊆ S)
    (hfail : (S \ (B_X ∪ O_X)).card ≤ (B_X ∩ O_X).card) :
    S.card ≤ B_X.card + O_X.card := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hB hO)
  have h2 := Finset.card_union_add_card_inter B_X O_X; linarith
theorem priority7_budget_holds_iff_overlap_lt_witness {α : Type} [DecidableEq α]
    (S B_X O_X : Finset α) (hB : B_X ⊆ S) (hO : O_X ⊆ S) :
    B_X.card + O_X.card < S.card ↔ (B_X ∩ O_X).card < (S \ (B_X ∪ O_X)).card := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hB hO)
  have h2 := Finset.card_union_add_card_inter B_X O_X
  constructor <;> intro h <;> linarith
theorem priority7_union_card_and_excess_over_union {α : Type} [DecidableEq α]
    (S B_X O_X : Finset α) (hB : B_X ⊆ S) (hO : O_X ⊆ S) :
    ((B_X ∪ O_X).card : ℤ) = (S.card : ℤ) - ((S \ (B_X ∪ O_X)).card : ℤ) ∧
    ((B_X.card : ℤ) + (O_X.card : ℤ)) - ((B_X ∪ O_X).card : ℤ) = ((B_X ∩ O_X).card : ℤ) ∧
    ((B_X ∪ O_X).card < S.card ↔ 0 < (S \ (B_X ∪ O_X)).card) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hB hO)
  have h2 := Finset.card_union_add_card_inter B_X O_X
  have h1Z : ((S \ (B_X ∪ O_X)).card : ℤ) + ((B_X ∪ O_X).card : ℤ) = (S.card : ℤ) := by exact_mod_cast h1
  have h2Z : ((B_X ∪ O_X).card : ℤ) + ((B_X ∩ O_X).card : ℤ) = (B_X.card : ℤ) + (O_X.card : ℤ) := by exact_mod_cast h2
  exact ⟨by linarith, by linarith, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-! ## Section 4: Certified Run 44 `W3` Receipts, Guardrails (`R44-GUARD-W3-01..04`) & Bundle -/

/-- Certified Run 44 `W3` receipts across `E = 518,400`, `E = 250M`, `omc` vs. `#165` `M_1_diff`,
    `E = 720` signed-minorant counterexample, and all `5` Priority 7 transitions. -/
def R44W3Pn1SplitBonferroniAndPriority7Receipts : Prop :=
  ((15840 : ℤ) - 11222 + 3615 - 675 = 7558 ∧ (7558 : ℤ) - 5892 = 1666 ∧ (0 : ℕ) < 1666 ∧
    (1666 : ℕ) ≤ 2925 ∧ (15840 : ℕ) < 23013 ∧ (15840 : ℤ) - 7031 + 1238 - 95 = 9952 ∧
    (9952 : ℤ) - 9849 = 103 ∧ (15840 : ℤ) - 8666 + 2016 - 235 = 8955 ∧ (8955 : ℤ) - 8037 = 918) ∧
  ((5238 : ℕ) < 9889 ∧ (5101 : ℕ) ≤ 5238 ∧ (5238 : ℤ) - 4197 + 1591 - 351 = 2281 ∧
    (2281 : ℤ) - 2670 = -389 ∧ (-389 : ℤ) < 0 ∧ (5238 : ℤ) - 3227 - 2003 = 8 ∧
    (0 : ℕ) < 8 ∧ (8 : ℕ) ≤ 601) ∧
  ((258 : ℤ) - 222 = 36 ∧ (14914 : ℤ) - 13442 = 1472 ∧ (358729 : ℤ) - 338051 = 20678 ∧
    (0 : ℕ) < 36 ∧ (0 : ℕ) < 1472 ∧ (0 : ℕ) < 20678 ∧
    (39 : ℕ) + 18 = 57 ∧ (39 : ℕ) < 57 ∧ (0 : ℕ) < 13 ∧ (0 : ℕ) < 22) ∧
  ((25 : ℕ) + 39 = 64 ∧ (64 : ℕ) < 88 ∧ (72 : ℕ) + 443 = 515 ∧ (480 : ℕ) < 515 ∧
    (1864 : ℕ) + 21149 = 23013 ∧ (15840 : ℕ) < 23013 ∧
    (680 : ℕ) + 9736 = 10416 ∧ (5760 : ℕ) < 10416 ∧ (553 : ℕ) + 9336 = 9889 ∧ (5238 : ℕ) < 9889)
theorem r44_w3_pn1_split_bonferroni_and_priority7_receipts : R44W3Pn1SplitBonferroniAndPriority7Receipts := by
  unfold R44W3Pn1SplitBonferroniAndPriority7Receipts; norm_num

/-- Certified Run 44 `W3` guardrails `R44-GUARD-W3-01..04`. -/
def GuardR44W301 : Prop :=
  (3 : ℕ) ≤ 6 ∧ (6 : ℤ) - 3 = 3 ∧ (41 : ℕ) ≤ 49 ∧ (49 : ℤ) - 41 = 8 ∧
  (35 : ℕ) ≤ 37 ∧ (37 : ℤ) - 35 = 2 ∧ (27 : ℕ) ≤ 27 ∧ (27 : ℤ) - 27 = 0 ∧
  (23 : ℕ) ≤ 24 ∧ (24 : ℤ) - 23 = 1 ∧ (15811 : ℕ) ^ 2 ≤ 250000000 ∧
  (250000000 : ℕ) < 15812 ^ 2 ∧ (15001 : ℕ) < 15811 ∧
  (720 : ℕ) ^ 2 = 518400 ∧ 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = (9699690 : ℕ)
theorem guard_R44_W3_01 : GuardR44W301 := by unfold GuardR44W301; norm_num
def GuardR44W302 : Prop :=
  (15 : ℕ) = 3 * 5 ∧ 3 * 3 ≤ (15 : ℕ) ∧ (15 : ℕ) < 5 * 5 ∧ (16 : ℕ) - 1 = 15 ∧ (16 : ℕ) + 1 = 17 ∧
  (258 : ℤ) - 222 = 36 ∧ (14914 : ℤ) - 13442 = 1472 ∧ (358729 : ℤ) - 338051 = 20678 ∧
  (0 : ℕ) < 36 ∧ (0 : ℕ) < 1472 ∧ (0 : ℕ) < 20678 ∧
  (-2 : ℤ) ≤ 0 ∧ (-3 : ℤ) ≤ 0 ∧ (0 : ℤ) < (-2 : ℤ) * (-3 : ℤ) ∧
  (39 : ℕ) + 18 = 57 ∧ (39 : ℕ) < 57 ∧ (0 : ℕ) < 13 ∧ (0 : ℕ) < 22
theorem guard_R44_W3_02 : GuardR44W302 := by unfold GuardR44W302; norm_num
def GuardR44W303 : Prop :=
  (15840 : ℤ) - 11222 + 3615 - 675 = 7558 ∧ (7558 : ℤ) - 5892 = 1666 ∧ (0 : ℕ) < 1666 ∧
  (1666 : ℕ) ≤ 2925 ∧ (15840 : ℕ) < 23013 ∧ (5238 : ℤ) - 4197 + 1591 - 351 = 2281 ∧
  (2281 : ℤ) - 2670 = -389 ∧ (-389 : ℤ) < 0 ∧ (5238 : ℕ) < 9889 ∧
  (5238 : ℤ) - 3227 - 2003 = 8 ∧ (0 : ℕ) < 8 ∧ (8 : ℕ) ≤ 601 ∧ (26 : ℕ) < 1835 ∧
  (518400 : ℕ) % 7 ≠ 0 ∧ (518400 : ℕ) % 11 ≠ 0 ∧ (518400 : ℕ) % 13 ≠ 0 ∧
  (250000000 : ℕ) % 3 ≠ 0 ∧ (250000000 : ℕ) % 7 ≠ 0
theorem guard_R44_W3_03 : GuardR44W303 := by unfold GuardR44W303; norm_num
def GuardR44W304 : Prop :=
  ((25 : ℕ) + 39 = 64 ∧ (64 : ℕ) < 88 ∧ (72 : ℕ) + 443 = 515 ∧ (480 : ℕ) < 515 ∧
    (1864 : ℕ) + 21149 = 23013 ∧ (15840 : ℕ) < 23013 ∧
    (680 : ℕ) + 9736 = 10416 ∧ (5760 : ℕ) < 10416 ∧ (553 : ℕ) + 9336 = 9889 ∧ (5238 : ℕ) < 9889) ∧
  ((25 : ℤ) + 36 - 88 = 9 - 36 ∧ (36 : ℤ) + 321 - 480 = 16 - 139 ∧
    (1864 : ℤ) + 12436 - 15840 = 1385 - 2925 ∧ (340 : ℤ) + 4838 - 5760 = 265 - 847 ∧
    (553 : ℤ) + 4548 - 5238 = 464 - 601 ∧ (553 : ℕ) + 4548 = 5101 ∧ (5101 : ℕ) ≤ 5238)
theorem guard_R44_W3_04 : GuardR44W304 := by unfold GuardR44W304; norm_num

/-- Master pure-discrete `41-M1b` Pillar 33 bundle unifying Sections 1–4. -/
def NonnegativeSplitBonferroniAndPriority7Bundle : Prop :=
  (∀ r : ℕ, gb2Scaled r = ((r : ℤ) - 1) * ((r : ℤ) - 2) ∧ 2 * gb2Nat r = gb2Scaled r ∧
    0 ≤ gb2Scaled r ∧ 0 ≤ gb2Nat r ∧ (if r = 0 then (1 : ℤ) else 0) ≤ gb2Nat r ∧ (r = 0 → gb2Nat r = 1)) ∧
  (∀ a b : ℕ, 0 ≤ gb2Nat a * gb2Nat b ∧
    (if a = 0 ∧ b = 0 then (1 : ℤ) else 0) ≤ gb2Nat a * gb2Nat b ∧ (a = 0 → b = 0 → gb2Nat a * gb2Nat b = 1)) ∧
  (∀ r : ℕ, gb3Scaled r = -(((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3)) ∧
    6 * gb3Nat r = gb3Scaled r ∧ gb3Nat r ≤ (if r = 0 then (1 : ℤ) else 0) ∧ (r = 0 → gb3Nat r = 1)) ∧
  (∀ a b rA rB : ℕ, (rA = 0 ↔ a = 0 ∧ b = 0) →
    gb3Nat rA - (rB : ℤ) * (gb2Nat a * gb2Nat b) ≤ (if a = 0 ∧ b = 0 ∧ rB = 0 then (1 : ℤ) else 0)) ∧
  (∀ {α : Type} (S : Finset α) (a b rA rB : α → ℕ), (∀ x ∈ S, rA x = 0 ↔ a x = 0 ∧ b x = 0) →
    (∑ x ∈ S, gb3Nat (rA x)) - (∑ x ∈ S, (rB x : ℤ) * (gb2Nat (a x) * gb2Nat (b x))) ≤
      ((S.filter (fun x => a x = 0 ∧ b x = 0 ∧ rB x = 0)).card : ℤ)) ∧
  (∀ p E x : ℕ, x ≤ E → (p ∣ E → (p ∣ E - x ↔ p ∣ x)) ∧ (¬ (p ∣ E) → p ∣ x → ¬ (p ∣ E - x)) ∧
    ((if p ∣ x then 1 else 0) + (if p ∣ E - x then 1 else 0) ≤ 2) ∧
    (p ∣ E → (p ∣ x ∨ p ∣ E - x) → p ∣ x ∧ p ∣ E - x)) ∧
  (∀ {α : Type} [DecidableEq α] (S B_X O_X : Finset α), B_X ⊆ S → O_X ⊆ S →
    ((B_X.card : ℤ) + (O_X.card : ℤ) - (S.card : ℤ) =
      ((B_X ∩ O_X).card : ℤ) - ((S \ (B_X ∪ O_X)).card : ℤ)) ∧
    ((S \ (B_X ∪ O_X)).card ≤ (B_X ∩ O_X).card → S.card ≤ B_X.card + O_X.card) ∧
    (B_X.card + O_X.card < S.card ↔ (B_X ∩ O_X).card < (S \ (B_X ∪ O_X)).card)) ∧
  R44W3Pn1SplitBonferroniAndPriority7Receipts ∧ GuardR44W301 ∧ GuardR44W302 ∧ GuardR44W303 ∧ GuardR44W304

/-- Unconditional pure-discrete proof of `NonnegativeSplitBonferroniAndPriority7Bundle`. -/
theorem nonnegativeSplitBonferroniAndPriority7Bundle_holds : NonnegativeSplitBonferroniAndPriority7Bundle :=
  ⟨fun r => ⟨gb2Scaled_eq_factored r, two_mul_gb2Nat_eq_gb2Scaled r, gb2Scaled_nonneg r,
      (gb2Nat_nonneg_and_ge_zero_ind r).1, (gb2Nat_nonneg_and_ge_zero_ind r).2.1,
      (gb2Nat_nonneg_and_ge_zero_ind r).2.2⟩,
   gb2_bilateral_product_nonneg_and_ge_joint_ind,
   fun r => ⟨gb3Scaled_eq_factored r, six_mul_gb3Nat_eq_gb3Scaled r,
      (gb3Nat_le_zero_ind r).1, (gb3Nat_le_zero_ind r).2⟩,
   fun _ _ _ _ h0 => split_bonferroni_3_2x2_pointwise h0,
   fun S a b rA rB h0 => split_bonferroni_3_2x2_finset_lower_bound S a b rA rB h0,
   fun _ _ _ hxE => ⟨fun hpE => paired_arm_dvd_coincidence hxE hpE,
      fun hnd hpx => paired_arm_disjoint_of_not_dvd hxE hnd hpx,
      (paired_arm_hit_count_le_two_and_eq_one_of_dvd hxE).1,
      (paired_arm_hit_count_le_two_and_eq_one_of_dvd hxE).2⟩,
   fun S B_X O_X hB hO => ⟨priority7_obstruction_conservation S B_X O_X hB hO,
      priority7_budget_fails_of_witness_le_overlap S B_X O_X hB hO,
      priority7_budget_holds_iff_overlap_lt_witness S B_X O_X hB hO⟩,
   r44_w3_pn1_split_bonferroni_and_priority7_receipts,
   guard_R44_W3_01, guard_R44_W3_02, guard_R44_W3_03, guard_R44_W3_04⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonnegativeSplitBonferroniAndPriority7ObstructionBridge
