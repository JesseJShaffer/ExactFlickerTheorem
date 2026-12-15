import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Peg Board #109 — Barker Sequence Structure & Turyn–Storer Symmetry

Upstream open target: `FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean`
(Barker Sequence Conjecture, **OPEN**: every Barker sequence has length at most 13).

Pure discrete (`ℕ` / `ℤ` / `List` / `Finset`, zero `ℝ` / `ℂ` imports) formalization proving:
1. Symmetry group invariance (`-a`, `a.reverse`, alternating sign twist `altSign a`).
2. Exact parity law `C_k(a) ≡ n - k [ZMOD 2]` and exact vanishing when `Even (n - k)`.
3. Exact periodic congruence `R_k(a) := C_k(a) + C_{n-k}(a) ≡ n [ZMOD 4]` (`0 < k < n`).
4. Full Even-Length Perfect-Square Characterization (`barker_even_length_eq_four_mul_sq`):
   every even Barker sequence of length `n > 2` satisfies `4 ∣ n`, `R_k(a) = 0`, `(a.sum)^2 = n`,
   and `∃ m, n = 4 * m ^ 2`.
5. Full Odd-Length Laws & **Turyn–Storer Symmetry Theorem (`turyn_storer_symmetry`)**:
   `R_k(a) = (-1)^((n-1)/2)`, `(a.sum)^2 = 2n - 1` (`n % 4 = 1`), `(a.sum)^2 = 1` (`n % 4 = 3`),
   and `a.getD i 0 * a.getD (n - 1 - i) 0 = (-1)^((n - 1)/2 + i)` for every `i < n`.
6. Algebraic exclusions for `n ∈ {6, 8, 9, 10, 12, 14, 17}` and all 8 known Barker witnesses
   (`n ∈ {1, 2, 3, 4, 5, 7, 11, 13}`).

**Status:** Global Barker conjecture (`n ≤ 13`) remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard109

open Finset

/-! ## Section 1: Exact Upstream Definitions & Discrete Helpers -/

def aperiodicAutocorrelation (a : List ℤ) (k : ℕ) : ℤ :=
  (List.zipWith (· * ·) a (a.drop k)).sum

def IsBarkerSequence (a : List ℤ) : Prop :=
  (∀ x ∈ a, x = 1 ∨ x = -1) ∧
    ∀ k : ℕ, 0 < k → k < a.length → |aperiodicAutocorrelation a k| ≤ 1

def periodicAutocorrelation (a : List ℤ) (k : ℕ) : ℤ :=
  aperiodicAutocorrelation a k + aperiodicAutocorrelation a (a.length - k)

def altSignAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, x :: xs => ((-1 : ℤ) ^ i * x) :: altSignAux (i + 1) xs

def altSign (a : List ℤ) : List ℤ := altSignAux 0 a

private lemma pm_one_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by rcases hx with rfl | rfl <;> ring
private lemma pm_one_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
private lemma not_four_dvd_two_int (q : ℤ) : 4 * q ≠ 2 := fun h => by rcases le_or_gt q 0 with _ | _ <;> linarith
private lemma not_two_dvd_one_int (q : ℤ) : 2 * q ≠ 1 := fun h => by rcases le_or_gt q 0 with _ | _ <;> linarith
private lemma two_dvd_of_two_dvd_sq {s : ℤ} (h : (2 : ℤ) ∣ s ^ 2) : (2 : ℤ) ∣ s := by
  rcases Int.even_or_odd s with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact ⟨q, by linarith⟩
  · rcases h with ⟨t, ht⟩; rw [hq] at ht; exact absurd (by linarith) (not_two_dvd_one_int (t - 2 * q ^ 2 - 2 * q))
private lemma getD_eq_getElem_local (a : List ℤ) {i : ℕ} (hi : i < a.length) : a.getD i 0 = a[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]
private lemma getD_eq_zero_of_le (a : List ℤ) {i : ℕ} (hi : a.length ≤ i) : a.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none hi]
private lemma pm_one_of_getD {a : List ℤ} (ha : ∀ x ∈ a, x = 1 ∨ x = -1)
    {i : ℕ} (hi : i < a.length) : a.getD i 0 = 1 ∨ a.getD i 0 = -1 := by
  rw [getD_eq_getElem_local a hi]; exact ha _ (List.getElem_mem hi)

private lemma list_sum_eq_finset_sum (l : List ℤ) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih]
    have h0 : (x :: xs).getD 0 0 = x := rfl
    have hs : ∀ i : ℕ, (x :: xs).getD (i + 1) 0 = xs.getD i 0 := fun _ => rfl
    simp only [h0, hs, add_comm]

private lemma getD_drop (a : List ℤ) (k i : ℕ) : (a.drop k).getD i 0 = a.getD (k + i) 0 := by
  by_cases h : k + i < a.length
  · have hi : i < (a.drop k).length := by
      rw [List.length_drop]; exact Nat.lt_sub_of_add_lt (by rw [Nat.add_comm]; exact h)
    rw [getD_eq_getElem_local _ hi, getD_eq_getElem_local _ h, List.getElem_drop]
  · have hi : (a.drop k).length ≤ i := by
      rw [List.length_drop]; exact Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact Nat.le_of_not_lt h)
    rw [getD_eq_zero_of_le _ hi, getD_eq_zero_of_le _ (Nat.le_of_not_lt h)]

private lemma getD_zipWith_mul (u v : List ℤ) {i : ℕ} (hi : i < min u.length v.length) :
    (List.zipWith (· * ·) u v).getD i 0 = u.getD i 0 * v.getD i 0 := by
  rw [getD_eq_getElem_local _ (by rw [List.length_zipWith]; exact hi), List.getElem_zipWith,
      getD_eq_getElem_local _ (lt_of_lt_of_le hi (Nat.min_le_left _ _)),
      getD_eq_getElem_local _ (lt_of_lt_of_le hi (Nat.min_le_right _ _))]

theorem aperiodicAutocorrelation_eq_sum (a : List ℤ) (k : ℕ) :
    aperiodicAutocorrelation a k =
      ∑ i ∈ Finset.range (a.length - k), a.getD i 0 * a.getD (i + k) 0 := by
  unfold aperiodicAutocorrelation
  rw [list_sum_eq_finset_sum, List.length_zipWith, List.length_drop]
  have hmin : min a.length (a.length - k) = a.length - k := Nat.min_eq_right (Nat.sub_le _ _)
  rw [hmin]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [getD_zipWith_mul a (a.drop k) (by rw [List.length_drop, hmin]; exact Finset.mem_range.mp hi),
      getD_drop, Nat.add_comm k i]

/-! ## Section 2: Symmetry Group Invariance -/

theorem aperiodicAutocorrelation_neg (a : List ℤ) (k : ℕ) :
    aperiodicAutocorrelation (a.map (- ·)) k = aperiodicAutocorrelation a k := by
  rw [aperiodicAutocorrelation_eq_sum, aperiodicAutocorrelation_eq_sum, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi1 : i < a.length := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le _ _)
  have hi2 : i + k < a.length := Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi)
  rw [getD_eq_getElem_local _ (by rw [List.length_map]; exact hi1),
      getD_eq_getElem_local _ (by rw [List.length_map]; exact hi2),
      getD_eq_getElem_local _ hi1, getD_eq_getElem_local _ hi2,
      List.getElem_map, List.getElem_map]; ring

theorem isBarkerSequence_neg {a : List ℤ} (ha : IsBarkerSequence a) :
    IsBarkerSequence (a.map (- ·)) := by
  refine ⟨fun x hx => ?_, fun k hkpos hklen => ?_⟩
  · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases ha.1 y hy with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [List.length_map] at hklen; rw [aperiodicAutocorrelation_neg]; exact ha.2 k hkpos hklen

theorem aperiodicAutocorrelation_reverse (a : List ℤ) (k : ℕ) :
    aperiodicAutocorrelation a.reverse k = aperiodicAutocorrelation a k := by
  rw [aperiodicAutocorrelation_eq_sum, aperiodicAutocorrelation_eq_sum, List.length_reverse]
  by_cases hkn : k ≤ a.length
  · refine Finset.sum_bij (fun i _ => a.length - k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      have h1 := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le i) h1) Nat.zero_lt_one))
    · intro i₁ hi₁ i₂ hi₂ heq
      have hadd : (a.length - k - 1 - i₁) + i₁ = (a.length - k - 1 - i₂) + i₂ := by
        rw [Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi₁)),
            Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi₂))]
      rw [heq] at hadd; exact Nat.add_left_cancel hadd
    · intro j hj
      have hj1 := Finset.mem_range.mp hj
      exact ⟨a.length - k - 1 - j, Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le j) hj1) Nat.zero_lt_one)),
        Nat.sub_sub_self (Nat.le_sub_one_of_lt hj1)⟩
    · intro i hi
      have h1 : i < a.length - k := Finset.mem_range.mp hi
      have hi1 : i < a.length := lt_of_lt_of_le h1 (Nat.sub_le _ _)
      have hi2 : i + k < a.length := Nat.add_lt_of_lt_sub h1
      have hpos : 0 < a.length := lt_of_le_of_lt (Nat.zero_le i) hi1
      have hsub_pos : 0 < a.length - k := lt_of_le_of_lt (Nat.zero_le i) h1
      have hj1 : a.length - k - 1 - i < a.length :=
        lt_of_le_of_lt (Nat.sub_le _ _)
          (lt_of_lt_of_le (Nat.sub_lt hsub_pos Nat.zero_lt_one) (Nat.sub_le _ _))
      have hidx2 : a.length - 1 - (i + k) = a.length - k - 1 - i := by
        zify [hpos, Nat.le_sub_one_of_lt hi2, hkn, hsub_pos, Nat.le_sub_one_of_lt h1]; ring
      have hidx1 : a.length - 1 - i = (a.length - k - 1 - i) + k := by
        zify [hpos, Nat.le_sub_one_of_lt hi1, hkn, hsub_pos, Nat.le_sub_one_of_lt h1]; ring
      have hj2 : a.length - k - 1 - i + k < a.length := by
        rw [← hidx1]; exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.zero_lt_one)
      rw [getD_eq_getElem_local _ (by rw [List.length_reverse]; exact hi1),
          getD_eq_getElem_local _ (by rw [List.length_reverse]; exact hi2),
          getD_eq_getElem_local _ hj1, getD_eq_getElem_local _ hj2,
          List.getElem_reverse, List.getElem_reverse]
      simp only [hidx1, hidx2]; exact mul_comm _ _
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hkn)]

theorem isBarkerSequence_reverse {a : List ℤ} (ha : IsBarkerSequence a) :
    IsBarkerSequence a.reverse := by
  refine ⟨fun x hx => ha.1 x (List.mem_reverse.mp hx), fun k hkpos hklen => ?_⟩
  rw [List.length_reverse] at hklen; rw [aperiodicAutocorrelation_reverse]; exact ha.2 k hkpos hklen

private lemma altSignAux_length (j : ℕ) (a : List ℤ) : (altSignAux j a).length = a.length := by
  induction a generalizing j with | nil => rfl | cons _ _ ih => simp [altSignAux, ih]

private lemma altSignAux_getD (j : ℕ) (a : List ℤ) {i : ℕ} (hi : i < a.length) :
    (altSignAux j a).getD i 0 = (-1 : ℤ) ^ (j + i) * a.getD i 0 := by
  induction a generalizing j i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons _ _ ih =>
    cases i with
    | zero => simp [altSignAux]
    | succ i' => simpa [altSignAux, Nat.add_assoc, Nat.add_comm 1 i'] using ih (j + 1) (Nat.lt_of_succ_lt_succ hi)

theorem aperiodicAutocorrelation_altSign (a : List ℤ) (k : ℕ) :
    aperiodicAutocorrelation (altSign a) k = (-1 : ℤ) ^ k * aperiodicAutocorrelation a k := by
  rw [aperiodicAutocorrelation_eq_sum, aperiodicAutocorrelation_eq_sum,
      altSign, altSignAux_length, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [altSignAux_getD 0 a (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le _ _)),
      altSignAux_getD 0 a (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi))]
  simp only [Nat.zero_add, pow_add]
  have hsq : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by rw [← mul_pow]; simp
  calc ((-1 : ℤ) ^ i * a.getD i 0) * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ k * a.getD (i + k) 0)
      = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) * ((-1 : ℤ) ^ k * (a.getD i 0 * a.getD (i + k) 0)) := by ring
    _ = (-1 : ℤ) ^ k * (a.getD i 0 * a.getD (i + k) 0) := by rw [hsq, one_mul]

theorem isBarkerSequence_altSign {a : List ℤ} (ha : IsBarkerSequence a) :
    IsBarkerSequence (altSign a) := by
  refine ⟨fun x hx => ?_, fun k hkpos hklen => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < a.length := by simpa [altSign, altSignAux_length] using hi
    rw [← getD_eq_getElem_local _ hi, altSign, altSignAux_getD 0 a hi']
    have hp : (-1 : ℤ) ^ (0 + i) = 1 ∨ (-1 : ℤ) ^ (0 + i) = -1 :=
      (Nat.even_or_odd (0 + i)).elim (fun h => Or.inl h.neg_one_pow) (fun h => Or.inr h.neg_one_pow)
    exact pm_one_mul hp (pm_one_of_getD ha.1 hi')
  · rw [altSign, altSignAux_length] at hklen
    rw [aperiodicAutocorrelation_altSign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact ha.2 k hkpos hklen

/-! ## Section 3: Parity Law, Periodic Mod-4 Law & Sum-of-Squares Identity -/

private lemma pm_one_sum_modEq_two (n : ℕ) (f : ℕ → ℤ) (hf : ∀ i < n, f i = 1 ∨ f i = -1) :
    (∑ i ∈ Finset.range n, f i) ≡ (n : ℤ) [ZMOD 2] := by
  induction n with
  | zero => simp [Int.ModEq]
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    refine (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)).add ?_
    rcases hf m (Nat.lt_succ_self m) with h | h
    · rw [h]
    · rw [h]; exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩

theorem aperiodicAutocorrelation_modEq_two {a : List ℤ} (ha : ∀ x ∈ a, x = 1 ∨ x = -1) (k : ℕ) :
    aperiodicAutocorrelation a k ≡ ((a.length - k : ℕ) : ℤ) [ZMOD 2] := by
  rw [aperiodicAutocorrelation_eq_sum]
  refine pm_one_sum_modEq_two (a.length - k) _ fun i hi =>
    pm_one_mul (pm_one_of_getD ha (lt_of_lt_of_le hi (Nat.sub_le _ _)))
      (pm_one_of_getD ha (Nat.add_lt_of_lt_sub hi))

theorem aperiodicAutocorrelation_eq_zero_of_even {a : List ℤ} (ha : IsBarkerSequence a)
    {k : ℕ} (hkpos : 0 < k) (hklen : k < a.length) (heven : Even (a.length - k)) :
    aperiodicAutocorrelation a k = 0 := by
  rcases heven with ⟨m, hm⟩
  have h2 : (2 : ℤ) ∣ aperiodicAutocorrelation a k := Int.modEq_zero_iff_dvd.mp
    ((aperiodicAutocorrelation_modEq_two ha.1 k).trans
      (by rw [hm]; push_cast; exact Int.modEq_zero_iff_dvd.mpr ⟨m, by ring⟩))
  rcases h2 with ⟨q, hq⟩
  have hle := abs_le.mp (hq ▸ ha.2 k hkpos hklen)
  have hq0 : q = 0 := by linarith
  simp [hq, hq0]

theorem aperiodicAutocorrelation_abs_eq_one_of_odd {a : List ℤ} (ha : IsBarkerSequence a)
    {k : ℕ} (hkpos : 0 < k) (hklen : k < a.length) (hodd : Odd (a.length - k)) :
    |aperiodicAutocorrelation a k| = 1 := by
  have hmod := aperiodicAutocorrelation_modEq_two ha.1 k
  have hle := abs_le.mp (ha.2 k hkpos hklen)
  rcases hodd with ⟨m, hm⟩
  have hne : aperiodicAutocorrelation a k ≠ 0 := by
    intro h0; rw [h0, hm] at hmod
    rcases Int.modEq_zero_iff_dvd.mp hmod.symm with ⟨q, hq⟩
    push_cast at hq; exact not_two_dvd_one_int (q - m) (by linarith)
  rcases lt_or_ge 0 (aperiodicAutocorrelation a k) with hpos | hnonpos
  · rw [show aperiodicAutocorrelation a k = 1 by linarith]; simp
  · have : aperiodicAutocorrelation a k < 0 := lt_of_le_of_ne hnonpos hne
    rw [show aperiodicAutocorrelation a k = -1 by linarith]; simp

private lemma pm_one_sum_modEq_four_of_prod_eq_one (n : ℕ) (f : ℕ → ℤ)
    (hf : ∀ i < n, f i = 1 ∨ f i = -1) (hprod : ∏ i ∈ Finset.range n, f i = 1) :
    (∑ i ∈ Finset.range n, f i) ≡ (n : ℤ) [ZMOD 4] := by
  suffices h : ∀ m : ℕ, (∀ i < m, f i = 1 ∨ f i = -1) →
      (∏ i ∈ Finset.range m, f i = 1 → (∑ i ∈ Finset.range m, f i) ≡ (m : ℤ) [ZMOD 4]) ∧
      (∏ i ∈ Finset.range m, f i = -1 → (∑ i ∈ Finset.range m, f i) ≡ (m : ℤ) - 2 [ZMOD 4]) by
    exact (h n hf).1 hprod
  intro m
  induction m with
  | zero => exact fun _ => ⟨fun _ => by simp [Int.ModEq], fun h => by simp at h⟩
  | succ r ih =>
    intro hfr
    have hr := ih fun i hi => hfr i (Nat.lt_succ_of_lt hi)
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    refine ⟨fun hp => ?_, fun hp => ?_⟩ <;> rcases hfr r (Nat.lt_succ_self r) with h1 | h1
    · rw [h1, mul_one] at hp; rw [h1]; exact (hr.1 hp).add_right 1
    · rw [h1] at hp; rw [h1]
      exact ((hr.2 (by linarith)).add_right (-1)).trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
    · rw [h1, mul_one] at hp; rw [h1]
      have hsub := (hr.2 hp).add_right 1
      rwa [show ((r : ℤ) - 2) + 1 = ((r : ℤ) + 1) - 2 by ring] at hsub
    · rw [h1] at hp; rw [h1]
      have hsub := (hr.1 (by linarith)).add_right (-1)
      rwa [show (r : ℤ) + (-1) = ((r : ℤ) + 1) - 2 by ring] at hsub

private lemma periodicAutocorrelation_eq_cyclic_sum {a : List ℤ} {k : ℕ} (hk : k ≤ a.length) :
    periodicAutocorrelation a k =
      ∑ i ∈ Finset.range a.length, a.getD i 0 * a.getD ((i + k) % a.length) 0 := by
  unfold periodicAutocorrelation
  rw [aperiodicAutocorrelation_eq_sum, aperiodicAutocorrelation_eq_sum, Nat.sub_sub_self hk]
  have hsplit : Finset.range a.length =
      Finset.range (a.length - k) ∪ Finset.Ico (a.length - k) a.length := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    exact ⟨fun hi => (lt_or_ge i (a.length - k)).elim Or.inl (fun h => Or.inr ⟨h, hi⟩),
      fun h => h.elim (fun h1 => lt_of_lt_of_le h1 (Nat.sub_le _ _)) And.right⟩
  have hdisj : Disjoint (Finset.range (a.length - k)) (Finset.Ico (a.length - k) a.length) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge (Finset.mem_Ico.mp h2).1 (Finset.mem_range.mp h1)
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hi))]
  · refine Finset.sum_bij (fun j _ => j + (a.length - k)) ?_ (fun _ _ _ _ h => Nat.add_right_cancel h) ?_ ?_
    · intro j hj
      exact Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _,
        by have := Nat.add_lt_add_right (Finset.mem_range.mp hj) (a.length - k); rwa [Nat.add_sub_of_le hk] at this⟩
    · intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
      exact ⟨i - (a.length - k), Finset.mem_range.mpr
        (by have := Nat.sub_lt_sub_right hlo hhi; rwa [Nat.sub_sub_self hk] at this),
        Nat.sub_add_cancel hlo⟩
    · intro j hj
      rw [show (j + (a.length - k) + k) % a.length = j by
        rw [Nat.add_assoc, Nat.sub_add_cancel hk, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hk), mul_comm]

private lemma cyclic_prod_eq_one {a : List ℤ} (ha : ∀ x ∈ a, x = 1 ∨ x = -1)
    {k : ℕ} (hk : k ≤ a.length) :
    ∏ i ∈ Finset.range a.length, (a.getD i 0 * a.getD ((i + k) % a.length) 0) = 1 := by
  rw [Finset.prod_mul_distrib]
  have hshift :
      ∏ i ∈ Finset.range a.length, a.getD ((i + k) % a.length) 0 =
        ∏ i ∈ Finset.range a.length, a.getD i 0 := by
    refine Finset.prod_bij (fun i _ => (i + k) % a.length) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      exact Finset.mem_range.mpr (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.mp hi)))
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_range.mp hi₁; have h2 := Finset.mem_range.mp hi₂
      have hm : ∀ i < a.length,
          (i + k) % a.length = if i + k < a.length then i + k else i + k - a.length := fun i hi => by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have hge := Nat.le_of_not_lt h
          have hlt := Nat.sub_lt_left_of_lt_add hge
            (lt_of_lt_of_le (Nat.add_lt_add_right hi k) (Nat.add_le_add_left hk a.length))
          rw [← Nat.mod_eq_of_lt hlt, Nat.mod_eq_sub_mod hge]
      rw [hm i₁ h1, hm i₂ h2] at heq
      split_ifs at heq with c1 c2 c2
      · exact Nat.add_right_cancel heq
      · have := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt c2) (Nat.add_lt_add_right h2 k); linarith
      · have := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt c1) (Nat.add_lt_add_right h1 k); linarith
      · have hadd : (i₁ + k - a.length) + a.length = (i₂ + k - a.length) + a.length := by rw [heq]
        rw [Nat.sub_add_cancel (Nat.le_of_not_lt c1),
            Nat.sub_add_cancel (Nat.le_of_not_lt c2)] at hadd
        exact Nat.add_right_cancel hadd
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      by_cases hjk : k ≤ j
      · exact ⟨j - k, Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) hj'),
          by rw [Nat.sub_add_cancel hjk, Nat.mod_eq_of_lt hj']⟩
      · have hmem : j + (a.length - k) < a.length := by
          have := Nat.add_lt_add_right (Nat.lt_of_not_le hjk) (a.length - k)
          rwa [Nat.add_sub_of_le hk] at this
        exact ⟨j + (a.length - k), Finset.mem_range.mpr hmem,
          by rw [Nat.add_assoc, Nat.sub_add_cancel hk, Nat.add_mod_right, Nat.mod_eq_of_lt hj']⟩
  rw [hshift, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i hi => pm_one_sq (pm_one_of_getD ha (Finset.mem_range.mp hi))

theorem periodicAutocorrelation_modEq_four {a : List ℤ} (ha : ∀ x ∈ a, x = 1 ∨ x = -1)
    {k : ℕ} (hk : k ≤ a.length) :
    periodicAutocorrelation a k ≡ (a.length : ℤ) [ZMOD 4] := by
  rw [periodicAutocorrelation_eq_cyclic_sum hk]
  exact pm_one_sum_modEq_four_of_prod_eq_one a.length _
    (fun i hi => pm_one_mul (pm_one_of_getD ha hi)
      (pm_one_of_getD ha (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i) hi))))
    (cyclic_prod_eq_one ha hk)

theorem sum_sq_eq_length_add_sum_periodic {a : List ℤ} (ha : ∀ x ∈ a, x = 1 ∨ x = -1) :
    a.sum ^ 2 = (a.length : ℤ) + ∑ k ∈ Finset.Ico 1 a.length, periodicAutocorrelation a k := by
  have hdouble :
      a.sum ^ 2 = (a.length : ℤ) +
        2 * ∑ k ∈ Finset.Ico 1 a.length, aperiodicAutocorrelation a k := by
    rw [sq, list_sum_eq_finset_sum, Finset.sum_mul_sum]
    have hdiag :
        ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range a.length, a.getD i 0 * a.getD j 0 =
          ∑ i ∈ Finset.range a.length, a.getD i 0 * a.getD i 0 +
          ∑ i ∈ Finset.range a.length, ∑ j ∈ (Finset.range a.length).filter (fun j => i < j),
            a.getD i 0 * a.getD j 0 +
          ∑ i ∈ Finset.range a.length, ∑ j ∈ (Finset.range a.length).filter (fun j => j < i),
            a.getD i 0 * a.getD j 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpart : Finset.range a.length =
          ({i} ∪ (Finset.range a.length).filter (fun j => i < j)) ∪
            (Finset.range a.length).filter (fun j => j < i) := by
        ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hj; rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact Or.inl (Or.inr ⟨hj, hlt⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hj, hgt⟩
        · rintro ((rfl | ⟨hj, _⟩) | ⟨hj, _⟩)
          · exact Finset.mem_range.mp hi
          · exact hj
          · exact hj
      have hd1 : Disjoint ({i} : Finset ℕ) ((Finset.range a.length).filter (fun j => i < j)) := by
        rw [Finset.disjoint_singleton_left]; simp
      have hd2 : Disjoint ({i} ∪ (Finset.range a.length).filter (fun j => i < j))
          ((Finset.range a.length).filter (fun j => j < i)) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 =>
          (Finset.mem_union.mp hj1).elim
            (fun h1 => lt_irrefl _ (Finset.mem_singleton.mp h1 ▸ (Finset.mem_filter.mp hj2).2))
            (fun h1 => lt_asymm (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp h1).2)
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hdiag_val : ∑ i ∈ Finset.range a.length, a.getD i 0 * a.getD i 0 = (a.length : ℤ) := by
      rw [Finset.sum_congr rfl fun i hi => pm_one_sq (pm_one_of_getD ha (Finset.mem_range.mp hi)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hupper :
        ∑ i ∈ Finset.range a.length, ∑ j ∈ (Finset.range a.length).filter (fun j => i < j),
          a.getD i 0 * a.getD j 0 =
        ∑ k ∈ Finset.Ico 1 a.length, aperiodicAutocorrelation a k := by
      simp_rw [aperiodicAutocorrelation_eq_sum]
      rw [← Finset.sum_sigma (s := Finset.range a.length)
            (t := fun i => (Finset.range a.length).filter (fun j => i < j))
            (f := fun p => a.getD p.1 0 * a.getD p.2 0),
          ← Finset.sum_sigma (s := Finset.Ico 1 a.length)
            (t := fun k => Finset.range (a.length - k))
            (f := fun p => a.getD p.2 0 * a.getD (p.2 + p.1) 0)]
      refine Finset.sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico] at hp ⊢
        exact ⟨⟨Nat.sub_pos_of_lt hp.2.2, lt_of_le_of_lt (Nat.sub_le _ _) hp.2.1⟩,
          Nat.lt_sub_of_add_lt (by rw [Nat.add_sub_of_le (Nat.le_of_lt hp.2.2)]; exact hp.2.1)⟩
      · rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hsub, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp₁ hp₂
        have hj : j₁ = j₂ := by
          have := congrArg (· + i₁) hsub
          rwa [Nat.sub_add_cancel (Nat.le_of_lt hp₁.2.2),
               Nat.sub_add_cancel (Nat.le_of_lt hp₂.2.2)] at this
        subst hj; rfl
      · rintro ⟨k, i⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range, Finset.mem_filter] at hp ⊢
        exact ⟨⟨i, i + k⟩,
          ⟨lt_of_lt_of_le hp.2 (Nat.sub_le _ _), Nat.add_lt_of_lt_sub hp.2,
           Nat.lt_add_of_pos_right hp.1.1⟩, by simp⟩
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
        simp only [Nat.add_sub_of_le (Nat.le_of_lt hp.2.2)]
    have hlower :
        ∑ i ∈ Finset.range a.length, ∑ j ∈ (Finset.range a.length).filter (fun j => j < i),
          a.getD i 0 * a.getD j 0 =
        ∑ i ∈ Finset.range a.length, ∑ j ∈ (Finset.range a.length).filter (fun j => i < j),
          a.getD i 0 * a.getD j 0 := by
      rw [← Finset.sum_sigma (s := Finset.range a.length)
            (t := fun i => (Finset.range a.length).filter (fun j => j < i))
            (f := fun p => a.getD p.1 0 * a.getD p.2 0),
          ← Finset.sum_sigma (s := Finset.range a.length)
            (t := fun i => (Finset.range a.length).filter (fun j => i < j))
            (f := fun p => a.getD p.1 0 * a.getD p.2 0)]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => mul_comm _ _)
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2⟩
      · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
      · rintro ⟨j, i⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp ⊢
        exact ⟨⟨i, j⟩, ⟨hp.2.1, hp.1, hp.2.2⟩, rfl⟩
    rw [hdiag, hdiag_val, hlower, hupper]; ring
  rw [hdouble]; congr 1
  simp only [periodicAutocorrelation, Finset.sum_add_distrib]
  have hrev :
      ∑ k ∈ Finset.Ico 1 a.length, aperiodicAutocorrelation a (a.length - k) =
        ∑ k ∈ Finset.Ico 1 a.length, aperiodicAutocorrelation a k := by
    refine Finset.sum_bij (fun k _ => a.length - k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
      exact Finset.mem_Ico.mpr ⟨Nat.sub_pos_of_lt hkn,
        Nat.sub_lt (lt_of_lt_of_le hk1 (Nat.le_of_lt hkn)) hk1⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have := congrArg (a.length - ·) heq
      rwa [Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_Ico.mp hk₁).2),
           Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_Ico.mp hk₂).2)] at this
    · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hj1, hjn⟩
      exact ⟨a.length - j, Finset.mem_Ico.mpr
        ⟨Nat.sub_pos_of_lt hjn, Nat.sub_lt (lt_of_lt_of_le hj1 (Nat.le_of_lt hjn)) hj1⟩,
        Nat.sub_sub_self (Nat.le_of_lt hjn)⟩
  rw [hrev]; ring

/-! ## Section 4: Even-Length Perfect-Square Characterization -/

theorem barker_even_dvd_four {a : List ℤ} (ha : IsBarkerSequence a)
    (heven : Even a.length) (hgt : 2 < a.length) : 4 ∣ a.length := by
  rcases heven with ⟨m, hm⟩
  have hev1 : Even (a.length - 2) := ⟨m - 1, by
    have hm1 : 1 ≤ m := by linarith
    have hm2 : 2 ≤ m + m := by linarith
    rw [hm]; zify [hm1, hm2]; ring⟩
  have hev2 : Even (a.length - (a.length - 2)) := by
    rw [Nat.sub_sub_self (Nat.le_of_lt hgt)]; exact ⟨1, rfl⟩
  have hR : periodicAutocorrelation a 2 = 0 := by
    unfold periodicAutocorrelation
    rw [aperiodicAutocorrelation_eq_zero_of_even ha (by norm_num) hgt hev1,
        aperiodicAutocorrelation_eq_zero_of_even ha (Nat.sub_pos_of_lt hgt)
          (Nat.sub_lt (lt_trans (by norm_num) hgt) (by norm_num)) hev2]
    ring
  have hmod := periodicAutocorrelation_modEq_four ha.1 (Nat.le_of_lt hgt)
  rw [hR] at hmod
  exact Int.ofNat_dvd.mp (Int.modEq_zero_iff_dvd.mp hmod.symm)

theorem barker_even_periodic_eq_zero {a : List ℤ} (ha : IsBarkerSequence a)
    (heven : Even a.length) (hgt : 2 < a.length) {k : ℕ} (hkpos : 0 < k) (hklen : k < a.length) :
    periodicAutocorrelation a k = 0 := by
  have h4 := barker_even_dvd_four ha heven hgt
  rcases Int.modEq_zero_iff_dvd.mp ((periodicAutocorrelation_modEq_four ha.1 (Nat.le_of_lt hklen)).trans
    (Int.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mpr h4))) with ⟨q, hq⟩
  have habs : |periodicAutocorrelation a k| ≤ 2 := by
    unfold periodicAutocorrelation
    have h2 := ha.2 (a.length - k) (Nat.sub_pos_of_lt hklen)
      (Nat.sub_lt (lt_of_lt_of_le hkpos (Nat.le_of_lt hklen)) hkpos)
    linarith [abs_add_le (aperiodicAutocorrelation a k) (aperiodicAutocorrelation a (a.length - k)),
              ha.2 k hkpos hklen]
  have hle := abs_le.mp (hq ▸ habs)
  have hq0 : q = 0 := by linarith
  simp [hq, hq0]

theorem barker_even_sum_sq_eq_length {a : List ℤ} (ha : IsBarkerSequence a)
    (heven : Even a.length) (hgt : 2 < a.length) : a.sum ^ 2 = (a.length : ℤ) := by
  rw [sum_sq_eq_length_add_sum_periodic ha.1,
      Finset.sum_eq_zero fun k hk => barker_even_periodic_eq_zero ha heven hgt
        (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2, add_zero]

/-- **Even-Length Perfect-Square Theorem:** Every even Barker sequence of length `n > 2`
satisfies `n = 4 * m ^ 2`. -/
theorem barker_even_length_eq_four_mul_sq {a : List ℤ} (ha : IsBarkerSequence a)
    (heven : Even a.length) (hgt : 2 < a.length) : ∃ m : ℕ, a.length = 4 * m ^ 2 := by
  have hsq := barker_even_sum_sq_eq_length ha heven hgt
  rcases barker_even_dvd_four ha heven hgt with ⟨r, hr⟩
  rcases two_dvd_of_two_dvd_sq ⟨2 * r, by rw [hsq, hr]; push_cast; ring⟩ with ⟨q, hq⟩
  refine ⟨q.natAbs, Int.ofNat.inj ?_⟩
  have hcast : ((a.length : ℕ) : ℤ) = ((4 * q.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [← hsq, hq]; push_cast; rw [sq_abs]; ring
  exact hcast

/-! ## Section 5: Odd-Length Laws & Turyn–Storer Symmetry Theorem -/

theorem barker_odd_periodic_eq {a : List ℤ} (ha : IsBarkerSequence a)
    (hodd : Odd a.length) {k : ℕ} (hkpos : 0 < k) (hklen : k < a.length) :
    periodicAutocorrelation a k = (-1 : ℤ) ^ ((a.length - 1) / 2) := by
  have hmod := periodicAutocorrelation_modEq_four ha.1 (Nat.le_of_lt hklen)
  have hsub_pos : 0 < a.length - k := Nat.sub_pos_of_lt hklen
  have hsub_lt : a.length - k < a.length := Nat.sub_lt (lt_of_lt_of_le hkpos (Nat.le_of_lt hklen)) hkpos
  have habs1 : |periodicAutocorrelation a k| = 1 := by
    unfold periodicAutocorrelation
    rcases Nat.even_or_odd k with hk_ev | hk_od
    · have h1 : Odd (a.length - k) := by
        rcases hodd with ⟨m, hm⟩; rcases hk_ev with ⟨r, hr⟩
        refine ⟨m - r, ?_⟩; have hrm : r ≤ m := by linarith
        zify [Nat.le_of_lt hklen, hrm]; rw [hm, hr]; push_cast; ring
      rw [aperiodicAutocorrelation_eq_zero_of_even ha hsub_pos hsub_lt
            (by rw [Nat.sub_sub_self (Nat.le_of_lt hklen)]; exact hk_ev), add_zero]
      exact aperiodicAutocorrelation_abs_eq_one_of_odd ha hkpos hklen h1
    · have h1 : Even (a.length - k) := by
        rcases hodd with ⟨m, hm⟩; rcases hk_od with ⟨r, hr⟩
        refine ⟨m - r, ?_⟩; have hrm : r ≤ m := by linarith
        zify [Nat.le_of_lt hklen, hrm]; rw [hm, hr]; push_cast; ring
      rw [aperiodicAutocorrelation_eq_zero_of_even ha hkpos hklen h1, zero_add]
      exact aperiodicAutocorrelation_abs_eq_one_of_odd ha hsub_pos hsub_lt
        (by rw [Nat.sub_sub_self (Nat.le_of_lt hklen)]; exact hk_od)
  rcases hodd with ⟨m, hm⟩
  rw [show (a.length - 1) / 2 = m by rw [hm, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]]
  have hR_pm := eq_or_eq_neg_of_abs_eq habs1
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [Even.neg_one_pow ⟨r, hr⟩]
    refine hR_pm.resolve_right fun h1 => ?_
    rw [h1, hm, hr] at hmod
    rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩; push_cast at hq
    exact not_four_dvd_two_int (-(q + r)) (by linarith)
  · rw [Odd.neg_one_pow ⟨r, hr⟩]
    refine hR_pm.resolve_left fun h1 => ?_
    rw [h1, hm, hr] at hmod
    rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩; push_cast at hq
    exact not_four_dvd_two_int (-(q + r)) (by linarith)

theorem barker_odd_aperiodic_of_even {a : List ℤ} (ha : IsBarkerSequence a)
    (hodd : Odd a.length) {k : ℕ} (hkpos : 0 < k) (hklen : k < a.length) (hkeven : Even k) :
    aperiodicAutocorrelation a k = (-1 : ℤ) ^ ((a.length - 1) / 2) := by
  have hR := barker_odd_periodic_eq ha hodd hkpos hklen
  unfold periodicAutocorrelation at hR
  rwa [aperiodicAutocorrelation_eq_zero_of_even ha (Nat.sub_pos_of_lt hklen)
        (Nat.sub_lt (lt_of_lt_of_le hkpos (Nat.le_of_lt hklen)) hkpos)
        (by rw [Nat.sub_sub_self (Nat.le_of_lt hklen)]; exact hkeven), add_zero] at hR

theorem barker_odd_aperiodic_of_odd {a : List ℤ} (ha : IsBarkerSequence a)
    (hodd : Odd a.length) {k : ℕ} (hkpos : 0 < k) (hklen : k < a.length) (hkodd : Odd k) :
    aperiodicAutocorrelation a k = 0 := by
  refine aperiodicAutocorrelation_eq_zero_of_even ha hkpos hklen ?_
  rcases hodd with ⟨m, hm⟩; rcases hkodd with ⟨r, hr⟩
  refine ⟨m - r, ?_⟩; have hrm : r ≤ m := by linarith
  zify [Nat.le_of_lt hklen, hrm]; rw [hm, hr]; push_cast; ring

theorem barker_odd_mod4_one_sum_sq {a : List ℤ} (ha : IsBarkerSequence a)
    (hmod : a.length % 4 = 1) : a.sum ^ 2 = 2 * (a.length : ℤ) - 1 := by
  have hdiv := Nat.div_add_mod a.length 4
  have hodd : Odd a.length := ⟨2 * (a.length / 4), by linarith⟩
  have hsub : a.length - 1 = 4 * (a.length / 4) := Nat.sub_eq_of_eq_add (by linarith)
  have hev_half : Even ((a.length - 1) / 2) := ⟨a.length / 4, by
    rw [hsub, show 4 * (a.length / 4) = 2 * (2 * (a.length / 4)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]; ring⟩
  rw [sum_sq_eq_length_add_sum_periodic ha.1,
      Finset.sum_congr rfl fun k hk =>
        barker_odd_periodic_eq ha hodd (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hev_half.neg_one_pow, mul_one]
  have hpos : 1 ≤ a.length := by linarith
  zify [hpos]; ring

theorem barker_odd_mod4_three_sum_sq {a : List ℤ} (ha : IsBarkerSequence a)
    (hmod : a.length % 4 = 3) : a.sum ^ 2 = 1 := by
  have hdiv := Nat.div_add_mod a.length 4
  have hodd : Odd a.length := ⟨2 * (a.length / 4) + 1, by linarith⟩
  have hsub : a.length - 1 = 2 * (2 * (a.length / 4) + 1) := Nat.sub_eq_of_eq_add (by linarith)
  have hodd_half : Odd ((a.length - 1) / 2) := ⟨a.length / 4, by
    rw [hsub, Nat.mul_div_cancel_left _ (by norm_num)]⟩
  rw [sum_sq_eq_length_add_sum_periodic ha.1,
      Finset.sum_congr rfl fun k hk =>
        barker_odd_periodic_eq ha hodd (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hodd_half.neg_one_pow]
  have hpos : 1 ≤ a.length := by linarith
  zify [hpos]; ring

/-- **Turyn–Storer Symmetry Theorem (1961):**
For every odd-length Barker sequence `a` and every `i < a.length`,
`a[i] * a[n - 1 - i] = (-1)^((n - 1)/2 + i)`. -/
theorem turyn_storer_symmetry {a : List ℤ} (ha : IsBarkerSequence a) (hodd : Odd a.length) :
    ∀ i < a.length, a.getD i 0 * a.getD (a.length - 1 - i) 0 =
      (-1 : ℤ) ^ ((a.length - 1) / 2 + i) := by
  set n := a.length
  set ε : ℤ := (-1 : ℤ) ^ ((n - 1) / 2)
  have hε_pm : ε = 1 ∨ ε = -1 :=
    (Nat.even_or_odd ((n - 1) / 2)).elim (fun h => Or.inl h.neg_one_pow) (fun h => Or.inr h.neg_one_pow)
  have hε_sq : ε * ε = 1 := pm_one_sq hε_pm
  have hn_pos : 0 < n := by rcases hodd with ⟨m, hm⟩; linarith
  have hbase : a.getD 0 0 * a.getD (n - 1) 0 = ε := by
    by_cases hn1 : n = 1
    · have h0 : n - 1 = 0 := by rw [hn1]
      rw [h0, show ε = 1 by simp [ε, h0]]; exact pm_one_sq (pm_one_of_getD ha.1 hn_pos)
    · have hC := barker_odd_aperiodic_of_even ha hodd
        (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hn_pos (Ne.symm hn1)))
        (Nat.sub_lt hn_pos Nat.zero_lt_one)
        (by rcases hodd with ⟨m, hm⟩; exact ⟨m, Nat.sub_eq_of_eq_add (by linarith)⟩)
      rw [aperiodicAutocorrelation_eq_sum, show a.length - (n - 1) = 1 from Nat.sub_sub_self hn_pos,
          Finset.sum_range_one, zero_add] at hC
      exact hC
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdn
    by_cases hd0 : d = 0
    · subst hd0; simpa [ε] using hbase
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    by_cases hdmax : d = n - 1
    · subst hdmax
      have hev : Even (n - 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, Nat.sub_eq_of_eq_add (by linarith)⟩
      rw [Nat.sub_self, mul_comm, hbase, pow_add, hev.neg_one_pow, mul_one]
    have hlt_sub : d < n - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hdn) hdmax
    set k := n - 1 - d with hk_def
    have hkpos : 0 < k := Nat.sub_pos_of_lt hlt_sub
    have hklt : k < n := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn_pos Nat.zero_lt_one)
    have hnk : n - k = d + 1 := by
      have hkle : n - 1 - d ≤ n := le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
      rw [hk_def]; zify [hkle, hn_pos, Nat.le_sub_one_of_lt hdn]; ring
    let t : ℕ → ℤ := fun j => a.getD j 0 * a.getD (j + k) 0
    have ht_pm : ∀ j ≤ d, t j = 1 ∨ t j = -1 := fun j hj =>
      pm_one_mul (pm_one_of_getD ha.1 (lt_of_le_of_lt hj hdn))
        (pm_one_of_getD ha.1 (lt_of_le_of_lt
          (by have := Nat.add_sub_of_le (Nat.le_sub_one_of_lt hdn); linarith : j + k ≤ n - 1)
          (Nat.sub_lt hn_pos Nat.zero_lt_one)))
    have hpair : ∀ j, 1 ≤ j → j < d → t j * t (d - j) = (-1 : ℤ) ^ d := by
      intro j hj1 hjd
      have hdj_lt : d - j < d := Nat.sub_lt hd_pos hj1
      have hidx1 : j + k = n - 1 - (d - j) := by
        have : d - j ≤ n - 1 := le_trans (Nat.sub_le _ _) (Nat.le_sub_one_of_lt hdn)
        rw [hk_def]; zify [Nat.le_of_lt hdn, Nat.le_of_lt hjd, Nat.le_sub_one_of_lt hdn, hn_pos, this]; ring
      have hidx2 : (d - j) + k = n - 1 - j := by
        have : j ≤ n - 1 := Nat.le_sub_one_of_lt (lt_trans hjd hdn)
        rw [hk_def]; zify [Nat.le_of_lt hdn, Nat.le_of_lt hjd, Nat.le_sub_one_of_lt hdn, hn_pos, this]; ring
      calc t j * t (d - j)
          = (a.getD j 0 * a.getD (n - 1 - j) 0) * (a.getD (d - j) 0 * a.getD (n - 1 - (d - j)) 0) := by
              simp only [t, hidx1, hidx2]; ring
        _ = (-1 : ℤ) ^ ((n - 1) / 2 + j) * (-1 : ℤ) ^ ((n - 1) / 2 + (d - j)) := by
              rw [ih j hjd (lt_trans hjd hdn), ih (d - j) hdj_lt (lt_trans hdj_lt hdn)]
        _ = (ε * ε) * (-1 : ℤ) ^ (j + (d - j)) := by simp only [ε, pow_add]; ring
        _ = (-1 : ℤ) ^ d := by rw [hε_sq, one_mul, Nat.add_sub_of_le (Nat.le_of_lt hjd)]
    have hsum_split : aperiodicAutocorrelation a k = t 0 + t d + ∑ j ∈ Finset.Ico 1 d, t j := by
      rw [aperiodicAutocorrelation_eq_sum, hnk, Finset.sum_range_succ]
      have hsplit1 : Finset.range d = {0} ∪ Finset.Ico 1 d := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        exact ⟨fun hj => match j, hj with | 0, _ => Or.inl rfl | _ + 1, h => Or.inr ⟨Nat.succ_pos _, h⟩,
               fun h => h.elim (fun h0 => h0 ▸ hd_pos) And.right⟩
      rw [hsplit1, Finset.sum_union (Finset.disjoint_singleton_left.mpr (by simp)), Finset.sum_singleton]
      simp only [t]; ring
    have hlink : a.getD d 0 * a.getD (n - 1 - d) 0 = ε * (t 0 * t d) := by
      have ha0 := pm_one_sq (pm_one_of_getD ha.1 hn_pos)
      have han := pm_one_sq (pm_one_of_getD ha.1 (Nat.sub_lt hn_pos Nat.zero_lt_one))
      have hdk : d + k = n - 1 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt hdn)
      calc a.getD d 0 * a.getD (n - 1 - d) 0
          = (a.getD 0 0 * a.getD 0 0) * (a.getD (n - 1) 0 * a.getD (n - 1) 0) *
              (a.getD d 0 * a.getD k 0) := by rw [ha0, han, one_mul, one_mul]
        _ = (a.getD 0 0 * a.getD (n - 1) 0) *
              ((a.getD 0 0 * a.getD (0 + k) 0) * (a.getD d 0 * a.getD (d + k) 0)) := by
                rw [zero_add, hdk]; ring
        _ = ε * (t 0 * t d) := by rw [hbase]
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hkeven : Even k := by
        rcases hodd with ⟨m, hm⟩; refine ⟨m - r, ?_⟩
        have hrm : r ≤ m := by linarith
        rw [hk_def]; zify [Nat.le_sub_one_of_lt hdn, hn_pos, hrm]; rw [hm, hr]; push_cast; ring
      have hCk := barker_odd_aperiodic_of_even ha hodd hkpos hklt hkeven
      have hr_pos : 0 < r := by linarith
      have hmid_split : ∑ j ∈ Finset.Ico 1 d, t j = t r + 2 * ∑ j ∈ Finset.Ico 1 r, t j := by
        have hset : Finset.Ico 1 d = ({r} ∪ Finset.Ico 1 r) ∪ Finset.Ico (r + 1) d := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hj1, hjd⟩; rcases lt_trichotomy j r with hlt | rfl | hgt
            · exact Or.inl (Or.inr ⟨hj1, hlt⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hgt, hjd⟩
          · rintro ((rfl | ⟨hj1, hjr⟩) | ⟨hjr, hjd⟩) <;> exact ⟨by linarith, by linarith⟩
        have hd1 : Disjoint ({r} : Finset ℕ) (Finset.Ico 1 r) := Finset.disjoint_singleton_left.mpr (by simp)
        have hd2 : Disjoint ({r} ∪ Finset.Ico 1 r) (Finset.Ico (r + 1) d) :=
          Finset.disjoint_left.mpr fun j hj1 hj2 =>
            (Finset.mem_union.mp hj1).elim
              (fun h1 => by rw [Finset.mem_singleton.mp h1] at hj2; linarith [(Finset.mem_Ico.mp hj2).1])
              (fun h1 => by linarith [(Finset.mem_Ico.mp h1).2, (Finset.mem_Ico.mp hj2).1])
        rw [hset, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        have hmirror : ∑ j ∈ Finset.Ico (r + 1) d, t j = ∑ j ∈ Finset.Ico 1 r, t j := by
          refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
          · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
            exact Finset.mem_Ico.mpr ⟨Nat.sub_pos_of_lt hhi, by zify [Nat.le_of_lt hhi]; linarith⟩
          · intro j₁ hj₁ j₂ hj₂ heq
            have := congrArg (d - ·) heq
            rwa [Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_Ico.mp hj₁).2),
                 Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_Ico.mp hj₂).2)] at this
          · intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
            have hi_le : i ≤ d := by linarith
            exact ⟨d - i, Finset.mem_Ico.mpr ⟨by zify [hi_le]; linarith, Nat.sub_lt hd_pos hlo⟩,
              Nat.sub_sub_self hi_le⟩
          · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
            have hprod := hpair j (by linarith) hhi
            rw [Even.neg_one_pow ⟨r, hr⟩] at hprod
            calc t j = (t j * t (d - j)) * t (d - j) := by
                  rw [mul_assoc, pm_one_sq (ht_pm (d - j) (Nat.sub_le _ _)), mul_one]
              _ = t (d - j) := by rw [hprod, one_mul]
        rw [hmirror]; ring
      have htr : t r = (-1 : ℤ) ^ r * ε := by
        have hr_lt : r < d := by linarith
        have hidx : r + k = n - 1 - r := by
          have : r ≤ n - 1 := Nat.le_sub_one_of_lt (lt_trans hr_lt hdn)
          rw [hk_def]; zify [Nat.le_of_lt hdn, Nat.le_sub_one_of_lt hdn, hn_pos, this]; linarith
        rw [show t r = a.getD r 0 * a.getD (n - 1 - r) 0 by simp only [t, hidx],
            ih r hr_lt (lt_trans hr_lt hdn), pow_add]; simp only [ε, mul_comm]
      have hsum_mod4 : (2 * ∑ j ∈ Finset.Ico 1 r, t j) ≡ 2 * ((r - 1 : ℕ) : ℤ) [ZMOD 4] := by
        have haux : ∀ s : Finset ℕ, (∀ j ∈ s, t j ≡ 1 [ZMOD 2]) →
            (∑ j ∈ s, t j) ≡ (s.card : ℤ) [ZMOD 2] := fun s =>
          Finset.induction (fun _ => by simp [Int.ModEq]) (fun x s hx ihs hs => by
            rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
            simpa [add_comm] using (hs x (Finset.mem_insert_self x s)).add
              (ihs fun y hy => hs y (Finset.mem_insert_of_mem hy))) s
        have hmod2 : (∑ j ∈ Finset.Ico 1 r, t j) ≡ ((r - 1 : ℕ) : ℤ) [ZMOD 2] := by
          simpa [Nat.card_Ico] using haux (Finset.Ico 1 r) fun j hj => by
            rcases ht_pm j (by linarith [(Finset.mem_Ico.mp hj).2]) with h | h
            · rw [h]
            · rw [h]; exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
        rcases Int.modEq_iff_dvd.mp hmod2 with ⟨q, hq⟩
        exact Int.modEq_iff_dvd.mpr ⟨q, by linarith⟩
      have hne0 : t 0 + t d ≠ 0 := by
        intro h0
        have heq_sum : 2 * ∑ j ∈ Finset.Ico 1 r, t j = ε - (-1 : ℤ) ^ r * ε := by
          rw [hCk, hmid_split, htr] at hsum_split; linarith
        rw [heq_sum] at hsum_mod4
        rcases Int.modEq_iff_dvd.mp hsum_mod4 with ⟨q, hq⟩
        rcases Nat.even_or_odd r with ⟨u, hu⟩ | ⟨u, hu⟩
        · rw [Even.neg_one_pow ⟨u, hu⟩] at hq
          rw [show ((r - 1 : ℕ) : ℤ) = 2 * (u : ℤ) - 1 by zify [hr_pos]; rw [hu]; push_cast; ring] at hq
          exact not_four_dvd_two_int (u - q) (by linarith)
        · rw [Odd.neg_one_pow ⟨u, hu⟩] at hq
          rw [show ((r - 1 : ℕ) : ℤ) = 2 * (u : ℤ) by zify [hr_pos]; rw [hu]; push_cast; ring] at hq
          rcases hε_pm with h1 | h1
          · rw [h1] at hq; exact not_four_dvd_two_int (u - q) (by linarith)
          · rw [h1] at hq; exact not_four_dvd_two_int (q - u) (by linarith)
      have ht0td : t 0 * t d = 1 := by
        rcases ht_pm 0 (Nat.zero_le d) with h0 | h0 <;> rcases ht_pm d (le_refl d) with hd1 | hd1
        · rw [h0, hd1]; ring
        · exfalso; exact hne0 (by rw [h0, hd1]; ring)
        · exfalso; exact hne0 (by rw [h0, hd1]; ring)
        · rw [h0, hd1]; ring
      rw [hlink, ht0td, mul_one, pow_add, Even.neg_one_pow ⟨r, hr⟩, mul_one]
    · have hkodd : Odd k := by
        rcases hodd with ⟨m, hm⟩; refine ⟨m - r - 1, ?_⟩
        have hrm : r ≤ m := by linarith
        have hm1 : 1 ≤ m - r := Nat.sub_pos_of_lt (by linarith)
        rw [hk_def]; zify [Nat.le_sub_one_of_lt hdn, hn_pos, hrm, hm1]; rw [hm, hr]; push_cast; ring
      have hCk := barker_odd_aperiodic_of_odd ha hodd hkpos hklt hkodd
      have hmid_zero : ∑ j ∈ Finset.Ico 1 d, t j = 0 := by
        have hneg : ∑ j ∈ Finset.Ico 1 d, t j = - ∑ j ∈ Finset.Ico 1 d, t j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
          · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
            exact Finset.mem_Ico.mpr ⟨Nat.sub_pos_of_lt hhi, Nat.sub_lt hd_pos hlo⟩
          · intro j₁ hj₁ j₂ hj₂ heq
            have := congrArg (d - ·) heq
            rwa [Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_Ico.mp hj₁).2),
                 Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_Ico.mp hj₂).2)] at this
          · intro i hi; rcases Finset.mem_Ico.mp hi with ⟨hlo, hhi⟩
            exact ⟨d - i, Finset.mem_Ico.mpr ⟨Nat.sub_pos_of_lt hhi, Nat.sub_lt hd_pos hlo⟩,
              Nat.sub_sub_self (Nat.le_of_lt hhi)⟩
          · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
            have hprod := hpair j hlo hhi
            rw [Odd.neg_one_pow ⟨r, hr⟩] at hprod
            calc t j = (t j * t (d - j)) * t (d - j) := by
                  rw [mul_assoc, pm_one_sq (ht_pm (d - j) (Nat.sub_le _ _)), mul_one]
              _ = - t (d - j) := by rw [hprod]; ring
        linarith
      rw [hCk, hmid_zero, add_zero] at hsum_split
      have ht0td : t 0 * t d = -1 := by
        rcases ht_pm 0 (Nat.zero_le d) with h0 | h0 <;> rcases ht_pm d (le_refl d) with hd1 | hd1 <;>
        rw [h0, hd1] at hsum_split ⊢ <;> linarith
      rw [hlink, ht0td, pow_add, Odd.neg_one_pow ⟨r, hr⟩]

/-! ## Section 6: Algebraic Exclusions & All 8 Known Barker Witnesses -/

private lemma nat_sq_ne_of_between {s n k : ℕ} (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    s ^ 2 ≠ n := by
  intro heq
  rcases le_or_gt s k with hle | hgt
  · have : s ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hle 2
    linarith
  · have : (k + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hgt 2
    linarith

theorem not_barker_length_six {a : List ℤ} (h : a.length = 6) : ¬ IsBarkerSequence a := fun ha => by
  rcases barker_even_dvd_four ha ⟨3, by linarith⟩ (by linarith) with ⟨q, hq⟩
  rw [h] at hq; rcases le_or_gt q 1 with _ | _ <;> linarith
theorem not_barker_length_eight {a : List ℤ} (h : a.length = 8) : ¬ IsBarkerSequence a := fun ha => by
  rcases barker_even_length_eq_four_mul_sq ha ⟨4, by linarith⟩ (by linarith) with ⟨m, hm⟩
  rw [h] at hm; exact nat_sq_ne_of_between (n := 2) (k := 1) (by norm_num) (by norm_num) (by linarith)
theorem not_barker_length_nine {a : List ℤ} (h : a.length = 9) : ¬ IsBarkerSequence a := fun ha => by
  have hsq := barker_odd_mod4_one_sum_sq ha (by rw [h]); rw [h] at hsq
  have hs : a.sum.natAbs ^ 2 = 17 := Int.ofNat.inj (show ((a.sum.natAbs ^ 2 : ℕ) : ℤ) = (17 : ℕ) by
    push_cast; rw [sq_abs, hsq]; norm_num)
  exact nat_sq_ne_of_between (n := 17) (k := 4) (by norm_num) (by norm_num) hs
theorem not_barker_length_ten {a : List ℤ} (h : a.length = 10) : ¬ IsBarkerSequence a := fun ha => by
  rcases barker_even_dvd_four ha ⟨5, by linarith⟩ (by linarith) with ⟨q, hq⟩
  rw [h] at hq; rcases le_or_gt q 2 with _ | _ <;> linarith
theorem not_barker_length_twelve {a : List ℤ} (h : a.length = 12) : ¬ IsBarkerSequence a := fun ha => by
  rcases barker_even_length_eq_four_mul_sq ha ⟨6, by linarith⟩ (by linarith) with ⟨m, hm⟩
  rw [h] at hm; exact nat_sq_ne_of_between (n := 3) (k := 1) (by norm_num) (by norm_num) (by linarith)
theorem not_barker_length_fourteen {a : List ℤ} (h : a.length = 14) : ¬ IsBarkerSequence a := fun ha => by
  rcases barker_even_dvd_four ha ⟨7, by linarith⟩ (by linarith) with ⟨q, hq⟩
  rw [h] at hq; rcases le_or_gt q 3 with _ | _ <;> linarith
theorem not_barker_length_seventeen {a : List ℤ} (h : a.length = 17) : ¬ IsBarkerSequence a := fun ha => by
  have hsq := barker_odd_mod4_one_sum_sq ha (by rw [h]); rw [h] at hsq
  have hs : a.sum.natAbs ^ 2 = 33 := Int.ofNat.inj (show ((a.sum.natAbs ^ 2 : ℕ) : ℤ) = (33 : ℕ) by
    push_cast; rw [sq_abs, hsq]; norm_num)
  exact nat_sq_ne_of_between (n := 33) (k := 5) (by norm_num) (by norm_num) hs

private def isUnitOrZero (z : ℤ) : Bool := z == 1 || z == 0 || z == -1

private lemma abs_le_one_of_isUnitOrZero {z : ℤ} (h : isUnitOrZero z = true) : |z| ≤ 1 := by
  simp only [isUnitOrZero, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> norm_num

private def checkAuto (a : List ℤ) : ℕ → Bool
  | 0 => true | 1 => true
  | m + 1 => isUnitOrZero (aperiodicAutocorrelation a m) && checkAuto a m

private lemma checkAuto_sound (a : List ℤ) :
    ∀ m, checkAuto a m = true → ∀ k, 0 < k → k < m → |aperiodicAutocorrelation a k| ≤ 1
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | 1, _, _, _, _ => by linarith
  | m + 2, h, k, hpos, hk => by
    simp only [checkAuto, Bool.and_eq_true] at h
    exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (checkAuto_sound a (m + 1) h.2 k hpos)
      (fun heq => heq ▸ abs_le_one_of_isUnitOrZero h.1)

private lemma barker_of_check {a : List ℤ} (hpm : ∀ x ∈ a, x = 1 ∨ x = -1)
    (hc : checkAuto a a.length = true) : IsBarkerSequence a := ⟨hpm, checkAuto_sound a a.length hc⟩

theorem barker_witness_1 : IsBarkerSequence [1] := barker_of_check (by simp) rfl
theorem barker_witness_2 : IsBarkerSequence [1, 1] := barker_of_check (by simp) rfl
theorem barker_witness_3 : IsBarkerSequence [1, 1, -1] := barker_of_check (by simp) rfl
theorem barker_witness_4 : IsBarkerSequence [1, 1, 1, -1] := barker_of_check (by simp) rfl
theorem barker_witness_5 : IsBarkerSequence [1, 1, 1, -1, 1] := barker_of_check (by simp) rfl
theorem barker_witness_7 : IsBarkerSequence [1, 1, 1, -1, -1, 1, -1] := barker_of_check (by simp) rfl
theorem barker_witness_11 : IsBarkerSequence [1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1] :=
  barker_of_check (by simp) rfl
theorem barker_witness_13 : IsBarkerSequence [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1] :=
  barker_of_check (by simp) rfl

end ExactFlickerTheorem.Research.PegBoard109
