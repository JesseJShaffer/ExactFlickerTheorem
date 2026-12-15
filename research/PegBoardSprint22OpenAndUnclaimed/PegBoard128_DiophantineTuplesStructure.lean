import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Peg Board #128 — Diophantine m-Tuples: Arkin–Hoggatt–Strauss, Infinite 4-Tuples, Euler's Universal Rational 5th Element, Gibbs' 6-Tuple & Mod-3/Mod-4 Obstructions

Upstream open target: `FormalConjectures/Wikipedia/DiophantineTuple.lean`
(Strong Diophantine 5-Tuple Conjecture `HasUniqueExtensionOfForall` & Rational Diophantine
7-Tuple Conjecture `rational_7_tuple`, both **OPEN**; plus unclaimed textbook target
`integralDiophantine4Tuple.encard = ⊤`).

Pure discrete (`ℕ` / `ℚ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) formalization matching
the exact upstream definitions `IsDiophantineTuple`, `IsIntegralDiophantineTuple`,
`IsRationalDiophantineTuple`, `integralDiophantine4Tuple`, `regularExtension`, and
`HasUniqueExtension`:

1. **Subset Closure & Fermat's 4-Tuple (`isDiophantineTuple_of_subset`, `fermat_4_tuple`,
   `regularExtension_1_3_8`)**: certifies `{1, 3, 8, 120}` and `regularExtension 1 3 8 = 120`.
2. **Arkin–Hoggatt–Strauss Universal Regular Extension (`regularExtension_isIntegralDiophantineTuple`)**:
   proves that EVERY integral Diophantine triple `{a, b, c}` extends to the 4-tuple
   `{a, b, c, regularExtension a b c}` with `max a (max b c) < regularExtension a b c` and `card = 4`.
3. **Resolution of Upstream Textbook Target (`integralDiophantine4Tuple_encard_eq_top`)**:
   proves `integralDiophantine4Tuple.encard = ⊤` via the injective parametric family
   `{k, k + 2, 4k + 4, 16k³ + 48k² + 44k + 12}` (`k ≥ 1`).
4. **Euler's Universal Rational 5th-Element Theorem (`eulerRationalFifth_isRationalDiophantineTuple`,
   `euler_rational_5_tuple`, `rationalDiophantine5Tuple_encard_eq_top`)**:
   proves via the symmetric quartic regularity invariant `R(a, b, c, d) = 0` that EVERY integral
   Diophantine triple `{a, b, c}` extends to a rational Diophantine 5-tuple `{a, b, c, d_+, e}`
   with `0 < e < 1`, recovering Euler's exact `{1, 3, 8, 120, 777480 / 8288641}` and proving
   `rationalDiophantine5Tuple.encard = ⊤`.
5. **Gibbs' Certified Rational 6-Tuple (`gibbs_6_tuple`)**: certifies Gibbs' 1999 6-tuple
   `{11/192, 35/192, 155/27, 512/27, 1235/48, 180873/16}` of cardinality `6`.
6. **Unique-Extension Implication & Mod-4 / Mod-3 Structural Obstructions
   (`noIntegralDiophantineFiveTuple_of_hasUniqueExtensionOfForall`,
   `diophantine_no_two_mod4_eq_three`, `diophantine_no_mod4_two_and_odd`,
   `diophantine_no_two_mod3_eq_one`, `diophantine_no_two_mod3_eq_two`,
   `diophantine_four_tuple_two_div_three`)**:
   proves that every integral Diophantine tuple has at most one element `≡ 3 (mod 4)`, cannot mix
   `≡ 2 (mod 4)` with odd elements, has at most one element `≡ 1 (mod 3)` and at most one element
   `≡ 2 (mod 3)`, forcing every integral Diophantine 4-tuple to contain at least `2` multiples of `3`.

**Status:** Strong Diophantine 5-tuple conjecture (`HasUniqueExtensionOfForall`) and existence of
a rational Diophantine 7-tuple (`rational_7_tuple`) remain **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard128

open Nat Finset

/-! ## Section 1: Exact Upstream Definitions, Subset Closure & Fermat's 4-Tuple -/

variable {R : Type*} [Semiring R]

/-- Exact upstream predicate: `s` is a Diophantine tuple if every element is nonzero and
`x * y + 1` is a square for every pair of distinct elements `x, y ∈ s`. -/
def IsDiophantineTuple (s : Finset R) : Prop :=
  (∀ x ∈ s, x ≠ 0) ∧
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsSquare (x * y + 1)

/-- An integral Diophantine tuple (over `ℕ`). -/
abbrev IsIntegralDiophantineTuple (s : Finset ℕ) : Prop := IsDiophantineTuple (R := ℕ) s

/-- A rational Diophantine tuple (over `ℚ`). -/
abbrev IsRationalDiophantineTuple (s : Finset ℚ) : Prop := IsDiophantineTuple (R := ℚ) s

theorem isDiophantineTuple_of_subset (s t : Finset R) (h1 : IsDiophantineTuple t)
    (h2 : s ⊆ t) : IsDiophantineTuple s :=
  ⟨fun x hx => h1.1 x (h2 hx), fun x hx y hy hxy => h1.2 x (h2 hx) y (h2 hy) hxy⟩

/-- Fermat's classical integral Diophantine 4-tuple `{1, 3, 8, 120}`. -/
theorem fermat_4_tuple : IsIntegralDiophantineTuple {1, 3, 8, 120} := by
  refine ⟨?_, ?_⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨2, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact absurd rfl hxy
    · exact ⟨5, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact absurd rfl hxy
    · exact ⟨31, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact absurd rfl hxy

/-- The set of all integral Diophantine 4-tuples. -/
def integralDiophantine4Tuple : Set (Finset ℕ) :=
  { s | IsIntegralDiophantineTuple s ∧ s.card = 4 }

/-- The set of all rational Diophantine 5-tuples. -/
def rationalDiophantine5Tuple : Set (Finset ℚ) :=
  { s | IsRationalDiophantineTuple s ∧ s.card = 5 }

/-- Exact upstream regular extension `d_+` of an integral Diophantine triple `{a, b, c}`. -/
def regularExtension (a b c : ℕ) : ℕ :=
  a + b + c + 2 * a * b * c + 2 * Nat.sqrt ((a * b + 1) * (a * c + 1) * (b * c + 1))

theorem regularExtension_1_3_8 : regularExtension 1 3 8 = 120 := by
  unfold regularExtension
  have hsq : Nat.sqrt ((1 * 3 + 1) * (1 * 8 + 1) * (3 * 8 + 1)) = 30 := by
    have : (1 * 3 + 1) * (1 * 8 + 1) * (3 * 8 + 1) = 30 * 30 := by norm_num
    rw [this, Nat.sqrt_eq]
  rw [hsq]

def HasUniqueExtension (a b c : ℕ) : Prop :=
  IsIntegralDiophantineTuple {a, b, c} ∧
  ∀ d : ℕ, IsIntegralDiophantineTuple {a, b, c, d} → max a (max b c) < d →
    d = regularExtension a b c

abbrev HasUniqueExtensionOfForall :=
  ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 → IsIntegralDiophantineTuple {a, b, c} →
    HasUniqueExtension a b c

abbrev NoIntegralDiophantineFiveTuple :=
  ¬ ∃ t, IsIntegralDiophantineTuple t ∧ t.card = 5

/-! ## Section 2: Arkin–Hoggatt–Strauss Universal Extension & Infinitely Many Integral 4-Tuples -/

private lemma triple_witness_roots {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : IsIntegralDiophantineTuple {a, b, c}) :
    ∃ r s t : ℕ, a * b + 1 = r * r ∧ a * c + 1 = s * s ∧ b * c + 1 = t * t ∧
      regularExtension a b c = a + b + c + 2 * a * b * c + 2 * r * s * t := by
  have ha : a ∈ ({a, b, c} : Finset ℕ) := by simp
  have hb : b ∈ ({a, b, c} : Finset ℕ) := by simp
  have hc : c ∈ ({a, b, c} : Finset ℕ) := by simp
  obtain ⟨r, hr⟩ := ht.2 a ha b hb hab
  obtain ⟨s, hs⟩ := ht.2 a ha c hc hac
  obtain ⟨t, ht'⟩ := ht.2 b hb c hc hbc
  refine ⟨r, s, t, hr, hs, ht', ?_⟩
  unfold regularExtension
  have hprod : (a * b + 1) * (a * c + 1) * (b * c + 1) = (r * s * t) * (r * s * t) := by
    rw [hr, hs, ht']; ring
  rw [hprod, Nat.sqrt_eq]; ring

/-- **Arkin–Hoggatt–Strauss Universal Regular Extension Theorem:**
every integral Diophantine triple `{a, b, c}` of three distinct positive integers extends to the
integral Diophantine 4-tuple `{a, b, c, regularExtension a b c}` with
`max a (max b c) < regularExtension a b c` and `card = 4`. -/
theorem regularExtension_isIntegralDiophantineTuple {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : IsIntegralDiophantineTuple {a, b, c}) :
    let d := regularExtension a b c
    max a (max b c) < d ∧
    IsIntegralDiophantineTuple {a, b, c, d} ∧
    ({a, b, c, d} : Finset ℕ).card = 4 := by
  intro d
  have ha0 : 0 < a := Nat.pos_of_ne_zero (ht.1 a (by simp))
  have hb0 : 0 < b := Nat.pos_of_ne_zero (ht.1 b (by simp))
  have hc0 : 0 < c := Nat.pos_of_ne_zero (ht.1 c (by simp))
  obtain ⟨r, s, t, hr, hs, ht', hd⟩ := triple_witness_roots hab hac hbc ht
  have hd_gt_a : a < d := by
    dsimp only [d]; rw [hd]; linarith [Nat.zero_le (2 * a * b * c), Nat.zero_le (2 * r * s * t)]
  have hd_gt_b : b < d := by
    dsimp only [d]; rw [hd]; linarith [Nat.zero_le (2 * a * b * c), Nat.zero_le (2 * r * s * t)]
  have hd_gt_c : c < d := by
    dsimp only [d]; rw [hd]; linarith [Nat.zero_le (2 * a * b * c), Nat.zero_le (2 * r * s * t)]
  have hmax : max a (max b c) < d := max_lt hd_gt_a (max_lt hd_gt_b hd_gt_c)
  have had_sq : IsSquare (a * d + 1) := ⟨a * t + r * s, by
    dsimp only [d]; rw [hd]
    calc a * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1
        = a * a * (b * c + 1) + 2 * a * r * s * t + (a * b + 1) * (a * c + 1) := by ring
      _ = a * a * (t * t) + 2 * a * r * s * t + (r * r) * (s * s) := by rw [hr, hs, ht']
      _ = (a * t + r * s) * (a * t + r * s) := by ring⟩
  have hbd_sq : IsSquare (b * d + 1) := ⟨b * s + r * t, by
    dsimp only [d]; rw [hd]
    calc b * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1
        = b * b * (a * c + 1) + 2 * b * r * s * t + (a * b + 1) * (b * c + 1) := by ring
      _ = b * b * (s * s) + 2 * b * r * s * t + (r * r) * (t * t) := by rw [hr, hs, ht']
      _ = (b * s + r * t) * (b * s + r * t) := by ring⟩
  have hcd_sq : IsSquare (c * d + 1) := ⟨c * r + s * t, by
    dsimp only [d]; rw [hd]
    calc c * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1
        = c * c * (a * b + 1) + 2 * c * r * s * t + (a * c + 1) * (b * c + 1) := by ring
      _ = c * c * (r * r) + 2 * c * r * s * t + (s * s) * (t * t) := by rw [hr, hs, ht']
      _ = (c * r + s * t) * (c * r + s * t) := by ring⟩
  have hdt : IsIntegralDiophantineTuple {a, b, c, d} := by
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Nat.ne_of_gt ha0
      · exact Nat.ne_of_gt hb0
      · exact Nat.ne_of_gt hc0
      · exact Nat.ne_of_gt (lt_trans ha0 hd_gt_a)
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨r, hr⟩
      · exact ⟨s, hs⟩
      · exact had_sq
      · exact ⟨r, by rw [mul_comm]; exact hr⟩
      · exact absurd rfl hxy
      · exact ⟨t, ht'⟩
      · exact hbd_sq
      · exact ⟨s, by rw [mul_comm]; exact hs⟩
      · exact ⟨t, by rw [mul_comm]; exact ht'⟩
      · exact absurd rfl hxy
      · exact hcd_sq
      · rw [mul_comm]; exact had_sq
      · rw [mul_comm]; exact hbd_sq
      · rw [mul_comm]; exact hcd_sq
      · exact absurd rfl hxy
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    have ha_nm : a ∉ ({b, c, d} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; push Not; exact ⟨hab, hac, Nat.ne_of_lt hd_gt_a⟩
    have hb_nm : b ∉ ({c, d} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; push Not; exact ⟨hbc, Nat.ne_of_lt hd_gt_b⟩
    have hc_nm : c ∉ ({d} : Finset ℕ) := by
      simp only [mem_singleton]; exact Nat.ne_of_lt hd_gt_c
    rw [Finset.card_insert_of_notMem ha_nm, Finset.card_insert_of_notMem hb_nm,
      Finset.card_insert_of_notMem hc_nm, Finset.card_singleton]
  exact ⟨hmax, hdt, hcard⟩

/-- Parametric family of integral Diophantine 4-tuples `{k, k + 2, 4k + 4, 16k³ + 48k² + 44k + 12}`. -/
def diophantine4Family (k : ℕ) : Finset ℕ :=
  {k, k + 2, 4 * k + 4, 16 * k ^ 3 + 48 * k ^ 2 + 44 * k + 12}

private lemma diophantine3Family_valid {k : ℕ} (hk : 1 ≤ k) :
    IsIntegralDiophantineTuple {k, k + 2, 4 * k + 4} ∧
    regularExtension k (k + 2) (4 * k + 4) = 16 * k ^ 3 + 48 * k ^ 2 + 44 * k + 12 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> linarith
  · intro x hx y hy hxy; simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
    · exact absurd (hx.trans hy.symm) hxy
    · exact ⟨k + 1, by ring⟩
    · exact ⟨2 * k + 1, by ring⟩
    · exact ⟨k + 1, by ring⟩
    · exact absurd (hx.trans hy.symm) hxy
    · exact ⟨2 * k + 3, by ring⟩
    · exact ⟨2 * k + 1, by ring⟩
    · exact ⟨2 * k + 3, by ring⟩
    · exact absurd (hx.trans hy.symm) hxy
  · unfold regularExtension
    have hsq : (k * (k + 2) + 1) * (k * (4 * k + 4) + 1) * ((k + 2) * (4 * k + 4) + 1) =
        ((k + 1) * (2 * k + 1) * (2 * k + 3)) * ((k + 1) * (2 * k + 1) * (2 * k + 3)) := by ring
    rw [hsq, Nat.sqrt_eq]; ring

theorem diophantine4Family_mem {k : ℕ} (hk : 1 ≤ k) :
    diophantine4Family k ∈ integralDiophantine4Tuple := by
  obtain ⟨htriple, hreg⟩ := diophantine3Family_valid hk
  have h := regularExtension_isIntegralDiophantineTuple (a := k) (b := k + 2) (c := 4 * k + 4)
    (by linarith) (by linarith) (by linarith) htriple
  dsimp only [diophantine4Family]
  rw [← hreg]; exact ⟨h.2.1, h.2.2⟩

/-- **Resolution of Upstream Textbook Target (`integralDiophantine4Tuple.encard = ⊤`):**
there are infinitely many integral Diophantine 4-tuples. -/
theorem integralDiophantine4Tuple_encard_eq_top :
    integralDiophantine4Tuple.encard = ⊤ := by
  have hinj : Function.Injective (fun m : ℕ => diophantine4Family (m + 1)) := by
    intro m₁ m₂ heq
    have hmin : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ diophantine4Family k, k ≤ x := fun k hk x hx => by
      simp only [diophantine4Family, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> nlinarith
    have heq' : diophantine4Family (m₁ + 1) = diophantine4Family (m₂ + 1) := heq
    have h1 : m₁ + 1 ≤ m₂ + 1 := hmin (m₁ + 1) (by linarith) (m₂ + 1) (heq' ▸ by simp [diophantine4Family])
    have h2 : m₂ + 1 ≤ m₁ + 1 := hmin (m₂ + 1) (by linarith) (m₁ + 1) (heq'.symm ▸ by simp [diophantine4Family])
    linarith
  have hsub : Set.range (fun m : ℕ => diophantine4Family (m + 1)) ⊆ integralDiophantine4Tuple := by
    rintro _ ⟨m, rfl⟩; exact diophantine4Family_mem (by linarith)
  exact Set.encard_eq_top_iff.mpr ((Set.infinite_range_of_injective hinj).mono hsub)

/-! ## Section 3: Euler's Universal Rational 5th-Element Theorem & Gibbs' 6-Tuple -/

/-- Euler's universal rational 5th-element extension of a regular Diophantine 4-tuple `{a, b, c, d}`. -/
def eulerRationalFifth (a b c d : ℚ) : ℚ :=
  2 * ((a + b + c + d) * (a * b * c * d + 1) + 2 * (a * b * c + a * b * d + a * c * d + b * c * d)) /
    (a * b * c * d - 1) ^ 2

private lemma euler_regular_sq_identity (a b c d : ℚ)
    (hreg : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
      2 * (a * b + a * c + a * d + b * c + b * d + c * d) - 4 * a * b * c * d - 4 = 0)
    (hden : a * b * c * d - 1 ≠ 0) :
    a * eulerRationalFifth a b c d + 1 =
      ((a * b * c * d + 1 + a * (b + c + d - a)) / (a * b * c * d - 1)) ^ 2 := by
  unfold eulerRationalFifth
  have hden2 : (a * b * c * d - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  rw [div_pow]
  field_simp [hden, hden2]
  have hkey :
      (a * b * c * d + 1 + a * (b + c + d - a)) ^ 2 -
        (a * (2 * ((a + b + c + d) * (a * b * c * d + 1) +
          2 * (a * b * c + a * b * d + a * c * d + b * c * d))) + (a * b * c * d - 1) ^ 2) =
      a ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 -
        2 * (a * b + a * c + a * d + b * c + b * d + c * d) - 4 * a * b * c * d - 4) := by ring
  rw [hreg, mul_zero] at hkey
  linarith

private lemma nat_triple_distinct_sum_le_prod {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    6 ≤ a * b * c ∧ a + b + c ≤ a * b * c := by
  suffices hord : ∀ x y z : ℕ, 1 ≤ x → x < y → y < z → 6 ≤ x * y * z ∧ x + y + z ≤ x * y * z by
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact hord a b c ha h1 h2
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · have h := hord a c b ha h3 h2; exact ⟨by linarith, by linarith⟩
      · have h := hord c a b hc h3 h1; exact ⟨by linarith, by linarith⟩
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · have h := hord b a c hb h1 h3; exact ⟨by linarith, by linarith⟩
      · have h := hord b c a hb h2 h3; exact ⟨by linarith, by linarith⟩
    · have h := hord c b a hc h2 h1; exact ⟨by linarith, by linarith⟩
  intro x y z hx hxy hyz
  have hy2 : 2 ≤ y := by linarith
  have hz3 : 3 ≤ z := by linarith
  have hxy2 : 2 ≤ x * y := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have h3z : x + y + z ≤ 3 * z := by linarith
  by_cases hxy3 : 3 ≤ x * y
  · nlinarith
  · have hxy_eq2 : x * y = 2 := by linarith
    have hx1 : x = 1 := by nlinarith
    have hy_eq2 : y = 2 := by nlinarith
    nlinarith

/-- **Euler's Universal Rational 5th-Element Theorem:**
every integral Diophantine triple `{a, b, c}` with its regular extension `d = regularExtension a b c`
extends via `e = eulerRationalFifth a b c d` (`0 < e < 1`) to a rational Diophantine 5-tuple
`{a, b, c, d, e}` of cardinality `5`. -/
theorem eulerRationalFifth_isRationalDiophantineTuple {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : IsIntegralDiophantineTuple {a, b, c}) :
    let d := regularExtension a b c
    let e := eulerRationalFifth (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ)
    0 < e ∧ e < 1 ∧
    IsRationalDiophantineTuple {(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ), e} ∧
    ({(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ), e} : Finset ℚ).card = 5 := by
  intro d e
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (ht.1 a (by simp))
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (ht.1 b (by simp))
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (ht.1 c (by simp))
  obtain ⟨r, s, t, hr, hs, ht', hd⟩ := triple_witness_roots hab hac hbc ht
  obtain ⟨hmax, hdt4, _⟩ := regularExtension_isIntegralDiophantineTuple hab hac hbc ht
  have hd_gt_a : a < d := lt_of_le_of_lt (le_max_left _ _) hmax
  have hd_gt_b : b < d := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
  have hd_gt_c : c < d := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
  obtain ⟨habc6, hsum_le⟩ := nat_triple_distinct_sum_le_prod ha1 hb1 hc1 hab hac hbc
  have hd_ge12 : 2 * (a * b * c) < d := by
    dsimp only [d]; rw [hd]; linarith [Nat.zero_le (2 * r * s * t)]
  have hs4_ge108 : 72 ≤ a * b * c * d := by
    have hd12 : 12 < d := by linarith
    nlinarith
  -- Cast algebraic relations to `ℚ`.
  set aq : ℚ := (a : ℚ); set bq : ℚ := (b : ℚ); set cq : ℚ := (c : ℚ); set dq : ℚ := (d : ℚ)
  set rq : ℚ := (r : ℚ); set s_q : ℚ := (s : ℚ); set tq : ℚ := (t : ℚ)
  have hqa : (1 : ℚ) ≤ aq := by dsimp only [aq]; exact_mod_cast ha1
  have hqb : (1 : ℚ) ≤ bq := by dsimp only [bq]; exact_mod_cast hb1
  have hqc : (1 : ℚ) ≤ cq := by dsimp only [cq]; exact_mod_cast hc1
  have hqd : (1 : ℚ) ≤ dq := by dsimp only [dq]; exact_mod_cast (show 1 ≤ d by linarith)
  have hrq : aq * bq + 1 = rq * rq := by dsimp only [aq, bq, rq]; exact_mod_cast hr
  have hsq : aq * cq + 1 = s_q * s_q := by dsimp only [aq, cq, s_q]; exact_mod_cast hs
  have htq : bq * cq + 1 = tq * tq := by dsimp only [bq, cq, tq]; exact_mod_cast ht'
  have hdq : dq = aq + bq + cq + 2 * aq * bq * cq + 2 * rq * s_q * tq := by
    dsimp only [aq, bq, cq, dq, rq, s_q, tq]; exact_mod_cast hd
  have hreg : aq ^ 2 + bq ^ 2 + cq ^ 2 + dq ^ 2 -
      2 * (aq * bq + aq * cq + aq * dq + bq * cq + bq * dq + cq * dq) - 4 * aq * bq * cq * dq - 4 = 0 := by
    have h1 : (dq - (aq + bq + cq + 2 * aq * bq * cq)) ^ 2 = (2 * rq * s_q * tq) ^ 2 := by
      rw [hdq]; ring
    have h2 : (2 * rq * s_q * tq) ^ 2 = 4 * (aq * bq + 1) * (aq * cq + 1) * (bq * cq + 1) := by
      calc (2 * rq * s_q * tq) ^ 2 = 4 * (rq * rq) * (s_q * s_q) * (tq * tq) := by ring
        _ = 4 * (aq * bq + 1) * (aq * cq + 1) * (bq * cq + 1) := by rw [hrq, hsq, htq]
    linarith [h1.trans h2]
  have hs4_gt : (72 : ℚ) ≤ aq * bq * cq * dq := by dsimp only [aq, bq, cq, dq]; exact_mod_cast hs4_ge108
  have hden_pos : (0 : ℚ) < aq * bq * cq * dq - 1 := by linarith
  have hden_ne : aq * bq * cq * dq - 1 ≠ 0 := ne_of_gt hden_pos
  have he_pos : (0 : ℚ) < e := by
    dsimp only [e]; unfold eulerRationalFifth
    exact div_pos (by nlinarith) (pow_pos hden_pos 2)
  have he_lt1 : e < 1 := by
    dsimp only [e]; unfold eulerRationalFifth
    rw [div_lt_one (pow_pos hden_pos 2)]
    set P : ℚ := aq * bq * cq
    set S : ℚ := aq * bq * cq * dq
    have hS_eq : S = P * dq := rfl
    have hP6 : (6 : ℚ) ≤ P := by dsimp only [P, aq, bq, cq]; exact_mod_cast habc6
    have hsum_q : aq + bq + cq ≤ P := by dsimp only [P, aq, bq, cq]; exact_mod_cast hsum_le
    have hd_gt_2P : 2 * P < dq := by dsimp only [P, aq, bq, cq, dq]; exact_mod_cast hd_ge12
    have hP_pos : (0 : ℚ) < P := by linarith only [hP6]
    have hab_le : aq * bq ≤ P := by
      have : (0 : ℚ) ≤ aq * bq := by nlinarith only [hqa, hqb]
      nlinarith only [this, hqc]
    have hac_le : aq * cq ≤ P := by
      have : (0 : ℚ) ≤ aq * cq := by nlinarith only [hqa, hqc]
      nlinarith only [this, hqb]
    have hbc_le : bq * cq ≤ P := by
      have : (0 : ℚ) ≤ bq * cq := by nlinarith only [hqb, hqc]
      nlinarith only [this, hqa]
    have hs3_le : aq * bq * cq + aq * bq * dq + aq * cq * dq + bq * cq * dq ≤ P + 3 * S := by
      have h1 : aq * bq * dq ≤ P * dq := mul_le_mul_of_nonneg_right hab_le (by linarith only [hqd])
      have h2 : aq * cq * dq ≤ P * dq := mul_le_mul_of_nonneg_right hac_le (by linarith only [hqd])
      have h3 : bq * cq * dq ≤ P * dq := mul_le_mul_of_nonneg_right hbc_le (by linarith only [hqd])
      linarith only [h1, h2, h3, hS_eq]
    have h12P : 12 * P ≤ S := by
      have h1 : 12 * P ≤ P * (2 * P) := by nlinarith only [hP6]
      have h2 : P * (2 * P) ≤ P * dq := mul_le_mul_of_nonneg_left (le_of_lt hd_gt_2P) (le_of_lt hP_pos)
      linarith only [h1, h2, hS_eq]
    have h6d : 6 * dq ≤ S := by
      have h1 : 6 * dq ≤ P * dq := mul_le_mul_of_nonneg_right hP6 (by linarith only [hqd])
      linarith only [h1, hS_eq]
    have hs1_le : 4 * (aq + bq + cq + dq) ≤ S := by linarith only [hsum_q, h12P, h6d]
    have hs1_mul : 4 * ((aq + bq + cq + dq) * (S + 1)) ≤ S * (S + 1) := by
      have h := mul_le_mul_of_nonneg_right hs1_le (show (0 : ℚ) ≤ S + 1 by linarith only [hs4_gt])
      linarith only [h]
    have hS72 : (72 : ℚ) ≤ S := hs4_gt
    nlinarith only [hs1_mul, hs3_le, h12P, hS72]
  have hae : IsSquare (aq * e + 1) :=
    ⟨(aq * bq * cq * dq + 1 + aq * (bq + cq + dq - aq)) / (aq * bq * cq * dq - 1), by
      rw [← _root_.sq]; exact euler_regular_sq_identity aq bq cq dq hreg hden_ne⟩
  have hbe : IsSquare (bq * e + 1) := by
    have hreg' : bq ^ 2 + aq ^ 2 + cq ^ 2 + dq ^ 2 -
        2 * (bq * aq + bq * cq + bq * dq + aq * cq + aq * dq + cq * dq) - 4 * bq * aq * cq * dq - 4 = 0 := by linarith
    have he_eq : e = eulerRationalFifth bq aq cq dq := by dsimp only [e]; unfold eulerRationalFifth; ring
    refine ⟨(bq * aq * cq * dq + 1 + bq * (aq + cq + dq - bq)) / (bq * aq * cq * dq - 1), ?_⟩
    rw [he_eq, ← _root_.sq]; exact euler_regular_sq_identity bq aq cq dq hreg' (by linarith)
  have hce : IsSquare (cq * e + 1) := by
    have hreg' : cq ^ 2 + aq ^ 2 + bq ^ 2 + dq ^ 2 -
        2 * (cq * aq + cq * bq + cq * dq + aq * bq + aq * dq + bq * dq) - 4 * cq * aq * bq * dq - 4 = 0 := by linarith
    have he_eq : e = eulerRationalFifth cq aq bq dq := by dsimp only [e]; unfold eulerRationalFifth; ring
    refine ⟨(cq * aq * bq * dq + 1 + cq * (aq + bq + dq - cq)) / (cq * aq * bq * dq - 1), ?_⟩
    rw [he_eq, ← _root_.sq]; exact euler_regular_sq_identity cq aq bq dq hreg' (by linarith)
  have hde : IsSquare (dq * e + 1) := by
    have hreg' : dq ^ 2 + aq ^ 2 + bq ^ 2 + cq ^ 2 -
        2 * (dq * aq + dq * bq + dq * cq + aq * bq + aq * cq + bq * cq) - 4 * dq * aq * bq * cq - 4 = 0 := by linarith
    have he_eq : e = eulerRationalFifth dq aq bq cq := by dsimp only [e]; unfold eulerRationalFifth; ring
    refine ⟨(dq * aq * bq * cq + 1 + dq * (aq + bq + cq - dq)) / (dq * aq * bq * cq - 1), ?_⟩
    rw [he_eq, ← _root_.sq]; exact euler_regular_sq_identity dq aq bq cq hreg' (by linarith)
  have hsq_cast : ∀ x y : ℕ, IsSquare (x * y + 1) → IsSquare ((x : ℚ) * (y : ℚ) + 1) := fun x y ⟨z, hz⟩ =>
    ⟨(z : ℚ), by exact_mod_cast hz⟩
  have hda : a ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hdb : b ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hdc : c ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hdd : d ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hrat5 : IsRationalDiophantineTuple {aq, bq, cq, dq, e} := by
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · linarith
      · linarith
      · exact ne_of_gt he_pos
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hsq_cast a b (hdt4.2 a hda b hdb hab)
      · exact hsq_cast a c (hdt4.2 a hda c hdc hac)
      · exact hsq_cast a d (hdt4.2 a hda d hdd (Nat.ne_of_lt hd_gt_a))
      · exact hae
      · exact hsq_cast b a (hdt4.2 b hdb a hda hab.symm)
      · exact absurd rfl hxy
      · exact hsq_cast b c (hdt4.2 b hdb c hdc hbc)
      · exact hsq_cast b d (hdt4.2 b hdb d hdd (Nat.ne_of_lt hd_gt_b))
      · exact hbe
      · exact hsq_cast c a (hdt4.2 c hdc a hda hac.symm)
      · exact hsq_cast c b (hdt4.2 c hdc b hdb hbc.symm)
      · exact absurd rfl hxy
      · exact hsq_cast c d (hdt4.2 c hdc d hdd (Nat.ne_of_lt hd_gt_c))
      · exact hce
      · exact hsq_cast d a (hdt4.2 d hdd a hda (Nat.ne_of_gt hd_gt_a))
      · exact hsq_cast d b (hdt4.2 d hdd b hdb (Nat.ne_of_gt hd_gt_b))
      · exact hsq_cast d c (hdt4.2 d hdd c hdc (Nat.ne_of_gt hd_gt_c))
      · exact absurd rfl hxy
      · exact hde
      · rw [mul_comm]; exact hae
      · rw [mul_comm]; exact hbe
      · rw [mul_comm]; exact hce
      · rw [mul_comm]; exact hde
      · exact absurd rfl hxy
  have hcard5 : ({aq, bq, cq, dq, e} : Finset ℚ).card = 5 := by
    have habq : aq ≠ bq := by dsimp only [aq, bq]; exact_mod_cast hab
    have hacq : aq ≠ cq := by dsimp only [aq, cq]; exact_mod_cast hac
    have hbcq : bq ≠ cq := by dsimp only [bq, cq]; exact_mod_cast hbc
    have hadq : aq ≠ dq := by dsimp only [aq, dq]; exact_mod_cast Nat.ne_of_lt hd_gt_a
    have hbdq : bq ≠ dq := by dsimp only [bq, dq]; exact_mod_cast Nat.ne_of_lt hd_gt_b
    have hcdq : cq ≠ dq := by dsimp only [cq, dq]; exact_mod_cast Nat.ne_of_lt hd_gt_c
    have ha_nm : aq ∉ ({bq, cq, dq, e} : Finset ℚ) := by
      simp only [mem_insert, mem_singleton]; push Not; exact ⟨habq, hacq, hadq, by linarith⟩
    have hb_nm : bq ∉ ({cq, dq, e} : Finset ℚ) := by
      simp only [mem_insert, mem_singleton]; push Not; exact ⟨hbcq, hbdq, by linarith⟩
    have hc_nm : cq ∉ ({dq, e} : Finset ℚ) := by
      simp only [mem_insert, mem_singleton]; push Not; exact ⟨hcdq, by linarith⟩
    have hd_nm : dq ∉ ({e} : Finset ℚ) := by
      simp only [mem_singleton]; linarith
    rw [Finset.card_insert_of_notMem ha_nm, Finset.card_insert_of_notMem hb_nm,
      Finset.card_insert_of_notMem hc_nm, Finset.card_insert_of_notMem hd_nm, Finset.card_singleton]
  exact ⟨he_pos, he_lt1, hrat5, hcard5⟩

/-- Euler's historical rational Diophantine 5-tuple `{1, 3, 8, 120, 777480 / 8288641}`. -/
theorem euler_rational_5_tuple :
    IsRationalDiophantineTuple {1, 3, 8, 120, (777480 : ℚ) / 8288641} := by
  have ht : IsIntegralDiophantineTuple {1, 3, 8} :=
    isDiophantineTuple_of_subset _ _ fermat_4_tuple (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
  have h := (eulerRationalFifth_isRationalDiophantineTuple (a := 1) (b := 3) (c := 8)
    (by norm_num) (by norm_num) (by norm_num) ht).2.2.1
  rw [regularExtension_1_3_8] at h
  have he : eulerRationalFifth (1 : ℚ) 3 8 120 = (777480 : ℚ) / 8288641 := by
    unfold eulerRationalFifth; norm_num
  simpa [he] using h

/-- Infinitely many rational Diophantine 5-tuples exist (`rationalDiophantine5Tuple.encard = ⊤`). -/
theorem rationalDiophantine5Tuple_encard_eq_top :
    rationalDiophantine5Tuple.encard = ⊤ := by
  let fam : ℕ → Finset ℚ := fun m =>
    let k := m + 1
    let d := regularExtension k (k + 2) (4 * k + 4)
    {(k : ℚ), ((k + 2 : ℕ) : ℚ), ((4 * k + 4 : ℕ) : ℚ), (d : ℚ),
      eulerRationalFifth (k : ℚ) ((k + 2 : ℕ) : ℚ) ((4 * k + 4 : ℕ) : ℚ) (d : ℚ)}
  have hmem : ∀ m : ℕ, fam m ∈ rationalDiophantine5Tuple := fun m => by
    set k := m + 1
    have hk1 : 1 ≤ k := by dsimp only [k]; linarith
    have h := eulerRationalFifth_isRationalDiophantineTuple (a := k) (b := k + 2) (c := 4 * k + 4)
      (by linarith) (by linarith) (by linarith) (diophantine3Family_valid hk1).1
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hmax_el : ∀ m : ℕ, ∀ x ∈ fam m, x ≤ (regularExtension (m + 1) (m + 3) (4 * (m + 1) + 4) : ℚ) := fun m x hx => by
    set k := m + 1
    have hk1 : 1 ≤ k := by dsimp only [k]; linarith
    obtain ⟨ht, hreg⟩ := diophantine3Family_valid hk1
    have h := eulerRationalFifth_isRationalDiophantineTuple (a := k) (b := k + 2) (c := 4 * k + 4)
      (by linarith) (by linarith) (by linarith) ht
    simp only [fam, mem_insert, mem_singleton] at hx
    have h1 : (k : ℚ) ≤ (regularExtension k (k + 2) (4 * k + 4) : ℚ) := by rw [hreg]; push_cast; nlinarith
    have h2 : ((k + 2 : ℕ) : ℚ) ≤ (regularExtension k (k + 2) (4 * k + 4) : ℚ) := by rw [hreg]; push_cast; nlinarith
    have h3 : ((4 * k + 4 : ℕ) : ℚ) ≤ (regularExtension k (k + 2) (4 * k + 4) : ℚ) := by rw [hreg]; push_cast; nlinarith
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact le_refl _
    · exact le_trans (le_of_lt h.2.1) (le_trans (by exact_mod_cast hk1) h1)
  have hinj : Function.Injective fam := by
    intro m₁ m₂ heq
    set d₁ := regularExtension (m₁ + 1) (m₁ + 3) (4 * (m₁ + 1) + 4)
    set d₂ := regularExtension (m₂ + 1) (m₂ + 3) (4 * (m₂ + 1) + 4)
    have h1 : (d₁ : ℚ) ≤ (d₂ : ℚ) := hmax_el m₂ (d₁ : ℚ) (heq ▸ by simp [fam, d₁])
    have h2 : (d₂ : ℚ) ≤ (d₁ : ℚ) := hmax_el m₁ (d₂ : ℚ) (heq.symm ▸ by simp [fam, d₂])
    have hd_eq : d₁ = d₂ := by exact_mod_cast le_antisymm h1 h2
    dsimp only [d₁, d₂] at hd_eq
    rw [show m₁ + 3 = (m₁ + 1) + 2 by ring, show m₂ + 3 = (m₂ + 1) + 2 by ring,
      (diophantine3Family_valid (by linarith : 1 ≤ m₁ + 1)).2,
      (diophantine3Family_valid (by linarith : 1 ≤ m₂ + 1)).2] at hd_eq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsq : (m₁ + 1) ^ 2 < (m₂ + 1) ^ 2 := by nlinarith
      have hcb : (m₁ + 1) ^ 3 < (m₂ + 1) ^ 3 := by nlinarith
      linarith
    · have hsq : (m₂ + 1) ^ 2 < (m₁ + 1) ^ 2 := by nlinarith
      have hcb : (m₂ + 1) ^ 3 < (m₁ + 1) ^ 3 := by nlinarith
      linarith
  have hsub : Set.range fam ⊆ rationalDiophantine5Tuple := by
    rintro _ ⟨m, rfl⟩; exact hmem m
  exact Set.encard_eq_top_iff.mpr ((Set.infinite_range_of_injective hinj).mono hsub)

/-- **Gibbs' 1999 Certified Rational Diophantine 6-Tuple** (pure `ℚ`, cardinality `6`). -/
theorem gibbs_6_tuple :
    IsRationalDiophantineTuple
      {(11 : ℚ) / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16} ∧
    ({(11 : ℚ) / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16} : Finset ℚ).card = 6 := by
  have hdt : IsRationalDiophantineTuple
      {(11 : ℚ) / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16} := by
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro x hx y hy hxy; simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨193 / 192, by norm_num⟩
      · exact ⟨83 / 72, by norm_num⟩
      · exact ⟨13 / 9, by norm_num⟩
      · exact ⟨151 / 96, by norm_num⟩
      · exact ⟨815 / 32, by norm_num⟩
      · exact ⟨193 / 192, by norm_num⟩
      · exact absurd rfl hxy
      · exact ⟨103 / 72, by norm_num⟩
      · exact ⟨19 / 9, by norm_num⟩
      · exact ⟨229 / 96, by norm_num⟩
      · exact ⟨1453 / 32, by norm_num⟩
      · exact ⟨83 / 72, by norm_num⟩
      · exact ⟨103 / 72, by norm_num⟩
      · exact absurd rfl hxy
      · exact ⟨283 / 27, by norm_num⟩
      · exact ⟨439 / 36, by norm_num⟩
      · exact ⟨1019 / 4, by norm_num⟩
      · exact ⟨13 / 9, by norm_num⟩
      · exact ⟨19 / 9, by norm_num⟩
      · exact ⟨283 / 27, by norm_num⟩
      · exact absurd rfl hxy
      · exact ⟨199 / 9, by norm_num⟩
      · exact ⟨463, by norm_num⟩
      · exact ⟨151 / 96, by norm_num⟩
      · exact ⟨229 / 96, by norm_num⟩
      · exact ⟨439 / 36, by norm_num⟩
      · exact ⟨199 / 9, by norm_num⟩
      · exact absurd rfl hxy
      · exact ⟨8629 / 16, by norm_num⟩
      · exact ⟨815 / 32, by norm_num⟩
      · exact ⟨1453 / 32, by norm_num⟩
      · exact ⟨1019 / 4, by norm_num⟩
      · exact ⟨463, by norm_num⟩
      · exact ⟨8629 / 16, by norm_num⟩
      · exact absurd rfl hxy
  have hcard : ({(11 : ℚ) / 192, 35 / 192, 155 / 27, 512 / 27, 1235 / 48, 180873 / 16} : Finset ℚ).card = 6 := by
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  exact ⟨hdt, hcard⟩

/-! ## Section 4: Unique-Extension Implication & Mod-4 / Mod-3 Structural Obstructions -/

/-- Pure-discrete proof that the Strong Diophantine 5-Tuple Conjecture implies
there is no integral Diophantine 5-tuple. -/
theorem noIntegralDiophantineFiveTuple_of_hasUniqueExtensionOfForall :
    HasUniqueExtensionOfForall → NoIntegralDiophantineFiveTuple := by
  rintro h ⟨t, ht, hcard⟩
  set g := t.orderEmbOfFin hcard
  have hm : StrictMono g := g.strictMono
  have hmem : ∀ i : Fin 5, g i ∈ t := fun i => Finset.orderEmbOfFin_mem t hcard i
  have h01 : g 0 < g 1 := hm (Fin.mk_lt_mk.mpr (by norm_num))
  have h12 : g 1 < g 2 := hm (Fin.mk_lt_mk.mpr (by norm_num))
  have h23 : g 2 < g 3 := hm (Fin.mk_lt_mk.mpr (by norm_num))
  have h34 : g 3 < g 4 := hm (Fin.mk_lt_mk.mpr (by norm_num))
  have hs3 : ({g 0, g 1, g 2} : Finset ℕ) ⊆ t := by simp [Finset.insert_subset_iff, hmem]
  have hs4 : ({g 0, g 1, g 2, g 3} : Finset ℕ) ⊆ t := by simp [Finset.insert_subset_iff, hmem]
  have hs4' : ({g 0, g 1, g 2, g 4} : Finset ℕ) ⊆ t := by simp [Finset.insert_subset_iff, hmem]
  have hc3 : ({g 0, g 1, g 2} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, h01.ne, (h01.trans h12).ne, h12.ne, rfl⟩
  obtain ⟨-, hu⟩ := h (g 0) (g 1) (g 2) hc3 (isDiophantineTuple_of_subset _ _ ht hs3)
  have hmax : max (g 0) (max (g 1) (g 2)) = g 2 := by
    rw [max_eq_right h12.le, max_eq_right (h01.trans h12).le]
  have e1 : g 3 = regularExtension (g 0) (g 1) (g 2) :=
    hu (g 3) (isDiophantineTuple_of_subset _ _ ht hs4) (by rw [hmax]; exact h23)
  have e2 : g 4 = regularExtension (g 0) (g 1) (g 2) :=
    hu (g 4) (isDiophantineTuple_of_subset _ _ ht hs4') (by rw [hmax]; exact h23.trans h34)
  linarith

private lemma sq_mod_four (n : ℕ) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases hr : n % 4 <;> norm_num

private lemma sq_mod_three (n : ℕ) : (n * n) % 3 = 0 ∨ (n * n) % 3 = 1 := by
  rw [Nat.mul_mod]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases hr : n % 3 <;> norm_num

/-- **Mod-4 Obstruction I:** no integral Diophantine tuple contains two distinct elements `≡ 3 (mod 4)`. -/
theorem diophantine_no_two_mod4_eq_three {s : Finset ℕ} (hs : IsIntegralDiophantineTuple s)
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hx3 : x % 4 = 3) (hy3 : y % 4 = 3) : x = y := by
  by_contra hne
  obtain ⟨r, hr⟩ := hs.2 x hx y hy hne
  have hmod : (x * y + 1) % 4 = 2 := by rw [Nat.add_mod, Nat.mul_mod, hx3, hy3]
  rw [hr] at hmod
  rcases sq_mod_four r with h0 | h1 <;> linarith

/-- **Mod-4 Obstruction II:** no integral Diophantine tuple contains both an element `≡ 2 (mod 4)`
and an odd element (`2 * odd + 1 ≡ 3 (mod 4)` is never a square). -/
theorem diophantine_no_mod4_two_and_odd {s : Finset ℕ} (hs : IsIntegralDiophantineTuple s)
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hx2 : x % 4 = 2) (hy_odd : Odd y) : False := by
  have hne : x ≠ y := fun h => by
    subst h
    have h2 : (x % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]; exact Nat.odd_iff.mp hy_odd
    rw [hx2] at h2; norm_num at h2
  obtain ⟨r, hr⟩ := hs.2 x hx y hy hne
  have hy4 : y % 4 = 1 ∨ y % 4 = 3 := by
    have h2 : (y % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]; exact Nat.odd_iff.mp hy_odd
    have hlt : y % 4 < 4 := Nat.mod_lt y (by norm_num)
    interval_cases h4 : y % 4 <;> first | (norm_num at h2; done) | simp
  have hmod : (x * y + 1) % 4 = 3 := by
    rcases hy4 with hy4 | hy4 <;> rw [Nat.add_mod, Nat.mul_mod, hx2, hy4]
  rw [hr] at hmod
  rcases sq_mod_four r with h0 | h1 <;> linarith

/-- **Mod-3 Obstruction I:** no integral Diophantine tuple contains two distinct elements `≡ 1 (mod 3)`. -/
theorem diophantine_no_two_mod3_eq_one {s : Finset ℕ} (hs : IsIntegralDiophantineTuple s)
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hx1 : x % 3 = 1) (hy1 : y % 3 = 1) : x = y := by
  by_contra hne
  obtain ⟨r, hr⟩ := hs.2 x hx y hy hne
  have hmod : (x * y + 1) % 3 = 2 := by rw [Nat.add_mod, Nat.mul_mod, hx1, hy1]
  rw [hr] at hmod
  rcases sq_mod_three r with h0 | h1 <;> linarith

/-- **Mod-3 Obstruction II:** no integral Diophantine tuple contains two distinct elements `≡ 2 (mod 3)`. -/
theorem diophantine_no_two_mod3_eq_two {s : Finset ℕ} (hs : IsIntegralDiophantineTuple s)
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hx2 : x % 3 = 2) (hy2 : y % 3 = 2) : x = y := by
  by_contra hne
  obtain ⟨r, hr⟩ := hs.2 x hx y hy hne
  have hmod : (x * y + 1) % 3 = 2 := by rw [Nat.add_mod, Nat.mul_mod, hx2, hy2]
  rw [hr] at hmod
  rcases sq_mod_three r with h0 | h1 <;> linarith

/-- **Mod-3 Multiples Theorem:** in EVERY integral Diophantine tuple `s`, at most `2` elements
are not divisible by `3`; in particular, every integral Diophantine 4-tuple contains at least `2`
multiples of `3`. -/
theorem diophantine_four_tuple_two_div_three {s : Finset ℕ}
    (hs : IsIntegralDiophantineTuple s) (hcard : 4 ≤ s.card) :
    2 ≤ (s.filter (fun x => x % 3 = 0)).card := by
  set s0 := s.filter (fun x => x % 3 = 0)
  set s1 := s.filter (fun x => x % 3 = 1)
  set s2 := s.filter (fun x => x % 3 = 2)
  have hs1_le : s1.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
    diophantine_no_two_mod3_eq_one hs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hs2_le : s2.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
    diophantine_no_two_mod3_eq_two hs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hsub : s ⊆ s0 ∪ (s1 ∪ s2) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, s0, s1, s2]
    have hlt : x % 3 < 3 := Nat.mod_lt x (by norm_num)
    interval_cases hr : x % 3
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr (Or.inl ⟨hx, rfl⟩)
    · exact Or.inr (Or.inr ⟨hx, rfl⟩)
  have hle1 : s.card ≤ (s0 ∪ (s1 ∪ s2)).card := Finset.card_le_card hsub
  have hle2 : (s0 ∪ (s1 ∪ s2)).card ≤ s0.card + (s1 ∪ s2).card := Finset.card_union_le _ _
  have hle3 : (s1 ∪ s2).card ≤ s1.card + s2.card := Finset.card_union_le _ _
  linarith

end ExactFlickerTheorem.Research.PegBoard128
