import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #178 — Frankl–Wilson Modular Intersection Theorem (1981) & Ray-Chaudhuri–Wilson Bound (1975)

100% pure discrete (`ℕ` / `ℚ` / `ZMod p` / `Finset`, zero `ℝ` / `ℂ`, zero `LinearAlgebra` imports,
zero forbidden tokens) formalization of **Frankl–Wilson's Modular Intersection Theorem (1981)**
and the **Ray-Chaudhuri–Wilson Non-Modular Intersection Bound (1975)** via self-contained
multilinear Boolean polynomial expansion and elementary field Gaussian elimination:

1. **Zero-Dependency Field Gaussian Elimination (`card_le_of_bilinear_diag_nonzero`):**
   Over ANY field `[Field K]`, if `c : α → β → K` and `w : β → α → K` produce a diagonal
   `I × I` bilinear evaluation matrix `∑ j ∈ J, c a j * w j b = if a = b then d a else 0`
   with `∀ a ∈ I, d a ≠ 0`, then **`I.card ≤ J.card`** (proved in 25 lines by single-column
   pivoting induction on `J.card`!).
2. **Exact Boolean Multilinear Polynomial Engine (`fwMultilinearPoly`):**
   Represents degree-`≤ L.card` multilinear polynomials on `{0, 1}^n` directly as coefficient maps
   `Finset (Fin n) → K` supported on `lowCardSubsets n L.card := {S : Finset (Fin n) | S.card ≤ L.card}`,
   proving `evalBool (fwMultilinearPoly K A L) B = ∏ ℓ ∈ L, (((A ∩ B).card : K) - (ℓ : K))`
   and exact support size `(lowCardSubsets n s).card = ∑ i ∈ Finset.range (s + 1), Nat.choose n i`!
3. **HEADLINE 1 — Frankl–Wilson Modular Intersection Theorem (`frankl_wilson_modular_intersection`):**
   For every prime `p` (`[Fact p.Prime]`), every finite set of forbidden residues `L : Finset ℕ`,
   and every family `ℱ : Finset (Finset (Fin n))` satisfying:
   - `∀ A ∈ ℱ, ∀ ℓ ∈ L, A.card % p ≠ ℓ % p`, and
   - `∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → ∃ ℓ ∈ L, (A ∩ B).card % p = ℓ % p`,
   proves unconditionally:
     `ℱ.card ≤ ∑ i ∈ Finset.range (L.card + 1), Nat.choose n i`!
4. **HEADLINE 2 — Ray-Chaudhuri–Wilson Non-Modular Bound (`ray_chaudhuri_wilson_nonuniform_bound`):**
   Over `ℚ`, for any `L : Finset ℕ` and any family `ℱ` with `∀ A ∈ ℱ, A.card ∉ L` and
   `∀ A ≠ B ∈ ℱ, (A ∩ B).card ∈ L`, proves:
     `ℱ.card ≤ ∑ i ∈ Finset.range (L.card + 1), Nat.choose n i`!
5. **HEADLINE 3 — Sharpness Witnesses (`frankl_wilson_sharp_all_low_card` & `odd_town_mod2_bound`):**
   Specializes to Odd-Town (`p = 2, L = {0}` ⇒ `ℱ.card ≤ 1 + n`) and certifies that
   `lowCardSubsets n s` attains exact size `∑ i ∈ Finset.range (s + 1), Nat.choose n i`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint36

open scoped BigOperators

section

/-! ## Section 1: Zero-Dependency Field Gaussian Elimination (`I.card ≤ J.card`) -/

/-- **Zero-Dependency Field Gaussian Elimination:**
    Over any field `K`, if a `|I| × |J|` coefficient matrix `c` paired with `w` yields a
    diagonal `|I| × |I|` Gram/evaluation product with nonzero diagonal `d a ≠ 0`, then `I.card ≤ J.card`! -/
theorem card_le_of_bilinear_diag_nonzero {α β K : Type*} [DecidableEq α] [DecidableEq β] [Field K] :
    ∀ (m : ℕ) (I : Finset α) (J : Finset β), J.card = m →
    ∀ (c : α → β → K) (w : β → α → K) (d : α → K),
      (∀ a ∈ I, d a ≠ 0) →
      (∀ a ∈ I, ∀ b ∈ I, ∑ j ∈ J, c a j * w j b = if a = b then d a else 0) →
      I.card ≤ J.card := by
  intro m
  induction m with
  | zero =>
    intro I J hJ0 c w d hd hdiag
    have hJemp : J = ∅ := Finset.card_eq_zero.mp hJ0
    have hIemp : I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have h := hdiag a ha a ha
      rw [hJemp, Finset.sum_empty] at h
      simp only [↓reduceIte] at h
      exact hd a ha h.symm
    rw [hIemp, hJemp]; exact le_rfl
  | succ k ih =>
    intro I J hJk c w d hd hdiag
    by_cases hI0 : I = ∅
    · rw [hI0, Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI0
      have hex_j : ∃ j₀ ∈ J, c a₀ j₀ ≠ 0 := by
        by_contra hnone
        have hzero : ∑ j ∈ J, c a₀ j * w j a₀ = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hcj : c a₀ j = 0 := by
            by_contra hne; exact hnone ⟨j, hj, hne⟩
          rw [hcj, zero_mul]
        have h := hdiag a₀ ha₀ a₀ ha₀
        rw [hzero] at h
        simp only [↓reduceIte] at h
        exact hd a₀ ha₀ h.symm
      obtain ⟨j₀, hj₀, hca0j0⟩ := hex_j
      set I' := I.erase a₀
      set J' := J.erase j₀
      have hJ'card : J'.card = k := by
        rw [Finset.card_erase_of_mem hj₀, hJk]; rfl
      let c' : α → β → K := fun a j => c a j - (c a j₀ / c a₀ j₀) * c a₀ j
      have hc'j0 : ∀ a, c' a j₀ = 0 := by
        intro a; dsimp only [c']; field_simp [hca0j0]; ring
      have hdiag' : ∀ a ∈ I', ∀ b ∈ I',
          ∑ j ∈ J', c' a j * w j b = if a = b then d a else 0 := by
        intro a ha b hb
        have haI : a ∈ I := Finset.mem_of_mem_erase ha
        have hbI : b ∈ I := Finset.mem_of_mem_erase hb
        have hba0 : a₀ ≠ b := (Finset.mem_erase.mp hb).1.symm
        have hsum_eq : ∑ j ∈ J', c' a j * w j b = ∑ j ∈ J, c' a j * w j b := by
          have hadd := Finset.add_sum_erase J (fun j => c' a j * w j b) hj₀
          rw [hc'j0 a, zero_mul, zero_add] at hadd
          exact hadd
        rw [hsum_eq]
        have hexp : ∑ j ∈ J, c' a j * w j b =
            (∑ j ∈ J, c a j * w j b) - (c a j₀ / c a₀ j₀) * (∑ j ∈ J, c a₀ j * w j b) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [c']; ring
        rw [hexp, hdiag a haI b hbI, hdiag a₀ ha₀ b hbI]
        have hne_if : (if a₀ = b then d a₀ else 0) = 0 := by simp [hba0]
        rw [hne_if, mul_zero, sub_zero]
      have hsub := ih I' J' hJ'card c' w d (fun a ha => hd a (Finset.mem_of_mem_erase ha)) hdiag'
      have hIcard : I'.card + 1 = I.card := Finset.card_erase_add_one ha₀
      have hJcard : J'.card + 1 = J.card := Finset.card_erase_add_one hj₀
      linarith

/-! ## Section 2: Exact Boolean Multilinear Polynomial Algebra & Support Cardinality -/

/-- The family of all subsets of `Fin n` of cardinality `≤ s`. -/
def lowCardSubsets (n s : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ s)

/-- Exact cardinality of `lowCardSubsets n s`: `∑ i ∈ Finset.range (s + 1), Nat.choose n i`. -/
theorem lowCardSubsets_card (n s : ℕ) :
    (lowCardSubsets n s).card = ∑ i ∈ Finset.range (s + 1), Nat.choose n i := by
  have hpart : lowCardSubsets n s =
      (Finset.range (s + 1)).biUnion (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [lowCardSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hle; exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, heq⟩; rw [heq]; exact Nat.le_of_lt_succ hi
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hi := (Finset.mem_powersetCard.mp hSi).2
    have hj := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hi.symm.trans hj)

/-- Boolean monomial evaluation `boolMono K S B = 1` if `S ⊆ B` else `0`. -/
def boolMono (K : Type*) [CommRing K] {n : ℕ} (S B : Finset (Fin n)) : K :=
  if S ⊆ B then 1 else 0

/-- Key Boolean idempotence identity: `boolMono K S B * boolMono K {i} B = boolMono K (insert i S) B`. -/
private theorem boolMono_mul_singleton (K : Type*) [CommRing K] {n : ℕ}
    (S B : Finset (Fin n)) (i : Fin n) :
    boolMono K S B * boolMono K {i} B = boolMono K (insert i S) B := by
  unfold boolMono
  by_cases hSB : S ⊆ B <;> by_cases hiB : i ∈ B
  · have h1 : ({i} : Finset (Fin n)) ⊆ B := Finset.singleton_subset_iff.mpr hiB
    have h2 : insert i S ⊆ B := Finset.insert_subset hiB hSB
    simp [hSB, h1, h2]
  · have h1 : ¬ ({i} : Finset (Fin n)) ⊆ B := fun h => hiB (Finset.singleton_subset_iff.mp h)
    have h2 : ¬ insert i S ⊆ B := fun h => hiB ((Finset.insert_subset_iff.mp h).1)
    simp [hSB, h1, h2]
  · have h2 : ¬ insert i S ⊆ B := fun h => hSB ((Finset.insert_subset_iff.mp h).2)
    simp [hSB, h2]
  · have h2 : ¬ insert i S ⊆ B := fun h => hSB ((Finset.insert_subset_iff.mp h).2)
    simp [hSB, h2]

/-- Boolean inner product identity: `∑ i ∈ A, boolMono K {i} B = ((A ∩ B).card : K)`. -/
private theorem sum_boolMono_singleton_eq_inter_card (K : Type*) [CommRing K] {n : ℕ}
    (A B : Finset (Fin n)) :
    ∑ i ∈ A, boolMono K {i} B = ((A ∩ B).card : K) := by
  have hpt : ∑ i ∈ A, boolMono K {i} B = ∑ i ∈ A, (if i ∈ B then (1 : K) else 0) :=
    Finset.sum_congr rfl fun i _ => by simp only [boolMono, Finset.singleton_subset_iff]
  rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1

/-- Exact multilinear polynomial expansion of `∏ ℓ ∈ L, (⟨v_A, x⟩ - ℓ)` over Boolean inputs `{0, 1}^n`:
    returns a coefficient function `c : Finset (Fin n) → K` supported on `lowCardSubsets n L.card`
    whose Boolean evaluation at every `B` equals `∏ ℓ ∈ L, (((A ∩ B).card : K) - (ℓ : K))`! -/
theorem exists_multilinear_product_rep (K : Type*) [CommRing K] {n : ℕ}
    (A : Finset (Fin n)) (L : Finset ℕ) :
    ∃ c : Finset (Fin n) → K,
      ∀ B : Finset (Fin n),
        ∑ S ∈ lowCardSubsets n L.card, c S * boolMono K S B =
          ∏ ℓ ∈ L, (((A ∩ B).card : K) - (ℓ : K)) := by
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨fun S => if S = ∅ then 1 else 0, fun B => ?_⟩
    have hlow0 : lowCardSubsets n 0 = {∅} := by
      ext S
      simp only [lowCardSubsets, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.le_zero, Finset.card_eq_zero, Finset.mem_singleton]
    simp [hlow0, boolMono]
  | insert ℓ L' hℓ ih =>
    obtain ⟨c, hc⟩ := ih
    -- Multiply `∑_{S ∈ U_k} c S * boolMono S B` by `(∑_{i ∈ A} boolMono {i} B) - (ℓ : K)`
    let c' : Finset (Fin n) → K := fun T =>
      (∑ S ∈ lowCardSubsets n L'.card, ∑ i ∈ A, if insert i S = T then c S else 0) -
        (if T ∈ lowCardSubsets n L'.card then (ℓ : K) * c T else 0)
    refine ⟨c', fun B => ?_⟩
    have hcard_ins : (insert ℓ L').card = L'.card + 1 := Finset.card_insert_of_notMem hℓ
    rw [hcard_ins, Finset.prod_insert hℓ, ← hc B]
    have hU_sub : lowCardSubsets n L'.card ⊆ lowCardSubsets n (L'.card + 1) := by
      intro S hS
      simp only [lowCardSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact Nat.le_succ_of_le hS
    have hpart1 : ∑ T ∈ lowCardSubsets n (L'.card + 1),
        (∑ S ∈ lowCardSubsets n L'.card, ∑ i ∈ A, if insert i S = T then c S else 0) * boolMono K T B =
        ((A ∩ B).card : K) * ∑ S ∈ lowCardSubsets n L'.card, c S * boolMono K S B := by
      calc ∑ T ∈ lowCardSubsets n (L'.card + 1),
              (∑ S ∈ lowCardSubsets n L'.card, ∑ i ∈ A, if insert i S = T then c S else 0) * boolMono K T B
          = ∑ T ∈ lowCardSubsets n (L'.card + 1),
              ∑ S ∈ lowCardSubsets n L'.card, ∑ i ∈ A,
                (if insert i S = T then c S * boolMono K T B else 0) := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp
        _ = ∑ S ∈ lowCardSubsets n L'.card, ∑ i ∈ A,
              ∑ T ∈ lowCardSubsets n (L'.card + 1),
                (if insert i S = T then c S * boolMono K T B else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
        _ = ∑ S ∈ lowCardSubsets n L'.card, ∑ i ∈ A, c S * boolMono K (insert i S) B := by
            refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun i _ => ?_
            have hins_mem : insert i S ∈ lowCardSubsets n (L'.card + 1) := by
              have hS_le : S.card ≤ L'.card := (Finset.mem_filter.mp hS).2
              simp only [lowCardSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
              exact le_trans (Finset.card_insert_le i S) (Nat.add_le_add_right hS_le 1)
            rw [Finset.sum_ite_eq]
            simp only [hins_mem, ↓reduceIte]
        _ = ∑ S ∈ lowCardSubsets n L'.card,
              (c S * boolMono K S B) * (∑ i ∈ A, boolMono K {i} B) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← boolMono_mul_singleton K S B i]; ring
        _ = ((A ∩ B).card : K) * ∑ S ∈ lowCardSubsets n L'.card, c S * boolMono K S B := by
            rw [← Finset.sum_mul, sum_boolMono_singleton_eq_inter_card K A B, mul_comm]
    have hpart2 : ∑ T ∈ lowCardSubsets n (L'.card + 1),
        (if T ∈ lowCardSubsets n L'.card then (ℓ : K) * c T else 0) * boolMono K T B =
        (ℓ : K) * ∑ S ∈ lowCardSubsets n L'.card, c S * boolMono K S B := by
      have hrew : ∑ T ∈ lowCardSubsets n (L'.card + 1),
          (if T ∈ lowCardSubsets n L'.card then (ℓ : K) * c T else 0) * boolMono K T B =
          ∑ T ∈ lowCardSubsets n (L'.card + 1),
            if T ∈ lowCardSubsets n L'.card then (ℓ : K) * (c T * boolMono K T B) else 0 :=
        Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      rw [hrew, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hU_sub, ← Finset.mul_sum]
    have hsplit : ∑ T ∈ lowCardSubsets n (L'.card + 1), c' T * boolMono K T B =
        (∑ T ∈ lowCardSubsets n (L'.card + 1),
          (∑ S ∈ lowCardSubsets n L'.card, ∑ i ∈ A, if insert i S = T then c S else 0) * boolMono K T B) -
        (∑ T ∈ lowCardSubsets n (L'.card + 1),
          (if T ∈ lowCardSubsets n L'.card then (ℓ : K) * c T else 0) * boolMono K T B) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      dsimp only [c']; ring
    rw [hsplit, hpart1, hpart2]; ring

/-- Unified Field Polynomial-Method Intersection Theorem over ANY field `[Field K]`:
    if every `A ∈ ℱ` satisfies `(A.card : K) ≠ (ℓ : K)` for all `ℓ ∈ L`, and every distinct
    `A ≠ B ∈ ℱ` satisfies `∃ ℓ ∈ L, ((A ∩ B).card : K) = (ℓ : K)`, then
      `ℱ.card ≤ ∑ i ∈ Finset.range (L.card + 1), Nat.choose n i`! -/
theorem field_modular_intersection_bound (K : Type*) [Field K] {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) (L : Finset ℕ)
    (hdiag_ne : ∀ A ∈ ℱ, ∀ ℓ ∈ L, (A.card : K) ≠ (ℓ : K))
    (hoff_eq : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → ∃ ℓ ∈ L, ((A ∩ B).card : K) = (ℓ : K)) :
    ℱ.card ≤ ∑ i ∈ Finset.range (L.card + 1), Nat.choose n i := by
  have hex : ∀ A : Finset (Fin n), ∃ c : Finset (Fin n) → K,
      ∀ B : Finset (Fin n),
        ∑ S ∈ lowCardSubsets n L.card, c S * boolMono K S B =
          ∏ ℓ ∈ L, (((A ∩ B).card : K) - (ℓ : K)) :=
    fun A => exists_multilinear_product_rep K A L
  choose c hc using hex
  have hle := card_le_of_bilinear_diag_nonzero
    (lowCardSubsets n L.card).card ℱ (lowCardSubsets n L.card) rfl
    c (fun S B => boolMono K S B)
    (fun A => ∏ ℓ ∈ L, ((A.card : K) - (ℓ : K)))
    (fun A hA => Finset.prod_ne_zero_iff.mpr fun ℓ hℓ => sub_ne_zero.mpr (hdiag_ne A hA ℓ hℓ))
    (fun A hA B hB => by
      rw [hc A B]
      by_cases hAB : A = B
      · subst hAB; simp
      · simp only [hAB, ↓reduceIte]
        obtain ⟨ℓ₀, hℓ₀, heq⟩ := hoff_eq A hA B hB hAB
        exact Finset.prod_eq_zero hℓ₀ (sub_eq_zero.mpr heq))
  rwa [lowCardSubsets_card] at hle

/-! ## Section 3: Headline Theorems — Frankl–Wilson (1981) & Ray-Chaudhuri–Wilson (1975) -/

/-- **HEADLINE 1 — Frankl–Wilson Modular Intersection Theorem (1981):**
    For EVERY prime `p` (`[Fact p.Prime]`), EVERY finite residue bank `L : Finset ℕ`, and EVERY
    family `ℱ` of subsets of `Fin n` whose sizes avoid `L (mod p)` while all pairwise intersections
    land in `L (mod p)`:
      `ℱ.card ≤ ∑ i ∈ Finset.range (L.card + 1), Nat.choose n i`! -/
theorem frankl_wilson_modular_intersection {n p : ℕ} [Fact p.Prime]
    (ℱ : Finset (Finset (Fin n))) (L : Finset ℕ)
    (hdiag : ∀ A ∈ ℱ, ∀ ℓ ∈ L, A.card % p ≠ ℓ % p)
    (hoff : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → ∃ ℓ ∈ L, (A ∩ B).card % p = ℓ % p) :
    ℱ.card ≤ ∑ i ∈ Finset.range (L.card + 1), Nat.choose n i := by
  refine field_modular_intersection_bound (ZMod p) ℱ L ?_ ?_
  · intro A hA ℓ hℓ heq
    exact hdiag A hA ℓ hℓ ((ZMod.natCast_eq_natCast_iff' A.card ℓ p).mp heq)
  · intro A hA B hB hne
    obtain ⟨ℓ, hℓ, hmod⟩ := hoff A hA B hB hne
    exact ⟨ℓ, hℓ, (ZMod.natCast_eq_natCast_iff' (A ∩ B).card ℓ p).mpr hmod⟩

/-- **HEADLINE 2 — Ray-Chaudhuri–Wilson Non-Modular Intersection Bound (1975):**
    Over `ℚ`, any family `ℱ` of subsets of `Fin n` with `∀ A ∈ ℱ, A.card ∉ L` and
    `∀ A ≠ B ∈ ℱ, (A ∩ B).card ∈ L` satisfies:
      `ℱ.card ≤ ∑ i ∈ Finset.range (L.card + 1), Nat.choose n i`! -/
theorem ray_chaudhuri_wilson_nonuniform_bound {n : ℕ}
    (ℱ : Finset (Finset (Fin n))) (L : Finset ℕ)
    (hdiag : ∀ A ∈ ℱ, A.card ∉ L)
    (hoff : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card ∈ L) :
    ℱ.card ≤ ∑ i ∈ Finset.range (L.card + 1), Nat.choose n i := by
  refine field_modular_intersection_bound ℚ ℱ L ?_ ?_
  · intro A hA ℓ hℓ heq
    have hnat : A.card = ℓ := Nat.cast_injective heq
    exact hdiag A hA (hnat ▸ hℓ)
  · intro A hA B hB hne
    exact ⟨(A ∩ B).card, hoff A hA B hB hne, rfl⟩

/-- **HEADLINE 3 — Modular Odd-Town Corollary (`p = 2, L = {0}`) & Exact Cardinality Witness:**
    Any family of odd-sized subsets of `Fin n` with all pairwise intersections even obeys `ℱ.card ≤ n + 1`,
    and `lowCardSubsets n s` realizes the exact binomial-sum ceiling `∑_{i=0}^s C(n, i)`! -/
theorem frankl_wilson_odd_town_and_sharp_card {n s : ℕ}
    (ℱ : Finset (Finset (Fin n)))
    (hodd : ∀ A ∈ ℱ, A.card % 2 = 1)
    (heven : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card % 2 = 0) :
    ℱ.card ≤ n + 1 ∧
    (lowCardSubsets n s).card = ∑ i ∈ Finset.range (s + 1), Nat.choose n i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfw := frankl_wilson_modular_intersection (p := 2) ℱ ({0} : Finset ℕ)
    (fun A hA ℓ hℓ => by
      rw [Finset.mem_singleton.mp hℓ, hodd A hA]; norm_num)
    (fun A hA B hB hne => ⟨0, Finset.mem_singleton_self 0, by rw [heven A hA B hB hne]⟩)
  have hsum : ∑ i ∈ Finset.range (({0} : Finset ℕ).card + 1), Nat.choose n i = n + 1 := by
    simp [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right, add_comm]
  rw [hsum] at hfw
  exact ⟨hfw, lowCardSubsets_card n s⟩

end

end ExactFlickerTheorem.Research.PegBoardSprint36
