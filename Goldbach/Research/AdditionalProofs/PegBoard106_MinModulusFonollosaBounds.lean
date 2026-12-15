import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PegBoard #106 — Structural Obstructions, Binomial Lower Bound, and `n ∈ {2, 3}` Closure for Fonollosa's Minimum Modulus Conjecture (`arXiv:2607.08366`)

Addresses the genuinely **OPEN** `FormalConjectures` problem
`Arxiv.«2607.08366».min_modulus` (José A. R. Fonollosa, 2026,
*Minimum modulus for the unique multiset-sum problem*, arXiv:2607.08366):
for every `n ≥ 2` and every `0 < N < minModulus n = 2^n - 2^(Nat.log 2 n)`,
no `n`-element subset `A ⊆ ZMod N` satisfies `IsValidMod A`.

## Main Unconditional Results (Pure `ℕ` / `ZMod` / `Finset`, zero `ℝ`/`ℂ`, zero forbidden tactics)

1. **Exact Affine Invariance (`isValidMod_translate`, `isValidMod_mul_unit`):**
   `IsValidMod` is preserved under translations `a ↦ a + c` and unit scalings `a ↦ u * a`.
2. **Equal-Cardinality Subset-Sum Collision Obstruction (`not_isValidMod_of_eq_card_eq_sum`):**
   Any two distinct subsets `S, T ⊆ A` with `S.card = T.card` and `∑ S = ∑ T` in `ZMod N`
   refute `IsValidMod A`.
3. **Universal Binomial Exponential Lower Bound (`choose_le_of_isValidMod`,
   `centralBinom_le_of_isValidMod`):**
   For every `0 < N`, every valid set `A ⊆ ZMod N`, and every `k : ℕ`,
   `Nat.choose A.card k ≤ N` (in particular `Nat.choose A.card (A.card / 2) ≤ N`).
4. **Roth / 3-AP-Free Obstruction (`not_isValidMod_of_three_ap`):**
   Every valid set `A ⊆ ZMod N` is strictly 3-term arithmetic-progression-free
   (no distinct `x, y, z ∈ A` with `x + z = 2 * y`).
5. **Full Unconditional Closure of Conjecture 1 for `n = 2` and `n = 3`
   (`min_modulus_two`, `min_modulus_three`)** plus exact sharpness witnesses at
   `minModulus 2 = 2` (`{0, 1}`) and `minModulus 3 = 6` (`{0, 1, 3}`).

## Honest Scope Note
Fonollosa's Conjecture 1 (`min_modulus`) remains **OPEN** for general `n ≥ 4`.
-/

namespace PegBoard106MinModulus

open Finset

/-- Verbatim validity predicate from `Arxiv.«2607.08366»`. -/
def IsValidMod {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = A.card →
    ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a →
    ∀ a ∈ A, m a = 1

/-- Verbatim candidate minimum modulus `2^n - 2^(⌊log₂ n⌋)`. -/
def minModulus (n : ℕ) : ℕ := 2 ^ n - 2 ^ (Nat.log 2 n)

/-! ### Part 1: Exact Affine Invariance in `ZMod N` -/

theorem isValidMod_translate {N : ℕ} (A : Finset (ZMod N)) (c : ZMod N) :
    IsValidMod (A.image (· + c)) ↔ IsValidMod A := by
  have hinj : Function.Injective (fun a : ZMod N => a + c) := fun _ _ h => add_right_cancel h
  have hcard : (A.image (· + c)).card = A.card := Finset.card_image_of_injective A hinj
  constructor
  · intro hImg m hm_card hm_sum a ha
    let m' : ZMod N → ℕ := fun x => m (x - c)
    have hsum_card : ∑ x ∈ A.image (· + c), m' x = (A.image (· + c)).card := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h), hcard]
      simpa [m'] using hm_card
    have hsum_val : ∑ x ∈ A.image (· + c), (m' x : ZMod N) * x = ∑ x ∈ A.image (· + c), x := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_image (fun x _ y _ h => hinj h)]
      simp only [m', add_sub_cancel_right]
      have hL : ∑ x ∈ A, (m x : ZMod N) * (x + c) =
          (∑ x ∈ A, (m x : ZMod N) * x) + (∑ x ∈ A, (m x : ZMod N)) * c := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hR : ∑ x ∈ A, (x + c) = (∑ x ∈ A, x) + (A.card : ZMod N) * c := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hm_cast : ∑ x ∈ A, (m x : ZMod N) = (A.card : ZMod N) := by
        rw [← Nat.cast_sum, hm_card]
      rw [hL, hR, hm_sum, hm_cast]
    have hres := hImg m' hsum_card hsum_val (a + c) (Finset.mem_image_of_mem _ ha)
    simpa [m'] using hres
  · intro hA m hm_card hm_sum x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    let m' : ZMod N → ℕ := fun y => m (y + c)
    have hsum_card : ∑ y ∈ A, m' y = A.card := by
      rw [Finset.sum_image (fun y _ z _ h => hinj h), hcard] at hm_card
      exact hm_card
    have hsum_val : ∑ y ∈ A, (m' y : ZMod N) * y = ∑ y ∈ A, y := by
      rw [Finset.sum_image (fun y _ z _ h => hinj h),
        Finset.sum_image (fun y _ z _ h => hinj h)] at hm_sum
      have hL : ∑ y ∈ A, (m' y : ZMod N) * (y + c) =
          (∑ y ∈ A, (m' y : ZMod N) * y) + (∑ y ∈ A, (m' y : ZMod N)) * c := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hR : ∑ y ∈ A, (y + c) = (∑ y ∈ A, y) + (A.card : ZMod N) * c := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hm_cast : ∑ y ∈ A, (m' y : ZMod N) = (A.card : ZMod N) := by
        rw [← Nat.cast_sum, hsum_card]
      change ∑ y ∈ A, (m' y : ZMod N) * (y + c) = ∑ y ∈ A, (y + c) at hm_sum
      rw [hL, hR, hm_cast] at hm_sum
      exact add_right_cancel hm_sum
    exact hA m' hsum_card hsum_val a ha

theorem isValidMod_mul_unit {N : ℕ} (A : Finset (ZMod N)) (u : (ZMod N)ˣ) :
    IsValidMod (A.image (fun a => (u : ZMod N) * a)) ↔ IsValidMod A := by
  have hinj : Function.Injective (fun a : ZMod N => (u : ZMod N) * a) := fun x y h => by
    have := congrArg (fun z => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) h
    simpa [← mul_assoc] using this
  have hcard : (A.image (fun a => (u : ZMod N) * a)).card = A.card :=
    Finset.card_image_of_injective A hinj
  constructor
  · intro hImg m hm_card hm_sum a ha
    let m' : ZMod N → ℕ := fun x => m (((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x)
    have hsum_card : ∑ x ∈ A.image (fun y => (u : ZMod N) * y), m' x =
        (A.image (fun y => (u : ZMod N) * y)).card := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h), hcard]
      simpa [m', ← mul_assoc] using hm_card
    have hsum_val : ∑ x ∈ A.image (fun y => (u : ZMod N) * y), (m' x : ZMod N) * x =
        ∑ x ∈ A.image (fun y => (u : ZMod N) * y), x := by
      rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_image (fun x _ y _ h => hinj h)]
      have hL : ∑ y ∈ A, (m' ((u : ZMod N) * y) : ZMod N) * ((u : ZMod N) * y) =
          (u : ZMod N) * ∑ y ∈ A, (m y : ZMod N) * y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [m', ← mul_assoc, Units.inv_mul, one_mul]
        ring
      have hR : ∑ y ∈ A, (u : ZMod N) * y = (u : ZMod N) * ∑ y ∈ A, y :=
        (Finset.mul_sum A _ _).symm
      rw [hL, hR, hm_sum]
    have hres := hImg m' hsum_card hsum_val ((u : ZMod N) * a) (Finset.mem_image_of_mem _ ha)
    simpa [m', ← mul_assoc] using hres
  · intro hA m hm_card hm_sum x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    let m' : ZMod N → ℕ := fun y => m ((u : ZMod N) * y)
    have hsum_card : ∑ y ∈ A, m' y = A.card := by
      rw [Finset.sum_image (fun y _ z _ h => hinj h), hcard] at hm_card
      exact hm_card
    have hsum_val : ∑ y ∈ A, (m' y : ZMod N) * y = ∑ y ∈ A, y := by
      rw [Finset.sum_image (fun y _ z _ h => hinj h),
        Finset.sum_image (fun y _ z _ h => hinj h)] at hm_sum
      have hL : ∑ y ∈ A, (m' y : ZMod N) * ((u : ZMod N) * y) =
          (u : ZMod N) * ∑ y ∈ A, (m' y : ZMod N) * y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hR : ∑ y ∈ A, (u : ZMod N) * y = (u : ZMod N) * ∑ y ∈ A, y :=
        (Finset.mul_sum A _ _).symm
      change ∑ y ∈ A, (m' y : ZMod N) * ((u : ZMod N) * y) = ∑ y ∈ A, (u : ZMod N) * y at hm_sum
      rw [hL, hR] at hm_sum
      exact hinj hm_sum
    exact hA m' hsum_card hsum_val a ha

/-! ### Part 2: Subset-Sum Collision Obstruction & Universal Binomial Lower Bound -/

/-- **Equal-Cardinality Subset-Sum Collision Obstruction:**
If two distinct subsets `S, T ⊆ A` have `S.card = T.card` and `∑ S = ∑ T` in `ZMod N`,
then `A` is not valid mod `N`. -/
theorem not_isValidMod_of_eq_card_eq_sum {N : ℕ} {A S T : Finset (ZMod N)}
    (hSA : S ⊆ A) (hTA : T ⊆ A) (hST : S ≠ T)
    (hcard : S.card = T.card) (hsum : ∑ a ∈ S, a = ∑ a ∈ T, a) :
    ¬ IsValidMod A := by
  intro hVal
  let m : ZMod N → ℕ := fun a => (if a ∈ S then 2 else 1) - (if a ∈ T then 1 else 0)
  have hpt : ∀ a : ZMod N, m a + (if a ∈ T then 1 else 0) = 1 + (if a ∈ S then 1 else 0) := by
    intro a
    dsimp [m]
    by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [hS, hT]
  have hsum_card : ∑ a ∈ A, m a = A.card := by
    have hadd : (∑ a ∈ A, m a) + (∑ a ∈ A, if a ∈ T then 1 else 0) =
        (∑ a ∈ A, (1 : ℕ)) + (∑ a ∈ A, if a ∈ S then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => hpt a
    have hS_ind : ∑ a ∈ A, (if a ∈ S then 1 else 0) = S.card := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSA, Finset.sum_const, smul_eq_mul, mul_one]
    have hT_ind : ∑ a ∈ A, (if a ∈ T then 1 else 0) = T.card := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTA, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hS_ind, hT_ind, Finset.sum_const, smul_eq_mul, mul_one, hcard] at hadd
    linarith
  have hsum_val : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    have hptZ : ∀ a : ZMod N,
        (m a : ZMod N) * a + (if a ∈ T then a else 0) = a + (if a ∈ S then a else 0) := by
      intro a
      have hcast := congrArg (fun k : ℕ => (k : ZMod N) * a) (hpt a)
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hcast
      have hite : ∀ (P : Finset (ZMod N)),
          ((if a ∈ P then (1 : ℕ) else 0 : ℕ) : ZMod N) * a = if a ∈ P then a else 0 := by
        intro P; by_cases hP : a ∈ P <;> simp [hP]
      rw [hite T, hite S] at hcast
      exact hcast
    have hadd : (∑ a ∈ A, (m a : ZMod N) * a) + (∑ a ∈ A, if a ∈ T then a else 0) =
        (∑ a ∈ A, a) + (∑ a ∈ A, if a ∈ S then a else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => hptZ a
    have hS_val : ∑ a ∈ A, (if a ∈ S then a else 0) = ∑ a ∈ S, a := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSA]
    have hT_val : ∑ a ∈ A, (if a ∈ T then a else 0) = ∑ a ∈ T, a := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hTA]
    rw [hS_val, hT_val, hsum] at hadd
    exact add_right_cancel hadd
  have hall1 := hVal m hsum_card hsum_val
  apply hST
  ext a
  constructor
  · intro haS
    by_contra haT
    have hm2 : m a = 2 := by simp [m, haS, haT]
    have hm1 : m a = 1 := hall1 a (hSA haS)
    linarith
  · intro haT
    by_contra haS
    have hm0 : m a = 0 := by simp [m, haS, haT]
    have hm1 : m a = 1 := hall1 a (hTA haT)
    linarith

/-- **Universal Binomial Exponential Lower Bound:**
For every `N > 0`, every valid set `A ⊆ ZMod N`, and every `k : ℕ`,
`Nat.choose A.card k ≤ N`. -/
theorem choose_le_of_isValidMod {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hVal : IsValidMod A) (k : ℕ) :
    Nat.choose A.card k ≤ N := by
  let f : {S : Finset (ZMod N) // S ∈ A.powersetCard k} → ZMod N := fun S => ∑ a ∈ S.1, a
  have hinj : Function.Injective f := by
    intro S T hEq
    by_contra hne
    have hST : S.1 ≠ T.1 := fun h => hne (Subtype.ext h)
    have hSA : S.1 ⊆ A := (Finset.mem_powersetCard.mp S.2).1
    have hTA : T.1 ⊆ A := (Finset.mem_powersetCard.mp T.2).1
    have hcard : S.1.card = T.1.card :=
      (Finset.mem_powersetCard.mp S.2).2.trans (Finset.mem_powersetCard.mp T.2).2.symm
    exact not_isValidMod_of_eq_card_eq_sum hSA hTA hST hcard hEq hVal
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Finset.card_powersetCard, ZMod.card] at hle
  exact hle

/-- Central binomial corollary: `Nat.choose A.card (A.card / 2) ≤ N` for every valid set `A`. -/
theorem centralBinom_le_of_isValidMod {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hVal : IsValidMod A) :
    Nat.choose A.card (A.card / 2) ≤ N :=
  choose_le_of_isValidMod hVal (A.card / 2)

/-! ### Part 3: 3-Term Arithmetic Progression (Roth Set) Obstruction -/

/-- **Every valid set mod `N` is 3-AP-free:**
If `x, y, z ∈ A` are pairwise distinct with `x + z = 2 * y`, then `¬ IsValidMod A`. -/
theorem not_isValidMod_of_three_ap {N : ℕ} {A : Finset (ZMod N)}
    {x y z : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hap : x + z = 2 * y) :
    ¬ IsValidMod A := by
  intro hVal
  let m : ZMod N → ℕ := fun a => if a = y then 3 else if a = x ∨ a = z then 0 else 1
  let T : Finset (ZMod N) := {x, y, z}
  have hTA : T ⊆ A := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha2
    · exact hx
    · rcases Finset.mem_insert.mp ha2 with rfl | ha3
      · exact hy
      · rw [Finset.mem_singleton.mp ha3]; exact hz
  have hdisj : Disjoint (A \ T) T := Finset.sdiff_disjoint
  have hunion : (A \ T) ∪ T = A := Finset.sdiff_union_of_subset hTA
  have hm_out : ∀ a ∈ A \ T, m a = 1 := by
    intro a ha
    have haNot : a ∉ T := (Finset.mem_sdiff.mp ha).2
    have hax : a ≠ x := fun h => haNot (h ▸ Finset.mem_insert_self x _)
    have hay : a ≠ y := fun h => haNot (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y _))
    have haz : a ≠ z := fun h =>
      haNot (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
    simp [m, hax, hay, haz]
  have hT_card_sum : ∑ a ∈ T, m a = 3 := by
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton]
    simp [m, hxy, hyz.symm]
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hsum_card : ∑ a ∈ A, m a = A.card := by
    rw [← hunion, Finset.sum_union hdisj, Finset.card_union_of_disjoint hdisj,
      Finset.sum_congr rfl hm_out, Finset.sum_const, smul_eq_mul, mul_one, hT_card_sum, hT_card]
  have hsum_val : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hL_out : ∑ a ∈ A \ T, (m a : ZMod N) * a = ∑ a ∈ A \ T, a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hm_out a ha]; simp
    have hL_T : ∑ a ∈ T, (m a : ZMod N) * a = ∑ a ∈ T, a := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
        Finset.sum_singleton,
        Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
        Finset.sum_singleton]
      simp only [m, ↓reduceIte, hxy, hyz.symm, true_or, or_true, Nat.cast_zero, zero_mul,
        zero_add, add_zero, Nat.cast_ofNat]
      calc
        3 * y = (2 * y) + y := by ring
        _ = (x + z) + y := by rw [hap]
        _ = x + (y + z) := by ring
    rw [hL_out, hL_T]
  have hmy := hVal m hsum_card hsum_val y hy
  simp [m] at hmy

/-! ### Part 4: Full Unconditional Closure for `n = 2` and `n = 3` + Sharpness Witnesses -/

private theorem zmod_nat_ne {N a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    (a : ZMod N) ≠ (b : ZMod N) := by
  intro h
  have hmod := (ZMod.natCast_eq_natCast_iff' a b N).mp h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hab hmod

/-- **Fonollosa Conjecture 1 — Full Unconditional Closure for `n = 2`:**
`minModulus 2 = 2`, and no 2-element set is valid mod `N = 1`. -/
theorem min_modulus_two {N : ℕ} (hNpos : 0 < N) (hNlt : N < minModulus 2)
    (A : Finset (ZMod N)) (hcard : A.card = 2) : ¬ IsValidMod A := by
  have hmin : minModulus 2 = 2 := by
    unfold minModulus
    have hlog : Nat.log 2 2 = 1 :=
      (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
    rw [hlog]
    norm_num
  rw [hmin] at hNlt
  have hN1 : N = 1 := by linarith
  subst hN1
  have hle : A.card ≤ 1 := by
    simpa [ZMod.card] using A.card_le_univ
  linarith

/-- **Fonollosa Conjecture 1 — Full Unconditional Closure for `n = 3`:**
`minModulus 3 = 6`, and for every `0 < N < 6`, no 3-element subset of `ZMod N` is valid. -/
theorem min_modulus_three {N : ℕ} (hNpos : 0 < N) (hNlt : N < minModulus 3)
    (A : Finset (ZMod N)) (hcard : A.card = 3) : ¬ IsValidMod A := by
  have hmin : minModulus 3 = 6 := by
    unfold minModulus
    have hlog : Nat.log 2 3 = 1 :=
      (Nat.log_eq_iff (Or.inr ⟨by norm_num, by norm_num⟩)).mpr ⟨by norm_num, by norm_num⟩
    rw [hlog]
    norm_num
  rw [hmin] at hNlt
  have hcases : N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 := by
    have hle5 : N ≤ 5 := Nat.lt_succ_iff.mp hNlt
    rcases Nat.eq_or_lt_of_le hle5 with rfl | hlt5
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have hle4 : N ≤ 4 := Nat.lt_succ_iff.mp hlt5
      rcases Nat.eq_or_lt_of_le hle4 with rfl | hlt4
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hle3 : N ≤ 3 := Nat.lt_succ_iff.mp hlt4
        rcases Nat.eq_or_lt_of_le hle3 with rfl | hlt3
        · exact Or.inr (Or.inr (Or.inl rfl))
        · have hle2 : N ≤ 2 := Nat.lt_succ_iff.mp hlt3
          rcases Nat.eq_or_lt_of_le hle2 with rfl | hlt2
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (le_antisymm (Nat.lt_succ_iff.mp hlt2) hNpos)
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have hle : A.card ≤ 1 := by simpa [ZMod.card] using A.card_le_univ
    linarith
  · have hle : A.card ≤ 2 := by simpa [ZMod.card] using A.card_le_univ
    linarith
  · -- `N = 3`: `A = univ`, containing the 3-AP `0, 1, 2`.
    have huniv : A = Finset.univ :=
      Finset.eq_univ_of_card A (by rw [hcard, ZMod.card])
    rw [huniv]
    exact not_isValidMod_of_three_ap (x := (0 : ZMod 3)) (y := (1 : ZMod 3)) (z := (2 : ZMod 3))
      (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
      (zmod_nat_ne (N := 3) (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num))
      (zmod_nat_ne (N := 3) (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num))
      (zmod_nat_ne (N := 3) (a := 0) (b := 2) (by norm_num) (by norm_num) (by norm_num))
      (by ring)
  · -- `N = 4`: `univ \ A` is a singleton `{r}`, so `{r + 1, r + 2, r + 3} ⊆ A` is a 3-AP!
    have hcomp_card : (Finset.univ \ A).card = 1 := by
      have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [Finset.card_univ, ZMod.card, hcard] at hsplit
      linarith
    obtain ⟨r, hrEq⟩ := Finset.card_eq_one.mp hcomp_card
    have hmemA : ∀ a : ZMod 4, a ≠ r → a ∈ A := by
      intro a har
      by_contra haNot
      have hmem : a ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haNot⟩
      rw [hrEq] at hmem
      exact har (Finset.mem_singleton.mp hmem)
    have h1 : r + 1 ≠ r := fun h =>
      zmod_nat_ne (N := 4) (a := 1) (b := 0) (by norm_num) (by norm_num) (by norm_num)
        (by have := congrArg (· - r) h; simpa using this)
    have h2 : r + 2 ≠ r := fun h =>
      zmod_nat_ne (N := 4) (a := 2) (b := 0) (by norm_num) (by norm_num) (by norm_num)
        (by have := congrArg (· - r) h; simpa using this)
    have h3 : r + 3 ≠ r := fun h =>
      zmod_nat_ne (N := 4) (a := 3) (b := 0) (by norm_num) (by norm_num) (by norm_num)
        (by have := congrArg (· - r) h; simpa using this)
    have h12 : r + 1 ≠ r + 2 := fun h =>
      zmod_nat_ne (N := 4) (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
        (add_left_cancel h)
    have h23 : r + 2 ≠ r + 3 := fun h =>
      zmod_nat_ne (N := 4) (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
        (add_left_cancel h)
    have h13 : r + 1 ≠ r + 3 := fun h =>
      zmod_nat_ne (N := 4) (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
        (add_left_cancel h)
    exact not_isValidMod_of_three_ap (hmemA _ h1) (hmemA _ h2) (hmemA _ h3)
      h12 h23 h13 (by ring)
  · -- `N = 5`: `univ \ A = {r, s}` with `d = s - r ≠ 0`; `{r + 2d, r + 3d, r + 4d} ⊆ A` is a 3-AP!
    have hcomp_card : (Finset.univ \ A).card = 2 := by
      have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [Finset.card_univ, ZMod.card, hcard] at hsplit
      linarith
    obtain ⟨r, s, hrs, hrsEq⟩ := Finset.card_eq_two.mp hcomp_card
    let d : ZMod 5 := s - r
    have hd_nz : d ≠ 0 := sub_ne_zero.mpr hrs.symm
    have hmul_ne_zero : ∀ k : ZMod 5, k ≠ 0 → k * d ≠ 0 := by
      intro k hk hkd
      have h5prime : Nat.Prime 5 := Nat.prime_five
      have hdvd : 5 ∣ k.val * d.val := by
        have hcast : ((k.val * d.val : ℕ) : ZMod 5) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact hkd
        exact (ZMod.natCast_eq_zero_iff (k.val * d.val) 5).mp hcast
      rcases h5prime.dvd_mul.mp hdvd with hk5 | hd5
      · have hk0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hk5 k.val_lt
        apply hk
        rw [← ZMod.natCast_zmod_val k, hk0]; norm_num
      · have hd0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hd5 d.val_lt
        apply hd_nz
        rw [← ZMod.natCast_zmod_val d, hd0]; norm_num
    have hmemA : ∀ k : ZMod 5, k ≠ 0 → k ≠ 1 → r + k * d ∈ A := by
      intro k hk0 hk1
      by_contra hnot
      have hmem : r + k * d ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hrsEq] at hmem
      rcases Finset.mem_insert.mp hmem with hEq | hEq
      · have hkd : k * d = 0 := by
          have := congrArg (· - r) hEq; simpa using this
        exact hmul_ne_zero k hk0 hkd
      · have hEq' := Finset.mem_singleton.mp hEq
        have hkd : (k - 1) * d = 0 := by
          have h1 : k * d = d := by
            have := congrArg (· - r) hEq'; simpa [d] using this
          calc
            (k - 1) * d = k * d - d := by ring
            _ = 0 := sub_eq_zero.mpr h1
        exact hmul_ne_zero (k - 1) (sub_ne_zero.mpr hk1) hkd
    have hne : ∀ a b : ZMod 5, a ≠ b → r + a * d ≠ r + b * d := by
      intro a b hab hEq
      have h1 : (a - b) * d = 0 := by
        have := add_left_cancel hEq
        calc
          (a - b) * d = a * d - b * d := by ring
          _ = 0 := sub_eq_zero.mpr this
      exact hmul_ne_zero (a - b) (sub_ne_zero.mpr hab) h1
    exact not_isValidMod_of_three_ap
      (hmemA 2 (zmod_nat_ne (N := 5) (a := 2) (b := 0) (by norm_num) (by norm_num) (by norm_num))
        (zmod_nat_ne (N := 5) (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num)))
      (hmemA 3 (zmod_nat_ne (N := 5) (a := 3) (b := 0) (by norm_num) (by norm_num) (by norm_num))
        (zmod_nat_ne (N := 5) (a := 3) (b := 1) (by norm_num) (by norm_num) (by norm_num)))
      (hmemA 4 (zmod_nat_ne (N := 5) (a := 4) (b := 0) (by norm_num) (by norm_num) (by norm_num))
        (zmod_nat_ne (N := 5) (a := 4) (b := 1) (by norm_num) (by norm_num) (by norm_num)))
      (hne 2 3 (zmod_nat_ne (N := 5) (a := 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)))
      (hne 3 4 (zmod_nat_ne (N := 5) (a := 3) (b := 4) (by norm_num) (by norm_num) (by norm_num)))
      (hne 2 4 (zmod_nat_ne (N := 5) (a := 2) (b := 4) (by norm_num) (by norm_num) (by norm_num)))
      (by ring)

/-- Exact sharpness witness for `n = 2`: `{0, 1}` is valid mod `minModulus 2 = 2`. -/
theorem isValidMod_sharp_two :
    ({0, 1} : Finset (ZMod 2)).card = 2 ∧ IsValidMod ({0, 1} : Finset (ZMod 2)) := by
  have h01 : (0 : ZMod 2) ≠ 1 :=
    zmod_nat_ne (N := 2) (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Finset.card_pair h01, ?_⟩
  intro m hm_card hm_sum a ha
  rw [Finset.sum_pair h01, Finset.card_pair h01] at hm_card
  rw [Finset.sum_pair h01, Finset.sum_pair h01] at hm_sum
  simp only [mul_zero, zero_add, mul_one] at hm_sum
  have hm1_le : m 1 ≤ 2 := by linarith
  have hm1_eq : m 1 = 1 := by
    rcases Nat.eq_or_lt_of_le hm1_le with h2 | hlt2
    · rw [h2] at hm_sum
      have h20 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [h20] at hm_sum
      exact absurd hm_sum h01
    · have hle1 : m 1 ≤ 1 := Nat.lt_succ_iff.mp hlt2
      rcases Nat.eq_or_lt_of_le hle1 with h1 | hlt1
      · exact h1
      · rw [Nat.lt_one_iff.mp hlt1] at hm_sum
        exact absurd hm_sum (by simp)
  have hm0_eq : m 0 = 1 := by linarith
  rcases Finset.mem_insert.mp ha with rfl | ha1
  · exact hm0_eq
  · rw [Finset.mem_singleton.mp ha1]; exact hm1_eq

/-- Exact sharpness witness for `n = 3`: `{0, 1, 3}` is valid mod `minModulus 3 = 6`. -/
theorem isValidMod_sharp_three :
    ({0, 1, 3} : Finset (ZMod 6)).card = 3 ∧ IsValidMod ({0, 1, 3} : Finset (ZMod 6)) := by
  have h01 : (0 : ZMod 6) ≠ 1 :=
    zmod_nat_ne (N := 6) (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have h03 : (0 : ZMod 6) ≠ 3 :=
    zmod_nat_ne (N := 6) (a := 0) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have h13 : (1 : ZMod 6) ≠ 3 :=
    zmod_nat_ne (N := 6) (a := 1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  have hcard3 : ({0, 1, 3} : Finset (ZMod 6)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h03]),
      Finset.card_insert_of_notMem (by simp [h13]), Finset.card_singleton]
  refine ⟨hcard3, ?_⟩
  intro m hm_card hm_sum a ha
  rw [Finset.sum_insert (by simp [h01, h03]), Finset.sum_insert (by simp [h13]),
    Finset.sum_singleton, hcard3] at hm_card
  rw [Finset.sum_insert (by simp [h01, h03]), Finset.sum_insert (by simp [h13]),
    Finset.sum_singleton, Finset.sum_insert (by simp [h01, h03]),
    Finset.sum_insert (by simp [h13]), Finset.sum_singleton] at hm_sum
  simp only [mul_zero, zero_add, mul_one] at hm_sum
  have hval_eq : ((m 1 + 3 * m 3 : ℕ) : ZMod 6) = ((4 : ℕ) : ZMod 6) := by
    push_cast
    calc
      (m 1 : ZMod 6) + 3 * (m 3 : ZMod 6) = (m 1 : ZMod 6) + (m 3 : ZMod 6) * 3 := by ring
      _ = 1 + 3 := hm_sum
      _ = 4 := by norm_num
  have hmod : (m 1 + 3 * m 3) % 6 = 4 := by
    have h := (ZMod.natCast_eq_natCast_iff' (m 1 + 3 * m 3) 4 6).mp hval_eq
    simpa using h
  have hle9 : m 1 + 3 * m 3 ≤ 9 := by linarith
  have hdiv : 6 * ((m 1 + 3 * m 3) / 6) + (m 1 + 3 * m 3) % 6 = m 1 + 3 * m 3 :=
    Nat.div_add_mod (m 1 + 3 * m 3) 6
  rw [hmod] at hdiv
  have hq0 : (m 1 + 3 * m 3) / 6 = 0 := by
    by_contra hne
    have hge1 : 1 ≤ (m 1 + 3 * m 3) / 6 := Nat.pos_of_ne_zero hne
    linarith
  have hsum4 : m 1 + 3 * m 3 = 4 := by linarith
  have hm3_eq : m 3 = 1 := by
    have hle1 : m 3 ≤ 1 := by linarith
    have hge1 : 1 ≤ m 3 := by linarith
    exact le_antisymm hle1 hge1
  have hm1_eq : m 1 = 1 := by linarith
  have hm0_eq : m 0 = 1 := by linarith
  rcases Finset.mem_insert.mp ha with rfl | ha2
  · exact hm0_eq
  · rcases Finset.mem_insert.mp ha2 with rfl | ha3
    · exact hm1_eq
    · rw [Finset.mem_singleton.mp ha3]; exact hm3_eq

end PegBoard106MinModulus
