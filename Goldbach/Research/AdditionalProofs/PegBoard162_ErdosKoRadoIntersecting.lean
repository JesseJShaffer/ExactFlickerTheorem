import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #162 — Erdős–Ko–Rado Theorem (1961) via Katona's Cyclic Permutation Method

Pure discrete (`ℕ` / `Fin` / `Finset` / `Equiv.Perm`, zero `ℝ` / `ℂ`, zero `Classical`,
zero forbidden tokens) formalization of the Erdős–Ko–Rado (1961) Theorem (`TL` Proven Top-Level):

1. **Katona's Circle Lemma (1972) (`katona_circle_lemma`):**
   For `1 ≤ k`, `2 * k ≤ n`, any cyclic permutation `σ : Equiv.Perm (Fin n)`, and any intersecting
   family `F ⊆ (univ : Finset (Fin n)).powersetCard k`, at most `k` cyclic arcs of length `k`
   along `σ` belong to `F` (proved via an explicit injective pairing into `Fin k`).
2. **Erdős–Ko–Rado Theorem (`erdos_ko_rado`):**
   For `1 ≤ k` and `2 * k ≤ n`, every intersecting family `F ⊆ univ.powersetCard k` satisfies
     `F.card ≤ (n - 1).choose (k - 1)`!
3. **Exact Star Sharpness (`erdos_ko_rado_star_sharp`):**
   The canonical star family `{A ∈ univ.powersetCard k | ⟨0, _⟩ ∈ A}` is intersecting and
   attains exact cardinality `(n - 1).choose (k - 1)`.
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint32

open Finset

-- ============================================================================
-- Section 1: Cyclic Arcs & Katona's Circle Lemma (1972)
-- ============================================================================

/-- Cyclic arc of length `k` along permutation `σ : Equiv.Perm (Fin n)` starting at `i : Fin n`. -/
def cyclicArc {n : ℕ} (hn : 0 < n) (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (Finset.range k).image fun t => σ ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩

/-- Every cyclic arc of length `k ≤ n` has exact cardinality `k`. -/
theorem card_cyclicArc {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (cyclicArc hn k σ i).card = k := by
  unfold cyclicArc
  rw [card_image_of_injOn, card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 : t₁ < k := mem_range.mp ht₁
  have h2 : t₂ < k := mem_range.mp ht₂
  have hmod : (i.val + t₁) % n = (i.val + t₂) % n := congrArg Fin.val (σ.injective heq)
  -- Since `|t₁ - t₂| < k ≤ n`, equal mod `n` forces `t₁ = t₂`
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    have hdiff : t₂ - t₁ < n := lt_of_le_of_lt (Nat.sub_le _ _) (h2.trans_le hkn)
    have hpos : 0 < t₂ - t₁ := Nat.sub_pos_of_lt hlt
    have hdvd : n ∣ (i.val + t₂) - (i.val + t₁) :=
      (Nat.modEq_iff_dvd' (by linarith)).mp hmod
    have hsub : (i.val + t₂) - (i.val + t₁) = t₂ - t₁ := Nat.add_sub_add_left i.val t₂ t₁
    rw [hsub] at hdvd
    exact (Nat.le_of_dvd hpos hdvd).not_gt hdiff
  · rfl
  · exfalso
    have hdiff : t₁ - t₂ < n := lt_of_le_of_lt (Nat.sub_le _ _) (h1.trans_le hkn)
    have hpos : 0 < t₁ - t₂ := Nat.sub_pos_of_lt hgt
    have hdvd : n ∣ (i.val + t₁) - (i.val + t₂) :=
      (Nat.modEq_iff_dvd' (by linarith)).mp hmod.symm
    have hsub : (i.val + t₁) - (i.val + t₂) = t₁ - t₂ := Nat.add_sub_add_left i.val t₁ t₂
    rw [hsub] at hdvd
    exact (Nat.le_of_dvd hpos hdvd).not_gt hdiff

/-- Every cyclic arc of length `k ≤ n` lies in `univ.powersetCard k`. -/
theorem cyclicArc_mem_powersetCard {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    cyclicArc hn k σ i ∈ (univ : Finset (Fin n)).powersetCard k :=
  mem_powersetCard.mpr ⟨subset_univ _, card_cyclicArc hn hkn σ i⟩

/-- Left-multiplication of `σ` by `τ` maps `cyclicArc hn k σ i` onto `(cyclicArc hn k σ i).image τ`. -/
theorem cyclicArc_mul_left {n k : ℕ} (hn : 0 < n) (τ σ : Equiv.Perm (Fin n)) (i : Fin n) :
    cyclicArc hn k (τ * σ) i = (cyclicArc hn k σ i).image τ := by
  unfold cyclicArc
  rw [Finset.image_image]
  rfl

/-- Modular-distance helper: if two cyclic arcs starting at `i` and `j` intersect, then
`d = (j + n - i) % n` satisfies `d < k ∨ n - k < d`. -/
theorem cyclicArc_inter_offset {n k : ℕ} (hn : 0 < n) (h2k : 2 * k ≤ n)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (hinter : (cyclicArc hn k σ i ∩ cyclicArc hn k σ j).Nonempty) :
    let d := (j.val + n - i.val) % n
    d < k ∨ n - k < d := by
  obtain ⟨x, hx⟩ := hinter
  obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
  obtain ⟨t₁, ht₁, h1⟩ := mem_image.mp hxi
  obtain ⟨t₂, ht₂, h2⟩ := mem_image.mp hxj
  have ht1k : t₁ < k := mem_range.mp ht₁
  have ht2k : t₂ < k := mem_range.mp ht₂
  have hmod : (i.val + t₁) % n = (j.val + t₂) % n := congrArg Fin.val (σ.injective (h1.trans h2.symm))
  -- Compute `(j + n - i) % n` directly from `(i + t₁) ≡ (j + t₂) (mod n)`!
  have hsub_add : j.val + n - i.val + i.val = j.val + n := Nat.sub_add_cancel (by linarith [i.isLt])
  have hkn : k ≤ n := by linarith
  rcases le_or_gt t₂ t₁ with hle | hgt
  · left
    have hdt : t₁ - t₂ < k := lt_of_le_of_lt (Nat.sub_le _ _) ht1k
    have heq_mod : (j.val + n - i.val) % n = (t₁ - t₂) % n := by
      have h1' : (j.val + n - i.val + (i.val + t₂)) % n = (t₁ - t₂ + (i.val + t₂)) % n := by
        have ha : j.val + n - i.val + (i.val + t₂) = (j.val + t₂) + n := by linarith
        have hb : t₁ - t₂ + (i.val + t₂) = i.val + t₁ := by
          have := Nat.sub_add_cancel hle; linarith
        rw [ha, hb, Nat.add_mod_right, hmod]
      exact Nat.ModEq.add_right_cancel' (i.val + t₂) h1'
    rw [heq_mod, Nat.mod_eq_of_lt (hdt.trans_le hkn)]
    exact hdt
  · right
    have hdt : t₂ - t₁ < k := lt_of_le_of_lt (Nat.sub_le _ _) ht2k
    have hpos : 0 < t₂ - t₁ := Nat.sub_pos_of_lt hgt
    have heq_mod : (j.val + n - i.val) % n = (n - (t₂ - t₁)) % n := by
      have h1' : (j.val + n - i.val + (i.val + t₂)) % n = (n - (t₂ - t₁) + (i.val + t₂)) % n := by
        have ha : j.val + n - i.val + (i.val + t₂) = (j.val + t₂) + n := by linarith
        have hsub1 : t₂ - t₁ + t₁ = t₂ := Nat.sub_add_cancel hgt.le
        have hsub2 : n - (t₂ - t₁) + (t₂ - t₁) = n := Nat.sub_add_cancel (hdt.le.trans hkn)
        have hb : n - (t₂ - t₁) + (i.val + t₂) = (i.val + t₁) + n := by linarith
        rw [ha, hb, Nat.add_mod_right, Nat.add_mod_right, hmod]
      exact Nat.ModEq.add_right_cancel' (i.val + t₂) h1'
    rw [heq_mod, Nat.mod_eq_of_lt (Nat.sub_lt hn hpos)]
    have h1 := Nat.sub_add_cancel (hdt.le.trans hkn)
    have h2 := Nat.sub_add_cancel hkn
    linarith

/-- Two cyclic arcs at opposite offsets `m` and `n - k + m` (`1 ≤ m < k`, `2 * k ≤ n`) are disjoint! -/
theorem cyclicArc_opposite_disjoint {n k : ℕ} (hn : 0 < n) (h2k : 2 * k ≤ n)
    (σ : Equiv.Perm (Fin n)) (i₀ i₁ i₂ : Fin n) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k)
    (hd1 : (i₁.val + n - i₀.val) % n = m)
    (hd2 : (i₂.val + n - i₀.val) % n = n - k + m) :
    Disjoint (cyclicArc hn k σ i₁) (cyclicArc hn k σ i₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨t₁, ht₁, h1⟩ := mem_image.mp hx1
  obtain ⟨t₂, ht₂, h2⟩ := mem_image.mp hx2
  have ht1k : t₁ < k := mem_range.mp ht₁
  have ht2k : t₂ < k := mem_range.mp ht₂
  have hmod : (i₁.val + t₁) % n = (i₂.val + t₂) % n := congrArg Fin.val (σ.injective (h1.trans h2.symm))
  have hs1 : i₁.val + n - i₀.val + i₀.val = i₁.val + n := Nat.sub_add_cancel (by linarith [i₀.isLt])
  have hs2 : i₂.val + n - i₀.val + i₀.val = i₂.val + n := Nat.sub_add_cancel (by linarith [i₀.isLt])
  have hkn : k ≤ n := by linarith
  have hnk : n - k + k = n := Nat.sub_add_cancel hkn
  -- Shift both sides by `+ n - i₀`: `(m + t₁) % n = (n - k + m + t₂) % n`
  have hshift : (m + t₁) % n = (n - k + m + t₂) % n := by
    have ha : (i₁.val + n - i₀.val + t₁) % n = (m + t₁) % n := by
      rw [Nat.add_mod, hd1, Nat.add_mod m t₁ n, Nat.mod_eq_of_lt (hmk.trans_le hkn)]
    have hb : (i₂.val + n - i₀.val + t₂) % n = (n - k + m + t₂) % n := by
      have hlt_d2 : n - k + m < n := by linarith
      rw [Nat.add_mod, hd2, Nat.add_mod (n - k + m) t₂ n, Nat.mod_eq_of_lt hlt_d2]
    rw [← ha, ← hb]
    have hadd : (i₁.val + n - i₀.val + t₁ + i₀.val) % n = (i₂.val + n - i₀.val + t₂ + i₀.val) % n := by
      have e1 : i₁.val + n - i₀.val + t₁ + i₀.val = (i₁.val + t₁) + n := by linarith
      have e2 : i₂.val + n - i₀.val + t₂ + i₀.val = (i₂.val + t₂) + n := by linarith
      rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right, hmod]
    exact Nat.ModEq.add_right_cancel' i₀.val hadd
  -- Now `m + t₁ ∈ [m, m + k - 1] ⊂ [0, n)` while `n - k + m + t₂ ∈ [n - k + m, n + m - 1]`!
  have hlt1 : m + t₁ < n := by linarith
  rw [Nat.mod_eq_of_lt hlt1] at hshift
  rcases lt_or_ge (n - k + m + t₂) n with hlt2 | hge2
  · rw [Nat.mod_eq_of_lt hlt2] at hshift
    linarith
  · have hsub_lt : n - k + m + t₂ - n < n := Nat.sub_lt_left_of_lt_add hge2 (by linarith)
    have hmod2 : (n - k + m + t₂) % n = n - k + m + t₂ - n := by
      rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod2] at hshift
    have hsub_add := Nat.sub_add_cancel hge2
    linarith

/-- **Peg Board #162 Theorem 1 — Katona's Circle Lemma (1972):**
for `1 ≤ k`, `2 * k ≤ n`, any intersecting family `F` of `k`-subsets of `Fin n`, and any
cyclic ordering `σ : Equiv.Perm (Fin n)`, at most `k` cyclic arcs along `σ` lie in `F`! -/
theorem katona_circle_lemma {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (F : Finset (Finset (Fin n)))
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (σ : Equiv.Perm (Fin n)) :
    let hn : 0 < n := by linarith
    ((univ : Finset (Fin n)).filter fun i => cyclicArc hn k σ i ∈ F).card ≤ k := by
  have hn : 0 < n := by linarith
  let S := (univ : Finset (Fin n)).filter fun i => cyclicArc hn k σ i ∈ F
  change S.card ≤ k
  rcases S.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · rw [hemp, card_empty]; exact Nat.zero_le k
  have hi₀F : cyclicArc hn k σ i₀ ∈ F := (mem_filter.mp hi₀).2
  -- Define injective fold `fold : Fin n → Fin k` on `S`
  let offset : Fin n → ℕ := fun i => (i.val + n - i₀.val) % n
  let fold : Fin n → Fin k := fun i =>
    if h : offset i < k then ⟨offset i, h⟩
    else if h2 : n - k < offset i then
      ⟨offset i + k - n, by
        have hlt : offset i < n := Nat.mod_lt _ hn
        have hnk : n - k + k = n := Nat.sub_add_cancel (by linarith)
        have hge : n ≤ offset i + k := by linarith
        have hsub := Nat.sub_add_cancel hge
        linarith⟩
    else ⟨0, hk⟩
  have hoffset_inj : ∀ i₁ i₂ : Fin n, offset i₁ = offset i₂ → i₁ = i₂ := by
    intro i₁ i₂ hoff
    dsimp only [offset] at hoff
    have hadd : (i₁.val + n - i₀.val + i₀.val) % n = (i₂.val + n - i₀.val + i₀.val) % n := by
      rw [Nat.add_mod, hoff, ← Nat.add_mod]
    have e1 : i₁.val + n - i₀.val + i₀.val = i₁.val + n := Nat.sub_add_cancel (by linarith [i₀.isLt])
    have e2 : i₂.val + n - i₀.val + i₀.val = i₂.val + n := Nat.sub_add_cancel (by linarith [i₀.isLt])
    rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hadd
    exact Fin.ext hadd
  have hinj : Set.InjOn fold S := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi1F : cyclicArc hn k σ i₁ ∈ F := (mem_filter.mp hi₁).2
    have hi2F : cyclicArc hn k σ i₂ ∈ F := (mem_filter.mp hi₂).2
    have ho1 := cyclicArc_inter_offset hn h2k σ i₀ i₁ (hinter _ hi₀F _ hi1F)
    have ho2 := cyclicArc_inter_offset hn h2k σ i₀ i₂ (hinter _ hi₀F _ hi2F)
    change offset i₁ < k ∨ n - k < offset i₁ at ho1
    change offset i₂ < k ∨ n - k < offset i₂ at ho2
    have hnk : n - k + k = n := Nat.sub_add_cancel (by linarith)
    dsimp only [fold] at heq
    by_cases c1 : offset i₁ < k <;> by_cases c2 : offset i₂ < k
    · simp only [c1, c2, ↓reduceDIte] at heq
      exact hoffset_inj i₁ i₂ (congrArg Fin.val heq)
    · exfalso
      have h2' : n - k < offset i₂ := ho2.resolve_left c2
      simp only [c1, c2, h2', ↓reduceDIte] at heq
      have hv : offset i₁ = offset i₂ + k - n := congrArg Fin.val heq
      have hge2 : n ≤ offset i₂ + k := by linarith
      have hs2 := Nat.sub_add_cancel hge2
      have hm1 : 1 ≤ offset i₁ := by linarith
      have hd2 : offset i₂ = n - k + offset i₁ := by linarith
      have hdisj := cyclicArc_opposite_disjoint hn h2k σ i₀ i₁ i₂ hm1 c1 rfl hd2
      exact Finset.not_disjoint_iff_nonempty_inter.mpr (hinter _ hi1F _ hi2F) hdisj
    · exfalso
      have h1' : n - k < offset i₁ := ho1.resolve_left c1
      simp only [c1, c2, h1', ↓reduceDIte] at heq
      have hv : offset i₁ + k - n = offset i₂ := congrArg Fin.val heq
      have hge1 : n ≤ offset i₁ + k := by linarith
      have hs1 := Nat.sub_add_cancel hge1
      have hm1 : 1 ≤ offset i₂ := by linarith
      have hd1 : offset i₁ = n - k + offset i₂ := by linarith
      have hdisj := cyclicArc_opposite_disjoint hn h2k σ i₀ i₂ i₁ hm1 c2 rfl hd1
      exact Finset.not_disjoint_iff_nonempty_inter.mpr (hinter _ hi2F _ hi1F) hdisj
    · have h1' : n - k < offset i₁ := ho1.resolve_left c1
      have h2' : n - k < offset i₂ := ho2.resolve_left c2
      simp only [c1, c2, h1', h2', ↓reduceDIte] at heq
      have hv : offset i₁ + k - n = offset i₂ + k - n := congrArg Fin.val heq
      have hge1 : n ≤ offset i₁ + k := by linarith
      have hge2 : n ≤ offset i₂ + k := by linarith
      have hs1 := Nat.sub_add_cancel hge1
      have hs2 := Nat.sub_add_cancel hge2
      exact hoffset_inj i₁ i₂ (by linarith)
  calc S.card = (S.image fold).card := (card_image_of_injOn hinj).symm
    _ ≤ (univ : Finset (Fin k)).card := card_le_card (subset_univ _)
    _ = k := by rw [card_univ, Fintype.card_fin]

-- ============================================================================
-- Section 2: Computable Transitivity of `Equiv.Perm (Fin n)` & Erdős–Ko–Rado
-- ============================================================================

/-- Computable permutation sending any `k`-subset `A` to any `k`-subset `B` via `orderIsoOfFin`. -/
def permMapSubset {n k : ℕ} (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k) :
    Equiv.Perm (Fin n) := by
  let Ac : Finset (Fin n) := Aᶜ
  let Bc : Finset (Fin n) := Bᶜ
  have hAc : Ac.card = n - k := by rw [card_compl, Fintype.card_fin, hA]
  have hBc : Bc.card = n - k := by rw [card_compl, Fintype.card_fin, hB]
  let e1 : A ≃ B := (A.orderIsoOfFin hA).symm.toEquiv.trans (B.orderIsoOfFin hB).toEquiv
  let e2 : Ac ≃ Bc := (Ac.orderIsoOfFin hAc).symm.toEquiv.trans (Bc.orderIsoOfFin hBc).toEquiv
  refine
    { toFun := fun x => if hx : x ∈ A then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, mem_compl.mpr hx⟩).1
      invFun := fun y => if hy : y ∈ B then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, mem_compl.mpr hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ A
        · have hy : (e1 ⟨x, hx⟩).1 ∈ B := (e1 ⟨x, hx⟩).2
          simp only [hx, hy, ↓reduceDIte]
          exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, hx⟩)
        · have hy : (e2 ⟨x, mem_compl.mpr hx⟩).1 ∉ B := mem_compl.mp (e2 ⟨x, mem_compl.mpr hx⟩).2
          simp only [hx, hy, ↓reduceDIte]
          exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, mem_compl.mpr hx⟩)
      right_inv := fun y => by
        by_cases hy : y ∈ B
        · have hx : (e1.symm ⟨y, hy⟩).1 ∈ A := (e1.symm ⟨y, hy⟩).2
          simp only [hy, hx, ↓reduceDIte]
          exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
        · have hx : (e2.symm ⟨y, mem_compl.mpr hy⟩).1 ∉ A := mem_compl.mp (e2.symm ⟨y, mem_compl.mpr hy⟩).2
          simp only [hy, hx, ↓reduceDIte]
          exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, mem_compl.mpr hy⟩) }

theorem permMapSubset_image {n k : ℕ} (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k) :
    A.image (permMapSubset A B hA hB) = B := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    dsimp only [permMapSubset, Equiv.coe_fn_mk]
    simp only [hx, ↓reduceDIte]
    exact ((A.orderIsoOfFin hA).symm.toEquiv.trans (B.orderIsoOfFin hB).toEquiv ⟨x, hx⟩).2
  · intro hy
    let τ := permMapSubset A B hA hB
    refine mem_image.mpr ⟨τ.symm y, ?_, τ.apply_symm_apply y⟩
    dsimp only [τ, permMapSubset, Equiv.coe_fn_symm_mk]
    simp only [hy, ↓reduceDIte]
    exact (((A.orderIsoOfFin hA).symm.toEquiv.trans (B.orderIsoOfFin hB).toEquiv).symm ⟨y, hy⟩).2

/-- Number of `(σ, i)` pairs producing a given `k`-subset `A` as a cyclic arc. -/
def arcMultiplicity {n k : ℕ} (hn : 0 < n) (A : Finset (Fin n)) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin n) × Fin n)).filter fun p => cyclicArc hn k p.1 p.2 = A).card

/-- Every two `k`-subsets of `Fin n` have the exact same cyclic-arc multiplicity! -/
theorem arcMultiplicity_eq_of_card {n k : ℕ} (hn : 0 < n) {A B : Finset (Fin n)}
    (hA : A.card = k) (hB : B.card = k) :
    arcMultiplicity (k := k) hn A = arcMultiplicity (k := k) hn B := by
  let τ := permMapSubset A B hA hB
  unfold arcMultiplicity
  refine Finset.card_nbij (fun p => (τ * p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    have heq := (mem_filter.mp (mem_coe.mp hp)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rw [cyclicArc_mul_left, heq, permMapSubset_image]
  · intro p _ q _ heq
    dsimp only at heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext (mul_left_cancel h1) h2
  · intro q hq
    have heq := (mem_filter.mp (mem_coe.mp hq)).2
    refine ⟨(τ⁻¹ * q.1, q.2), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩),
      Prod.ext (by simp) rfl⟩
    have h1 : (cyclicArc hn k (τ⁻¹ * q.1) q.2).image τ = B := by
      rw [← cyclicArc_mul_left]; simp [heq]
    have h2 : (cyclicArc hn k (τ⁻¹ * q.1) q.2).image τ = A.image τ := by
      rw [h1, permMapSubset_image]
    ext x
    constructor
    · intro hx
      have hmx : τ x ∈ A.image τ := h2 ▸ mem_image_of_mem τ hx
      obtain ⟨a, ha, hae⟩ := mem_image.mp hmx
      exact (τ.injective hae) ▸ ha
    · intro hx
      have hmx : τ x ∈ (cyclicArc hn k (τ⁻¹ * q.1) q.2).image τ := h2.symm ▸ mem_image_of_mem τ hx
      obtain ⟨a, ha, hae⟩ := mem_image.mp hmx
      exact (τ.injective hae) ▸ ha

/-- **Peg Board #162 Theorem 2 — Erdős–Ko–Rado Theorem (1961):**
for EVERY `1 ≤ k`, EVERY `2 * k ≤ n`, and EVERY intersecting family
`F ⊆ (univ : Finset (Fin n)).powersetCard k`,
  `F.card ≤ (n - 1).choose (k - 1)`! -/
theorem erdos_ko_rado {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (F : Finset (Finset (Fin n)))
    (hsub : F ⊆ (univ : Finset (Fin n)).powersetCard k)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card ≤ (n - 1).choose (k - 1) := by
  have hn : 0 < n := by linarith
  have hkn : k ≤ n := by linarith
  let A₀ : Finset (Fin n) := cyclicArc hn k 1 ⟨0, hn⟩
  have hA₀ : A₀.card = k := card_cyclicArc hn hkn 1 ⟨0, hn⟩
  let c : ℕ := arcMultiplicity (k := k) hn A₀
  have hc_pos : 0 < c := card_pos.mpr ⟨(1, ⟨0, hn⟩), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  -- 1. Total pairs `(σ, i)` partition across all `k`-subsets: `n.choose k * c = n! * n`
  have htot : n.choose k * c = Fintype.card (Equiv.Perm (Fin n)) * n := by
    have hpart : ∑ A ∈ (univ : Finset (Fin n)).powersetCard k, arcMultiplicity (k := k) hn A =
        (univ : Finset (Equiv.Perm (Fin n) × Fin n)).card := by
      unfold arcMultiplicity
      rw [← card_biUnion]
      · congr 1
        ext p
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
        exact ⟨cyclicArc hn k p.1 p.2, cyclicArc_mem_powersetCard hn hkn p.1 p.2, rfl⟩
      · intro A _ B _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hconst : ∑ A ∈ (univ : Finset (Fin n)).powersetCard k, arcMultiplicity (k := k) hn A =
        ((univ : Finset (Fin n)).powersetCard k).card * c := by
      rw [sum_congr rfl fun A hA => arcMultiplicity_eq_of_card hn (mem_powersetCard.mp hA).2 hA₀,
        sum_const, smul_eq_mul]
    rw [hconst, card_powersetCard, card_univ, Fintype.card_fin] at hpart
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
    exact hpart
  -- 2. Double-count pairs `(σ, i)` landing in `F`: `F.card * c ≤ n! * k` via Katona's Circle Lemma!
  have hF_le : F.card * c ≤ Fintype.card (Equiv.Perm (Fin n)) * k := by
    have hlhs : F.card * c = ∑ A ∈ F, arcMultiplicity (k := k) hn A := by
      rw [sum_congr rfl fun A hA => arcMultiplicity_eq_of_card hn (mem_powersetCard.mp (hsub hA)).2 hA₀,
        sum_const, smul_eq_mul]
    have hswap : ∑ A ∈ F, arcMultiplicity (k := k) hn A =
        ∑ σ : Equiv.Perm (Fin n), ((univ : Finset (Fin n)).filter fun i => cyclicArc hn k σ i ∈ F).card := by
      unfold arcMultiplicity
      rw [← card_biUnion]
      · have hbi : F.biUnion (fun A => (univ : Finset (Equiv.Perm (Fin n) × Fin n)).filter
            fun p => cyclicArc hn k p.1 p.2 = A) =
            (univ : Finset (Equiv.Perm (Fin n) × Fin n)).filter fun p => cyclicArc hn k p.1 p.2 ∈ F := by
          ext p; simp
        rw [hbi]
        have hprod : ((univ : Finset (Equiv.Perm (Fin n) × Fin n)).filter
            fun p => cyclicArc hn k p.1 p.2 ∈ F).card =
            ∑ σ : Equiv.Perm (Fin n), ((univ : Finset (Fin n)).filter fun i => cyclicArc hn k σ i ∈ F).card := by
          rw [← card_sigma]
          refine Finset.card_nbij (fun p => ⟨p.1, p.2⟩) ?_ ?_ ?_
          · intro p hp
            exact mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hp)).2⟩⟩)
          · intro p _ q _ h
            exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
          · intro s hs
            obtain ⟨_, h2⟩ := mem_sigma.mp (mem_coe.mp hs)
            exact ⟨(s.1, s.2), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h2).2⟩), rfl⟩
        exact hprod
      · intro A _ B _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hlhs, hswap]
    calc ∑ σ : Equiv.Perm (Fin n), ((univ : Finset (Fin n)).filter fun i => cyclicArc hn k σ i ∈ F).card
        ≤ ∑ _σ : Equiv.Perm (Fin n), k := sum_le_sum fun σ _ => katona_circle_lemma hk h2k F hinter σ
      _ = Fintype.card (Equiv.Perm (Fin n)) * k := by rw [sum_const, card_univ, smul_eq_mul]
  -- 3. Combine `F.card * n * c ≤ n.choose k * k * c` and cancel `c` and `n`!
  have hcomb : F.card * n * c ≤ k * n.choose k * c := by
    calc F.card * n * c = (F.card * c) * n := by ring
      _ ≤ (Fintype.card (Equiv.Perm (Fin n)) * k) * n := Nat.mul_le_mul_right n hF_le
      _ = (Fintype.card (Equiv.Perm (Fin n)) * n) * k := by ring
      _ = (n.choose k * c) * k := by rw [htot]
      _ = k * n.choose k * c := by ring
  have hnc : F.card * n ≤ k * n.choose k := Nat.le_of_mul_le_mul_right hcomb hc_pos
  have hchoose_id : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rw [hn1, hk1] at h
    exact h.trans (mul_comm _ _)
  rw [← hchoose_id, mul_comm n] at hnc
  exact Nat.le_of_mul_le_mul_right hnc hn

-- ============================================================================
-- Section 3: Exact Star Family Sharpness
-- ============================================================================

/-- **Peg Board #162 Theorem 3 — Exact Star Sharpness:**
the star family `{A ∈ powersetCard k univ | 0 ∈ A}` is intersecting and has exact
cardinality `(n - 1).choose (k - 1)`! -/
theorem erdos_ko_rado_star_sharp {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    let star := ((univ : Finset (Fin n)).powersetCard k).filter fun A => (⟨0, hn⟩ : Fin n) ∈ A
    (∀ A ∈ star, ∀ B ∈ star, (A ∩ B).Nonempty) ∧
    star.card = (n - 1).choose (k - 1) := by
  let z : Fin n := ⟨0, hn⟩
  let star := ((univ : Finset (Fin n)).powersetCard k).filter fun A => z ∈ A
  constructor
  · intro A hA B hB
    exact ⟨z, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩
  · have hbij : star.card = (((univ : Finset (Fin n)).erase z).powersetCard (k - 1)).card := by
      refine Finset.card_nbij (fun A => A.erase z) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hp, hzA⟩ := mem_filter.mp (mem_coe.mp hA)
        obtain ⟨_, hAc⟩ := mem_powersetCard.mp hp
        refine mem_coe.mpr (mem_powersetCard.mpr ⟨?_, ?_⟩)
        · intro x hx
          exact mem_erase.mpr ⟨ne_of_mem_erase hx, mem_univ _⟩
        · rw [card_erase_of_mem hzA, hAc]
      · intro A hA B hB heq
        dsimp only at heq
        have hzA := (mem_filter.mp (mem_coe.mp hA)).2
        have hzB := (mem_filter.mp (mem_coe.mp hB)).2
        rw [← insert_erase hzA, ← insert_erase hzB, heq]
      · intro S hS
        obtain ⟨hSsub, hScard⟩ := mem_powersetCard.mp (mem_coe.mp hS)
        have hzS : z ∉ S := fun hz => (mem_erase.mp (hSsub hz)).1 rfl
        refine ⟨insert z S, mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          mem_insert_self z S⟩), erase_insert hzS⟩
        rw [card_insert_of_notMem hzS, hScard, Nat.sub_add_cancel hk]
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]

end ExactFlickerTheorem.Research.PegBoardSprint32
