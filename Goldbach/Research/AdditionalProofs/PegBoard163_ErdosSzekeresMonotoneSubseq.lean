import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Peg Board #163 — Erdős–Szekeres Monotone Subsequence Theorem (1935) & Sharp `r · s` Grid

Pure discrete (`ℕ` / `Fin` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of the Erdős–Szekeres (1935) Monotone Subsequence Theorem (`TL` Proven Top-Level):

1. **Seidenberg (1959) Pigeonhole Proof (`erdos_szekeres_monotone_subseq`):**
   Every sequence `f : Fin (r * s + 1) → ℕ` contains EITHER:
   - a weakly increasing subsequence of length `r + 1` (`Fin (r + 1) → Fin (r * s + 1)` strictly
     increasing in index, weakly increasing in value), OR
   - a strictly decreasing subsequence of length `s + 1` (`Fin (s + 1) → Fin (r * s + 1)` strictly
     increasing in index, strictly decreasing in value).
2. **Exact Sharpness Grid (`erdos_szekeres_sharp_grid`):**
   The explicit `r * s`-element block-descending sequence
   `esGrid r s idx = (idx / s + 1) * s - idx % s` contains NO weakly increasing subsequence of
   length `r + 1` and NO strictly decreasing subsequence of length `s + 1`.
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint32

open Finset

-- ============================================================================
-- Section 1: Longest Monotone Chains Ending at Index `i`
-- ============================================================================

/-- Weakly increasing chain of length `k` inside `f : Fin N → ℕ` ending at index `i`. -/
def IsIncChainEnding {N : ℕ} (f : Fin N → ℕ) (i : Fin N) (k : ℕ) : Prop :=
  ∃ g : Fin k → Fin N,
    (∀ a b : Fin k, a < b → g a < g b) ∧
    (∀ a b : Fin k, a ≤ b → f (g a) ≤ f (g b)) ∧
    ∃ hk : 0 < k, g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = i

/-- Strictly decreasing chain of length `k` inside `f : Fin N → ℕ` ending at index `i`. -/
def IsDecChainEnding {N : ℕ} (f : Fin N → ℕ) (i : Fin N) (k : ℕ) : Prop :=
  ∃ g : Fin k → Fin N,
    (∀ a b : Fin k, a < b → g a < g b) ∧
    (∀ a b : Fin k, a < b → f (g b) < f (g a)) ∧
    ∃ hk : 0 < k, g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = i

/-- Extending a weakly increasing chain of length `k` ending at `i` by `j > i` with `f i ≤ f j`. -/
theorem isIncChainEnding_extend {N : ℕ} {f : Fin N → ℕ} {i j : Fin N} {k : ℕ}
    (h : IsIncChainEnding f i k) (hij : i < j) (hf : f i ≤ f j) :
    IsIncChainEnding f j (k + 1) := by
  obtain ⟨g, hidx, hval, hkpos, hlast⟩ := h
  let g' : Fin (k + 1) → Fin N := fun a =>
    if ha : a.val < k then g ⟨a.val, ha⟩ else j
  refine ⟨g', ?_, ?_, Nat.succ_pos k, ?_⟩
  · intro a b hab
    dsimp only [g']
    split_ifs with ha hb hb
    · exact hidx ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
    · have ha_le : ⟨a.val, ha⟩ ≤ (⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩ : Fin k) :=
        Nat.le_sub_one_of_lt ha
      rcases eq_or_lt_of_le ha_le with heq | hlt
      · rw [heq, hlast]; exact hij
      · exact (hidx _ _ hlt).trans (hlast ▸ hij)
    · exfalso
      have ha' : k ≤ a.val := Nat.le_of_not_gt ha
      have : a.val < b.val := hab
      linarith
    · exfalso
      have ha' : k ≤ a.val := Nat.le_of_not_gt ha
      have hb' : b.val ≤ k := Nat.le_of_lt_succ b.isLt
      have : a.val < b.val := hab
      linarith
  · intro a b hab
    dsimp only [g']
    split_ifs with ha hb hb
    · exact hval ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
    · have ha_le : ⟨a.val, ha⟩ ≤ (⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩ : Fin k) :=
        Nat.le_sub_one_of_lt ha
      exact (hval _ _ ha_le).trans (hlast ▸ hf)
    · exfalso
      have ha' : k ≤ a.val := Nat.le_of_not_gt ha
      have : a.val ≤ b.val := hab
      linarith
    · exact le_rfl
  · dsimp only [g']
    have hnot : ¬ (k < k) := lt_irrefl k
    simp only [Nat.add_sub_cancel, hnot, ↓reduceDIte]

/-- Extending a strictly decreasing chain of length `k` ending at `i` by `j > i` with `f j < f i`. -/
theorem isDecChainEnding_extend {N : ℕ} {f : Fin N → ℕ} {i j : Fin N} {k : ℕ}
    (h : IsDecChainEnding f i k) (hij : i < j) (hf : f j < f i) :
    IsDecChainEnding f j (k + 1) := by
  obtain ⟨g, hidx, hval, hkpos, hlast⟩ := h
  let g' : Fin (k + 1) → Fin N := fun a =>
    if ha : a.val < k then g ⟨a.val, ha⟩ else j
  refine ⟨g', ?_, ?_, Nat.succ_pos k, ?_⟩
  · intro a b hab
    dsimp only [g']
    split_ifs with ha hb hb
    · exact hidx ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
    · have ha_le : ⟨a.val, ha⟩ ≤ (⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩ : Fin k) :=
        Nat.le_sub_one_of_lt ha
      rcases eq_or_lt_of_le ha_le with heq | hlt
      · rw [heq, hlast]; exact hij
      · exact (hidx _ _ hlt).trans (hlast ▸ hij)
    · exfalso
      have ha' : k ≤ a.val := Nat.le_of_not_gt ha
      have : a.val < b.val := hab
      linarith
    · exfalso
      have ha' : k ≤ a.val := Nat.le_of_not_gt ha
      have hb' : b.val ≤ k := Nat.le_of_lt_succ b.isLt
      have : a.val < b.val := hab
      linarith
  · intro a b hab
    dsimp only [g']
    split_ifs with hb ha ha
    · exact hval ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
    · exfalso
      have ha' : k ≤ a.val := Nat.le_of_not_gt ha
      have : a.val < b.val := hab
      linarith
    · have ha_le : ⟨a.val, ha⟩ ≤ (⟨k - 1, Nat.sub_lt hkpos Nat.zero_lt_one⟩ : Fin k) :=
        Nat.le_sub_one_of_lt ha
      rcases eq_or_lt_of_le ha_le with heq | hlt
      · rw [heq, hlast]; exact hf
      · exact hf.trans (hlast ▸ hval _ _ hlt)
    · exfalso
      have ha' : k ≤ a.val := Nat.le_of_not_gt ha
      have hb' : b.val ≤ k := Nat.le_of_lt_succ b.isLt
      have : a.val < b.val := hab
      linarith
  · dsimp only [g']
    have hnot : ¬ (k < k) := lt_irrefl k
    simp only [Nat.add_sub_cancel, hnot, ↓reduceDIte]

/-- Computable DP length of the longest weakly increasing chain ending at index `m < N`. -/
def incLenAux {N : ℕ} (f : Fin N → ℕ) : (m : ℕ) → m < N → ℕ
  | m, hm =>
    1 + ((Finset.range m).filter fun j =>
      if hj : j < N then f ⟨j, hj⟩ ≤ f ⟨m, hm⟩ else False).sup fun j =>
        if hj : j < m then incLenAux f j (hj.trans hm) else 0

/-- Computable DP length of the longest strictly decreasing chain ending at index `m < N`. -/
def decLenAux {N : ℕ} (f : Fin N → ℕ) : (m : ℕ) → m < N → ℕ
  | m, hm =>
    1 + ((Finset.range m).filter fun j =>
      if hj : j < N then f ⟨m, hm⟩ < f ⟨j, hj⟩ else False).sup fun j =>
        if hj : j < m then decLenAux f j (hj.trans hm) else 0

theorem incLenAux_pos {N : ℕ} (f : Fin N → ℕ) (m : ℕ) (hm : m < N) :
    1 ≤ incLenAux f m hm := by
  rw [incLenAux]; exact Nat.le_add_right 1 _

theorem decLenAux_pos {N : ℕ} (f : Fin N → ℕ) (m : ℕ) (hm : m < N) :
    1 ≤ decLenAux f m hm := by
  rw [decLenAux]; exact Nat.le_add_right 1 _

theorem incLenAux_strict_step {N : ℕ} (f : Fin N → ℕ) {i j : ℕ} (hij : i < j) (hj : j < N)
    (hf : f ⟨i, hij.trans hj⟩ ≤ f ⟨j, hj⟩) :
    incLenAux f i (hij.trans hj) < incLenAux f j hj := by
  conv_rhs => rw [incLenAux]
  have hmem : i ∈ (Finset.range j).filter fun t =>
      if ht : t < N then f ⟨t, ht⟩ ≤ f ⟨j, hj⟩ else False := by
    refine mem_filter.mpr ⟨mem_range.mpr hij, ?_⟩
    simp only [hij.trans hj, ↓reduceDIte]; exact hf
  have hle : (if hi : i < j then incLenAux f i (hi.trans hj) else 0) ≤
      ((Finset.range j).filter fun t =>
        if ht : t < N then f ⟨t, ht⟩ ≤ f ⟨j, hj⟩ else False).sup fun t =>
          if ht : t < j then incLenAux f t (ht.trans hj) else 0 :=
    le_sup (f := fun t => if ht : t < j then incLenAux f t (ht.trans hj) else 0) hmem
  simp only [hij, ↓reduceDIte] at hle
  linarith

theorem decLenAux_strict_step {N : ℕ} (f : Fin N → ℕ) {i j : ℕ} (hij : i < j) (hj : j < N)
    (hf : f ⟨j, hj⟩ < f ⟨i, hij.trans hj⟩) :
    decLenAux f i (hij.trans hj) < decLenAux f j hj := by
  conv_rhs => rw [decLenAux]
  have hmem : i ∈ (Finset.range j).filter fun t =>
      if ht : t < N then f ⟨j, hj⟩ < f ⟨t, ht⟩ else False := by
    refine mem_filter.mpr ⟨mem_range.mpr hij, ?_⟩
    simp only [hij.trans hj, ↓reduceDIte]; exact hf
  have hle : (if hi : i < j then decLenAux f i (hi.trans hj) else 0) ≤
      ((Finset.range j).filter fun t =>
        if ht : t < N then f ⟨j, hj⟩ < f ⟨t, ht⟩ else False).sup fun t =>
          if ht : t < j then decLenAux f t (ht.trans hj) else 0 :=
    le_sup (f := fun t => if ht : t < j then decLenAux f t (ht.trans hj) else 0) hmem
  simp only [hij, ↓reduceDIte] at hle
  linarith

/-- Every DP value `incLenAux f m hm` is realized by an actual weakly increasing chain. -/
theorem incLenAux_realizable {N : ℕ} (f : Fin N → ℕ) :
    ∀ (m : ℕ) (hm : m < N), IsIncChainEnding f ⟨m, hm⟩ (incLenAux f m hm) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let S := (Finset.range m).filter fun j =>
      if hj : j < N then f ⟨j, hj⟩ ≤ f ⟨m, hm⟩ else False
    let val : ℕ → ℕ := fun j => if hj : j < m then incLenAux f j (hj.trans hm) else 0
    have hdef : incLenAux f m hm = 1 + S.sup val := by rw [incLenAux]
    rw [hdef]
    rcases S.eq_empty_or_nonempty with hne | hne
    · rw [hne, sup_empty]
      change IsIncChainEnding f ⟨m, hm⟩ 1
      exact ⟨fun _ => ⟨m, hm⟩,
        fun a b hab => by exfalso; have hlt : a.val < b.val := hab; linarith [a.isLt, b.isLt],
        fun _ _ _ => le_rfl, Nat.zero_lt_one, rfl⟩
    · obtain ⟨j0, hj0, hmax⟩ := exists_mem_eq_sup S hne val
      have hj0m : j0 < m := mem_range.mp (mem_filter.mp hj0).1
      have hj0N : j0 < N := hj0m.trans hm
      have hfj : f ⟨j0, hj0N⟩ ≤ f ⟨m, hm⟩ := by
        have hcond := (mem_filter.mp hj0).2
        simpa only [hj0N, ↓reduceDIte] using hcond
      have hsup_eq : S.sup val = incLenAux f j0 hj0N := by
        rw [hmax]; dsimp only [val]; simp only [hj0m, ↓reduceDIte]
      rw [hsup_eq, add_comm]
      exact isIncChainEnding_extend (ih j0 hj0m hj0N) hj0m hfj

/-- Every DP value `decLenAux f m hm` is realized by an actual strictly decreasing chain. -/
theorem decLenAux_realizable {N : ℕ} (f : Fin N → ℕ) :
    ∀ (m : ℕ) (hm : m < N), IsDecChainEnding f ⟨m, hm⟩ (decLenAux f m hm) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let S := (Finset.range m).filter fun j =>
      if hj : j < N then f ⟨m, hm⟩ < f ⟨j, hj⟩ else False
    let val : ℕ → ℕ := fun j => if hj : j < m then decLenAux f j (hj.trans hm) else 0
    have hdef : decLenAux f m hm = 1 + S.sup val := by rw [decLenAux]
    rw [hdef]
    rcases S.eq_empty_or_nonempty with hne | hne
    · rw [hne, sup_empty]
      change IsDecChainEnding f ⟨m, hm⟩ 1
      exact ⟨fun _ => ⟨m, hm⟩,
        fun a b hab => by exfalso; have hlt : a.val < b.val := hab; linarith [a.isLt, b.isLt],
        fun a b hab => by exfalso; have hlt : a.val < b.val := hab; linarith [a.isLt, b.isLt],
        Nat.zero_lt_one, rfl⟩
    · obtain ⟨j0, hj0, hmax⟩ := exists_mem_eq_sup S hne val
      have hj0m : j0 < m := mem_range.mp (mem_filter.mp hj0).1
      have hj0N : j0 < N := hj0m.trans hm
      have hfj : f ⟨m, hm⟩ < f ⟨j0, hj0N⟩ := by
        have hcond := (mem_filter.mp hj0).2
        simpa only [hj0N, ↓reduceDIte] using hcond
      have hsup_eq : S.sup val = decLenAux f j0 hj0N := by
        rw [hmax]; dsimp only [val]; simp only [hj0m, ↓reduceDIte]
      rw [hsup_eq, add_comm]
      exact isDecChainEnding_extend (ih j0 hj0m hj0N) hj0m hfj

-- ============================================================================
-- Section 2: Erdős–Szekeres Theorem (1935)
-- ============================================================================

/-- **Peg Board #163 Theorem 1 — Erdős–Szekeres Monotone Subsequence Theorem (1935):**
every sequence `f : Fin (r * s + 1) → ℕ` contains either a weakly increasing subsequence
of length `r + 1` or a strictly decreasing subsequence of length `s + 1`! -/
theorem erdos_szekeres_monotone_subseq (r s : ℕ) (f : Fin (r * s + 1) → ℕ) :
    (∃ g : Fin (r + 1) → Fin (r * s + 1),
      (∀ a b, a < b → g a < g b) ∧ (∀ a b, a ≤ b → f (g a) ≤ f (g b))) ∨
    (∃ g : Fin (s + 1) → Fin (r * s + 1),
      (∀ a b, a < b → g a < g b) ∧ (∀ a b, a < b → f (g b) < f (g a))) := by
  let label : Fin (r * s + 1) → ℕ × ℕ := fun i => (incLenAux f i.val i.isLt, decLenAux f i.val i.isLt)
  have hinj : Function.Injective label := by
    intro i j heq
    by_contra hne
    have h1 : incLenAux f i.val i.isLt = incLenAux f j.val j.isLt := congrArg Prod.fst heq
    have h2 : decLenAux f i.val i.isLt = decLenAux f j.val j.isLt := congrArg Prod.snd heq
    rcases lt_or_gt_of_ne hne with hij | hji
    · rcases le_or_gt (f i) (f j) with hle | hgt
      · exact (incLenAux_strict_step f hij j.isLt hle).ne h1
      · exact (decLenAux_strict_step f hij j.isLt hgt).ne h2
    · rcases le_or_gt (f j) (f i) with hle | hgt
      · exact (incLenAux_strict_step f hji i.isLt hle).ne h1.symm
      · exact (decLenAux_strict_step f hji i.isLt hgt).ne h2.symm
  -- Either some index exceeds `r` in incLen, or exceeds `s` in decLen
  have hex : ∃ i : Fin (r * s + 1), r < incLenAux f i.val i.isLt ∨ s < decLenAux f i.val i.isLt := by
    by_contra hall
    have hbox : (univ : Finset (Fin (r * s + 1))).image label ⊆ Icc 1 r ×ˢ Icc 1 s := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      have hnot : ¬ (r < incLenAux f i.val i.isLt ∨ s < decLenAux f i.val i.isLt) :=
        fun h => hall ⟨i, h⟩
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨incLenAux_pos f i.val i.isLt, Nat.le_of_not_gt fun h => hnot (Or.inl h)⟩,
        mem_Icc.mpr ⟨decLenAux_pos f i.val i.isLt, Nat.le_of_not_gt fun h => hnot (Or.inr h)⟩⟩
    have hcard_img : ((univ : Finset (Fin (r * s + 1))).image label).card = r * s + 1 := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    have hcard_box : (Icc 1 r ×ˢ Icc 1 s).card = r * s := by
      rw [card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
    have hle := card_le_card hbox
    rw [hcard_img, hcard_box] at hle
    linarith
  obtain ⟨i, hinc | hdec⟩ := hex
  · left
    obtain ⟨g, hidx, hval, _, _⟩ := incLenAux_realizable f i.val i.isLt
    let emb : Fin (r + 1) → Fin (incLenAux f i.val i.isLt) :=
      fun a => ⟨a.val, lt_of_lt_of_le a.isLt hinc⟩
    exact ⟨fun a => g (emb a), fun a b hab => hidx _ _ hab, fun a b hab => hval _ _ hab⟩
  · right
    obtain ⟨g, hidx, hval, _, _⟩ := decLenAux_realizable f i.val i.isLt
    let emb : Fin (s + 1) → Fin (decLenAux f i.val i.isLt) :=
      fun a => ⟨a.val, lt_of_lt_of_le a.isLt hdec⟩
    exact ⟨fun a => g (emb a), fun a b hab => hidx _ _ hab, fun a b hab => hval _ _ hab⟩

-- ============================================================================
-- Section 3: Exact Sharpness Grid of Length `r * s`
-- ============================================================================

/-- Sharp `r * s`-element block-descending grid: `r` ascending blocks of `s` descending integers. -/
def esGrid (r s : ℕ) (idx : Fin (r * s)) : ℕ :=
  (idx.val / s + 1) * s - idx.val % s

/-- **Peg Board #163 Theorem 2 — Sharpness at Length `r * s`:**
`esGrid r s` has NO weakly increasing subsequence of length `r + 1` AND NO strictly decreasing
subsequence of length `s + 1`! -/
theorem erdos_szekeres_sharp_grid (r s : ℕ) :
    (¬ ∃ g : Fin (r + 1) → Fin (r * s),
      (∀ a b, a < b → g a < g b) ∧ (∀ a b, a ≤ b → esGrid r s (g a) ≤ esGrid r s (g b))) ∧
    (¬ ∃ g : Fin (s + 1) → Fin (r * s),
      (∀ a b, a < b → g a < g b) ∧ (∀ a b, a < b → esGrid r s (g b) < esGrid r s (g a))) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · constructor
    · rintro ⟨g, _, _⟩; exact Fin.elim0 (by simpa using g ⟨0, Nat.succ_pos r⟩)
    · rintro ⟨g, _, _⟩; exact Fin.elim0 (by simpa using g ⟨0, Nat.succ_pos 0⟩)
  constructor
  · -- Any two indices in the same block `i / s = j / s` with `i < j` have `esGrid j < esGrid i`!
    rintro ⟨g, hidx, hval⟩
    let block : Fin (r + 1) → Fin r := fun a =>
      ⟨(g a).val / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (g a).isLt (mul_comm r s))⟩
    have hinj : Function.Injective block := by
      intro a b heq
      by_contra hne
      have hq : (g a).val / s = (g b).val / s := congrArg Fin.val heq
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hlt : (g a).val < (g b).val := hidx a b hab
        have hrem : (g a).val % s < (g b).val % s := by
          have d1 := Nat.div_add_mod (g a).val s
          have d2 := Nat.div_add_mod (g b).val s
          rw [hq] at d1; linarith
        have hle := hval a b hab.le
        dsimp only [esGrid] at hle
        rw [hq] at hle
        have hr1 : (g a).val % s < s := Nat.mod_lt _ hs
        have hr2 : (g b).val % s < s := Nat.mod_lt _ hs
        have htop : s ≤ ((g b).val / s + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
        have s1 := Nat.sub_add_cancel (hr1.le.trans htop)
        have s2 := Nat.sub_add_cancel (hr2.le.trans htop)
        linarith
      · have hlt : (g b).val < (g a).val := hidx b a hba
        have hrem : (g b).val % s < (g a).val % s := by
          have d1 := Nat.div_add_mod (g a).val s
          have d2 := Nat.div_add_mod (g b).val s
          rw [hq] at d1; linarith
        have hle := hval b a hba.le
        dsimp only [esGrid] at hle
        rw [hq] at hle
        have hr1 : (g a).val % s < s := Nat.mod_lt _ hs
        have hr2 : (g b).val % s < s := Nat.mod_lt _ hs
        have htop : s ≤ ((g b).val / s + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
        have s1 := Nat.sub_add_cancel (hr1.le.trans htop)
        have s2 := Nat.sub_add_cancel (hr2.le.trans htop)
        linarith
    have hcard := Fintype.card_le_of_injective block hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    linarith
  · -- Any two indices in different blocks `i / s < j / s` have `esGrid i < esGrid j`!
    rintro ⟨g, hidx, hval⟩
    let rem : Fin (s + 1) → Fin s := fun a => ⟨(g a).val % s, Nat.mod_lt _ hs⟩
    have hinj : Function.Injective rem := by
      intro a b heq
      by_contra hne
      have hr : (g a).val % s = (g b).val % s := congrArg Fin.val heq
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hlt : (g a).val < (g b).val := hidx a b hab
        have hq : (g a).val / s < (g b).val / s := by
          have d1 := Nat.div_add_mod (g a).val s
          have d2 := Nat.div_add_mod (g b).val s
          rw [hr] at d1
          by_contra hle
          have hge : (g b).val / s ≤ (g a).val / s := Nat.le_of_not_gt hle
          nlinarith
        have hdec := hval a b hab
        dsimp only [esGrid] at hdec
        rw [hr] at hdec
        have hrb : (g b).val % s < s := Nat.mod_lt _ hs
        have hta : s ≤ ((g a).val / s + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
        have htb : s ≤ ((g b).val / s + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
        have s1 := Nat.sub_add_cancel (hrb.le.trans hta)
        have s2 := Nat.sub_add_cancel (hrb.le.trans htb)
        nlinarith
      · have hlt : (g b).val < (g a).val := hidx b a hba
        have hq : (g b).val / s < (g a).val / s := by
          have d1 := Nat.div_add_mod (g a).val s
          have d2 := Nat.div_add_mod (g b).val s
          rw [hr] at d1
          by_contra hle
          have hge : (g a).val / s ≤ (g b).val / s := Nat.le_of_not_gt hle
          nlinarith
        have hdec := hval b a hba
        dsimp only [esGrid] at hdec
        rw [hr] at hdec
        have hrb : (g b).val % s < s := Nat.mod_lt _ hs
        have hta : s ≤ ((g a).val / s + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
        have htb : s ≤ ((g b).val / s + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
        have s1 := Nat.sub_add_cancel (hrb.le.trans hta)
        have s2 := Nat.sub_add_cancel (hrb.le.trans htb)
        nlinarith
    have hcard := Fintype.card_le_of_injective rem hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    linarith

end ExactFlickerTheorem.Research.PegBoardSprint32
