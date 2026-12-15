import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board #111 — Černý Conjecture: Pair-Merging, `n ≤ 3`, Monotone DFAs & The Černý Family `C_n`

Upstream open target: `FormalConjectures/Wikipedia/CernyConjecture.lean`
(Černý Conjecture (1964), **OPEN**: every synchronizing `n`-state DFA admits a synchronizing word
of length at most `(n - 1) ^ 2`).

Pure discrete (`ℕ` / `Finset` / `List`, zero `ℝ` / `ℂ` imports, purely constructive Finset proofs)
formalization matching `Mathlib.Computability.DFA` and `FormalConjecturesForMathlib.Computability.DFA`
field-for-field:

1. **Exact Pair-Merging Bound (`exists_short_pair_merge`)**: in any synchronizing `n`-state DFA,
   every pair of states `(s, t)` can be merged by a word of length at most `Nat.choose n 2`
   (proved constructively via strong induction and pigeonhole on unordered state pairs).
2. **First-Step Compression & Universal Cubic Upper Bound (`cerny_universal_cubic_bound`)**:
   every synchronizing `n`-state DFA (`n ≥ 2`) admits a non-injective letter and hence a
   synchronizing word of length at most `1 + (n - 2) * Nat.choose n 2`.
3. **Full Closure for ALL `n ≤ 3` Automata (`cerny_conjecture_card_le_three`)**:
   every synchronizing DFA on `n ≤ 3` states over any alphabet has a synchronizing word of length
   at most `(n - 1) ^ 2` (`0`, `1`, `4`).
4. **Full Closure for ALL Monotone (Order-Preserving) Synchronizing DFAs (`cerny_conjecture_monotone`)**:
   for any finite linear order `σ` and any synchronizing DFA whose letter transitions are monotone,
   merging just the extremal pair `(min, max)` synchronizes the entire automaton in at most
   `Nat.choose |σ| 2 ≤ (|σ| - 1) ^ 2` steps.
5. **The Classic Černý Sharpness Family `C_n` (`∀ n ≥ 2`)**:
   constructs `cernyDFA n hn` on `Fin n`, proves `cernyWord n` has exact length `(n - 1) ^ 2`,
   and proves `cernyWord n` synchronizes `cernyDFA n hn` to state `0` for every `n ≥ 2`.

**Status:** Global Černý Conjecture (`w.length ≤ (n - 1)^2` for general `n ≥ 4`) remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard111

open Finset

/-! ## Section 1: Exact Upstream DFA & Synchronizing Word Definitions -/

/-- Deterministic finite automaton matching `Mathlib.Computability.DFA` field-for-field. -/
structure FiniteDFA (α σ : Type*) where
  step : σ → α → σ
  start : σ
  accept : Set σ

namespace FiniteDFA

variable {α σ : Type*}

/-- State reached from `q` after reading word `w`. -/
def evalFrom (M : FiniteDFA α σ) (q : σ) (w : List α) : σ :=
  w.foldl M.step q

@[simp] theorem evalFrom_nil (M : FiniteDFA α σ) (q : σ) : M.evalFrom q [] = q := rfl

@[simp] theorem evalFrom_cons (M : FiniteDFA α σ) (q : σ) (a : α) (w : List α) :
    M.evalFrom q (a :: w) = M.evalFrom (M.step q a) w := rfl

theorem evalFrom_of_append (M : FiniteDFA α σ) (q : σ) (v w : List α) :
    M.evalFrom q (v ++ w) = M.evalFrom (M.evalFrom q v) w := by
  simp only [evalFrom, List.foldl_append]

end FiniteDFA

/-- Exact upstream predicate: `w` drives every state of `M` to the same target state `p`. -/
def IsSynchronizingWord {α σ : Type*} (M : FiniteDFA α σ) (w : List α) : Prop :=
  ∃ p : σ, ∀ q : σ, M.evalFrom q w = p

/-- Exact upstream predicate: `M` admits at least one synchronizing word. -/
def IsSynchronizing {α σ : Type*} (M : FiniteDFA α σ) : Prop :=
  ∃ w : List α, IsSynchronizingWord M w

theorem isSynchronizingWord_nil {α σ : Type*} (M : FiniteDFA α σ) :
    IsSynchronizingWord M [] ↔ ∃ p : σ, ∀ q : σ, q = p := by
  simp only [IsSynchronizingWord, FiniteDFA.evalFrom_nil]

theorem isSynchronizingWord_append {α σ : Type*} {M : FiniteDFA α σ} {w : List α}
    (hw : IsSynchronizingWord M w) (v : List α) : IsSynchronizingWord M (w ++ v) := by
  obtain ⟨p, hp⟩ := hw
  exact ⟨M.evalFrom p v, fun q => by rw [M.evalFrom_of_append, hp q]⟩

theorem isSynchronizingWord_prepend {α σ : Type*} {M : FiniteDFA α σ} {w : List α}
    (v : List α) (hw : IsSynchronizingWord M w) : IsSynchronizingWord M (v ++ w) := by
  obtain ⟨p, hp⟩ := hw
  exact ⟨p, fun q => by rw [M.evalFrom_of_append, hp]⟩

theorem isSynchronizing_nonempty {α σ : Type*} {M : FiniteDFA α σ} (hM : IsSynchronizing M) :
    Nonempty σ := by
  obtain ⟨_, p, _⟩ := hM
  exact ⟨p⟩

/-! ## Section 2: Constructive Pair-Merging Lemma (`≤ C(n, 2)`) & Universal Cubic Bound -/

private lemma shorten_pair_merge {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (s t : σ) :
    ∀ L : ℕ, ∀ w : List α, w.length = L → M.evalFrom s w = M.evalFrom t w →
      ∃ w' : List α, M.evalFrom s w' = M.evalFrom t w' ∧ w'.length ≤ Nat.choose (Fintype.card σ) 2 := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro w hwlen hmerge
    by_cases hbound : w.length ≤ Nat.choose (Fintype.card σ) 2
    · exact ⟨w, hmerge, hbound⟩
    -- Check whether some strict prefix already merges `s` and `t`.
    by_cases hpre : ∃ i : Fin w.length, M.evalFrom s (w.take i.val) = M.evalFrom t (w.take i.val)
    · obtain ⟨i, hi⟩ := hpre
      have hlen_lt : (w.take i.val).length < L := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt i.isLt), ← hwlen]; exact i.isLt
      exact ih _ hlen_lt (w.take i.val) rfl hi
    push Not at hpre
    -- All `w.length` prefix pairs are distinct-element 2-subsets; pigeonhole forces a repeat!
    let pairAt : Fin w.length → Finset σ := fun i =>
      {M.evalFrom s (w.take i.val), M.evalFrom t (w.take i.val)}
    have hmem : ∀ i : Fin w.length, pairAt i ∈ Finset.powersetCard 2 (Finset.univ : Finset σ) :=
      fun i => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (hpre i)⟩
    have hnot_inj : ¬ Function.Injective pairAt := by
      intro hinj
      have hle : w.length ≤ Nat.choose (Fintype.card σ) 2 := by
        calc w.length
            = (Finset.univ : Finset (Fin w.length)).card := (Fintype.card_fin w.length).symm
          _ = (Finset.univ.image pairAt).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.powersetCard 2 (Finset.univ : Finset σ)).card :=
                Finset.card_le_card fun x hx => by
                  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem i
          _ = Nat.choose (Fintype.card σ) 2 := by rw [Finset.card_powersetCard, Finset.card_univ]
      exact hbound hle
    have hex_dup : ∃ i j : Fin w.length, i.val < j.val ∧ pairAt i = pairAt j := by
      by_contra hno
      apply hnot_inj
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact absurd ⟨i, j, hlt, hij⟩ hno
      · exact Fin.ext heq
      · exact absurd ⟨j, i, hgt, hij.symm⟩ hno
    obtain ⟨i, j, hlt, hij⟩ := hex_dup
    let w' : List α := w.take i.val ++ w.drop j.val
    have hdecomp_j : w.take j.val ++ w.drop j.val = w := List.take_append_drop j.val w
    have hmerge_j :
        M.evalFrom (M.evalFrom s (w.take j.val)) (w.drop j.val) =
        M.evalFrom (M.evalFrom t (w.take j.val)) (w.drop j.val) := by
      rw [← M.evalFrom_of_append, ← M.evalFrom_of_append, hdecomp_j, hmerge]
    have hpair_cases :
        (M.evalFrom s (w.take i.val) = M.evalFrom s (w.take j.val) ∧
         M.evalFrom t (w.take i.val) = M.evalFrom t (w.take j.val)) ∨
        (M.evalFrom s (w.take i.val) = M.evalFrom t (w.take j.val) ∧
         M.evalFrom t (w.take i.val) = M.evalFrom s (w.take j.val)) := by
      have hs_mem : M.evalFrom s (w.take i.val) ∈ pairAt j := by
        rw [← hij]; exact Finset.mem_insert_self _ _
      have ht_mem : M.evalFrom t (w.take i.val) ∈ pairAt j := by
        rw [← hij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hs_mem with hs1 | hs2
      · rcases Finset.mem_insert.mp ht_mem with ht1 | ht2
        · exfalso; exact hpre i (hs1.trans ht1.symm)
        · exact Or.inl ⟨hs1, Finset.mem_singleton.mp ht2⟩
      · have hs' := Finset.mem_singleton.mp hs2
        rcases Finset.mem_insert.mp ht_mem with ht1 | ht2
        · exact Or.inr ⟨hs', ht1⟩
        · exfalso; exact hpre i (hs'.trans (Finset.mem_singleton.mp ht2).symm)
    have hmerge' : M.evalFrom s w' = M.evalFrom t w' := by
      simp only [w', M.evalFrom_of_append]
      rcases hpair_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hmerge_j]
      · rw [h1, h2, hmerge_j.symm]
    have hlen' : w'.length < L := by
      rw [← hwlen]
      simp only [w', List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (Nat.le_of_lt i.isLt)]
      have hadd : j.val + (w.length - j.val) = w.length := Nat.add_sub_of_le (Nat.le_of_lt j.isLt)
      linarith
    exact ih _ hlen' w' rfl hmerge'

/-- **Pair-Merging Lemma:** In any synchronizing `n`-state DFA, any two states `s, t` can be
merged by a word of length at most `Nat.choose n 2`. -/
theorem exists_short_pair_merge {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hM : IsSynchronizing M) (s t : σ) :
    ∃ w : List α, M.evalFrom s w = M.evalFrom t w ∧ w.length ≤ Nat.choose (Fintype.card σ) 2 := by
  obtain ⟨w₀, p, hp⟩ := hM
  exact shorten_pair_merge M s t w₀.length w₀ rfl (by rw [hp s, hp t])

/-- Any synchronizing DFA with at least 2 states has a single letter whose image has cardinality
at most `Fintype.card σ - 1`. -/
theorem exists_compressing_letter {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hM : IsSynchronizing M) (h2 : 2 ≤ Fintype.card σ) :
    ∃ a : α, (Finset.univ.image (fun q => M.step q a)).card ≤ Fintype.card σ - 1 := by
  by_contra hall
  push Not at hall
  have hinj_letter : ∀ a : α, Function.Injective (fun q => M.step q a) := by
    intro a
    have hge : Fintype.card σ ≤ (Finset.univ.image (fun q => M.step q a)).card := by
      have h1 := hall a
      have hsub : Fintype.card σ - 1 + 1 = Fintype.card σ := Nat.sub_add_cancel (by linarith)
      linarith
    have hle : (Finset.univ.image (fun q => M.step q a)).card ≤ Fintype.card σ := by
      simpa [Finset.card_univ] using Finset.card_image_le (f := fun q => M.step q a) (s := Finset.univ)
    have heq : (Finset.univ.image (fun q => M.step q a)).card = (Finset.univ : Finset σ).card := by
      rw [Finset.card_univ]; exact le_antisymm hle hge
    intro x y hxy
    by_contra hne
    have himg : Finset.univ.image (fun q => M.step q a) =
        (Finset.univ.erase y).image (fun q => M.step q a) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_erase, and_true, true_and]
      constructor
      · rintro ⟨q, rfl⟩
        by_cases hqy : q = y
        · subst hqy; exact ⟨x, hne, hxy⟩
        · exact ⟨q, hqy, rfl⟩
      · rintro ⟨q, _, rfl⟩; exact ⟨q, rfl⟩
    have hlt : (Finset.univ.image (fun q => M.step q a)).card < (Finset.univ : Finset σ).card := by
      rw [himg]
      exact lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem (Finset.mem_univ y))
    exact ne_of_lt hlt heq
  have hinj_word : ∀ w : List α, Function.Injective (fun q => M.evalFrom q w) := by
    intro w
    induction w with
    | nil => intro x y h; simpa using h
    | cons a ws ih =>
      intro x y h
      simp only [FiniteDFA.evalFrom_cons] at h
      exact hinj_letter a (ih h)
  obtain ⟨w, p, hp⟩ := hM
  have h1lt : 1 < (Finset.univ : Finset σ).card := by rw [Finset.card_univ]; linarith
  obtain ⟨s, _, t, _, hst⟩ := Finset.one_lt_card.mp h1lt
  exact hst (hinj_word w (show M.evalFrom s w = M.evalFrom t w by rw [hp s, hp t]))

private lemma exists_merge_finset {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hM : IsSynchronizing M) :
    ∀ k : ℕ, 1 ≤ k → ∀ S : Finset σ, S.card ≤ k → S.Nonempty →
      ∃ w : List α, w.length ≤ (k - 1) * Nat.choose (Fintype.card σ) 2 ∧
        ∃ p : σ, ∀ q ∈ S, M.evalFrom q w = p := by
  intro k
  induction k with
  | zero => intro h0; exact absurd h0 (by norm_num)
  | succ m ih =>
    intro _ S hScard hSne
    by_cases hm : m = 0
    · subst hm
      obtain ⟨p, hp⟩ := hSne
      refine ⟨[], by simp, p, fun q hq => ?_⟩
      simp only [FiniteDFA.evalFrom_nil]
      exact Finset.card_le_one.mp hScard q hq p hp
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    by_cases hle : S.card ≤ 1
    · obtain ⟨p, hp⟩ := hSne
      refine ⟨[], by simp, p, fun q hq => ?_⟩
      simp only [FiniteDFA.evalFrom_nil]
      exact Finset.card_le_one.mp hle q hq p hp
    have hgt1 : 1 < S.card := Nat.lt_of_not_ge hle
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp hgt1
    obtain ⟨w₁, hmerge₁, hlen₁⟩ := exists_short_pair_merge M hM s t
    let S' : Finset σ := S.image (fun q => M.evalFrom q w₁)
    have hS'_ne : S'.Nonempty := hSne.image _
    have hS'_lt : S'.card < S.card := by
      have hsub : S' = (S.erase t).image (fun q => M.evalFrom q w₁) := by
        ext y
        simp only [S', Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨q, hq, rfl⟩
          by_cases hqt : q = t
          · subst hqt; exact ⟨s, ⟨hst, hs⟩, hmerge₁⟩
          · exact ⟨q, ⟨hqt, hq⟩, rfl⟩
        · rintro ⟨q, ⟨_, hq⟩, rfl⟩; exact ⟨q, hq, rfl⟩
      rw [hsub]
      calc ((S.erase t).image (fun q => M.evalFrom q w₁)).card
          ≤ (S.erase t).card := Finset.card_image_le
        _ < S.card := Finset.card_erase_lt_of_mem ht
    obtain ⟨w₂, hlen₂, p, hp⟩ := ih hm1 S' (by linarith) hS'_ne
    refine ⟨w₁ ++ w₂, ?_, p, fun q hq => ?_⟩
    · rw [List.length_append]
      have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hmul : m * Nat.choose (Fintype.card σ) 2 =
          Nat.choose (Fintype.card σ) 2 + (m - 1) * Nat.choose (Fintype.card σ) 2 := by
        have hm_eq : m = 1 + (m - 1) := (Nat.add_sub_of_le hm1).symm
        conv_lhs => rw [hm_eq]
        rw [Nat.add_mul, one_mul]
      rw [hsub1, hmul]; linarith
    · rw [M.evalFrom_of_append]
      exact hp _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)

/-- **Universal Cubic Bound (Černý 1964 / Moore):**
Every synchronizing DFA on `n ≥ 2` states admits a synchronizing word of length at most
`1 + (n - 2) * Nat.choose n 2`. -/
theorem cerny_universal_cubic_bound {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hM : IsSynchronizing M) (h2 : 2 ≤ Fintype.card σ) :
    ∃ w : List α, IsSynchronizingWord M w ∧
      w.length ≤ 1 + (Fintype.card σ - 2) * Nat.choose (Fintype.card σ) 2 := by
  obtain ⟨a, ha⟩ := exists_compressing_letter M hM h2
  have : Nonempty σ := isSynchronizing_nonempty hM
  let S₁ : Finset σ := Finset.univ.image (fun q => M.step q a)
  have hS₁_ne : S₁.Nonempty := Finset.univ_nonempty.image _
  have h1 : 1 ≤ Fintype.card σ - 1 := Nat.le_sub_of_add_le h2
  obtain ⟨w₂, hlen₂, p, hp⟩ := exists_merge_finset M hM (Fintype.card σ - 1) h1 S₁ ha hS₁_ne
  refine ⟨a :: w₂, ⟨p, fun q => ?_⟩, ?_⟩
  · rw [FiniteDFA.evalFrom_cons]
    exact hp _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)
  · simp only [List.length_cons]
    have hsub : Fintype.card σ - 1 - 1 = Fintype.card σ - 2 := Nat.sub_sub _ 1 1
    rw [hsub] at hlen₂
    linarith

/-! ## Section 3: Full Černý Closure for `n ≤ 3` & ALL Monotone DFAs -/

/-- **Full Černý Conjecture Closure for ALL `n ≤ 3` Automata:**
Every synchronizing DFA on `n ≤ 3` states over any alphabet has a synchronizing word of length
at most `(n - 1) ^ 2`. -/
theorem cerny_conjecture_card_le_three {α σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : FiniteDFA α σ) (hM : IsSynchronizing M) (h3 : Fintype.card σ ≤ 3) :
    ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  have hne : Nonempty σ := isSynchronizing_nonempty hM
  have hpos : 1 ≤ Fintype.card σ := Fintype.card_pos
  by_cases h1 : Fintype.card σ = 1
  · obtain ⟨p⟩ := hne
    refine ⟨[], ⟨p, fun q => ?_⟩, by simp⟩
    simp only [FiniteDFA.evalFrom_nil]
    have huniv : (Finset.univ : Finset σ).card ≤ 1 := by rw [Finset.card_univ]; exact le_of_eq h1
    exact Finset.card_le_one.mp huniv q (Finset.mem_univ q) p (Finset.mem_univ p)
  have h2 : 2 ≤ Fintype.card σ := Nat.lt_of_le_of_ne hpos (Ne.symm h1)
  obtain ⟨w, hw, hlen⟩ := cerny_universal_cubic_bound M hM h2
  refine ⟨w, hw, le_trans hlen ?_⟩
  by_cases h2eq : Fintype.card σ = 2
  · rw [h2eq]; norm_num
  · have h3eq : Fintype.card σ = 3 := le_antisymm h3 (Nat.lt_of_le_of_ne h2 (Ne.symm h2eq))
    rw [h3eq]; norm_num [Nat.choose]

private lemma choose_two_le_pred_sq (n : ℕ) : Nat.choose n 2 ≤ (n - 1) ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : (m + 1) * m ≤ 2 * m ^ 2 := by
      cases m with
      | zero => simp
      | succ k => nlinarith
    exact Nat.div_le_of_le_mul (by linarith)

private lemma evalFrom_monotone {α σ : Type*} [Preorder σ] {M : FiniteDFA α σ}
    (hmono : ∀ a : α, Monotone (fun q => M.step q a)) :
    ∀ w : List α, Monotone (fun q => M.evalFrom q w)
  | [] => fun _ _ h => by simpa using h
  | a :: ws => fun x y hxy => by
    simp only [FiniteDFA.evalFrom_cons]
    exact evalFrom_monotone hmono ws (hmono a hxy)

/-- **Full Černý Conjecture Closure for ALL Monotone (Order-Preserving) DFAs (Ananichev–Volkov):**
Every synchronizing DFA on a finite linear order whose transitions are monotone admits a
synchronizing word of length at most `Nat.choose |σ| 2 ≤ (|σ| - 1) ^ 2`. -/
theorem cerny_conjecture_monotone {α σ : Type*} [Fintype σ] [LinearOrder σ]
    (M : FiniteDFA α σ) (hM : IsSynchronizing M) (hmono : ∀ a : α, Monotone (fun q => M.step q a)) :
    ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  have : Nonempty σ := isSynchronizing_nonempty hM
  let sMin : σ := Finset.univ.min' Finset.univ_nonempty
  let sMax : σ := Finset.univ.max' Finset.univ_nonempty
  obtain ⟨w, hmerge, hlen⟩ := exists_short_pair_merge M hM sMin sMax
  refine ⟨w, ⟨M.evalFrom sMin w, fun q => ?_⟩, le_trans hlen (choose_two_le_pred_sq _)⟩
  have h1 : sMin ≤ q := Finset.min'_le _ q (Finset.mem_univ q)
  have h2 : q ≤ sMax := Finset.le_max' _ q (Finset.mem_univ q)
  have hm := evalFrom_monotone hmono w
  have hlo : M.evalFrom sMin w ≤ M.evalFrom q w := hm h1
  have hhi : M.evalFrom q w ≤ M.evalFrom sMin w := by rw [hmerge]; exact hm h2
  exact le_antisymm hhi hlo

/-- Any DFA possessing a reset letter (`∀ q, M.step q a = p`) satisfies Černý's conjecture
with a word of length `1` whenever `2 ≤ Fintype.card σ`. -/
theorem cerny_conjecture_of_reset_letter {α σ : Type*} [Fintype σ]
    (M : FiniteDFA α σ) (a : α) (p : σ) (hr : ∀ q : σ, M.step q a = p) (h2 : 2 ≤ Fintype.card σ) :
    ∃ w : List α, IsSynchronizingWord M w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
  refine ⟨[a], ⟨p, fun q => by simp [hr]⟩, ?_⟩
  simp only [List.length_singleton]
  have h1 : 1 ≤ Fintype.card σ - 1 := Nat.le_sub_of_add_le h2
  nlinarith

/-! ## Section 4: The Classic Černý Sharpness Family `C_n` (`∀ n ≥ 2`) -/

/-- The `n`-state Černý automaton `C_n` (`false` = cyclic rotation `+1 mod n`,
`true` = contraction `n - 1 ↦ 0` fixing `0, ..., n - 2`). -/
def cernyDFA (n : ℕ) (hn : 2 ≤ n) : FiniteDFA Bool (Fin n) where
  step q b :=
    if b then
      if q.val = n - 1 then ⟨0, by linarith⟩ else q
    else
      ⟨(q.val + 1) % n, Nat.mod_lt _ (by linarith)⟩
  start := ⟨0, by linarith⟩
  accept := {⟨0, by linarith⟩}

/-- One cycle block `a^{n-1} b` of length `n` for `C_n`. -/
def cernyBlock (n : ℕ) : List Bool :=
  List.replicate (n - 1) false ++ [true]

/-- The classic Černý synchronizing word `b (a^{n-1} b)^{n-2}` of length `(n - 1)^2`. -/
def cernyWord (n : ℕ) : List Bool :=
  [true] ++ (List.replicate (n - 2) (cernyBlock n)).flatten

/-- Exact length identity: `(cernyWord n).length = (n - 1) ^ 2` for all `n ≥ 2`. -/
theorem cernyWord_length {n : ℕ} (hn : 2 ≤ n) : (cernyWord n).length = (n - 1) ^ 2 := by
  unfold cernyWord cernyBlock
  rw [List.length_append, List.length_singleton, List.length_flatten, List.map_replicate,
      List.sum_replicate, List.length_append, List.length_replicate, List.length_singleton,
      nsmul_eq_mul]
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
  have h2 : n - 2 + 2 = n := Nat.sub_add_cancel hn
  rw [h1]
  have hsub : n - 1 = (n - 2) + 1 := Nat.sub_eq_of_eq_add (by linarith)
  rw [hsub]
  set m := n - 2
  have hnm : n = m + 2 := h2.symm
  rw [hnm]
  simp only [Nat.cast_id]
  ring

private lemma evalFrom_replicate_false {n : ℕ} (hn : 2 ≤ n) (q : Fin n) :
    ∀ k : ℕ, ((cernyDFA n hn).evalFrom q (List.replicate k false)).val = (q.val + k) % n
  | 0 => by simp [Nat.mod_eq_of_lt q.isLt]
  | k + 1 => by
    rw [List.replicate_succ, FiniteDFA.evalFrom_cons, evalFrom_replicate_false hn _ k]
    simp only [cernyDFA, Bool.false_eq_true, ↓reduceIte, Nat.mod_add_mod, Nat.add_assoc]
    rw [Nat.add_comm 1 k]

private lemma evalFrom_cernyBlock {n : ℕ} (hn : 2 ≤ n) (q : Fin n) :
    ((cernyDFA n hn).evalFrom q (cernyBlock n)).val = q.val - 1 := by
  unfold cernyBlock
  rw [FiniteDFA.evalFrom_of_append]
  set r := (cernyDFA n hn).evalFrom q (List.replicate (n - 1) false)
  have hr : r.val = (q.val + (n - 1)) % n := evalFrom_replicate_false hn q (n - 1)
  simp only [FiniteDFA.evalFrom_cons, FiniteDFA.evalFrom_nil, cernyDFA, ↓reduceIte]
  by_cases hq0 : q.val = 0
  · have hrm : r.val = n - 1 := by
      rw [hr, hq0, Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt (by linarith) Nat.zero_lt_one)]
    simp only [hrm, ↓reduceIte, hq0]
  · have hqpos : 1 ≤ q.val := Nat.pos_of_ne_zero hq0
    have hrm : r.val = q.val - 1 := by
      have hadd : q.val + (n - 1) = (q.val - 1) + n := by
        have h1 : q.val - 1 + 1 = q.val := Nat.sub_add_cancel hqpos
        have h2 : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
        linarith
      rw [hr, hadd, Nat.add_mod_right,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) q.isLt)]
    have hne : r.val ≠ n - 1 := by
      rw [hrm]
      exact Nat.ne_of_lt (Nat.sub_lt_sub_right hqpos q.isLt)
    simp only [hne, ↓reduceIte]
    exact hrm

private lemma evalFrom_replicate_cernyBlock {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ∀ q : Fin n,
      ((cernyDFA n hn).evalFrom q (List.replicate k (cernyBlock n)).flatten).val = q.val - k
  | 0, q => by simp
  | k + 1, q => by
    rw [List.replicate_succ, List.flatten_cons, FiniteDFA.evalFrom_of_append,
        evalFrom_replicate_cernyBlock hn k, evalFrom_cernyBlock hn q, Nat.sub_sub, Nat.add_comm]

/-- **Černý Sharpness Family Synchronization (`∀ n ≥ 2`):**
The word `cernyWord n` of exact length `(n - 1)^2` synchronizes `cernyDFA n hn` to state `0`. -/
theorem cernyWord_isSynchronizingWord {n : ℕ} (hn : 2 ≤ n) :
    IsSynchronizingWord (cernyDFA n hn) (cernyWord n) := by
  refine ⟨⟨0, by linarith⟩, fun q => ?_⟩
  apply Fin.ext
  unfold cernyWord
  rw [FiniteDFA.evalFrom_of_append, evalFrom_replicate_cernyBlock hn (n - 2)]
  set q₁ := (cernyDFA n hn).evalFrom q [true]
  have hq₁_le : q₁.val ≤ n - 2 := by
    simp only [q₁, FiniteDFA.evalFrom_cons, FiniteDFA.evalFrom_nil, cernyDFA, ↓reduceIte]
    by_cases hlast : q.val = n - 1
    · simp only [hlast, ↓reduceIte]; exact Nat.zero_le _
    · simp only [hlast, ↓reduceIte]
      have hlt1 : q.val < n - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt q.isLt) hlast
      have hsub : n - 2 + 1 = n - 1 := by
        have h1 : n - 2 + 2 = n := Nat.sub_add_cancel hn
        have h2 : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
        linarith
      linarith
  exact Nat.sub_eq_zero_of_le hq₁_le

theorem cernyDFA_isSynchronizing {n : ℕ} (hn : 2 ≤ n) :
    IsSynchronizing (cernyDFA n hn) :=
  ⟨cernyWord n, cernyWord_isSynchronizingWord hn⟩

end ExactFlickerTheorem.Research.PegBoard111
