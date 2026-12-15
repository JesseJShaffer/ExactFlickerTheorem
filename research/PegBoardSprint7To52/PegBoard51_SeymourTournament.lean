import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Peg Board Point #51 — Seymour's Second Neighborhood Conjecture for Tournaments (Dean's Conjecture)

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`:
  - `Digraph.IsTournament`
- `FormalConjectures/Wikipedia/SeymourSecondNeighborhoodConjecture.lean`:
  - `SeymourSecondNeighborhoodConjecture.IsOriented`
  - `SeymourSecondNeighborhoodConjecture.outNeighbors`
  - `SeymourSecondNeighborhoodConjecture.secondOutNeighbors`
  - `SeymourSecondNeighborhoodConjecture.seymour_second_neighborhood_conjecture.variants.tournament`
    (Point #51)

Proof overview (Havet–Thomassé 2000 median-order method):
1. Transport the tournament `D` on finite nonempty `V` to `T` on `Fin n` (`n = Fintype.card V ≥ 1`)
   and choose a permutation `σ : Equiv.Perm (Fin n)` maximizing the number of forward arcs
   `#{(a, b) | a < b ∧ T.Adj (σ a) (σ b)}`.
2. Relabeling by `σ` yields an isomorphic tournament `T'` on `Fin n` satisfying the
   right-feedback property: for all `i < j < n`, moving `j` right before `i` reverses only arcs
   between `j` and `[i, j)`, hence `#{k ∈ [i, j) | T'.Adj j k} ≤ #{k ∈ [i, j) | T'.Adj k j}`.
3. Let `x = ⟨n - 1, _⟩` be the feed vertex. For any suffix `[s, n)` (`s < n`), define
   `A(s) = {k ∈ [s, n - 1) | x → k}`, `B(s) = {k ∈ [s, n - 1) | k → x}`, and the good set
   `G(s) = {b ∈ B(s) | ∃ a ∈ A(s), a < b ∧ a → b}`.
4. By strong induction on `n - s`, `|A(s)| ≤ |G(s)|`:
   - If `Bad = B(s) \ G(s)` is empty, then `G(s) = B(s)` and right-feedback at `[s, n - 1)` gives
     `|A(s)| ≤ |B(s)| = |G(s)|`.
   - Otherwise let `d = min(Bad)`. Since `d ∉ G(s)`, `d` beats every `a ∈ A(s)` with `a < d`;
     since `d` is minimal in `Bad`, every `k ∈ [s, d)` with `k → d` lies in `G(s)`. Hence
     right-feedback at `[s, d)` gives `|A(s) ∩ [s, d)| ≤ |G(s) ∩ [s, d)|`, while strong IH at
     `s' = d + 1` gives `|A(s) ∩ (d, n - 1)| ≤ |G(s) ∩ (d, n - 1)|`. Summing yields `|A(s)| ≤ |G(s)|`.
5. At `s = 0`, `A(0) = outNeighbors T' x` and `G(0) ⊆ secondOutNeighbors T' x`.
-/

/--
Verbatim 2-line `Digraph` structure from `Mathlib.Combinatorics.Digraph.Basic`
(inlined for read-only verification without rebuilding Mathlib `.olean`s).
-/
@[ext]
structure Digraph (V : Type*) where
  /-- The adjacency relation of a digraph. -/
  Adj : V → V → Prop

namespace Digraph

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

open Finset

namespace SeymourSecondNeighborhoodConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A digraph is an **oriented graph** if it has no loops and no pair of opposite arcs. -/
def IsOriented (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, D.Adj u v → ¬ D.Adj v u

/-- The (first) out-neighbourhood `N⁺(v)` of `v`: the vertices `w` with an arc `v → w`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => D.Adj v w

/-- The **second out-neighbourhood** `N⁺⁺(v)` of `v`: the vertices at directed distance exactly
`2` from `v`, i.e. those `w ≠ v` that are not out-neighbours of `v` but are out-neighbours of
some out-neighbour of `v`. -/
def secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w

private lemma mem_secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] {v w : V} :
    w ∈ secondOutNeighbors D v ↔ w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w := by
  simp [secondOutNeighbors]

section MedianOrderProof

/-- Number of forward arcs of a tournament `T` under vertex ordering `σ : Equiv.Perm (Fin n)`. -/
private def forwardScore {n : ℕ} (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1.val < p.2.val ∧ T.Adj (σ p.1) (σ p.2))).card

/-- Cyclic permutation moving position `j` right before position `i` (`i < j`),
shifting `[i, j)` up by `1` into `(i, j]`. -/
private def rotRight {n : ℕ} (i j : Fin n) (hij : i.val < j.val) : Equiv.Perm (Fin n) where
  toFun k :=
    if h1 : k.val = i.val then j
    else if h2 : i.val < k.val ∧ k.val ≤ j.val then ⟨k.val - 1, by
      have hk := k.isLt
      have : k.val - 1 + 1 = k.val := Nat.sub_add_cancel (by linarith)
      linarith⟩
    else k
  invFun k :=
    if h1 : k.val = j.val then i
    else if h2 : i.val ≤ k.val ∧ k.val < j.val then ⟨k.val + 1, by
      have hj := j.isLt
      linarith⟩
    else k
  left_inv k := by
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    · exact Fin.ext h1.symm
    · exact (h2 rfl).elim
    · exact (h2 rfl).elim
    · exfalso; have := Nat.sub_add_cancel (by linarith : 1 ≤ k.val); linarith
    · apply Fin.ext; exact Nat.sub_add_cancel (by linarith : 1 ≤ k.val)
    · exfalso; have := Nat.sub_add_cancel (by linarith : 1 ≤ k.val)
      exact h6 ⟨by linarith, by linarith⟩
    · exfalso; exact h4 ⟨by linarith, by linarith⟩
    · exfalso; exact h4 ⟨lt_of_le_of_ne h8.1 (Ne.symm h1), le_of_lt h8.2⟩
    · rfl
  right_inv k := by
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    · exact Fin.ext h1.symm
    · exact (h2 rfl).elim
    · exact (h2 rfl).elim
    · exfalso; linarith
    · apply Fin.ext; exact Nat.add_sub_cancel k.val 1
    · exfalso; exact h6 ⟨by linarith, by linarith⟩
    · exfalso; exact h4 ⟨by linarith, by linarith⟩
    · exfalso; exact h4 ⟨le_of_lt h8.1, lt_of_le_of_ne h8.2 h1⟩
    · rfl

private lemma rotRight_symm_val {n : ℕ} (i j : Fin n) (hij : i.val < j.val) (u : Fin n) :
    ((rotRight i j hij).symm u).val =
      if u.val = j.val then i.val
      else if i.val ≤ u.val ∧ u.val < j.val then u.val + 1
      else u.val := by
  change (if h1 : u.val = j.val then i
    else if h2 : i.val ≤ u.val ∧ u.val < j.val then ⟨u.val + 1, _⟩
    else u).val = _
  split_ifs <;> rfl

private lemma fin_four_cases {n : ℕ} (i j u : Fin n) :
    u.val < i.val ∨ (i.val ≤ u.val ∧ u.val < j.val) ∨ u.val = j.val ∨ j.val < u.val := by
  rcases lt_or_ge u.val i.val with h1 | h1
  · exact Or.inl h1
  · rcases lt_trichotomy u.val j.val with h2 | h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h2))

/-- Relative order of two indices under `(rotRight i j hij).symm` changes only on pairs
involving `j` and an element of `[i, j)`. -/
private lemma rotRight_symm_lt_iff {n : ℕ} (i j : Fin n) (hij : i.val < j.val) (u v : Fin n)
    (hnot1 : ¬ (u.val = j.val ∧ i.val ≤ v.val ∧ v.val < j.val))
    (hnot2 : ¬ (v.val = j.val ∧ i.val ≤ u.val ∧ u.val < j.val)) :
    ((rotRight i j hij).symm u).val < ((rotRight i j hij).symm v).val ↔ u.val < v.val := by
  have hval : ∀ w : Fin n,
      (w.val < i.val → ((rotRight i j hij).symm w).val = w.val) ∧
      (i.val ≤ w.val ∧ w.val < j.val → ((rotRight i j hij).symm w).val = w.val + 1) ∧
      (w.val = j.val → ((rotRight i j hij).symm w).val = i.val) ∧
      (j.val < w.val → ((rotRight i j hij).symm w).val = w.val) := by
    intro w
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hw; rw [rotRight_symm_val]; split_ifs <;> first | rfl | linarith
    · intro hw; rw [rotRight_symm_val]; split_ifs <;> first | rfl | linarith
    · intro hw; rw [rotRight_symm_val]; simp [hw]
    · intro hw; rw [rotRight_symm_val]; split_ifs <;> first | rfl | linarith
  rcases fin_four_cases i j u with hu | hu | hu | hu <;>
    rcases fin_four_cases i j v with hv | hv | hv | hv
  · rw [(hval u).1 hu, (hval v).1 hv]
  · rw [(hval u).1 hu, (hval v).2.1 hv]; constructor <;> intro h <;> linarith
  · rw [(hval u).1 hu, (hval v).2.2.1 hv]; constructor <;> intro h <;> linarith
  · rw [(hval u).1 hu, (hval v).2.2.2 hv]
  · rw [(hval u).2.1 hu, (hval v).1 hv]; constructor <;> intro h <;> linarith
  · rw [(hval u).2.1 hu, (hval v).2.1 hv]; constructor <;> intro h <;> linarith
  · exact (hnot2 ⟨hv, hu⟩).elim
  · rw [(hval u).2.1 hu, (hval v).2.2.2 hv]; constructor <;> intro h <;> linarith
  · rw [(hval u).2.2.1 hu, (hval v).1 hv]; constructor <;> intro h <;> linarith
  · exact (hnot1 ⟨hu, hv⟩).elim
  · rw [(hval u).2.2.1 hu, (hval v).2.2.1 hv]; constructor <;> intro h <;> linarith
  · rw [(hval u).2.2.1 hu, (hval v).2.2.2 hv]; constructor <;> intro h <;> linarith
  · rw [(hval u).2.2.2 hu, (hval v).1 hv]
  · rw [(hval u).2.2.2 hu, (hval v).2.1 hv]; constructor <;> intro h <;> linarith
  · rw [(hval u).2.2.2 hu, (hval v).2.2.1 hv]; constructor <;> intro h <;> linarith
  · rw [(hval u).2.2.2 hu, (hval v).2.2.2 hv]

/-- Right-feedback inequality for a median ordering `σ_max`: moving `j` right before `i`
cannot increase the forward score, so `j` loses to at least as many vertices in `[i, j)`
as it beats in `[i, j)`. -/
private lemma median_right_feedback {n : ℕ} (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (σ : Equiv.Perm (Fin n)) (hmax : ∀ τ : Equiv.Perm (Fin n), forwardScore T τ ≤ forwardScore T σ)
    (i j : Fin n) (hij : i.val < j.val) :
    (Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val < j.val ∧ T.Adj (σ j) (σ k))).card ≤
    (Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val < j.val ∧ T.Adj (σ k) (σ j))).card := by
  let r := rotRight i j hij
  have hle : forwardScore T (σ * r) ≤ forwardScore T σ := hmax (σ * r)
  let S1 : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1.val < p.2.val ∧ T.Adj (σ p.1) (σ p.2))
  let S2 : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1.val < p.2.val ∧ T.Adj (σ (r p.1)) (σ (r p.2)))
  let S2' : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => (r.symm p.1).val < (r.symm p.2).val ∧ T.Adj (σ p.1) (σ p.2))
  have hS2_eq : S2.card = S2'.card := by
    refine Finset.card_bij (fun p _ => (r p.1, r p.2)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hlt, hadj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hadj⟩
      simpa only [Equiv.symm_apply_apply] using hlt
    · intro p1 _ p2 _ heq
      exact Prod.ext (r.injective (Prod.mk.inj heq).1) (r.injective (Prod.mk.inj heq).2)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨_, hlt, hadj⟩
      refine ⟨(r.symm q.1, r.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using hadj
      · simp only [Equiv.apply_symm_apply]
  have hS2'_le_S1 : S2'.card ≤ S1.card := by
    rw [← hS2_eq]
    exact hle
  let Lost : Finset (Fin n × Fin n) := S1 \ S2'
  let Gain : Finset (Fin n × Fin n) := S2' \ S1
  have hS1_split : (S1 ∩ S2').card + Lost.card = S1.card := by
    have hunion : (S1 ∩ S2') ∪ Lost = S1 := by
      ext p
      simp only [Finset.mem_union, Finset.mem_inter, Lost, Finset.mem_sdiff]
      by_cases h2 : p ∈ S2' <;> simp [h2]
    rw [← Finset.card_union_of_disjoint disjoint_inf_sdiff, hunion]
  have hS2'_split : (S1 ∩ S2').card + Gain.card = S2'.card := by
    have hunion : (S2' ∩ S1) ∪ Gain = S2' := by
      ext p
      simp only [Finset.mem_union, Finset.mem_inter, Gain, Finset.mem_sdiff]
      by_cases h1 : p ∈ S1 <;> simp [h1]
    have hcomm : S1 ∩ S2' = S2' ∩ S1 := Finset.inter_comm S1 S2'
    rw [hcomm, ← Finset.card_union_of_disjoint disjoint_inf_sdiff, hunion]
  have hGain_le_Lost : Gain.card ≤ Lost.card := by linarith
  let OutJ : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val < j.val ∧ T.Adj (σ j) (σ k))
  let InJ : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val < j.val ∧ T.Adj (σ k) (σ j))
  have hOutJ_eq : OutJ.card = Gain.card := by
    refine Finset.card_bij (fun k _ => (j, k)) ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hik, hkj, hadj⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hadj⟩, ?_⟩
      · rw [rotRight_symm_val, rotRight_symm_val]
        have hne : k.val ≠ j.val := ne_of_lt hkj
        simp only [hne, hik, hkj, and_self, ↓reduceIte]
        linarith
      · intro hS1
        have hlt := (Finset.mem_filter.mp hS1).2.1
        exact Nat.lt_asymm hkj hlt
    · intro k1 _ k2 _ heq
      exact (Prod.mk.inj heq).2
    · intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hp2, hp1⟩
      rcases Finset.mem_filter.mp hp2 with ⟨_, hlt2, hadj⟩
      have hnlt1 : ¬ p.1.val < p.2.val := fun hlt1 =>
        hp1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hadj⟩)
      have hcase : p.1.val = j.val ∧ i.val ≤ p.2.val ∧ p.2.val < j.val := by
        by_contra hnot1
        have hnot2 : ¬ (p.2.val = j.val ∧ i.val ≤ p.1.val ∧ p.1.val < j.val) := by
          rintro ⟨h2j, _, h1j⟩
          exact hnlt1 (by linarith)
        exact hnlt1 ((rotRight_symm_lt_iff i j hij p.1 p.2 hnot1 hnot2).mp hlt2)
      have hp1j : p.1 = j := Fin.ext hcase.1
      refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcase.2.1, hcase.2.2, hp1j ▸ hadj⟩,
        Prod.ext hp1j.symm rfl⟩
  have hInJ_eq : InJ.card = Lost.card := by
    refine Finset.card_bij (fun k _ => (k, j)) ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hik, hkj, hadj⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, hadj⟩, ?_⟩
      intro hS2'
      have hlt := (Finset.mem_filter.mp hS2').2.1
      rw [rotRight_symm_val, rotRight_symm_val] at hlt
      have hne : k.val ≠ j.val := ne_of_lt hkj
      simp only [hne, hik, hkj, and_self, ↓reduceIte] at hlt
      linarith
    · intro k1 _ k2 _ heq
      exact (Prod.mk.inj heq).1
    · intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨_, hlt1, hadj⟩
      have hnlt2 : ¬ (r.symm p.1).val < (r.symm p.2).val := fun hlt2 =>
        hp2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2, hadj⟩)
      have hcase : p.2.val = j.val ∧ i.val ≤ p.1.val ∧ p.1.val < j.val := by
        by_contra hnot2
        have hnot1 : ¬ (p.1.val = j.val ∧ i.val ≤ p.2.val ∧ p.2.val < j.val) := by
          rintro ⟨h1j, _, h2j⟩
          linarith
        exact hnlt2 ((rotRight_symm_lt_iff i j hij p.1 p.2 hnot1 hnot2).mpr hlt1)
      have hp2j : p.2 = j := Fin.ext hcase.1
      refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcase.2.1, hcase.2.2, hp2j ▸ hadj⟩,
        Prod.ext rfl hp2j.symm⟩
  exact hOutJ_eq.trans_le (hGain_le_Lost.trans hInJ_eq.symm.le)

/-- Core Havet–Thomassé induction on suffix `[s, n)` of a right-feedback tournament on `Fin n`. -/
private lemma feed_suffix_out_le_good {n : ℕ} (hn : 1 ≤ n)
    (T : Digraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTournament)
    (hfb : ∀ i j : Fin n, i.val < j.val →
      (Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val < j.val ∧ T.Adj j k)).card ≤
      (Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val < j.val ∧ T.Adj k j)).card) :
    let x : Fin n := ⟨n - 1, by have : n - 1 + 1 = n := Nat.sub_add_cancel hn; linarith⟩
    ∀ (len s : ℕ), s < n → n - s = len →
      let A : Finset (Fin n) := Finset.univ.filter (fun k => s ≤ k.val ∧ k.val < n - 1 ∧ T.Adj x k)
      let B : Finset (Fin n) := Finset.univ.filter (fun k => s ≤ k.val ∧ k.val < n - 1 ∧ T.Adj k x)
      let G : Finset (Fin n) := B.filter (fun b => ∃ a ∈ A, a.val < b.val ∧ T.Adj a b)
      A.card ≤ G.card := by
  intro x len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro s hs hlen A B G
    let Bad : Finset (Fin n) := B \ G
    rcases Bad.eq_empty_or_nonempty with hBad_empty | hBad_ne
    · have hG_eq_B : G = B := by
        apply Finset.Subset.antisymm (Finset.filter_subset _ B)
        intro b hb
        by_contra hbG
        have hbBad : b ∈ Bad := Finset.mem_sdiff.mpr ⟨hb, hbG⟩
        rw [hBad_empty] at hbBad
        exact Finset.notMem_empty b hbBad
      rw [hG_eq_B]
      rcases lt_or_ge s (n - 1) with hslt | hsge
      · exact hfb ⟨s, hs⟩ x hslt
      · have hA_empty : A = ∅ := by
          ext k
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨h1, h2, _⟩
          linarith
        rw [hA_empty, Finset.card_empty]
        exact Nat.zero_le _
    · let d : Fin n := Bad.min' hBad_ne
      have hd_mem : d ∈ Bad := Finset.min'_mem Bad hBad_ne
      have hd_B : d ∈ B := (Finset.mem_sdiff.mp hd_mem).1
      have hd_notG : d ∉ G := (Finset.mem_sdiff.mp hd_mem).2
      have hd_ge_s : s ≤ d.val := (Finset.mem_filter.mp hd_B).2.1
      have hd_lt_last : d.val < n - 1 := (Finset.mem_filter.mp hd_B).2.2.1
      have hd_adj_x : T.Adj d x := (Finset.mem_filter.mp hd_B).2.2.2
      have hd_notA : d ∉ A := by
        intro hdA
        have hx_adj_d : T.Adj x d := (Finset.mem_filter.mp hdA).2.2.2
        have hne : d ≠ x := fun heq => by
          have : d.val = n - 1 := congrArg Fin.val heq
          linarith
        exact (hT.2 d x hne).mp hd_adj_x hx_adj_d
      let AL : Finset (Fin n) := A.filter (fun k => k.val < d.val)
      let AR : Finset (Fin n) := A.filter (fun k => d.val < k.val)
      let GL : Finset (Fin n) := G.filter (fun k => k.val < d.val)
      let GR : Finset (Fin n) := G.filter (fun k => d.val < k.val)
      have hA_split : A.card = AL.card + AR.card := by
        have hdisj : Disjoint AL AR := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          exact Nat.lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : AL ∪ AR = A := by
          ext k
          simp only [Finset.mem_union, AL, AR, Finset.mem_filter]
          constructor
          · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
          · intro hk
            have hne : k.val ≠ d.val := fun heq => hd_notA (Fin.ext heq ▸ hk)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hk, hlt⟩
            · exact Or.inr ⟨hk, hgt⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hG_split : G.card = GL.card + GR.card := by
        have hdisj : Disjoint GL GR := by
          rw [Finset.disjoint_left]
          intro k h1 h2
          exact Nat.lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : GL ∪ GR = G := by
          ext k
          simp only [Finset.mem_union, GL, GR, Finset.mem_filter]
          constructor
          · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
          · intro hk
            have hne : k.val ≠ d.val := fun heq => hd_notG (Fin.ext heq ▸ hk)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hk, hlt⟩
            · exact Or.inr ⟨hk, hgt⟩
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      -- Left half: `AL.card ≤ GL.card` via right-feedback on `[s, d)`
      have hleft : AL.card ≤ GL.card := by
        rcases lt_or_ge s d.val with hsd | hsd
        · let OutD := Finset.univ.filter (fun k : Fin n => s ≤ k.val ∧ k.val < d.val ∧ T.Adj d k)
          let InD := Finset.univ.filter (fun k : Fin n => s ≤ k.val ∧ k.val < d.val ∧ T.Adj k d)
          have hAL_sub : AL ⊆ OutD := by
            intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkA, hkd⟩
            rcases Finset.mem_filter.mp hkA with ⟨_, hsk, _, _⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hkd, ?_⟩
            have hne : d ≠ k := fun heq => Nat.lt_irrefl k.val (heq ▸ hkd)
            refine (hT.2 d k hne).mpr ?_
            intro hkd_adj
            exact hd_notG (Finset.mem_filter.mpr ⟨hd_B, k, hkA, hkd, hkd_adj⟩)
          have hInD_sub : InD ⊆ GL := by
            intro k hk
            rcases Finset.mem_filter.mp hk with ⟨_, hsk, hkd, hkd_adj⟩
            have hklast : k.val < n - 1 := by linarith
            have hk_notA : k ∉ A := fun hkA =>
              hd_notG (Finset.mem_filter.mpr ⟨hd_B, k, hkA, hkd, hkd_adj⟩)
            have hk_B : k ∈ B := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hklast, ?_⟩
              have hne : k ≠ x := fun heq => by
                have : k.val = n - 1 := congrArg Fin.val heq
                linarith
              refine (hT.2 k x hne).mpr ?_
              intro hxk
              exact hk_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hklast, hxk⟩)
            have hk_notBad : k ∉ Bad := by
              intro hkBad
              have hmin : d ≤ k := Finset.min'_le Bad k hkBad
              exact not_le_of_gt hkd hmin
            have hk_G : k ∈ G := by
              by_contra hk_notG
              exact hk_notBad (Finset.mem_sdiff.mpr ⟨hk_B, hk_notG⟩)
            exact Finset.mem_filter.mpr ⟨hk_G, hkd⟩
          have hfb_d : OutD.card ≤ InD.card := hfb ⟨s, hs⟩ d hsd
          exact (Finset.card_le_card hAL_sub).trans (hfb_d.trans (Finset.card_le_card hInD_sub))
        · have hAL_empty : AL = ∅ := by
            ext k
            simp only [AL, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨⟨hsk, _, _⟩, hkd⟩
            linarith
          rw [hAL_empty, Finset.card_empty]
          exact Nat.zero_le _
      -- Right half: `AR.card ≤ GR.card` via strong IH at `s' = d.val + 1`
      have hright : AR.card ≤ GR.card := by
        set s' := d.val + 1 with hs'_def
        have hs'_lt : s' < n := by
          have : n - 1 + 1 = n := Nat.sub_add_cancel hn
          linarith
        have hlen'_lt : n - s' < len := by
          have h1 : (n - s') + s' = n := Nat.sub_add_cancel (le_of_lt hs'_lt)
          have h2 : (n - s) + s = n := Nat.sub_add_cancel (le_of_lt hs)
          linarith
        let A' : Finset (Fin n) := Finset.univ.filter (fun k => s' ≤ k.val ∧ k.val < n - 1 ∧ T.Adj x k)
        let B' : Finset (Fin n) := Finset.univ.filter (fun k => s' ≤ k.val ∧ k.val < n - 1 ∧ T.Adj k x)
        let G' : Finset (Fin n) := B'.filter (fun b => ∃ a ∈ A', a.val < b.val ∧ T.Adj a b)
        have hih : A'.card ≤ G'.card := ih (n - s') hlen'_lt s' hs'_lt rfl
        have hAR_eq : AR = A' := by
          ext k
          simp only [AR, A, A', Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨_, hklast, hadj⟩, hdk⟩
            exact ⟨hdk, hklast, hadj⟩
          · rintro ⟨hs'k, hklast, hadj⟩
            exact ⟨⟨by linarith, hklast, hadj⟩, by linarith⟩
        have hG'_sub : G' ⊆ GR := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbB', a, haA', hab, hadj⟩
          rcases Finset.mem_filter.mp hbB' with ⟨_, hs'b, hblast, hbx⟩
          have hbB : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, hblast, hbx⟩
          have haA : a ∈ A := by
            rcases Finset.mem_filter.mp haA' with ⟨_, hs'a, halast, hxa⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, halast, hxa⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbB, a, haA, hab, hadj⟩, by linarith⟩
        rw [hAR_eq]
        exact hih.trans (Finset.card_le_card hG'_sub)
      linarith

private lemma seymour_tournament_fin {n : ℕ} (hn : 1 ≤ n)
    (T : Digraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTournament) :
    ∃ v : Fin n, (outNeighbors T v).card ≤ (secondOutNeighbors T v).card := by
  have huniv_ne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  rcases Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (forwardScore T) huniv_ne with ⟨σ, _, hmax⟩
  let T' : Digraph (Fin n) := ⟨fun a b => T.Adj (σ a) (σ b)⟩
  let _ : DecidableRel T'.Adj := fun a b => inferInstanceAs (Decidable (T.Adj (σ a) (σ b)))
  have hT' : T'.IsTournament := by
    refine ⟨fun v => hT.1 (σ v), fun u v huv => hT.2 (σ u) (σ v) (fun heq => huv (σ.injective heq))⟩
  have hfb : ∀ i j : Fin n, i.val < j.val →
      (Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val < j.val ∧ T'.Adj j k)).card ≤
      (Finset.univ.filter (fun k : Fin n => i.val ≤ k.val ∧ k.val < j.val ∧ T'.Adj k j)).card :=
    fun i j hij => median_right_feedback T σ (fun τ => hmax τ (Finset.mem_univ τ)) i j hij
  let x : Fin n := ⟨n - 1, by have : n - 1 + 1 = n := Nat.sub_add_cancel hn; linarith⟩
  have hAG := feed_suffix_out_le_good hn T' hT' hfb n 0 (by linarith) (Nat.sub_zero n)
  let A : Finset (Fin n) := Finset.univ.filter (fun k => 0 ≤ k.val ∧ k.val < n - 1 ∧ T'.Adj x k)
  let B : Finset (Fin n) := Finset.univ.filter (fun k => 0 ≤ k.val ∧ k.val < n - 1 ∧ T'.Adj k x)
  let G : Finset (Fin n) := B.filter (fun b => ∃ a ∈ A, a.val < b.val ∧ T'.Adj a b)
  have hA_eq : A = outNeighbors T' x := by
    ext k
    simp only [A, outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
    constructor
    · exact fun h => h.2
    · intro hxk
      refine ⟨?_, hxk⟩
      have hne : k ≠ x := fun heq => hT'.1 x (heq ▸ hxk)
      have hne_val : k.val ≠ n - 1 := fun heq => hne (Fin.ext heq)
      have hle : k.val ≤ n - 1 := by
        have hk := k.isLt
        have : n - 1 + 1 = n := Nat.sub_add_cancel hn
        linarith
      exact lt_of_le_of_ne hle hne_val
  have hG_sub : G ⊆ secondOutNeighbors T' x := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbB, a, haA, _, hab⟩
    rcases Finset.mem_filter.mp hbB with ⟨_, _, hblast, hbx⟩
    have hne : b ≠ x := fun heq => by
      have : b.val = n - 1 := congrArg Fin.val heq
      linarith
    have hnot : ¬ T'.Adj x b := (hT'.2 b x hne).mp hbx
    have hxa : T'.Adj x a := (Finset.mem_filter.mp haA).2.2.2
    exact (mem_secondOutNeighbors T').mpr ⟨hne, hnot, a, hxa, hab⟩
  have hT'_ineq : (outNeighbors T' x).card ≤ (secondOutNeighbors T' x).card := by
    rw [← hA_eq]
    exact hAG.trans (Finset.card_le_card hG_sub)
  refine ⟨σ x, ?_⟩
  have hout_eq : (outNeighbors T (σ x)).card = (outNeighbors T' x).card := by
    refine (Finset.card_bij (fun w _ => σ w) ?_ ?_ ?_).symm
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
    · intro w1 _ w2 _ heq
      exact σ.injective heq
    · intro u hu
      refine ⟨σ.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply u⟩
      have hu_adj := (Finset.mem_filter.mp hu).2
      change T.Adj (σ x) (σ (σ.symm u))
      simpa only [Equiv.apply_symm_apply] using hu_adj
  have hsec_eq : (secondOutNeighbors T (σ x)).card = (secondOutNeighbors T' x).card := by
    refine (Finset.card_bij (fun w _ => σ w) ?_ ?_ ?_).symm
    · intro w hw
      rcases (mem_secondOutNeighbors T').mp hw with ⟨hne, hnot, u, hxu, huw⟩
      exact (mem_secondOutNeighbors T).mpr ⟨fun heq => hne (σ.injective heq),
        hnot, σ u, hxu, huw⟩
    · intro w1 _ w2 _ heq
      exact σ.injective heq
    · intro u hu
      rcases (mem_secondOutNeighbors T).mp hu with ⟨hne, hnot, z, hxz, hzu⟩
      refine ⟨σ.symm u, (mem_secondOutNeighbors T').mpr ⟨
        fun heq => hne (by simpa only [Equiv.apply_symm_apply] using congrArg σ heq),
        ?_, σ.symm z, ?_, ?_⟩, σ.apply_symm_apply u⟩
      · change ¬ T.Adj (σ x) (σ (σ.symm u))
        simpa only [Equiv.apply_symm_apply] using hnot
      · change T.Adj (σ x) (σ (σ.symm z))
        simpa only [Equiv.apply_symm_apply] using hxz
      · change T.Adj (σ (σ.symm z)) (σ (σ.symm u))
        simpa only [Equiv.apply_symm_apply] using hzu
  rw [hout_eq, hsec_eq]
  exact hT'_ineq

end MedianOrderProof

/--
**Tournaments (Dean's conjecture; proved by Fisher 1996, and again by Havet–Thomassé 2000).**

Every tournament has a vertex whose second out-neighbourhood is at least as large as its first.
-/
theorem seymour_second_neighborhood_conjecture.variants.tournament
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsTournament) :
    ∃ v, (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  let T : Digraph (Fin (Fintype.card V)) := ⟨fun i j => D.Adj (e.symm i) (e.symm j)⟩
  let _ : DecidableRel T.Adj :=
    fun i j => inferInstanceAs (Decidable (D.Adj (e.symm i) (e.symm j)))
  have hT : T.IsTournament := by
    refine ⟨fun i => hD.1 (e.symm i),
      fun i j hij => hD.2 (e.symm i) (e.symm j) (fun heq => hij (e.symm.injective heq))⟩
  rcases seymour_tournament_fin hn T hT with ⟨i, hi⟩
  refine ⟨e.symm i, ?_⟩
  have hout_eq : (outNeighbors D (e.symm i)).card = (outNeighbors T i).card := by
    refine (Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_).symm
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j1 _ j2 _ heq
      exact e.symm.injective heq
    · intro w hw
      refine ⟨e w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply w⟩
      change D.Adj (e.symm i) (e.symm (e w))
      simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp hw).2
  have hsec_eq : (secondOutNeighbors D (e.symm i)).card = (secondOutNeighbors T i).card := by
    refine (Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_).symm
    · intro j hj
      rcases (mem_secondOutNeighbors T).mp hj with ⟨hne, hnot, u, hiu, huj⟩
      exact (mem_secondOutNeighbors D).mpr ⟨fun heq => hne (e.symm.injective heq),
        hnot, e.symm u, hiu, huj⟩
    · intro j1 _ j2 _ heq
      exact e.symm.injective heq
    · intro w hw
      rcases (mem_secondOutNeighbors D).mp hw with ⟨hne, hnot, u, hiu, huw⟩
      refine ⟨e w, (mem_secondOutNeighbors T).mpr ⟨
        fun heq => hne (by simpa only [Equiv.symm_apply_apply] using congrArg e.symm heq),
        ?_, e u, ?_, ?_⟩, e.symm_apply_apply w⟩
      · change ¬ D.Adj (e.symm i) (e.symm (e w))
        simpa only [Equiv.symm_apply_apply] using hnot
      · change D.Adj (e.symm i) (e.symm (e u))
        simpa only [Equiv.symm_apply_apply] using hiu
      · change D.Adj (e.symm (e u)) (e.symm (e w))
        simpa only [Equiv.symm_apply_apply] using huw
  rw [hout_eq, hsec_eq]
  exact hi

end SeymourSecondNeighborhoodConjecture
