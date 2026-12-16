import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Peg Board #138 — Catlin's Disproof of Hajós' Conjecture for all `k ≥ 7` (`HajosConjecture.lean`)

Full pure-discrete formalization of Catlin's 1979 counterexamples to Hajós' Conjecture for
every `k ≥ 7` and the resulting disproof of Hajós' Conjecture, closing BOTH unclaimed
`research solved` targets `hajos_conjecture.variants.catlin` and `hajos_conjecture` from
`FormalConjectures/Wikipedia/HajosConjecture.lean`.

The base graph `catlin13` is the 13-vertex `C_5`-blowup with clique sizes `(3, 3, 2, 3, 2)`:
its independence number is `2`, forcing `χ(catlin13) ≥ 7`, while a 5-cycle separator
disjointness argument proves `¬ ContainsSubdivision K_7 catlin13`. Repeatedly adjoining a
universal apex vertex extends the counterexample inductively to every `k ≥ 7`.

Companion targets in the same upstream file (`hajos_conjecture.variants.le_four` and the
open conjecture `hajos_conjecture.variants.five_six`) are not claimed by this module.
-/

open SimpleGraph Finset

namespace PegBoard138_HajosConjectureCatlinDisproof

variable {V W : Type*}

/-- A subdivision model of `H` in `G`: an injective map `f` of the vertices of `H` to
branch vertices of `G`, together with, for each edge `w w'` of `H`, a path in `G` from
`f w` to `f w'` whose internal vertices avoid all branch vertices and are disjoint from the
internal vertices of the paths of all other edges. -/
structure IsSubdivisionModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')) : Prop where
  injective : Function.Injective f
  isPath : ∀ w w' h, (P w w' h).IsPath
  internal_avoid : ∀ w w' h x, x ∈ (P w w' h).support.tail.dropLast → x ∉ Set.range f
  internal_disjoint : ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
    ∀ x, x ∈ (P w₁ w₁' h₁).support.tail.dropLast → x ∉ (P w₂ w₂' h₂).support.tail.dropLast

/-- `G` contains a subdivision of `H` (topological minor). -/
def ContainsSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), IsSubdivisionModel H G f P

/-- The identity map with trivial paths is a subdivision model of `G` in itself. -/
lemma containsSubdivision_self (G : SimpleGraph V) : ContainsSubdivision G G := by
  refine ⟨id, fun u v h => Walk.cons h Walk.nil, ⟨Function.injective_id, fun u v h => ?_,
    fun u v h x hx => ?_, fun u₁ v₁ h₁ u₂ v₂ h₂ _ x hx => ?_⟩⟩
  · exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj h)
  · simp at hx
  · simp at hx

/-! ### Part 1: Walk internal-vertex helper and witness-counting lemma -/

/-- For a nodup nonempty list `l`, `x ∈ l.dropLast` iff `x ∈ l` and `x ≠ l.getLast`. -/
private lemma mem_dropLast_iff_of_nodup {α : Type*} :
    ∀ (l : List α) (hne : l ≠ []), l.Nodup →
      ∀ x : α, x ∈ l.dropLast ↔ x ∈ l ∧ x ≠ l.getLast hne
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, x => by
      simp
  | a :: b :: t, _, hnd, x => by
      have hnd_tail : (b :: t).Nodup := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ b :: t := (List.nodup_cons.mp hnd).1
      have hne_tail : b :: t ≠ [] := List.cons_ne_nil b t
      have hlast_eq : (a :: b :: t).getLast (List.cons_ne_nil _ _) = (b :: t).getLast hne_tail :=
        List.getLast_cons hne_tail
      rw [hlast_eq]
      have hdl : (a :: b :: t).dropLast = a :: (b :: t).dropLast := rfl
      rw [hdl, List.mem_cons, List.mem_cons]
      rw [mem_dropLast_iff_of_nodup (b :: t) hne_tail hnd_tail x]
      constructor
      · rintro (rfl | ⟨hx, hne_last⟩)
        · refine ⟨Or.inl rfl, fun heq => ha_not ?_⟩
          rw [heq]
          exact List.getLast_mem hne_tail
        · exact ⟨Or.inr hx, hne_last⟩
      · rintro ⟨rfl | hx, hne_last⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne_last⟩

/-- On any path `p : G.Walk u v` with `u ≠ v`, `x` is in `p.support.tail.dropLast` iff
`x ∈ p.support` and `x ≠ u` and `x ≠ v`. -/
private lemma mem_support_tail_dropLast_iff_of_isPath {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hne : u ≠ v) (x : V) :
    x ∈ p.support.tail.dropLast ↔ x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj p₁ =>
    have hnd : (u :: p₁.support).Nodup := hp.support_nodup
    have hu_not : u ∉ p₁.support := (List.nodup_cons.mp hnd).1
    have hnd₁ : p₁.support.Nodup := (List.nodup_cons.mp hnd).2
    have hne₁ : p₁.support ≠ [] := Walk.support_ne_nil p₁
    have hlast : p₁.support.getLast hne₁ = v := Walk.getLast_support p₁
    simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
    rw [mem_dropLast_iff_of_nodup p₁.support hne₁ hnd₁ x, hlast]
    constructor
    · rintro ⟨hx, hxv⟩
      exact ⟨Or.inr hx, fun hxu => hu_not (hxu ▸ hx), hxv⟩
    · rintro ⟨rfl | hx, hxu, hxv⟩
      · exact absurd rfl hxu
      · exact ⟨hx, hxv⟩

/-- If every `a ∈ s` has a witness `b ∈ t` under a relation `R` such that distinct elements
of `s` never share a witness, then `s.card ≤ t.card`. -/
private lemma card_le_of_exists_unique_witness {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (R : α → β → Prop)
    (hex : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (huniq : ∀ a₁ ∈ s, ∀ a₂ ∈ s, ∀ b, R a₁ b → R a₂ b → a₁ = a₂) :
    s.card ≤ t.card := by
  induction s using Finset.induction generalizing t with
  | empty => exact Nat.zero_le _
  | @insert a s ha ih =>
    obtain ⟨b, hbt, hRab⟩ := hex a (Finset.mem_insert_self a s)
    have hsub : ∀ a' ∈ s, ∃ b' ∈ t.erase b, R a' b' := by
      intro a' ha'
      obtain ⟨b', hb't, hRa'b'⟩ := hex a' (Finset.mem_insert_of_mem ha')
      have hne : b' ≠ b := by
        intro heq
        rw [heq] at hRa'b'
        exact ha (huniq a (Finset.mem_insert_self a s) a' (Finset.mem_insert_of_mem ha') b
          hRab hRa'b' ▸ ha')
      exact ⟨b', Finset.mem_erase.mpr ⟨hne, hb't⟩, hRa'b'⟩
    have huniq' : ∀ a₁ ∈ s, ∀ a₂ ∈ s, ∀ b', R a₁ b' → R a₂ b' → a₁ = a₂ :=
      fun a₁ h1 a₂ h2 b' r1 r2 =>
        huniq a₁ (Finset.mem_insert_of_mem h1) a₂ (Finset.mem_insert_of_mem h2) b' r1 r2
    have hle := ih (t.erase b) hsub huniq'
    rw [Finset.card_insert_of_notMem ha]
    have hcard_er : (t.erase b).card + 1 = t.card := Finset.card_erase_add_one hbt
    linarith

/-! ### Part 2: Catlin's 13-vertex `C_5`-blowup `(3, 3, 2, 3, 2)` -/

/-- Successor on `Fin 5` modulo `5`. -/
def step5 (i : Fin 5) : Fin 5 :=
  ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by norm_num)⟩

/-- Adjacency in `C_5` (reflexive, used for the blowup). -/
def c5Adj (a b : Fin 5) : Prop :=
  a = b ∨ step5 a = b ∨ step5 b = a

/-- Partition of `Fin 13` into 5 cliques of sizes `(3, 3, 2, 3, 2)` around `C_5`. -/
def catlinPart (v : Fin 13) : Fin 5 :=
  if v.1 < 3 then 0
  else if v.1 < 6 then 1
  else if v.1 < 8 then 2
  else if v.1 < 11 then 3
  else 4

/-- Catlin's 13-vertex counterexample to Hajós' Conjecture for `k = 7`. -/
def catlin13 : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧ c5Adj (catlinPart u) (catlinPart v)
  symm := ⟨fun u v ⟨hne, hadj⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases hadj with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

/-- No three elements of `Fin 5` can be pairwise non-adjacent in `c5Adj`. -/
private lemma c5_no_three_nonadj (a b c : Fin 5)
    (hab : ¬ c5Adj a b) (hac : ¬ c5Adj a c) (hbc : ¬ c5Adj b c) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [c5Adj, step5] at hab hac hbc

/-- Every colour class in a colouring of `catlin13` has size at most `2`. -/
private lemma catlin13_color_class_le_two {c : ℕ} (C : catlin13.Coloring (Fin c)) (k : Fin c) :
    ((Finset.univ : Finset (Fin 13)).filter fun v => C v = k).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let S := (Finset.univ : Finset (Fin 13)).filter fun v => C v = k
  have h1 : 0 < S.card := by linarith
  obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
  have h2 : 0 < (S.erase u).card := by
    have := Finset.card_erase_add_one hu
    linarith
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h2
  have hvS : v ∈ S := Finset.mem_of_mem_erase hv
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv
  have h3 : 0 < ((S.erase u).erase v).card := by
    have h3a := Finset.card_erase_add_one hv
    have h3b := Finset.card_erase_add_one hu
    linarith
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h3
  have hwv : w ≠ v := Finset.ne_of_mem_erase hw
  have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
  have hwS : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
  have hCu : C u = k := (Finset.mem_filter.mp hu).2
  have hCv : C v = k := (Finset.mem_filter.mp hvS).2
  have hCw : C w = k := (Finset.mem_filter.mp hwS).2
  have hna_uv : ¬ catlin13.Adj u v := fun h => C.valid h (hCu.trans hCv.symm)
  have hna_uw : ¬ catlin13.Adj u w := fun h => C.valid h (hCu.trans hCw.symm)
  have hna_vw : ¬ catlin13.Adj v w := fun h => C.valid h (hCv.trans hCw.symm)
  exact c5_no_three_nonadj (catlinPart u) (catlinPart v) (catlinPart w)
    (fun h => hna_uv ⟨hvu.symm, h⟩)
    (fun h => hna_uw ⟨hwu.symm, h⟩)
    (fun h => hna_vw ⟨hwv.symm, h⟩)

/-- `catlin13` has chromatic number at least `7`. -/
theorem catlin13_chromaticNumber_ge_seven : (7 : ℕ∞) ≤ catlin13.chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hle6 : catlin13.chromaticNumber ≤ (6 : ℕ) := by
    cases h : catlin13.chromaticNumber with
    | top =>
      rw [h] at hlt
      exact absurd hlt (not_lt_of_ge le_top)
    | coe m =>
      rw [h] at hlt
      have hm : m < 7 := Nat.cast_lt.mp hlt
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ hm)
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle6
  have hsum : ∑ k : Fin 6, ((Finset.univ : Finset (Fin 13)).filter fun v => C v = k).card = 13 := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin 13 => C v)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using hcard.symm
  have hbound : ∑ k : Fin 6, ((Finset.univ : Finset (Fin 13)).filter fun v => C v = k).card ≤
      ∑ _k : Fin 6, 2 :=
    Finset.sum_le_sum fun k _ => catlin13_color_class_le_two C k
  have h12 : (∑ _k : Fin 6, (2 : ℕ)) = 12 := by simp
  linarith

/-! ### Part 3: 5-cycle separator lemmas and proof that `catlin13` is `K_7`-subdivision-free -/

/-- Exact cardinalities `(3, 3, 2, 3, 2)` of the five clique parts of `catlin13`. -/
private def partSize : Fin 5 → ℕ := ![3, 3, 2, 3, 2]

private lemma card_catlinPart_eq (i : Fin 5) :
    ((Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = i).card = partSize i := by
  have hmem : ∀ (j : Fin 5) (S : Finset (Fin 13)),
      (∀ v : Fin 13, catlinPart v = j ↔ v ∈ S) →
      ((Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = j) = S := by
    intro j S hS
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS v
  fin_cases i
  · change ((Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = 0).card = 3
    rw [hmem 0 {0, 1, 2} (fun v => by
      fin_cases v <;> simp only [Finset.mem_insert, Finset.mem_singleton, catlinPart, Fin.ext_iff] <;> norm_num)]
    norm_num
  · change ((Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = 1).card = 3
    rw [hmem 1 {3, 4, 5} (fun v => by
      fin_cases v <;> simp only [Finset.mem_insert, Finset.mem_singleton, catlinPart, Fin.ext_iff] <;> norm_num)]
    norm_num
  · change ((Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = 2).card = 2
    rw [hmem 2 {6, 7} (fun v => by
      fin_cases v <;> simp only [Finset.mem_insert, Finset.mem_singleton, catlinPart, Fin.ext_iff] <;> norm_num)]
    norm_num
  · change ((Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = 3).card = 3
    rw [hmem 3 {8, 9, 10} (fun v => by
      fin_cases v <;> simp only [Finset.mem_insert, Finset.mem_singleton, catlinPart, Fin.ext_iff] <;> norm_num)]
    norm_num
  · change ((Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = 4).card = 2
    rw [hmem 4 {11, 12} (fun v => by
      fin_cases v <;> simp only [Finset.mem_insert, Finset.mem_singleton, catlinPart, Fin.ext_iff] <;> norm_num)]
    norm_num

/-- Iterated `step5` helper `shift5 i k`. -/
private def shift5 (i : Fin 5) (k : ℕ) : Fin 5 :=
  ⟨(i.1 + k) % 5, Nat.mod_lt _ (by norm_num)⟩

private lemma c5Adj_step_cases (i a b : Fin 5) (hab : c5Adj a b) :
    (a = i → b = i ∨ b = shift5 i 1 ∨ b = shift5 i 4) ∧
    (a = shift5 i 4 → b = shift5 i 4 ∨ b = i ∨ b = shift5 i 3) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [c5Adj, step5, shift5] at hab ⊢

/-- Escape from `{i}` along a walk to `shift5 i 2` that avoids `shift5 i 1` must hit `shift5 i 4`. -/
private lemma walk_hits_shift4 {i : Fin 5} {u v : Fin 13} (w : catlin13.Walk u v)
    (hu : catlinPart u = i) (hv : catlinPart v = shift5 i 2)
    (havoid : ∀ x ∈ w.support, catlinPart x ≠ shift5 i 1) :
    ∃ x ∈ w.support, catlinPart x = shift5 i 4 := by
  induction w with
  | nil =>
    exfalso
    have heq : i = shift5 i 2 := hu.symm.trans hv
    fin_cases i <;> simp [shift5] at heq
  | @cons a b c hadj w' ih =>
    have hb_cases := (c5Adj_step_cases i (catlinPart a) (catlinPart b) hadj.2).1 hu
    rcases hb_cases with hb0 | hb1 | hb4
    · obtain ⟨x, hx, hxp⟩ := ih hb0 hv (fun x hx => havoid x (List.mem_cons_of_mem a hx))
      exact ⟨x, List.mem_cons_of_mem a hx, hxp⟩
    · exfalso
      exact havoid b (List.mem_cons_of_mem a (Walk.start_mem_support w')) hb1
    · exact ⟨b, List.mem_cons_of_mem a (Walk.start_mem_support w'), hb4⟩

/-- Escape from `{i, shift5 i 4}` along a walk to `shift5 i 2` avoiding `shift5 i 1` must hit
`shift5 i 3`. -/
private lemma walk_hits_shift3 {i : Fin 5} {u v : Fin 13} (w : catlin13.Walk u v)
    (hu : catlinPart u = i ∨ catlinPart u = shift5 i 4) (hv : catlinPart v = shift5 i 2)
    (havoid : ∀ x ∈ w.support, catlinPart x ≠ shift5 i 1) :
    ∃ x ∈ w.support, catlinPart x = shift5 i 3 := by
  induction w with
  | nil =>
    exfalso
    rcases hu with hu0 | hu4
    · have heq : i = shift5 i 2 := hu0.symm.trans hv
      fin_cases i <;> simp [shift5] at heq
    · have heq : shift5 i 4 = shift5 i 2 := hu4.symm.trans hv
      fin_cases i <;> simp [shift5] at heq
  | @cons a b c hadj w' ih =>
    rcases hu with ha0 | ha4
    · have hb_cases := (c5Adj_step_cases i (catlinPart a) (catlinPart b) hadj.2).1 ha0
      rcases hb_cases with hb0 | hb1 | hb4
      · obtain ⟨x, hx, hxp⟩ := ih (Or.inl hb0) hv (fun x hx => havoid x (List.mem_cons_of_mem a hx))
        exact ⟨x, List.mem_cons_of_mem a hx, hxp⟩
      · exfalso
        exact havoid b (List.mem_cons_of_mem a (Walk.start_mem_support w')) hb1
      · obtain ⟨x, hx, hxp⟩ := ih (Or.inr hb4) hv (fun x hx => havoid x (List.mem_cons_of_mem a hx))
        exact ⟨x, List.mem_cons_of_mem a hx, hxp⟩
    · have hb_cases := (c5Adj_step_cases i (catlinPart a) (catlinPart b) hadj.2).2 ha4
      rcases hb_cases with hb4 | hb0 | hb3
      · obtain ⟨x, hx, hxp⟩ := ih (Or.inr hb4) hv (fun x hx => havoid x (List.mem_cons_of_mem a hx))
        exact ⟨x, List.mem_cons_of_mem a hx, hxp⟩
      · obtain ⟨x, hx, hxp⟩ := ih (Or.inl hb0) hv (fun x hx => havoid x (List.mem_cons_of_mem a hx))
        exact ⟨x, List.mem_cons_of_mem a hx, hxp⟩
      · exact ⟨b, List.mem_cons_of_mem a (Walk.start_mem_support w'), hb3⟩

/-- Arithmetic obstruction for the branch-vertex distribution `(a₀, a₁, a₂, a₃, a₄)` in
`catlin13`. -/
private lemma catlin13_branch_counts_impossible
    (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : ℕ)
    (hr0 : a0 + r0 = 3) (hr1 : a1 + r1 = 3) (hr2 : a2 + r2 = 2)
    (hr3 : a3 + r3 = 3) (hr4 : a4 + r4 = 2)
    (hsum7 : a0 + a1 + a2 + a3 + a4 = 7)
    (hprod_sum : a0 * a2 + a1 * a3 + a2 * a4 + a3 * a0 + a4 * a1 ≤ 6)
    (hb0a : a0 * a2 ≤ r1 + r3) (hb0b : a0 * a2 ≤ r1 + r4)
    (hb1a : a1 * a3 ≤ r2 + r4) (hb1b : a1 * a3 ≤ r2 + r0)
    (hb2a : a2 * a4 ≤ r3 + r0) (hb2b : a2 * a4 ≤ r3 + r1)
    (hb3a : a3 * a0 ≤ r4 + r1) (hb3b : a3 * a0 ≤ r4 + r2)
    (hb4a : a4 * a1 ≤ r0 + r2) (hb4b : a4 * a1 ≤ r0 + r3) : False := by
  have ha2 : a2 ≤ 2 := by linarith
  have ha3 : a3 ≤ 3 := by linarith
  have ha4 : a4 ≤ 2 := by linarith
  interval_cases a2 <;> interval_cases a4 <;> interval_cases a3 <;> linarith

/-- `catlin13` contains no subdivision of `K_7`. -/
theorem catlin13_not_containsSubdivision_K7 :
    ¬ ContainsSubdivision (completeGraph (Fin 7)) catlin13 := by
  rintro ⟨f, P, hM⟩
  let B : Fin 5 → Finset (Fin 7) := fun i =>
    (Finset.univ : Finset (Fin 7)).filter fun w => catlinPart (f w) = i
  let U : Fin 5 → Finset (Fin 13) := fun i =>
    ((Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = i) \
      (Finset.univ : Finset (Fin 7)).image f
  have hpart_split : ∀ i : Fin 5, (B i).card + (U i).card = partSize i := by
    intro i
    let Fi : Finset (Fin 13) := (Finset.univ : Finset (Fin 13)).filter fun v => catlinPart v = i
    have hBi_img : (B i).image f = Fi ∩ (Finset.univ : Finset (Fin 7)).image f := by
      ext v
      simp only [B, Fi, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, ⟨w, rfl⟩⟩
      · rintro ⟨hv, w, rfl⟩
        exact ⟨w, hv, rfl⟩
    have hcard_img : ((B i).image f).card = (B i).card :=
      Finset.card_image_of_injective (B i) hM.injective
    have hsub : (B i).image f ⊆ Fi := by
      rw [hBi_img]
      exact Finset.inter_subset_left
    have hUeq : U i = Fi \ (B i).image f := by
      ext v
      simp only [U, Fi, hBi_img, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨hv, hnot⟩
        exact ⟨hv, fun h => hnot h.2⟩
      · rintro ⟨hv, hnot⟩
        exact ⟨hv, fun h => hnot ⟨hv, h⟩⟩
    rw [hUeq, ← hcard_img, Finset.card_sdiff_of_subset hsub]
    have hle := Finset.card_le_card hsub
    have hFi := card_catlinPart_eq i
    change Fi.card = partSize i at hFi
    linarith [Nat.sub_add_cancel hle]
  have hsumB : (B 0).card + (B 1).card + (B 2).card + (B 3).card + (B 4).card = 7 := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := fun w : Fin 7 => catlinPart (f w))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hsum5 : ∑ i : Fin 5, (B i).card = 7 := by
      simpa [B, Finset.card_univ, Fintype.card_fin] using hcard.symm
    rw [Fin.sum_univ_five] at hsum5
    exact hsum5
  -- For any pair `(w₁, w₂) ∈ B i ×ˢ B (shift5 i 2)`, `w₁ ≠ w₂`.
  have hne_pair : ∀ (i : Fin 5) (q : Fin 7 × Fin 7),
      q ∈ B i ×ˢ B (shift5 i 2) → (completeGraph (Fin 7)).Adj q.1 q.2 := by
    intro i q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    have hp1 : catlinPart (f q.1) = i := (Finset.mem_filter.mp h1).2
    have hp2 : catlinPart (f q.2) = shift5 i 2 := (Finset.mem_filter.mp h2).2
    change q.1 ≠ q.2
    intro heq
    rw [heq] at hp1
    have hcontra : i = shift5 i 2 := hp1.symm.trans hp2
    fin_cases i <;> simp [shift5] at hcontra
  -- Internal vertex list for a pair `(q.1, q.2)` (empty if `q.1 = q.2`).
  let intList : Fin 7 × Fin 7 → List (Fin 13) := fun q =>
    if h : q.1 ≠ q.2 then (P q.1 q.2 h).support.tail.dropLast else []
  have hintList_eq : ∀ (q : Fin 7 × Fin 7) (h : q.1 ≠ q.2),
      intList q = (P q.1 q.2 h).support.tail.dropLast := fun q h => by
    dsimp only [intList]
    split_ifs
    rfl
  -- Split `B i ×ˢ B (shift5 i 2)` into `X i` (hits `shift5 i 1`) and `Y i` (avoids `shift5 i 1`).
  let X : Fin 5 → Finset (Fin 7 × Fin 7) := fun i =>
    (B i ×ˢ B (shift5 i 2)).filter fun q => ∃ x ∈ intList q, catlinPart x = shift5 i 1
  let Y : Fin 5 → Finset (Fin 7 × Fin 7) := fun i =>
    (B i ×ˢ B (shift5 i 2)) \ X i
  have hXY_sum : ∀ i : Fin 5, (X i).card + (Y i).card = (B i).card * (B (shift5 i 2)).card := by
    intro i
    have hsub : X i ⊆ B i ×ˢ B (shift5 i 2) := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_product] at *
    linarith [Nat.sub_add_cancel hle]
  -- Every `q ∈ Y i` hits both `shift5 i 3` and `shift5 i 4` in `intList q`.
  have hY_hits : ∀ (i : Fin 5) (q : Fin 7 × Fin 7), q ∈ Y i →
      (∃ x ∈ intList q, catlinPart x = shift5 i 3) ∧
      (∃ x ∈ intList q, catlinPart x = shift5 i 4) := by
    intro i q hqY
    obtain ⟨hqP, hnotX⟩ := Finset.mem_sdiff.mp hqY
    have hne : q.1 ≠ q.2 := hne_pair i q hqP
    have hne_f : f q.1 ≠ f q.2 := fun h => hne (hM.injective h)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
    have hp1 : catlinPart (f q.1) = i := (Finset.mem_filter.mp h1).2
    have hp2 : catlinPart (f q.2) = shift5 i 2 := (Finset.mem_filter.mp h2).2
    have havoid_int : ∀ x ∈ (P q.1 q.2 hne).support.tail.dropLast, catlinPart x ≠ shift5 i 1 := by
      intro x hx hxp
      apply hnotX
      exact Finset.mem_filter.mpr ⟨hqP, ⟨x, by simp [intList, hne, hx], hxp⟩⟩
    have havoid_sup : ∀ x ∈ (P q.1 q.2 hne).support, catlinPart x ≠ shift5 i 1 := by
      intro x hx hxp
      by_cases hx1 : x = f q.1
      · subst hx1
        have heq : i = shift5 i 1 := hp1.symm.trans hxp
        fin_cases i <;> simp [shift5] at heq
      · by_cases hx2 : x = f q.2
        · subst hx2
          have heq : shift5 i 2 = shift5 i 1 := hp2.symm.trans hxp
          fin_cases i <;> simp [shift5] at heq
        · exact havoid_int x
            ((mem_support_tail_dropLast_iff_of_isPath (hM.isPath q.1 q.2 hne) hne_f x).mpr
              ⟨hx, hx1, hx2⟩) hxp
    constructor
    · obtain ⟨x, hx, hxp⟩ := walk_hits_shift3 (P q.1 q.2 hne) (Or.inl hp1) hp2 havoid_sup
      have hx1 : x ≠ f q.1 := by
        intro heq; subst heq
        have hc : i = shift5 i 3 := hp1.symm.trans hxp
        fin_cases i <;> simp [shift5] at hc
      have hx2 : x ≠ f q.2 := by
        intro heq; subst heq
        have hc : shift5 i 2 = shift5 i 3 := hp2.symm.trans hxp
        fin_cases i <;> simp [shift5] at hc
      exact ⟨x, by
        rw [hintList_eq q hne]
        exact (mem_support_tail_dropLast_iff_of_isPath (hM.isPath q.1 q.2 hne) hne_f x).mpr
          ⟨hx, hx1, hx2⟩, hxp⟩
    · obtain ⟨x, hx, hxp⟩ := walk_hits_shift4 (P q.1 q.2 hne) hp1 hp2 havoid_sup
      have hx1 : x ≠ f q.1 := by
        intro heq; subst heq
        have hc : i = shift5 i 4 := hp1.symm.trans hxp
        fin_cases i <;> simp [shift5] at hc
      have hx2 : x ≠ f q.2 := by
        intro heq; subst heq
        have hc : shift5 i 2 = shift5 i 4 := hp2.symm.trans hxp
        fin_cases i <;> simp [shift5] at hc
      exact ⟨x, by
        rw [hintList_eq q hne]
        exact (mem_support_tail_dropLast_iff_of_isPath (hM.isPath q.1 q.2 hne) hne_f x).mpr
          ⟨hx, hx1, hx2⟩, hxp⟩
  -- For each `j : Fin 5`, the three sets `X (shift5 j 4)`, `Y (shift5 j 2)`, `Y (shift5 j 1)`
  -- represent distinct unordered edges of `K_7` and each pair claims an exclusive witness in `U j`.
  have hslot_bound : ∀ j : Fin 5,
      (X (shift5 j 4)).card + (Y (shift5 j 2)).card + (Y (shift5 j 1)).card ≤ (U j).card := by
    intro j
    let iA := shift5 j 4
    let iB := shift5 j 2
    let iC := shift5 j 1
    let S : Finset (Fin 7 × Fin 7) := X iA ∪ Y iB ∪ Y iC
    have hdisj_AB : Disjoint (X iA) (Y iB) := by
      rw [Finset.disjoint_left]
      intro q hqA hqB
      have h1 : catlinPart (f q.1) = iA :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hqA).1).1).2
      have h2 : catlinPart (f q.1) = iB :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sdiff.mp hqB).1).1).2
      have heq : iA = iB := h1.symm.trans h2
      fin_cases j <;> simp [iA, iB, shift5] at heq
    have hdisj_AC : Disjoint (X iA) (Y iC) := by
      rw [Finset.disjoint_left]
      intro q hqA hqC
      have h1 : catlinPart (f q.1) = iA :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hqA).1).1).2
      have h2 : catlinPart (f q.1) = iC :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sdiff.mp hqC).1).1).2
      have heq : iA = iC := h1.symm.trans h2
      fin_cases j <;> simp [iA, iC, shift5] at heq
    have hdisj_BC : Disjoint (Y iB) (Y iC) := by
      rw [Finset.disjoint_left]
      intro q hqB hqC
      have h1 : catlinPart (f q.1) = iB :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sdiff.mp hqB).1).1).2
      have h2 : catlinPart (f q.1) = iC :=
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sdiff.mp hqC).1).1).2
      have heq : iB = iC := h1.symm.trans h2
      fin_cases j <;> simp [iB, iC, shift5] at heq
    have hScard : S.card = (X iA).card + (Y iB).card + (Y iC).card := by
      simp only [S]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩),
        Finset.card_union_of_disjoint hdisj_AB]
    rw [← hScard]
    refine card_le_of_exists_unique_witness S (U j) (fun q x => x ∈ intList q) ?_ ?_
    · intro q hqS
      have hmem_int_U : ∀ (hne : q.1 ≠ q.2) (x : Fin 13),
          x ∈ intList q → catlinPart x = j → x ∈ U j := by
        intro hne x hx hxp
        rw [hintList_eq q hne] at hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp⟩, ?_⟩
        intro himg
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp himg
        exact hM.internal_avoid q.1 q.2 hne (f w) hx ⟨w, rfl⟩
      simp only [S, Finset.mem_union] at hqS
      rcases hqS with (hqA | hqB) | hqC
      · obtain ⟨hqP, x, hx, hxp⟩ := Finset.mem_filter.mp hqA
        have hjA : shift5 iA 1 = j := by fin_cases j <;> simp [iA, shift5]
        exact ⟨x, hmem_int_U (hne_pair iA q hqP) x hx (hjA ▸ hxp), hx⟩
      · have hqP := (Finset.mem_sdiff.mp hqB).1
        obtain ⟨⟨x, hx, hxp⟩, _⟩ := hY_hits iB q hqB
        have hjB : shift5 iB 3 = j := by fin_cases j <;> simp [iB, shift5]
        exact ⟨x, hmem_int_U (hne_pair iB q hqP) x hx (hjB ▸ hxp), hx⟩
      · have hqP := (Finset.mem_sdiff.mp hqC).1
        obtain ⟨_, ⟨x, hx, hxp⟩⟩ := hY_hits iC q hqC
        have hjC : shift5 iC 4 = j := by fin_cases j <;> simp [iC, shift5]
        exact ⟨x, hmem_int_U (hne_pair iC q hqP) x hx (hjC ▸ hxp), hx⟩
    · intro q₁ hq₁ q₂ hq₂ x hx₁ hx₂
      -- Every element of `S` has its two endpoints in distinct parts at directed distance `+2`,
      -- so distinct ordered pairs in `S` yield distinct unordered pairs `s(q₁.1, q₁.2) ≠ s(q₂.1, q₂.2)`.
      have hdir : ∀ q ∈ S,
          catlinPart (f q.2) = shift5 (catlinPart (f q.1)) 2 ∧ q.1 ≠ q.2 := by
        intro q hq
        simp only [S, Finset.mem_union] at hq
        rcases hq with (hqA | hqB) | hqC
        · have hP := (Finset.mem_filter.mp hqA).1
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
          exact ⟨(Finset.mem_filter.mp h1).2.symm ▸ (Finset.mem_filter.mp h2).2,
            hne_pair iA q hP⟩
        · have hP := (Finset.mem_sdiff.mp hqB).1
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
          exact ⟨(Finset.mem_filter.mp h1).2.symm ▸ (Finset.mem_filter.mp h2).2,
            hne_pair iB q hP⟩
        · have hP := (Finset.mem_sdiff.mp hqC).1
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
          exact ⟨(Finset.mem_filter.mp h1).2.symm ▸ (Finset.mem_filter.mp h2).2,
            hne_pair iC q hP⟩
      obtain ⟨hd1, hne1⟩ := hdir q₁ hq₁
      obtain ⟨hd2, hne2⟩ := hdir q₂ hq₂
      rw [hintList_eq q₁ hne1] at hx₁
      rw [hintList_eq q₂ hne2] at hx₂
      have hsym_eq : s(q₁.1, q₁.2) = s(q₂.1, q₂.2) := by
        by_contra hne_s
        exact hM.internal_disjoint q₁.1 q₁.2 hne1 q₂.1 q₂.2 hne2 hne_s x hx₁ hx₂
      rw [Sym2.eq_iff] at hsym_eq
      rcases hsym_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        -- Swapping endpoints would imply `i = shift5 (shift5 i 2) 2 = shift5 i 4`, impossible.
        rw [h1, h2] at hd1
        have hloop : catlinPart (f q₂.1) = shift5 (shift5 (catlinPart (f q₂.1)) 2) 2 := by
          rw [← hd2, ← hd1]
        generalize catlinPart (f q₂.1) = t at hloop
        fin_cases t <;> simp [shift5] at hloop
  -- Specialize `hslot_bound` and `hXY_sum` to the five parts `0, 1, 2, 3, 4`.
  have hsh :
      shift5 0 1 = 1 ∧ shift5 0 2 = 2 ∧ shift5 0 4 = 4 ∧
      shift5 1 1 = 2 ∧ shift5 1 2 = 3 ∧ shift5 1 4 = 0 ∧
      shift5 2 1 = 3 ∧ shift5 2 2 = 4 ∧ shift5 2 4 = 1 ∧
      shift5 3 1 = 4 ∧ shift5 3 2 = 0 ∧ shift5 3 4 = 2 ∧
      shift5 4 1 = 0 ∧ shift5 4 2 = 1 ∧ shift5 4 4 = 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ext <;> simp [shift5]
  have hs0 := hslot_bound 0
  have hs1 := hslot_bound 1
  have hs2 := hslot_bound 2
  have hs3 := hslot_bound 3
  have hs4 := hslot_bound 4
  have hxy0 := hXY_sum 0
  have hxy1 := hXY_sum 1
  have hxy2 := hXY_sum 2
  have hxy3 := hXY_sum 3
  have hxy4 := hXY_sum 4
  have hp0 := hpart_split 0
  have hp1 := hpart_split 1
  have hp2 := hpart_split 2
  have hp3 := hpart_split 3
  have hp4 := hpart_split 4
  simp only [hsh, partSize, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs0 hs1 hs2 hs3 hs4 hxy0 hxy1 hxy2 hxy3 hxy4 hp0 hp1 hp2 hp3 hp4
  exact catlin13_branch_counts_impossible
    (B 0).card (B 1).card (B 2).card (B 3).card (B 4).card
    (U 0).card (U 1).card (U 2).card (U 3).card (U 4).card
    hp0 hp1 hp2 hp3 hp4 hsumB
    (by linarith)
    (by linarith) (by linarith)
    (by linarith) (by linarith)
    (by linarith) (by linarith)
    (by linarith) (by linarith)
    (by linarith) (by linarith)

/-! ### Part 4: Universal apex-vertex induction for all `k ≥ 7` -/

/-- Adjoin a universal apex vertex `none` to `G` on vertex type `Option V`. -/
def addApex (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
  symm := ⟨fun {u v} h => by
    cases u <;> cases v
    · exact h
    · exact trivial
    · exact trivial
    · exact G.adj_symm h⟩
  loopless := ⟨fun u h => by
    cases u
    · exact h
    · exact G.loopless.irrefl _ h⟩

/-- Adjoining a universal apex vertex increases the chromatic number lower bound by `1`. -/
theorem addApex_chromaticNumber_ge {G : SimpleGraph V} {k : ℕ}
    (hk : (k : ℕ∞) ≤ G.chromaticNumber) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (addApex G).chromaticNumber := by
  by_contra hlt
  push Not at hlt
  have hle : (addApex G).chromaticNumber ≤ (k : ℕ) := by
    cases h : (addApex G).chromaticNumber with
    | top =>
      rw [h] at hlt
      exact absurd hlt (not_lt_of_ge le_top)
    | coe m =>
      rw [h] at hlt
      have hm : m < k + 1 := Nat.cast_lt.mp hlt
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ hm)
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  cases k with
  | zero => exact Fin.elim0 (C none)
  | succ m =>
    let c0 : Fin (m + 1) := C none
    have hne : ∀ v : V, C (some v) ≠ c0 := fun v heq =>
      C.valid (show (addApex G).Adj (some v) none from trivial) heq
    let shrink : ∀ c : Fin (m + 1), c ≠ c0 → Fin m := fun c hc =>
      if hlt_c : c < c0 then ⟨c.1, Nat.lt_of_lt_of_le hlt_c (Nat.le_of_lt_succ c0.2)⟩
      else ⟨c.1 - 1, by
        have hgt : c0 < c := lt_of_le_of_ne (le_of_not_gt hlt_c) hc.symm
        have h1 : 1 ≤ c.1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
        exact Nat.sub_lt_right_of_lt_add h1 c.2⟩
    have hshrink_inj : ∀ c₁ (h₁ : c₁ ≠ c0) c₂ (h₂ : c₂ ≠ c0),
        shrink c₁ h₁ = shrink c₂ h₂ → c₁ = c₂ := by
      intro c₁ h₁ c₂ h₂ heq
      by_cases l1 : c₁ < c0 <;> by_cases l2 : c₂ < c0
      · simp only [shrink, l1, l2, ↓reduceDIte] at heq
        exact Fin.ext (Fin.mk.inj heq)
      · exfalso
        simp only [shrink, l1, l2, ↓reduceDIte] at heq
        have hv : c₁.1 = c₂.1 - 1 := congrArg Fin.val heq
        have hgt2 : c0 < c₂ := lt_of_le_of_ne (le_of_not_gt l2) h₂.symm
        have h1 : c₁.1 < c0.1 := l1
        have h2 : c0.1 ≤ c₂.1 - 1 := Nat.le_sub_one_of_lt hgt2
        linarith
      · exfalso
        simp only [shrink, l1, l2, ↓reduceDIte] at heq
        have hv : c₁.1 - 1 = c₂.1 := congrArg Fin.val heq
        have hgt1 : c0 < c₁ := lt_of_le_of_ne (le_of_not_gt l1) h₁.symm
        have h1 : c0.1 ≤ c₁.1 - 1 := Nat.le_sub_one_of_lt hgt1
        have h2 : c₂.1 < c0.1 := l2
        linarith
      · simp only [shrink, l1, l2, ↓reduceDIte] at heq
        have hv : c₁.1 - 1 = c₂.1 - 1 := congrArg Fin.val heq
        have hgt1 : c0 < c₁ := lt_of_le_of_ne (le_of_not_gt l1) h₁.symm
        have hgt2 : c0 < c₂ := lt_of_le_of_ne (le_of_not_gt l2) h₂.symm
        have hp1 : 1 ≤ c₁.1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt1)
        have hp2 : 1 ≤ c₂.1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt2)
        exact Fin.ext (by linarith [Nat.sub_add_cancel hp1, Nat.sub_add_cancel hp2])
    have hcol : G.Colorable m :=
      ⟨⟨fun v => shrink (C (some v)) (hne v), fun {u v} huv heq =>
        C.valid (show (addApex G).Adj (some u) (some v) from huv)
          (hshrink_inj (C (some u)) (hne u) (C (some v)) (hne v) heq)⟩⟩
    have hle_m : G.chromaticNumber ≤ (m : ℕ∞) := hcol.chromaticNumber_le
    have hcontra : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hk.trans hle_m
    have hnat : m + 1 ≤ m := Nat.cast_le.mp hcontra
    linarith

/-- Helper: mapping over a list commutes with `List.dropLast`. -/
private lemma map_dropLast {α β : Type*} (f : α → β) :
    ∀ l : List α, l.dropLast.map f = (l.map f).dropLast
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => by
      change f _ :: (b :: t).dropLast.map f = f _ :: ((b :: t).map f).dropLast
      rw [map_dropLast f (b :: t)]

/-- Lift a walk in `addApex G` whose entire support avoids `none` down to a walk in `G`. -/
private def liftWalk {G : SimpleGraph V} :
    ∀ {u v : Option V} (w : (addApex G).Walk u v),
      ∀ {a b : V}, u = some a → v = some b →
      (∀ x ∈ w.support, x ≠ none) → G.Walk a b
  | _, _, Walk.nil, a, b, hu, hv, _ => by
      have hab : a = b := Option.some.inj (hu.symm.trans hv)
      subst hab
      exact Walk.nil
  | _, _, @Walk.cons _ _ _ none _ _ w', a, _, hu, _, havoid => by
      subst hu
      exact False.elim (havoid none (List.mem_cons_of_mem _ (Walk.start_mem_support w')) rfl)
  | _, _, @Walk.cons _ _ _ (some c) _ hadj w', a, b, hu, hv, havoid => by
      subst hu
      exact Walk.cons (show G.Adj a c from hadj)
        (liftWalk w' rfl hv (fun x hx => havoid x (List.mem_cons_of_mem _ hx)))

private lemma support_liftWalk {G : SimpleGraph V} :
    ∀ {u v : Option V} (w : (addApex G).Walk u v) {a b : V}
      (hu : u = some a) (hv : v = some b) (havoid : ∀ x ∈ w.support, x ≠ none),
      (liftWalk w hu hv havoid).support.map some = w.support
  | _, _, Walk.nil, a, b, hu, hv, _ => by
      have hab : a = b := Option.some.inj (hu.symm.trans hv)
      subst hab
      subst hu
      rfl
  | _, _, @Walk.cons _ _ _ none _ _ w', a, _, hu, _, havoid => by
      subst hu
      exact False.elim (havoid none (List.mem_cons_of_mem _ (Walk.start_mem_support w')) rfl)
  | _, _, @Walk.cons _ _ _ (some c) _ hadj w', a, b, hu, hv, havoid => by
      subst hu
      simp only [liftWalk, Walk.support_cons, List.map_cons]
      congr 1
      exact support_liftWalk w' rfl hv (fun x hx => havoid x (List.mem_cons_of_mem _ hx))

/-- Deleting a single branch vertex `w₀` whose surviving edges avoid `none` projects a
`K_{k+1}`-subdivision in `addApex G` down to a `K_k`-subdivision in `G`. -/
private lemma subdivision_of_delete_branch {G : SimpleGraph V} {k : ℕ}
    {f : Fin (k + 1) → Option V}
    {P : ∀ w w', (completeGraph (Fin (k + 1))).Adj w w' → (addApex G).Walk (f w) (f w')}
    (hM : IsSubdivisionModel (completeGraph (Fin (k + 1))) (addApex G) f P)
    (w₀ : Fin (k + 1))
    (hbranch : ∀ i : Fin k, f (w₀.succAbove i) ≠ none)
    (hint : ∀ (i j : Fin k) (h : i ≠ j),
      none ∉ (P (w₀.succAbove i) (w₀.succAbove j)
        (fun heq => h (Fin.succAbove_right_injective heq))).support.tail.dropLast) :
    ContainsSubdivision (completeGraph (Fin k)) G := by
  let g : Fin k → V := fun i =>
    match h : f (w₀.succAbove i) with
    | some v => v
    | none => absurd h (hbranch i)
  have hg_some : ∀ i : Fin k, f (w₀.succAbove i) = some (g i) := by
    intro i
    dsimp only [g]
    split
    · rename_i v hv; exact hv
    · rename_i hv; exact absurd hv (hbranch i)
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hf_eq : f (w₀.succAbove i) = f (w₀.succAbove j) := by
      rw [hg_some i, hg_some j, hij]
    exact Fin.succAbove_right_injective (hM.injective hf_eq)
  have havoid_sup : ∀ (i j : Fin k) (h : i ≠ j),
      ∀ x ∈ (P (w₀.succAbove i) (w₀.succAbove j)
        (fun heq => h (Fin.succAbove_right_injective heq))).support, x ≠ none := by
    intro i j h x hx hnone
    subst hnone
    have hne_idx : w₀.succAbove i ≠ w₀.succAbove j :=
      fun heq => h (Fin.succAbove_right_injective heq)
    have hne_f : f (w₀.succAbove i) ≠ f (w₀.succAbove j) :=
      fun heq => hne_idx (hM.injective heq)
    have hx_int : none ∈ (P (w₀.succAbove i) (w₀.succAbove j) hne_idx).support.tail.dropLast :=
      (mem_support_tail_dropLast_iff_of_isPath (hM.isPath _ _ hne_idx) hne_f none).mpr
        ⟨hx, (hbranch i).symm, (hbranch j).symm⟩
    exact hint i j h hx_int
  let Q : ∀ i j : Fin k, (completeGraph (Fin k)).Adj i j → G.Walk (g i) (g j) :=
    fun i j h =>
      liftWalk (P (w₀.succAbove i) (w₀.succAbove j)
        (fun heq => h (Fin.succAbove_right_injective heq)))
        (hg_some i) (hg_some j) (havoid_sup i j h)
  have hQ_sup : ∀ (i j : Fin k) (h : i ≠ j),
      (Q i j h).support.map some =
        (P (w₀.succAbove i) (w₀.succAbove j)
          (fun heq => h (Fin.succAbove_right_injective heq))).support :=
    fun i j h => support_liftWalk _ (hg_some i) (hg_some j) (havoid_sup i j h)
  have hQ_int : ∀ (i j : Fin k) (h : i ≠ j) (x : V),
      x ∈ (Q i j h).support.tail.dropLast →
      some x ∈ (P (w₀.succAbove i) (w₀.succAbove j)
        (fun heq => h (Fin.succAbove_right_injective heq))).support.tail.dropLast := by
    intro i j h x hx
    have hmap_int : ((Q i j h).support.tail.dropLast).map some =
        (P (w₀.succAbove i) (w₀.succAbove j)
          (fun heq => h (Fin.succAbove_right_injective heq))).support.tail.dropLast := by
      rw [map_dropLast, List.map_tail, hQ_sup i j h]
    rw [← hmap_int]
    exact List.mem_map_of_mem hx
  refine ⟨g, Q, ⟨hg_inj, ?_, ?_, ?_⟩⟩
  · intro i j h
    rw [Walk.isPath_def]
    have hnd := (hM.isPath (w₀.succAbove i) (w₀.succAbove j)
      (fun heq => h (Fin.succAbove_right_injective heq))).support_nodup
    rw [← hQ_sup i j h] at hnd
    exact List.Nodup.of_map some hnd
  · intro i j h x hx hrange
    obtain ⟨m, rfl⟩ := hrange
    have hsx := hQ_int i j h (g m) hx
    exact hM.internal_avoid _ _ _ (some (g m)) hsx ⟨w₀.succAbove m, hg_some m⟩
  · intro i₁ j₁ h₁ i₂ j₂ h₂ hne_s x hx₁ hx₂
    have hs₁ := hQ_int i₁ j₁ h₁ x hx₁
    have hs₂ := hQ_int i₂ j₂ h₂ x hx₂
    have hne_s' : s(w₀.succAbove i₁, w₀.succAbove j₁) ≠ s(w₀.succAbove i₂, w₀.succAbove j₂) := by
      intro heq
      apply hne_s
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨Fin.succAbove_right_injective a, Fin.succAbove_right_injective b⟩
      · exact Or.inr ⟨Fin.succAbove_right_injective a, Fin.succAbove_right_injective b⟩
    exact hM.internal_disjoint _ _ _ _ _ _ hne_s' (some x) hs₁ hs₂

/-- If `G` contains no `K_k`-subdivision, then `addApex G` contains no `K_{k+1}`-subdivision. -/
theorem not_containsSubdivision_addApex {G : SimpleGraph V} {k : ℕ}
    (hno : ¬ ContainsSubdivision (completeGraph (Fin k)) G) :
    ¬ ContainsSubdivision (completeGraph (Fin (k + 1))) (addApex G) := by
  rintro ⟨f, P, hM⟩
  apply hno
  by_cases hhit : ∃ w₀ : Fin (k + 1), f w₀ = none
  · obtain ⟨w₀, hw₀⟩ := hhit
    refine subdivision_of_delete_branch hM w₀ ?_ ?_
    · intro i heq
      have := hM.injective (heq.trans hw₀.symm)
      exact Fin.succAbove_ne w₀ i this
    · intro i j h hnone
      exact hM.internal_avoid _ _ _ none hnone ⟨w₀, hw₀⟩
  · push Not at hhit
    by_cases hint : ∃ (w₁ w₂ : Fin (k + 1)) (h : w₁ ≠ w₂),
        none ∈ (P w₁ w₂ h).support.tail.dropLast
    · obtain ⟨w₁, w₂, h₁₂, hnone⟩ := hint
      refine subdivision_of_delete_branch hM w₁ (fun i => hhit (w₁.succAbove i)) ?_
      intro i j hij hmem
      have hne_s : s(w₁, w₂) ≠ s(w₁.succAbove i, w₁.succAbove j) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Fin.succAbove_ne w₁ i h1.symm
        · exact Fin.succAbove_ne w₁ j h1.symm
      exact hM.internal_disjoint w₁ w₂ h₁₂ _ _ _ hne_s none hnone hmem
    · push Not at hint
      refine subdivision_of_delete_branch hM 0 (fun i => hhit ((0 : Fin (k + 1)).succAbove i)) ?_
      intro i j hij
      exact hint _ _ _

/-! ### Part 5: Catlin (1979) for all `k ≥ 7` and full disproof of Hajós' Conjecture -/

/-- **Catlin (1979): counterexamples for every `k ≥ 7`.**
Exact upstream target `hajos_conjecture.variants.catlin`. -/
theorem hajos_conjecture_catlin (k : ℕ) (hk : 7 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (k : ℕ∞) ≤ G.chromaticNumber ∧ ¬ ContainsSubdivision (completeGraph (Fin k)) G := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨Fin 13, inferInstance, catlin13, catlin13_chromaticNumber_ge_seven,
      catlin13_not_containsSubdivision_K7⟩
  | succ m _ ih =>
    obtain ⟨V, instV, G, hchi, hnosub⟩ := ih
    exact ⟨Option V, @instFintypeOption V instV, addApex G,
      addApex_chromaticNumber_ge hchi, not_containsSubdivision_addApex hnosub⟩

/-- **Hajós' conjecture (1961) — disproved.**
Exact upstream target `hajos_conjecture`. -/
theorem hajos_conjecture : ¬
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ),
      (k : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin k)) G := by
  intro hall
  obtain ⟨V, instV, G, hchi, hnosub⟩ := hajos_conjecture_catlin 7 (le_refl 7)
  exact hnosub (@hall V instV G 7 hchi)

end PegBoard138_HajosConjectureCatlinDisproof
