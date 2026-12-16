import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Peg Board #139 — Gyárfás' `χ`-Boundedness Theorem for `P_n`-Free Graphs (`GyarfasSumnerConjecture.lean`)

Full pure-discrete formalization of Gyárfás' Theorem (1975/1987) that for every `n : ℕ`,
the class of `P_n`-free graphs is `χ`-bounded — establishing the explicit bound
`χ(G) ≤ (n - 1) ^ (ω(G) - 1)` for `n ≥ 2` and nonempty `P_n`-free finite graphs `G` —
closing the unclaimed `research solved` target `gyarfas_sumner_conjecture.variants.path`
from `FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean`.

Companion targets in the same upstream file (`gyarfas_sumner_conjecture` OPEN and
`gyarfas_sumner_conjecture.variants.radius_two`) are not claimed by this module.
-/

open SimpleGraph Finset

namespace PegBoard139_GyarfasSumnerPathsChiBounded

/-- A class of graphs given by a forbidden induced subgraph `T` is `χ`-bounded by `f` if
every finite graph `G` with no induced copy of `T` satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

/-- The conjecture is trivial when `T` is a single vertex. -/
theorem gyarfas_sumner_conjecture_singleton :
    IsChiBoundedBy (⊥ : SimpleGraph (Fin 1)) (fun _ => 0) := by
  intro V _ _ G _ hT
  have hV : IsEmpty V := by
    by_contra h
    rw [not_isEmpty_iff] at h
    obtain ⟨v⟩ := h
    exact hT ⟨⟨⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩, fun {a b} => by
      simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]⟩⟩
  simp

/-! ### Part 1: Colouring combination helpers -/

/-- Combining a `c₁`-colouring on `S ∩ P` and a `c₂`-colouring on `S \ P` into a
`(c₁ + c₂)`-colouring on `S`. -/
private lemma colorable_induce_union_split {V : Type*} (G : SimpleGraph V) (S : Set V)
    (P : V → Prop) [DecidablePred P] {c₁ c₂ : ℕ}
    (h1 : (G.induce {v | v ∈ S ∧ P v}).Colorable c₁)
    (h2 : (G.induce {v | v ∈ S ∧ ¬ P v}).Colorable c₂) :
    (G.induce S).Colorable (c₁ + c₂) := by
  obtain ⟨C₁⟩ := h1
  obtain ⟨C₂⟩ := h2
  let f : S → Fin (c₁ + c₂) := fun u =>
    if h : P u.1 then
      ⟨(C₁ ⟨u.1, u.2, h⟩).1, Nat.lt_of_lt_of_le (C₁ ⟨u.1, u.2, h⟩).2 (Nat.le_add_right c₁ c₂)⟩
    else
      ⟨c₁ + (C₂ ⟨u.1, u.2, h⟩).1, Nat.add_lt_add_left (C₂ ⟨u.1, u.2, h⟩).2 c₁⟩
  refine ⟨⟨f, fun {u v} huv heq => ?_⟩⟩
  by_cases hu : P u.1 <;> by_cases hv : P v.1
  · simp only [f, hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    exact C₁.valid (show (G.induce {w | w ∈ S ∧ P w}).Adj ⟨u.1, u.2, hu⟩ ⟨v.1, v.2, hv⟩ from huv)
      (Fin.ext heq)
  · simp only [f, hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    have hlt := (C₁ ⟨u.1, u.2, hu⟩).2
    linarith
  · simp only [f, hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    have hlt := (C₁ ⟨v.1, v.2, hv⟩).2
    linarith
  · simp only [f, hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
    have hval : (C₂ ⟨u.1, u.2, hu⟩).1 = (C₂ ⟨v.1, v.2, hv⟩).1 := by linarith
    exact C₂.valid
      (show (G.induce {w | w ∈ S ∧ ¬ P w}).Adj ⟨u.1, u.2, hu⟩ ⟨v.1, v.2, hv⟩ from huv)
      (Fin.ext hval)

/-- Adding an isolated-from-`R` vertex `v₀` whose neighbours lie in `B` reuses one of `R`'s
colours when `R`'s colour budget `c₂ ≥ 1`. -/
private lemma colorable_induce_insert_reuse {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Set V) (v₀ : V) {c₁ c₂ : ℕ} (hc₂ : 1 ≤ c₂)
    (hB : (G.induce {v | v ∈ S ∧ v ≠ v₀ ∧ G.Adj v₀ v}).Colorable c₁)
    (hR : (G.induce {v | v ∈ S ∧ v ≠ v₀ ∧ ¬ G.Adj v₀ v}).Colorable c₂)
    [DecidableRel G.Adj] :
    (G.induce S).Colorable (c₁ + c₂) := by
  obtain ⟨CB⟩ := hB
  obtain ⟨CR⟩ := hR
  let f : S → Fin (c₁ + c₂) := fun u =>
    if h0 : u.1 = v₀ then
      ⟨c₁, by linarith⟩
    else if hB' : G.Adj v₀ u.1 then
      ⟨(CB ⟨u.1, u.2, h0, hB'⟩).1,
        Nat.lt_of_lt_of_le (CB ⟨u.1, u.2, h0, hB'⟩).2 (Nat.le_add_right c₁ c₂)⟩
    else
      ⟨c₁ + (CR ⟨u.1, u.2, h0, hB'⟩).1,
        Nat.add_lt_add_left (CR ⟨u.1, u.2, h0, hB'⟩).2 c₁⟩
  refine ⟨⟨f, fun {u v} huv heq => ?_⟩⟩
  by_cases hu0 : u.1 = v₀
  · have hv0 : v.1 ≠ v₀ := fun hv0 => by
      have huvG : G.Adj u.1 v.1 := huv
      rw [hu0, hv0] at huvG
      exact G.loopless.irrefl v₀ huvG
    have hvu : G.Adj v₀ v.1 := hu0 ▸ huv
    simp only [f, hu0, hv0, hvu, ↓reduceDIte, Fin.mk.injEq] at heq
    have hlt := (CB ⟨v.1, v.2, hv0, hvu⟩).2
    linarith
  · by_cases hv0 : v.1 = v₀
    · have huv' : G.Adj v₀ u.1 := G.adj_symm (hv0 ▸ huv)
      simp only [f, hu0, hv0, huv', ↓reduceDIte, Fin.mk.injEq] at heq
      have hlt := (CB ⟨u.1, u.2, hu0, huv'⟩).2
      linarith
    · by_cases huB : G.Adj v₀ u.1 <;> by_cases hvB : G.Adj v₀ v.1
      · simp only [f, hu0, hv0, huB, hvB, ↓reduceDIte, Fin.mk.injEq] at heq
        exact CB.valid
          (show (G.induce {w | w ∈ S ∧ w ≠ v₀ ∧ G.Adj v₀ w}).Adj
            ⟨u.1, u.2, hu0, huB⟩ ⟨v.1, v.2, hv0, hvB⟩ from huv)
          (Fin.ext heq)
      · simp only [f, hu0, hv0, huB, hvB, ↓reduceDIte, Fin.mk.injEq] at heq
        have hlt := (CB ⟨u.1, u.2, hu0, huB⟩).2
        linarith
      · simp only [f, hu0, hv0, huB, hvB, ↓reduceDIte, Fin.mk.injEq] at heq
        have hlt := (CB ⟨v.1, v.2, hv0, hvB⟩).2
        linarith
      · simp only [f, hu0, hv0, huB, hvB, ↓reduceDIte, Fin.mk.injEq] at heq
        have hval : (CR ⟨u.1, u.2, hu0, huB⟩).1 = (CR ⟨v.1, v.2, hv0, hvB⟩).1 := by linarith
        exact CR.valid
          (show (G.induce {w | w ∈ S ∧ w ≠ v₀ ∧ ¬ G.Adj v₀ w}).Adj
            ⟨u.1, u.2, hu0, huB⟩ ⟨v.1, v.2, hv0, hvB⟩ from huv)
          (Fin.ext hval)

/-! ### Part 2: Walk boundary-crossing and clique-reduction helpers -/

/-- Clean 2-branch walk exit lemma: for any walk `w` in `G.induce S` ending at `u` with
`¬ P u.1`, EITHER `¬ P a.1` and `a` is reachable from `u` inside `S \ P`, OR there exist
`b ∈ S ∩ P` and `v ∈ S \ P` with `G.Adj b v` and `v` reachable from `u` inside `S \ P`. -/
private lemma walk_exit_or_inside {V : Type*} {G : SimpleGraph V} {S : Set V} {P : V → Prop}
    {a u : S} (w : (G.induce S).Walk a u) (hu : ¬ P u.1) :
    (∃ ha : ¬ P a.1, (G.induce {x | x ∈ S ∧ ¬ P x}).Reachable ⟨a.1, a.2, ha⟩ ⟨u.1, u.2, hu⟩) ∨
    (∃ (b v : S) (_ : P b.1) (hv : ¬ P v.1),
      G.Adj b.1 v.1 ∧
      (G.induce {x | x ∈ S ∧ ¬ P x}).Reachable ⟨v.1, v.2, hv⟩ ⟨u.1, u.2, hu⟩) := by
  induction w with
  | nil =>
    exact Or.inl ⟨hu, Reachable.refl _⟩
  | @cons x y z hxy w' ih =>
    rcases ih hu with ⟨hy, hreach⟩ | hexit
    · by_cases hx : P x.1
      · exact Or.inr ⟨x, y, hx, hy, hxy, hreach⟩
      · refine Or.inl ⟨hx, Reachable.trans ?_ hreach⟩
        exact Adj.reachable (show (G.induce {t | t ∈ S ∧ ¬ P t}).Adj
          ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩ from hxy)
    · exact Or.inr hexit

/-- If `G` is `CliqueFree (k + 1)`, then the open neighbourhood `{u ∈ S | G.Adj v u}` of any
vertex `v` induces a `CliqueFree k` subgraph. -/
private lemma cliqueFree_induce_neighbors {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {k : ℕ}
    (hcf : G.CliqueFree (k + 1)) (v : V) :
    (G.induce {u | u ∈ S ∧ G.Adj v u}).CliqueFree k := by
  intro t ht
  let T : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not : v ∉ T := by
    intro hm
    obtain ⟨⟨u, _, huv⟩, _, hEq⟩ := Finset.mem_map.mp hm
    exact G.loopless.irrefl v (hEq ▸ huv)
  have hcl : G.IsNClique (k + 1) (insert v T) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | haT <;> rcases hb with rfl | hbT
      · exact absurd rfl hab
      · obtain ⟨⟨u, _, huv⟩, _, rfl⟩ := Finset.mem_map.mp hbT
        exact huv
      · obtain ⟨⟨u, _, huv⟩, _, rfl⟩ := Finset.mem_map.mp haT
        exact G.adj_symm huv
      · obtain ⟨a', ha't, rfl⟩ := Finset.mem_map.mp haT
        obtain ⟨b', hb't, rfl⟩ := Finset.mem_map.mp hbT
        have hne' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
        exact ht.1 ha't hb't hne'
    · rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, ht.2]
  exact hcf (insert v T) hcl

/-- Induced subgraph of a `P_n`-free graph is `P_n`-free. -/
private lemma not_isIndContained_induce {V W : Type*} {G : SimpleGraph V} {T : SimpleGraph W}
    (hfree : ¬ SimpleGraph.IsIndContained T G) (S : Set V) :
    ¬ SimpleGraph.IsIndContained T (G.induce S) := by
  intro ⟨e⟩
  exact hfree ⟨(SimpleGraph.Embedding.induce S).comp e⟩

/-! ### Part 3: Gyárfás' downward induction on induced path length `r` -/

/-- Extending an induced `P_r` by a vertex `b` adjacent ONLY to the last endpoint `p ⟨r - 1, _⟩`
yields an induced `P_{r + 1}`. -/
private lemma induced_path_snoc {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (p : Fin r → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i j : Fin r, G.Adj (p i) (p j) ↔ (pathGraph r).Adj i j)
    (b : V) (hb_not : ∀ i : Fin r, p i ≠ b)
    (hb_last : G.Adj (p ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) b)
    (hb_prev : ∀ i : Fin r, i.1 + 1 < r → ¬ G.Adj (p i) b) :
    let p' : Fin (r + 1) → V := Fin.snoc p b
    Function.Injective p' ∧ ∀ i j : Fin (r + 1), G.Adj (p' i) (p' j) ↔ (pathGraph (r + 1)).Adj i j := by
  intro p'
  have hp'_inj : Function.Injective p' := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
      simp only [p', Fin.snoc_last, Fin.snoc_castSucc] at h
      exact absurd h.symm (hb_not j')
    · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
      · simp only [p', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h (hb_not i')
      · simp only [p', Fin.snoc_castSucc] at h
        exact congrArg Fin.castSucc (hp_inj h)
  refine ⟨hp'_inj, fun i j => ?_⟩
  have hcheck : ∀ (i' : Fin r), G.Adj (p i') b ↔ i'.1 + 1 = r := by
    intro i'
    constructor
    · intro hadj
      by_contra hne
      have hlt : i'.1 + 1 < r := Nat.lt_of_le_of_ne i'.2 hne
      exact hb_prev i' hlt hadj
    · intro heq
      have hi'_eq : i' = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
        ext
        dsimp only
        linarith [Nat.sub_add_cancel hr]
      rw [hi'_eq]
      exact hb_last
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [p', Fin.snoc_last, pathGraph_adj, Fin.val_last]
      constructor
      · intro h; exact absurd h (G.loopless.irrefl b)
      · rintro (h | h) <;> linarith
    · simp only [p', Fin.snoc_last, Fin.snoc_castSucc, pathGraph_adj, Fin.val_last,
        Fin.val_castSucc]
      rw [G.adj_comm, hcheck j']
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · have := j'.2; linarith
        · exact h
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [p', Fin.snoc_last, Fin.snoc_castSucc, pathGraph_adj, Fin.val_last,
        Fin.val_castSucc]
      rw [hcheck i']
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · have := i'.2; linarith
    · simp only [p', Fin.snoc_castSucc]
      rw [hp_adj i' j', pathGraph_adj, pathGraph_adj]
      simp

/-- Gyárfás' core downward induction on `d = n - r`: if `G` is `P_n`-free, `p` is an induced
`P_r` (`1 ≤ r ≤ n`), and `S` is disjoint from `range p`, non-adjacent to `p 0, ..., p (r - 2)`,
and every vertex of `S` is reachable inside `S` from some neighbour of `p (r - 1)` in `S`,
and every neighbourhood subset in `G` is `C`-colourable, then `G.induce S` is `(d * C)`-colourable. -/
private lemma gyarfas_layer_colorable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n C : ℕ}
    (hfree : ¬ SimpleGraph.IsIndContained (pathGraph n) G)
    (hneigh : ∀ (T : Set V) (v : V), (G.induce {u | u ∈ T ∧ G.Adj v u}).Colorable C) :
    ∀ d : ℕ, ∀ (r : ℕ) (hr1 : 1 ≤ r), r + d = n → ∀ (p : Fin r → V),
      Function.Injective p →
      (∀ i j : Fin r, G.Adj (p i) (p j) ↔ (pathGraph r).Adj i j) →
      ∀ (S : Set V),
        (∀ i : Fin r, p i ∉ S) →
        (∀ i : Fin r, i.1 + 1 < r → ∀ u ∈ S, ¬ G.Adj (p i) u) →
        (∀ u (hu : u ∈ S), ∃ b, ∃ hb : b ∈ S,
          G.Adj (p ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩) b ∧
          (G.induce S).Reachable ⟨b, hb⟩ ⟨u, hu⟩) →
        (G.induce S).Colorable (d * C) := by
  intro d
  induction d with
  | zero =>
    intro r _ hrn p hp_inj hp_adj _ _ _ _
    exfalso
    have hr_eq : r = n := by linarith
    subst hr_eq
    exact hfree ⟨⟨⟨p, hp_inj⟩, fun {i j} => hp_adj i j⟩⟩
  | succ d ih =>
    intro r hr1 hrn p hp_inj hp_adj S hdisj hno_prev hreach
    let plast : V := p ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩
    have hB : (G.induce {u | u ∈ S ∧ G.Adj plast u}).Colorable C := hneigh S plast
    let R : Set V := {u | u ∈ S ∧ ¬ G.Adj plast u}
    have hR : (G.induce R).Colorable (d * C) := by
      rw [SimpleGraph.colorable_iff_forall_connectedComponent]
      intro comp
      obtain ⟨⟨u₀, hu₀R⟩, hu₀_comp⟩ := comp.exists_rep
      obtain ⟨b₀, hb₀S, hb₀_adj, hreach₀⟩ := hreach u₀ hu₀R.1
      obtain ⟨w₀⟩ := hreach₀
      have hexit := walk_exit_or_inside (P := fun v => G.Adj plast v) w₀ hu₀R.2
      rcases hexit with ⟨hnot, _⟩ | ⟨⟨b, hbS⟩, ⟨u₁, hu₁S⟩, hb_adj, hu₁_not, hbu₁, hreach_u₁⟩
      · exact absurd hb₀_adj hnot
      · have hu₁_comp : (G.induce R).connectedComponentMk ⟨u₁, hu₁S, hu₁_not⟩ = comp := by
          rw [← hu₀_comp]
          exact SimpleGraph.ConnectedComponent.eq.mpr hreach_u₁
        let S' : Set V := {v | ∃ hv : v ∈ R, (G.induce R).connectedComponentMk ⟨v, hv⟩ = comp}
        have hb_not_p : ∀ i : Fin r, p i ≠ b := fun i heq => hdisj i (heq.symm ▸ hbS)
        have hb_prev : ∀ i : Fin r, i.1 + 1 < r → ¬ G.Adj (p i) b :=
          fun i hi => hno_prev i hi b hbS
        obtain ⟨hp'_inj, hp'_adj⟩ :=
          induced_path_snoc hr1 p hp_inj hp_adj b hb_not_p hb_adj hb_prev
        have hS'_color : (G.induce S').Colorable (d * C) := by
          refine ih (r + 1) (Nat.succ_le_succ (Nat.zero_le _)) (by linarith)
            (Fin.snoc p b) hp'_inj hp'_adj S' ?_ ?_ ?_
          · intro i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · intro hiS'
              obtain ⟨hiR, _⟩ := hiS'
              simp only [Fin.snoc_last] at hiR
              exact hiR.2 hb_adj
            · intro hiS'
              obtain ⟨hiR, _⟩ := hiS'
              simp only [Fin.snoc_castSucc] at hiR
              exact hdisj i' hiR.1
          · intro i
            refine Fin.lastCases ?_ (fun i' => ?_) i
            · intro hi_lt _ _
              simp only [Fin.val_last] at hi_lt
              linarith
            · intro hi_lt u huS'
              obtain ⟨huR, _⟩ := huS'
              simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hi_lt ⊢
              by_cases hlt : i'.1 + 1 < r
              · exact hno_prev i' hlt u huR.1
              · have heq : i' = ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one⟩ := by
                  ext
                  dsimp only
                  have := i'.2
                  linarith [Nat.sub_add_cancel hr1]
                rw [heq]
                exact huR.2
          · intro u huS'
            obtain ⟨huR, hu_comp⟩ := huS'
            have hu₁S' : u₁ ∈ S' := ⟨⟨hu₁S, hu₁_not⟩, hu₁_comp⟩
            have hreach_R : (G.induce R).Reachable ⟨u₁, hu₁S, hu₁_not⟩ ⟨u, huR⟩ :=
              SimpleGraph.ConnectedComponent.eq.mp (hu₁_comp.trans hu_comp.symm)
            obtain ⟨wR⟩ := hreach_R
            have hlift : ∀ {x y : R} (w : (G.induce R).Walk x y)
                (hx : (G.induce R).connectedComponentMk x = comp),
                (G.induce S').Reachable ⟨x.1, x.2, hx⟩
                  ⟨y.1, y.2, (SimpleGraph.ConnectedComponent.eq.mpr ⟨w⟩).symm.trans hx⟩ := by
              intro x y w
              induction w with
              | nil =>
                intro hx
                exact Reachable.refl _
              | @cons a c z hac w' ihw =>
                intro ha
                have hc : (G.induce R).connectedComponentMk c = comp := by
                  rw [← ha]
                  exact SimpleGraph.ConnectedComponent.eq.mpr (Adj.reachable hac).symm
                exact Reachable.trans
                  (Adj.reachable (show (G.induce S').Adj ⟨a.1, a.2, ha⟩ ⟨c.1, c.2, hc⟩ from hac))
                  (ihw hc)
            refine ⟨u₁, hu₁S', ?_, hlift wR hu₁_comp⟩
            have hidx : (⟨r + 1 - 1, Nat.sub_lt (Nat.succ_le_succ (Nat.zero_le _)) Nat.zero_lt_one⟩ :
                Fin (r + 1)) = Fin.last r := by
              ext; simp
            rw [hidx, Fin.snoc_last]
            exact hbu₁
        -- Transfer `hS'_color` along the graph homomorphism `comp.toSimpleGraph →g G.induce S'`.
        exact hS'_color.of_hom
          ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun hadj => hadj⟩
    have hcomb := colorable_induce_union_split G S (fun u => G.Adj plast u) hB hR
    have hmul : C + d * C = (d + 1) * C := by ring
    rwa [hmul] at hcomb

/-! ### Part 4: Gyárfás' outer induction on clique number and `IsChiBoundedBy` -/

/-- Exact Gyárfás bound: for `n ≥ 2` and `ω ≥ 1`, every finite `P_n`-free `CliqueFree (ω + 1)`
graph is `((n - 1) ^ (ω - 1))`-colourable. -/
theorem colorable_of_not_isIndContained_pathGraph_cliqueFree {n : ℕ} (hn : 2 ≤ n) :
    ∀ k : ℕ, ∀ {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ SimpleGraph.IsIndContained (pathGraph n) G →
      G.CliqueFree (k + 1) →
      G.Colorable (if k = 0 then 0 else (n - 1) ^ (k - 1)) := by
  intro k
  induction k with
  | zero =>
    intro V _ G _ _ hcf
    simp only [↓reduceIte]
    refine ⟨⟨fun v => False.elim (hcf {v} (by simp)), fun {u _} _ _ => ?_⟩⟩
    exact False.elim (hcf {u} (by simp))
  | succ k ih =>
    intro V _ G _ hfree hcf
    cases k with
    | zero =>
      -- `G.CliqueFree 2` means `G` has no edges, so `G` is `1`-colourable.
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero]
      refine ⟨⟨fun _ => 0, fun {u v} huv _ => ?_⟩⟩
      exact hcf {u, v} (by
        refine ⟨?_, Finset.card_pair (G.ne_of_adj huv)⟩
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact huv
        · exact G.adj_symm huv
        · exact absurd rfl hab)
    | succ m =>
      -- Now `k = m + 1 ≥ 1`, `G` is `CliqueFree (m + 3)`, and IH gives `C = (n - 1) ^ m`.
      by_cases hn2 : n = 2
      · -- `P_2`-free means `K_2`-free (no edges), so `1`-colourable.
        subst hn2
        have hpow1 : (if m + 2 = 0 then 0 else (2 - 1) ^ (m + 2 - 1)) = 1 := by simp
        rw [hpow1]
        refine ⟨⟨fun _ => 0, fun {u v} huv _ => ?_⟩⟩
        let f2 : Fin 2 → V := fun i => if i = 0 then u else v
        have hf2_inj : Function.Injective f2 := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp only [f2] at hij ⊢
          · exact absurd hij (G.ne_of_adj huv)
          · exact absurd hij.symm (G.ne_of_adj huv)
        have hf2_adj : ∀ {i j : Fin 2}, G.Adj (f2 i) (f2 j) ↔ (pathGraph 2).Adj i j := by
          intro i j
          fin_cases i <;> fin_cases j
          · simp [f2]
          · simp [f2, pathGraph_adj, huv]
          · simp [f2, pathGraph_adj, G.adj_symm huv]
          · simp [f2]
        exact hfree ⟨⟨⟨f2, hf2_inj⟩, hf2_adj⟩⟩
      · have hn3 : 3 ≤ n := Nat.lt_of_le_of_ne hn (Ne.symm hn2)
        have hn1 : 1 ≤ n - 1 := by
          have := Nat.sub_add_cancel (show 1 ≤ n by linarith)
          linarith
        let C : ℕ := (n - 1) ^ m
        have hC_pos : 1 ≤ C := Nat.one_le_pow m (n - 1) hn1
        have hgoal_eq : (if m + 2 = 0 then 0 else (n - 1) ^ (m + 2 - 1)) = (n - 1) * C := by
          change (n - 1) ^ (m + 1) = (n - 1) * (n - 1) ^ m
          rw [pow_succ, mul_comm]
        rw [hgoal_eq]
        rw [SimpleGraph.colorable_iff_forall_connectedComponent]
        intro comp
        obtain ⟨v₀, hv₀⟩ := comp.exists_rep
        have hneigh : ∀ (T : Set V) (v : V), (G.induce {u | u ∈ T ∧ G.Adj v u}).Colorable C := by
          intro T v
          have hcf' := cliqueFree_induce_neighbors (S := T) hcf v
          have hfree' := not_isIndContained_induce hfree {u | u ∈ T ∧ G.Adj v u}
          have hcol := ih (G.induce {u | u ∈ T ∧ G.Adj v u}) hfree' hcf'
          simpa [C] using hcol
        -- Neighbourhood `B` of `v₀` inside `comp.supp` is `C`-colourable.
        have hB : (G.induce {u | u ∈ comp.supp ∧ u ≠ v₀ ∧ G.Adj v₀ u}).Colorable C := by
          have hsub : {u | u ∈ comp.supp ∧ u ≠ v₀ ∧ G.Adj v₀ u} =
              {u | u ∈ comp.supp ∧ G.Adj v₀ u} := by
            ext u
            exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩,
              fun ⟨h1, h3⟩ => ⟨h1, (G.ne_of_adj h3).symm, h3⟩⟩
          rw [hsub]
          exact hneigh comp.supp v₀
        -- Remaining vertices `R` inside `comp.supp \ ({v₀} ∪ N(v₀))` are `((n - 2) * C)`-colourable.
        let S : Set V := {u | u ∈ comp.supp ∧ u ≠ v₀}
        have hS_reach : ∀ u (hu : u ∈ S), ∃ b, ∃ hb : b ∈ S, G.Adj v₀ b ∧
            (G.induce S).Reachable ⟨b, hb⟩ ⟨u, hu⟩ := by
          intro u huS
          have hreach_G : G.Reachable v₀ u :=
            SimpleGraph.ConnectedComponent.eq.mp (hv₀.trans huS.1.symm)
          obtain ⟨wG⟩ := hreach_G
          have hlift_comp : ∀ {x y : V} (w : G.Walk x y)
              (hx : G.connectedComponentMk x = comp),
              comp.toSimpleGraph.Reachable ⟨x, hx⟩
                ⟨y, (SimpleGraph.ConnectedComponent.eq.mpr ⟨w⟩).symm.trans hx⟩ := by
            intro x y w
            induction w with
            | nil => intro hx; exact Reachable.refl _
            | @cons a c z hac w' ihw =>
              intro ha
              have hc : G.connectedComponentMk c = comp := by
                rw [← ha]
                exact SimpleGraph.ConnectedComponent.eq.mpr (Adj.reachable hac).symm
              exact Reachable.trans
                (Adj.reachable (show comp.toSimpleGraph.Adj ⟨a, ha⟩ ⟨c, hc⟩ from hac))
                (ihw hc)
          obtain ⟨wc⟩ := hlift_comp wG hv₀
          have hex := walk_exit_or_inside (S := comp.supp) (P := fun v => v = v₀) wc huS.2
          rcases hex with ⟨hnot, _⟩ | ⟨⟨b0, _⟩, ⟨b, hb_supp⟩, hb0_eq, hb_ne, hbadj, hreach_b⟩
          · exact absurd rfl hnot
          · subst hb0_eq
            exact ⟨b, ⟨hb_supp, hb_ne⟩, hbadj, hreach_b⟩
        let R : Set V := {u | u ∈ comp.supp ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u}
        have hR : (G.induce R).Colorable ((n - 2) * C) := by
          rw [SimpleGraph.colorable_iff_forall_connectedComponent]
          intro rcomp
          obtain ⟨⟨u₀, hu₀R⟩, hu₀_rcomp⟩ := rcomp.exists_rep
          obtain ⟨b₀, hb₀S, hb₀_adj, hreach₀⟩ := hS_reach u₀ ⟨hu₀R.1, hu₀R.2.1⟩
          obtain ⟨w₀⟩ := hreach₀
          have hex := walk_exit_or_inside (P := fun v => G.Adj v₀ v) w₀ hu₀R.2.2
          rcases hex with ⟨hnot, _⟩ | ⟨⟨b, hbS⟩, ⟨u₁, hu₁S⟩, hb_adj, hu₁_not, hbu₁, hreach_u₁⟩
          · exact absurd hb₀_adj hnot
          · have hu₁R : u₁ ∈ R := ⟨hu₁S.1, hu₁S.2, hu₁_not⟩
            have hreach_R : (G.induce R).Reachable ⟨u₁, hu₁R⟩ ⟨u₀, hu₀R⟩ := by
              obtain ⟨w⟩ := hreach_u₁
              let emb : G.induce {x | x ∈ S ∧ ¬ G.Adj v₀ x} →g G.induce R :=
                ⟨fun x => ⟨x.1, x.2.1.1, x.2.1.2, x.2.2⟩, fun h => h⟩
              exact ⟨w.map emb⟩
            have hu₁_rcomp : (G.induce R).connectedComponentMk ⟨u₁, hu₁R⟩ = rcomp := by
              rw [← hu₀_rcomp]
              exact SimpleGraph.ConnectedComponent.eq.mpr hreach_R
            let S' : Set V := {v | ∃ hv : v ∈ R, (G.induce R).connectedComponentMk ⟨v, hv⟩ = rcomp}
            let p2 : Fin 2 → V := fun i => if i = 0 then v₀ else b
            have hp2_inj : Function.Injective p2 := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp only [p2] at hij ⊢
              · exact absurd hij.symm hbS.2
              · exact absurd hij hbS.2
            have hp2_adj : ∀ i j : Fin 2, G.Adj (p2 i) (p2 j) ↔ (pathGraph 2).Adj i j := by
              intro i j
              fin_cases i <;> fin_cases j
              · simp [p2]
              · simp [p2, pathGraph_adj, hb_adj]
              · simp [p2, pathGraph_adj, G.adj_symm hb_adj]
              · simp [p2]
            have h2sub : 2 + (n - 2) = n := by
              have h2le : 2 ≤ n := by linarith
              linarith [Nat.sub_add_cancel h2le]
            have hS'_col : (G.induce S').Colorable ((n - 2) * C) := by
              refine gyarfas_layer_colorable hfree hneigh (n - 2) 2 (by norm_num)
                h2sub p2 hp2_inj hp2_adj S' ?_ ?_ ?_
              · intro i hiS'
                obtain ⟨hiR, _⟩ := hiS'
                fin_cases i
                · exact hiR.2.1 rfl
                · exact hiR.2.2 hb_adj
              · intro i hi_lt u huS'
                obtain ⟨huR, _⟩ := huS'
                fin_cases i
                · exact huR.2.2
                · simp at hi_lt
              · intro u huS'
                obtain ⟨huR, hu_rcomp⟩ := huS'
                have hu₁S' : u₁ ∈ S' := ⟨hu₁R, hu₁_rcomp⟩
                obtain ⟨wR⟩ := SimpleGraph.ConnectedComponent.eq.mp (hu₁_rcomp.trans hu_rcomp.symm)
                have hlift : ∀ {x y : R} (w : (G.induce R).Walk x y)
                    (hx : (G.induce R).connectedComponentMk x = rcomp),
                    (G.induce S').Reachable ⟨x.1, x.2, hx⟩
                      ⟨y.1, y.2, (SimpleGraph.ConnectedComponent.eq.mpr ⟨w⟩).symm.trans hx⟩ := by
                  intro x y w
                  induction w with
                  | nil => intro hx; exact Reachable.refl _
                  | @cons a c z hac w' ihw =>
                    intro ha
                    have hc : (G.induce R).connectedComponentMk c = rcomp := by
                      rw [← ha]
                      exact SimpleGraph.ConnectedComponent.eq.mpr (Adj.reachable hac).symm
                    exact Reachable.trans
                      (Adj.reachable (show (G.induce S').Adj ⟨a.1, a.2, ha⟩ ⟨c.1, c.2, hc⟩ from hac))
                      (ihw hc)
                exact ⟨u₁, hu₁S', hbu₁, hlift wR hu₁_rcomp⟩
            exact hS'_col.of_hom ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun h => h⟩
        have hn2_pos : 1 ≤ n - 2 := by
          have := Nat.sub_add_cancel (show 2 ≤ n by linarith)
          linarith
        have hc2_pos : 1 ≤ (n - 2) * C := Nat.mul_pos hn2_pos hC_pos
        have hcomp_col := colorable_induce_insert_reuse G comp.supp v₀ hc2_pos hB hR
        have hsum_eq : C + (n - 2) * C = (n - 1) * C := by
          have h12 : 1 + (n - 2) = n - 1 := by
            have h1 := Nat.sub_add_cancel (show 1 ≤ n by linarith)
            have h2 := Nat.sub_add_cancel (show 2 ≤ n by linarith)
            linarith
          calc
            C + (n - 2) * C = (1 + (n - 2)) * C := by ring
            _ = (n - 1) * C := by rw [h12]
        rw [hsum_eq] at hcomp_col
        exact hcomp_col

/-- Explicit `χ`-bounding function `gyarfasPathBound n ω` for `P_n`-free graphs. -/
def gyarfasPathBound (n ω : ℕ) : ℕ :=
  if n ≤ 1 then 0 else if ω = 0 then 0 else (n - 1) ^ (ω - 1)

/-- Explicit Gyárfás bound: every finite `P_n`-free graph satisfies
`G.chromaticNumber ≤ gyarfasPathBound n G.cliqueNum`. -/
theorem isChiBoundedBy_pathGraph (n : ℕ) :
    IsChiBoundedBy (pathGraph n) (gyarfasPathBound n) := by
  intro V _ _ G _ hfree
  by_cases hn0 : n = 0
  · subst hn0
    exfalso
    exact hfree ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun {i} => Fin.elim0 i⟩⟩
  · by_cases hn1 : n = 1
    · subst hn1
      have hV : IsEmpty V := by
        by_contra h
        rw [not_isEmpty_iff] at h
        obtain ⟨v⟩ := h
        exact hfree ⟨⟨⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩, fun {a b} => by
          simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]⟩⟩
      simp [gyarfasPathBound]
    · have hn2 : 2 ≤ n := by
        cases n with
        | zero => exact absurd rfl hn0
        | succ m =>
          cases m with
          | zero => exact absurd rfl hn1
          | succ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      have hcf : G.CliqueFree (G.cliqueNum + 1) := by
        intro s hs
        have hle : s.card ≤ G.cliqueNum := hs.isClique.card_le_cliqueNum
        rw [hs.card_eq] at hle
        exact Nat.not_succ_le_self G.cliqueNum hle
      have hcol := colorable_of_not_isIndContained_pathGraph_cliqueFree hn2 G.cliqueNum G hfree hcf
      have hnotle : ¬ n ≤ 1 := by linarith
      simpa [gyarfasPathBound, hnotle] using hcol.chromaticNumber_le

/-- **Paths (Gyárfás 1987).**
Exact upstream target `gyarfas_sumner_conjecture.variants.path`:
for every `n : ℕ`, the class of `P_n`-free graphs is `χ`-bounded. -/
theorem gyarfas_sumner_conjecture_path (n : ℕ) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy (pathGraph n) f :=
  ⟨gyarfasPathBound n, isChiBoundedBy_pathGraph n⟩

end PegBoard139_GyarfasSumnerPathsChiBounded
