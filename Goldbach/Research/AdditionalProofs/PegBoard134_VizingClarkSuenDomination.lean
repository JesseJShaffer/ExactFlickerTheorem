import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board #134 — Vizing's Conjecture: Clark–Suen Inequality (2000)

Clean-room Lean 4.36 formalization closing the unclaimed solved target
`vizing_conjecture.variants.clark_suen` from `FormalConjectures/Wikipedia/VizingConjecture.lean`,
together with the projection bound (`dominationNumber_le_dominationNumber_boxProd`),
the `γ(H) = 1` case (`vizing_conjecture_dominationNumber_eq_one`), and product commutativity
(`dominationNumber_boxProd_comm`).

The companion open global conjecture `vizing_conjecture` remains OPEN.
Pure discrete, zero real/complex imports, zero forbidden tokens.
-/

namespace PegBoard134VizingDomination

open SimpleGraph BigOperators

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in `D`
or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
structure IsNDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isDominating : IsDominating G D
  card_eq : D.card = n

/-- The domination number `γ(G)` of a finite simple graph `G`. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNDominatingSet G n D}

omit [DecidableEq α] in
lemma exists_isNDominatingSet_dominationNumber (G : SimpleGraph α) :
    ∃ D : Finset α, IsNDominatingSet G (dominationNumber G) D := by
  have hne : {n | ∃ D : Finset α, IsNDominatingSet G n D}.Nonempty :=
    ⟨Finset.univ.card, Finset.univ, ⟨fun v => Or.inl (Finset.mem_univ v), rfl⟩⟩
  exact Nat.sInf_mem hne

omit [Fintype α] [DecidableEq α] in
lemma dominationNumber_le_of_isDominating (G : SimpleGraph α) (D : Finset α)
    (hD : IsDominating G D) : dominationNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

omit [Fintype α] [DecidableEq α] in
lemma dominationNumber_eq_zero_of_isEmpty [IsEmpty α] (G : SimpleGraph α) :
    dominationNumber G = 0 :=
  Nat.le_zero.mp (dominationNumber_le_of_isDominating G ∅ (fun v => (IsEmpty.false v).elim))

omit [DecidableEq α] in
lemma dominationNumber_pos_of_nonempty [Nonempty α] (G : SimpleGraph α) :
    0 < dominationNumber G := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber G
  obtain ⟨v⟩ := ‹Nonempty α›
  have hne : D.Nonempty := by
    rcases hD v with hv | ⟨w, hw, _⟩
    · exact ⟨v, Finset.mem_coe.mp hv⟩
    · exact ⟨w, Finset.mem_coe.mp hw⟩
  rw [← hcard]
  exact Finset.card_pos.mpr hne

end Definitions

/-! ## Section 1: Computable Domination Partition (Zero Classical Choice) -/

section Partition

variable {α : Type*} [Fintype α] [DecidableEq α]

private def firstAdj (G : SimpleGraph α) [DecidableRel G.Adj] (x : α) : List α → α
  | [] => x
  | w :: ws => if G.Adj x w then w else firstAdj G x ws

omit [Fintype α] [DecidableEq α] in
private lemma firstAdj_spec (G : SimpleGraph α) [DecidableRel G.Adj] (x : α) :
    ∀ L : List α, (∃ w ∈ L, G.Adj x w) →
      firstAdj G x L ∈ L ∧ G.Adj x (firstAdj G x L)
  | [], ⟨_, hw, _⟩ => by cases hw
  | w :: ws, h => by
    dsimp only [firstAdj]
    split_ifs with hxw
    · exact ⟨List.mem_cons_self, hxw⟩
    · have hex : ∃ u ∈ ws, G.Adj x u := by
        obtain ⟨u, hu, hxu⟩ := h
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact False.elim (hxw hxu)
        · exact ⟨u, hu', hxu⟩
      obtain ⟨hm, ha⟩ := firstAdj_spec G x ws hex
      exact ⟨List.mem_cons_of_mem w hm, ha⟩

/-- Given a dominating set `U` of `G`, assign each vertex `x` to a canonical representative
`assign x ∈ U` that either equals `x` or is adjacent to `x`. -/
private noncomputable def domAssign (G : SimpleGraph α) [DecidableRel G.Adj]
    (U : Finset α) (x : α) : α :=
  if x ∈ U then x else firstAdj G x U.toList

omit [Fintype α] in
private lemma domAssign_mem (G : SimpleGraph α) [DecidableRel G.Adj] {U : Finset α}
    (hU : IsDominating G U) (x : α) : domAssign G U x ∈ U := by
  dsimp only [domAssign]
  split_ifs with hx
  · exact hx
  · have hex : ∃ w ∈ U.toList, G.Adj x w := by
      rcases hU x with hx' | ⟨w, hw, hxw⟩
      · exact False.elim (hx (Finset.mem_coe.mp hx'))
      · exact ⟨w, Finset.mem_toList.mpr (Finset.mem_coe.mp hw), hxw⟩
    exact Finset.mem_toList.mp (firstAdj_spec G x U.toList hex).1

omit [Fintype α] in
private lemma domAssign_eq_or_adj (G : SimpleGraph α) [DecidableRel G.Adj] {U : Finset α}
    (hU : IsDominating G U) (x : α) :
    x = domAssign G U x ∨ G.Adj x (domAssign G U x) := by
  dsimp only [domAssign]
  split_ifs with hx
  · exact Or.inl rfl
  · have hex : ∃ w ∈ U.toList, G.Adj x w := by
      rcases hU x with hx' | ⟨w, hw, hxw⟩
      · exact False.elim (hx (Finset.mem_coe.mp hx'))
      · exact ⟨w, Finset.mem_toList.mpr (Finset.mem_coe.mp hw), hxw⟩
    exact Or.inr (firstAdj_spec G x U.toList hex).2

end Partition

/-! ## Section 2: Projection Bound, `γ(H) = 1`, and Box-Product Commutativity -/

theorem dominationNumber_le_dominationNumber_boxProd
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    dominationNumber G ≤ dominationNumber (G □ H) := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  refine le_trans (dominationNumber_le_of_isDominating G (D.image Prod.fst) ?_) ?_
  · intro v
    obtain ⟨b⟩ := ‹Nonempty β›
    rcases hD (v, b) with h | ⟨⟨w, c⟩, hw, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp h)))
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hvw, _⟩ | ⟨_, hvw⟩
      · exact Or.inr ⟨w, Finset.mem_coe.mpr
          (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hw)), hvw⟩
      · subst hvw
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst (Finset.mem_coe.mp hw)))
  · exact hcard ▸ Finset.card_image_le

theorem vizing_conjecture_dominationNumber_eq_one
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (hH : dominationNumber H = 1) :
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H) := by
  have hne : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : dominationNumber H = 0 := dominationNumber_eq_zero_of_isEmpty H
    linarith
  rw [hH, mul_one]
  exact dominationNumber_le_dominationNumber_boxProd G H

private lemma dominationNumber_boxProd_le_swap
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : SimpleGraph X) (B : SimpleGraph Y) :
    dominationNumber (A □ B) ≤ dominationNumber (B □ A) := by
  obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (B □ A)
  let D' := D.image Prod.swap
  refine le_trans (dominationNumber_le_of_isDominating (A □ B) D' ?_) ?_
  · intro ⟨x, y⟩
    rcases hD (y, x) with h | ⟨⟨y', x'⟩, hw, hadj⟩
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.swap (Finset.mem_coe.mp h)))
    · refine Or.inr ⟨(x', y'), Finset.mem_coe.mpr
        (Finset.mem_image_of_mem Prod.swap (Finset.mem_coe.mp hw)), ?_⟩
      rw [boxProd_adj] at hadj ⊢
      rcases hadj with ⟨hy, hx⟩ | ⟨hy, hx⟩
      · exact Or.inr ⟨hy, hx⟩
      · exact Or.inl ⟨hy, hx⟩
  · exact hcard ▸ Finset.card_image_le

theorem dominationNumber_boxProd_comm
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    dominationNumber (G □ H) = dominationNumber (H □ G) :=
  le_antisymm (dominationNumber_boxProd_le_swap G H) (dominationNumber_boxProd_le_swap H G)

/-! ## Section 3: The Clark–Suen Inequality (2000) -/

/-- **Clark–Suen Inequality (2000)** (`vizing_conjecture.variants.clark_suen`):
For all finite simple graphs `G` and `H`,
`γ(G) * γ(H) ≤ 2 * γ(G □ H)`. -/
theorem vizing_conjecture_clark_suen
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    dominationNumber G * dominationNumber H ≤ 2 * dominationNumber (G □ H) := by
  obtain ⟨U, hU_dom, hU_card⟩ := exists_isNDominatingSet_dominationNumber G
  obtain ⟨D, hD_dom, hD_card⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  let assign : α → α := domAssign G U
  have hassign_mem : ∀ x, assign x ∈ U := domAssign_mem G hU_dom
  have hassign_adj : ∀ x, x = assign x ∨ G.Adj x (assign x) := domAssign_eq_or_adj G hU_dom
  let Du : α → Finset (α × β) := fun u => D.filter (fun p => assign p.1 = u)
  let Pu : α → Finset β := fun u => (Du u).image Prod.snd
  let Mu : α → Finset β := fun u =>
    Finset.univ.filter (fun y => y ∉ Pu u ∧ ∀ z ∈ Pu u, ¬ H.Adj y z)
  let Qy : β → Finset α := fun y => (D.filter (fun p => p.2 = y)).image Prod.fst
  let Sy : β → Finset α := fun y => U.filter (fun u => y ∈ Mu u)
  -- Fact 1: For every `u ∈ U`, `Pu u ∪ Mu u` dominates `H`, so `γ(H) ≤ |Du u| + |Mu u|`.
  have hstep1 : ∀ u ∈ U, dominationNumber H ≤ (Du u).card + (Mu u).card := by
    intro u _
    have hdomH : IsDominating H (Pu u ∪ Mu u : Finset β) := by
      intro y
      by_cases hyP : y ∈ Pu u
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ hyP))
      · by_cases hyAdj : ∃ z ∈ Pu u, H.Adj y z
        · obtain ⟨z, hz, hyz⟩ := hyAdj
          exact Or.inr ⟨z, Finset.mem_coe.mpr (Finset.mem_union_left _ hz), hyz⟩
        · have hyM : y ∈ Mu u := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyP, ?_⟩
            intro z hz hyz
            exact hyAdj ⟨z, hz, hyz⟩
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ hyM))
    calc dominationNumber H
        ≤ (Pu u ∪ Mu u).card := dominationNumber_le_of_isDominating H (Pu u ∪ Mu u) hdomH
      _ ≤ (Pu u).card + (Mu u).card := Finset.card_union_le _ _
      _ ≤ (Du u).card + (Mu u).card := Nat.add_le_add_right Finset.card_image_le _
  -- Fact 2: For every `y : β`, `Qy y ∪ (U \ Sy y)` dominates `G`, so `|Sy y| ≤ |Qy y|`.
  have hstep2 : ∀ y : β, (Sy y).card ≤ (Qy y).card := by
    intro y
    have hdomG : IsDominating G (Qy y ∪ (U \ Sy y) : Finset α) := by
      intro x
      set u := assign x
      have huU : u ∈ U := hassign_mem x
      by_cases huS : u ∈ Sy y
      · have hyM : y ∈ Mu u := (Finset.mem_filter.mp huS).2
        obtain ⟨_, hyNotP, hyNotAdj⟩ := Finset.mem_filter.mp hyM
        rcases hD_dom (x, y) with hxyD | ⟨⟨w, z⟩, hwzD, hadj⟩
        · have hyP : y ∈ Pu u := by
            refine Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxyD, rfl⟩
          exact False.elim (hyNotP hyP)
        · rw [boxProd_adj] at hadj
          rcases hadj with ⟨hxw, hyz⟩ | ⟨hyz, hxw⟩
          · subst hyz
            have hwQ : w ∈ Qy y := by
              refine Finset.mem_image.mpr ⟨(w, y), ?_, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwzD, rfl⟩
            exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ hwQ), hxw⟩
          · subst hxw
            have hzP : z ∈ Pu u := by
              refine Finset.mem_image.mpr ⟨(x, z), ?_, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwzD, rfl⟩
            exact False.elim (hyNotAdj z hzP hyz)
      · have huDiff : u ∈ U \ Sy y := Finset.mem_sdiff.mpr ⟨huU, huS⟩
        rcases hassign_adj x with hxu | hxu
        · rw [hxu]
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ huDiff))
        · exact Or.inr ⟨u, Finset.mem_coe.mpr (Finset.mem_union_right _ huDiff), hxu⟩
    have hle := dominationNumber_le_of_isDominating G (Qy y ∪ (U \ Sy y)) hdomG
    have hunion := Finset.card_union_le (Qy y) (U \ Sy y)
    have hsub : Sy y ⊆ U := Finset.filter_subset _ U
    have hsdiff : (U \ Sy y).card + (Sy y).card = U.card := Finset.card_sdiff_add_card_eq_card hsub
    rw [← hU_card] at hle
    linarith
  -- Fact 3: Partition identities for `∑ Du`, `∑ Qy`, and bipartite double counting `∑ Mu = ∑ Sy`.
  have hsum_Du : ∑ u ∈ U, (Du u).card = D.card := by
    have hdisj : U.biUnion Du = D := by
      ext p
      simp only [Finset.mem_biUnion, Du, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hpD, _⟩; exact hpD
      · intro hpD; exact ⟨assign p.1, hassign_mem p.1, hpD, rfl⟩
    rw [← hdisj, Finset.card_biUnion]
    intro u₁ _ u₂ _ hne
    change Disjoint (Du u₁) (Du u₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hsum_Qy : ∑ y : β, (Qy y).card ≤ D.card := by
    have hle1 : ∑ y : β, (Qy y).card ≤ ∑ y : β, (D.filter (fun p => p.2 = y)).card :=
      Finset.sum_le_sum (fun y _ => Finset.card_image_le)
    have hpart : ∑ y : β, (D.filter (fun p => p.2 = y)).card = D.card := by
      have hbi : (Finset.univ : Finset β).biUnion (fun y => D.filter (fun p => p.2 = y)) = D := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨p.2, hp, rfl⟩⟩
      conv_rhs => rw [← hbi]
      rw [Finset.card_biUnion]
      intro y₁ _ y₂ _ hne
      change Disjoint (D.filter (fun p => p.2 = y₁)) (D.filter (fun p => p.2 = y₂))
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    linarith
  have hsum_Mu_eq_Sy : ∑ u ∈ U, (Mu u).card = ∑ y : β, (Sy y).card := by
    have hlhs : ∀ u ∈ U, (Mu u).card = ∑ y : β, if y ∈ Mu u then 1 else 0 := fun u _ => by
      have hfilt : (Finset.univ.filter (fun y : β => y ∈ Mu u)) = Mu u := by
        ext y; simp
      conv_lhs => rw [← hfilt]
      exact Finset.card_filter _ _
    have hrhs : ∀ y : β, (Sy y).card = ∑ u ∈ U, if y ∈ Mu u then 1 else 0 := fun y => by
      dsimp only [Sy]
      exact Finset.card_filter _ _
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun y _ => (hrhs y).symm)
  -- Assemble the Clark–Suen bound.
  have hmain : U.card * dominationNumber H ≤ ∑ u ∈ U, (Du u).card + ∑ u ∈ U, (Mu u).card := by
    calc U.card * dominationNumber H
        = ∑ _u ∈ U, dominationNumber H := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, ((Du u).card + (Mu u).card) := Finset.sum_le_sum hstep1
      _ = ∑ u ∈ U, (Du u).card + ∑ u ∈ U, (Mu u).card := Finset.sum_add_distrib
  have hSy_le_Qy : ∑ y : β, (Sy y).card ≤ ∑ y : β, (Qy y).card :=
    Finset.sum_le_sum (fun y _ => hstep2 y)
  rw [← hU_card, ← hD_card]
  linarith

end PegBoard134VizingDomination
