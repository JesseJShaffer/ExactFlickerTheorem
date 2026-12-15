import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false

/-!
# Peg Board Point #93 — Written on the Wall II Conjecture 422c (Counterexample)

Unconditional pure-discrete Lean 4.36 proof of
`WrittenOnTheWallII.GraphConjecture422c.conjecture422c` from
`FormalConjectures/WrittenOnTheWallII/GraphConjecture422c.lean`:

  `theorem conjecture422c :`
  `  ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],`
  `    G.Connected → 3 < Fintype.card α →`
  `    let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α`
  `    G.indepDominationNumber ≤`
  `      (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3)`

Proof (Zixuan He's 162-vertex counterexample, 100% symbolic):
1. Let `V := Fin 2 × (Fin 9 × Option (Fin 8))` (`Fintype.card V = 162 > 3`).
2. Each copy `H` on `Fin 9 × Option (Fin 8)` consists of a 9-clique of hubs `(i, none)` with
   eight leaves `(i, some l)` attached exclusively to hub `(i, none)`.
3. `counterG` is the complete join `H ∨ H`: two vertices are adjacent iff they lie on opposite
   sides or lie on the same side and are adjacent in `H`.
4. `counterG` is connected (diameter 2), every leaf has degree `82` and every hub has degree `97`.
   Since `2 * 82 = 164 > 162`, the low-degree set `A` is empty, so `(counterG.induce A).indepNum = 0`
   and `2 * ((counterG.induce Aᶜ).maxDegree / 3) ≤ 2 * (97 / 3) = 64`.
5. Every independent dominating set `D` lies on a single side `s₀` and contains either one hub plus
   all `64` leaves of the remaining `8` hubs (`card ≥ 65`), or zero hubs and all `72` leaves
   (`card ≥ 72`). Since an explicit independent dominating set of size `65` exists,
   `65 ≤ counterG.indepDominationNumber`, contradicting `≤ 64`.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-independent dominating set is an independent dominating set with `n` vertices. -/
@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number of a graph `G`. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture422c

open SimpleGraph

section Counterexample

private abbrev Half := Fin 9 × Option (Fin 8)

private abbrev Vert := Fin 2 × Half

private def otherSide (s : Fin 2) : Fin 2 :=
  if s = 0 then 1 else 0

private lemma otherSide_ne (s : Fin 2) : otherSide s ≠ s := by
  by_cases h : s = 0
  · subst h
    simp [otherSide]
  · simp [otherSide, h, Ne.symm h]

private lemma ne_iff_eq_otherSide (s t : Fin 2) : t ≠ s ↔ t = otherSide s := by
  constructor
  · intro hne
    rcases s with ⟨sv, hsv⟩
    rcases t with ⟨tv, htv⟩
    cases sv with
    | zero =>
      cases tv with
      | zero => exact (hne rfl).elim
      | succ tv' =>
        cases tv' with
        | zero => simp [otherSide]
        | succ k => exact (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) htv).elim
    | succ sv' =>
      cases sv' with
      | zero =>
        cases tv with
        | zero => simp [otherSide]
        | succ tv' =>
          cases tv' with
          | zero => exact (hne rfl).elim
          | succ k => exact (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) htv).elim
      | succ k => exact (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))) hsv).elim
  · rintro rfl
    exact otherSide_ne s

private def halfAdj : Half → Half → Prop
  | (i, none), (j, none) => i ≠ j
  | (i, none), (j, some _) => i = j
  | (i, some _), (j, none) => i = j
  | (_, some _), (_, some _) => False

private instance instDecidableRelHalfAdj : DecidableRel halfAdj
  | (_, none), (_, none) => inferInstanceAs (Decidable (_ ≠ _))
  | (_, none), (_, some _) => inferInstanceAs (Decidable (_ = _))
  | (_, some _), (_, none) => inferInstanceAs (Decidable (_ = _))
  | (_, some _), (_, some _) => inferInstanceAs (Decidable False)

private lemma halfAdj_symm {u v : Half} (h : halfAdj u v) : halfAdj v u := by
  rcases u with ⟨i, ou⟩
  rcases v with ⟨j, ov⟩
  cases ou <;> cases ov
  · exact Ne.symm h
  · exact Eq.symm h
  · exact Eq.symm h
  · exact h

private lemma halfAdj_irrefl (u : Half) : ¬ halfAdj u u := by
  rcases u with ⟨i, ou⟩
  cases ou with
  | none => exact fun h => h rfl
  | some _ => exact fun h => h

private def counterG : SimpleGraph Vert where
  Adj u v := u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ halfAdj u.2 v.2)
  symm := ⟨by
    intro u v h
    rcases h with hne | ⟨heq, hadj⟩
    · exact Or.inl hne.symm
    · exact Or.inr ⟨heq.symm, halfAdj_symm hadj⟩⟩
  loopless := ⟨by
    intro v h
    rcases h with hne | ⟨_, hadj⟩
    · exact hne rfl
    · exact halfAdj_irrefl v.2 hadj⟩

private instance instDecidableRelCounterG : DecidableRel counterG.Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 ≠ v.1 ∨ (u.1 = v.1 ∧ halfAdj u.2 v.2)))

private lemma card_vert : Fintype.card Vert = 162 := by
  simp [Vert, Half, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]

private lemma counterG_connected : counterG.Connected := by
  have : Nonempty Vert := ⟨(0, (0, none))⟩
  refine ⟨fun u v => ?_⟩
  by_cases h : u.1 = v.1
  · let w : Vert := (otherSide u.1, (0, none))
    have huw : counterG.Adj u w := Or.inl (otherSide_ne u.1).symm
    have hwv : counterG.Adj w v := Or.inl (by rw [← h]; exact otherSide_ne u.1)
    exact huw.reachable.trans hwv.reachable
  · have huv : counterG.Adj u v := Or.inl h
    exact huv.reachable

private lemma degree_leaf [DecidableRel counterG.Adj] (s : Fin 2) (i : Fin 9) (l : Fin 8) :
    counterG.degree (s, (i, some l)) = 82 := by
  let others : Finset Vert :=
    (Finset.univ : Finset Half).image (fun w => (otherSide s, w))
  have hmem :
      counterG.neighborFinset (s, (i, some l)) = insert (s, (i, none)) others := by
    ext ⟨t, j, ov⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, others]
    constructor
    · intro h
      rcases h with hne | ⟨heq, hadj⟩
      · right
        refine ⟨(j, ov), ?_⟩
        have ht : t = otherSide s := (ne_iff_eq_otherSide s t).mp hne.symm
        exact Prod.ext ht.symm rfl
      · left
        cases ov with
        | none =>
          have hij : i = j := hadj
          exact Prod.ext heq.symm (Prod.ext hij.symm rfl)
        | some _ => exact False.elim hadj
    · rintro (h | ⟨w, hw⟩)
      · rcases Prod.mk.inj h with ⟨ht, h2⟩
        rcases Prod.mk.inj h2 with ⟨hj, hov⟩
        subst ht; subst hj; subst hov
        exact Or.inr ⟨rfl, rfl⟩
      · rcases Prod.mk.inj hw with ⟨ht, _⟩
        exact Or.inl (by rw [← ht]; exact (otherSide_ne s).symm)
  have hnotmem : (s, (i, none)) ∉ others := by
    simp only [others, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro w hw
    exact otherSide_ne s (congrArg Prod.fst hw)
  have hinj : Function.Injective (fun w : Half => (otherSide s, w)) := by
    intro w₁ w₂ h
    exact (Prod.mk.inj h).2
  have hcard_others : others.card = 81 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [Half, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hmem, Finset.card_insert_of_notMem hnotmem,
    hcard_others]

private lemma degree_hub [DecidableRel counterG.Adj] (s : Fin 2) (i : Fin 9) :
    counterG.degree (s, (i, none)) = 97 := by
  let hubs : Finset Vert :=
    (Finset.univ.erase i).image (fun j : Fin 9 => (s, (j, none)))
  let leaves : Finset Vert :=
    (Finset.univ : Finset (Fin 8)).image (fun l : Fin 8 => (s, (i, some l)))
  let others : Finset Vert :=
    (Finset.univ : Finset Half).image (fun w : Half => (otherSide s, w))
  have hmem :
      counterG.neighborFinset (s, (i, none)) = (hubs ∪ leaves) ∪ others := by
    ext ⟨t, j, ov⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, hubs, leaves, others]
    constructor
    · intro h
      rcases h with hne | ⟨heq, hadj⟩
      · right
        refine ⟨(j, ov), ?_⟩
        have ht : t = otherSide s := (ne_iff_eq_otherSide s t).mp hne.symm
        exact Prod.ext ht.symm rfl
      · left
        cases ov with
        | none =>
          left
          refine ⟨j, Ne.symm hadj, Prod.ext heq rfl⟩
        | some l =>
          right
          have hij : i = j := hadj
          exact ⟨l, Prod.ext heq (Prod.ext hij rfl)⟩
    · rintro ((⟨j', hj', h⟩ | ⟨l', h⟩) | ⟨w, h⟩)
      · rcases Prod.mk.inj h with ⟨ht, h2⟩
        rcases Prod.mk.inj h2 with ⟨hj, hov⟩
        subst ht; subst hj; subst hov
        exact Or.inr ⟨rfl, Ne.symm hj'⟩
      · rcases Prod.mk.inj h with ⟨ht, h2⟩
        rcases Prod.mk.inj h2 with ⟨hj, hov⟩
        subst ht; subst hj; subst hov
        exact Or.inr ⟨rfl, rfl⟩
      · rcases Prod.mk.inj h with ⟨ht, _⟩
        exact Or.inl (by rw [← ht]; exact (otherSide_ne s).symm)
  have hdisj1 : Disjoint hubs leaves := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨l, _, h⟩
    have hopt : some l = none := congrArg (fun x : Vert => x.2.2) h
    cases hopt
  have hdisj2 : Disjoint (hubs ∪ leaves) others := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv2 with ⟨w, _, rfl⟩
    rcases Finset.mem_union.mp hv1 with hv | hv
    · rcases Finset.mem_image.mp hv with ⟨j, _, h⟩
      exact (otherSide_ne s).symm (congrArg Prod.fst h)
    · rcases Finset.mem_image.mp hv with ⟨l, _, h⟩
      exact (otherSide_ne s).symm (congrArg Prod.fst h)
  have hcard_hubs : hubs.card = 8 := by
    have hinj : Function.Injective (fun j : Fin 9 => (s, (j, (none : Option (Fin 8))))) := by
      intro a b h
      exact (Prod.mk.inj (Prod.mk.inj h).2).1
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hcard_leaves : leaves.card = 8 := by
    have hinj : Function.Injective (fun l : Fin 8 => (s, (i, some l))) := by
      intro a b h
      exact Option.some.inj (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard_others : others.card = 81 := by
    have hinj : Function.Injective (fun w : Half => (otherSide s, w)) := by
      intro a b h
      exact (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [Half, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hmem, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, hcard_hubs, hcard_leaves, hcard_others]

private lemma degree_bounds [DecidableRel counterG.Adj] (v : Vert) :
    82 ≤ counterG.degree v ∧ counterG.degree v ≤ 97 := by
  rcases v with ⟨s, i, ov⟩
  cases ov with
  | none =>
    rw [degree_hub]
    exact ⟨Nat.le_add_right 82 15, le_rfl⟩
  | some l =>
    rw [degree_leaf]
    exact ⟨le_rfl, Nat.le_add_right 82 15⟩

private lemma indepNum_empty {β : Type*} [IsEmpty β] (G : SimpleGraph β) :
    G.indepNum = 0 := by
  rw [SimpleGraph.indepNum]
  refine Nat.eq_zero_of_le_zero (csSup_le ?_ ?_)
  · exact ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
  · rintro n ⟨s, _, rfl⟩
    have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    simp [hs]

private lemma degree_induce_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (S : Set α) [Fintype S]
    [DecidableRel (G.induce S).Adj] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ((G.induce S).neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    exact (SimpleGraph.mem_neighborFinset G v.1 u.1).mpr
      ((SimpleGraph.mem_neighborFinset (G.induce S) v u).mp hu)
  calc
    ((G.induce S).neighborFinset v).card
        = (((G.induce S).neighborFinset v).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset v.1).card := Finset.card_le_card hsub

private lemma exists_indepDominatingSet :
    ∃ D : Finset Vert, counterG.IsNIndepDominatingSet 65 D := by
  let leafPart : Finset Vert :=
    ((Finset.univ.erase (0 : Fin 9)) ×ˢ (Finset.univ : Finset (Fin 8))).image
      (fun p => ((0 : Fin 2), (p.1, some p.2)))
  let D : Finset Vert := insert ((0 : Fin 2), ((0 : Fin 9), none)) leafPart
  have hnotmem : ((0 : Fin 2), ((0 : Fin 9), none)) ∉ leafPart := by
    simp only [leafPart, Finset.mem_image, not_exists, not_and]
    intro p _ h
    have hopt : some p.2 = none := congrArg (fun x : Vert => x.2.2) h
    cases hopt
  have hinj : Function.Injective (fun p : Fin 9 × Fin 8 => ((0 : Fin 2), (p.1, some p.2))) := by
    intro p₁ p₂ h
    have h2 := (Prod.mk.inj h).2
    exact Prod.ext (Prod.mk.inj h2).1 (Option.some.inj (Prod.mk.inj h2).2)
  have hcard : D.card = 65 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj,
      Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  refine ⟨D, ?_, ?_, hcard⟩
  · intro u hu v hv huv hadj
    have hu' : u ∈ D := Finset.mem_coe.mp hu
    have hv' : v ∈ D := Finset.mem_coe.mp hv
    rcases Finset.mem_insert.mp hu' with rfl | huL
    · rcases Finset.mem_insert.mp hv' with rfl | hvL
      · exact huv rfl
      · rcases Finset.mem_image.mp hvL with ⟨⟨j, l⟩, hjl, rfl⟩
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hjl).1).1
        rcases hadj with hne | ⟨_, hhalf⟩
        · exact hne rfl
        · exact hj0 hhalf.symm
    · rcases Finset.mem_image.mp huL with ⟨⟨i, l₁⟩, hil, rfl⟩
      rcases Finset.mem_insert.mp hv' with rfl | hvL
      · have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hil).1).1
        rcases hadj with hne | ⟨_, hhalf⟩
        · exact hne rfl
        · exact hi0 hhalf
      · rcases Finset.mem_image.mp hvL with ⟨⟨j, l₂⟩, _, rfl⟩
        rcases hadj with hne | ⟨_, hhalf⟩
        · exact hne rfl
        · exact hhalf
  · intro v
    rcases v with ⟨s, i, ov⟩
    by_cases hs : s = 0
    · subst hs
      cases ov with
      | none =>
        by_cases hi : i = 0
        · subst hi
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        · exact Or.inr ⟨(0, (0, none)), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
            Or.inr ⟨rfl, hi⟩⟩
      | some l =>
        by_cases hi : i = 0
        · subst hi
          exact Or.inr ⟨(0, (0, none)), Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
            Or.inr ⟨rfl, rfl⟩⟩
        · left
          refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_)
          refine Finset.mem_image.mpr ⟨(i, l), ?_, rfl⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩,
            Finset.mem_univ l⟩
    · exact Or.inr ⟨(0, (0, none)), Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Or.inl hs⟩

private lemma card_ge_65_of_isIndepDominating {D : Finset Vert}
    (hInd : counterG.IsIndepSet (D : Set Vert))
    (hDom : counterG.IsDominating (D : Set Vert)) :
    65 ≤ D.card := by
  have hne : D.Nonempty := by
    rcases hDom (0, (0, none)) with h | ⟨w, hw, _⟩
    · exact ⟨(0, (0, none)), Finset.mem_coe.mp h⟩
    · exact ⟨w, Finset.mem_coe.mp hw⟩
  rcases hne with ⟨u₀, hu₀⟩
  set s₀ := u₀.1
  have hsame : ∀ w ∈ D, w.1 = s₀ := by
    intro w hw
    by_contra hne_side
    have hneq : w ≠ u₀ := fun heq => hne_side (congrArg Prod.fst heq)
    exact hInd (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hu₀) hneq (Or.inl hne_side)
  by_cases hhub : ∃ i₀ : Fin 9, (s₀, (i₀, none)) ∈ D
  · rcases hhub with ⟨i₀, hi₀⟩
    let leafPart : Finset Vert :=
      ((Finset.univ.erase i₀) ×ˢ (Finset.univ : Finset (Fin 8))).image
        (fun p => (s₀, (p.1, some p.2)))
    let target : Finset Vert := insert (s₀, (i₀, none)) leafPart
    have hsub : target ⊆ D := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvL
      · exact hi₀
      · rcases Finset.mem_image.mp hvL with ⟨⟨j, l⟩, hjl, rfl⟩
        have hj : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_product.mp hjl).1).1
        rcases hDom (s₀, (j, some l)) with hmem | ⟨w, hw, hadj⟩
        · exact Finset.mem_coe.mp hmem
        · have hwD : w ∈ D := Finset.mem_coe.mp hw
          have hws : w.1 = s₀ := hsame w hwD
          rcases hadj with hne_side | ⟨_, hhalf⟩
          · exact (hne_side hws.symm).elim
          · rcases w with ⟨ws, wj, wov⟩
            cases wov with
            | some _ => exact False.elim hhalf
            | none =>
              have hwj : j = wj := hhalf
              have hw_eq : (ws, (wj, none)) = (s₀, (j, none)) :=
                Prod.ext hws (Prod.ext hwj.symm rfl)
              have hjD : (s₀, (j, none)) ∈ D := hw_eq ▸ hwD
              have hne_hub : ((s₀, (j, none)) : Vert) ≠ (s₀, (i₀, none)) := by
                intro heq
                exact hj (Prod.mk.inj (Prod.mk.inj heq).2).1
              have hadj_hub : counterG.Adj (s₀, (j, none)) (s₀, (i₀, none)) := Or.inr ⟨rfl, hj⟩
              exact (hInd (Finset.mem_coe.mpr hjD) (Finset.mem_coe.mpr hi₀) hne_hub hadj_hub).elim
    have hnotmem : (s₀, (i₀, none)) ∉ leafPart := by
      simp only [leafPart, Finset.mem_image, not_exists, not_and]
      intro p _ h
      have hopt : some p.2 = none := congrArg (fun x : Vert => x.2.2) h
      cases hopt
    have hinj : Function.Injective (fun p : Fin 9 × Fin 8 => (s₀, (p.1, some p.2))) := by
      intro p₁ p₂ h
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).1 (Option.some.inj (Prod.mk.inj h2).2)
    have hcard : target.card = 65 := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj,
        Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    exact hcard ▸ Finset.card_le_card hsub
  · have hnohub : ∀ i : Fin 9, (s₀, (i, none)) ∉ D := fun i hi => hhub ⟨i, hi⟩
    let allLeaves : Finset Vert :=
      ((Finset.univ : Finset (Fin 9)) ×ˢ (Finset.univ : Finset (Fin 8))).image
        (fun p => (s₀, (p.1, some p.2)))
    have hsub : allLeaves ⊆ D := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨j, l⟩, _, rfl⟩
      rcases hDom (s₀, (j, some l)) with hmem | ⟨w, hw, hadj⟩
      · exact Finset.mem_coe.mp hmem
      · have hwD : w ∈ D := Finset.mem_coe.mp hw
        have hws : w.1 = s₀ := hsame w hwD
        rcases hadj with hne_side | ⟨_, hhalf⟩
        · exact (hne_side hws.symm).elim
        · rcases w with ⟨ws, wj, wov⟩
          cases wov with
          | some _ => exact False.elim hhalf
          | none =>
            have hwj : j = wj := hhalf
            have hw_eq : (ws, (wj, none)) = (s₀, (j, none)) :=
              Prod.ext hws (Prod.ext hwj.symm rfl)
            exact (hnohub j (hw_eq ▸ hwD)).elim
    have hinj : Function.Injective (fun p : Fin 9 × Fin 8 => (s₀, (p.1, some p.2))) := by
      intro p₁ p₂ h
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).1 (Option.some.inj (Prod.mk.inj h2).2)
    have hcard : allLeaves.card = 72 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have h72 : 72 ≤ D.card := by
      rw [← hcard]
      exact Finset.card_le_card hsub
    exact le_trans (show 65 ≤ 72 from Nat.le_add_right 65 7) h72

private lemma sixtyfive_le_indepDominationNumber : 65 ≤ counterG.indepDominationNumber := by
  rw [SimpleGraph.indepDominationNumber]
  refine le_csInf ?_ ?_
  · obtain ⟨D, hD⟩ := exists_indepDominatingSet
    exact ⟨65, D, hD⟩
  · rintro n ⟨D, hInd, hDom, rfl⟩
    exact card_ge_65_of_isIndepDominating hInd hDom

end Counterexample

/--
WOWII Conjecture 422c is false: Zixuan He's 162-vertex complete join of two copies of $K_9$
with eight leaves attached to each clique vertex satisfies $A = \emptyset$, $\Delta(G) = 97$,
and $i(G) = 65 > 64 = 0 + 2 \lfloor 97 / 3 \rfloor$.
-/
theorem conjecture422c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α
      G.indepDominationNumber ≤
        (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3) := by
  intro h
  have hspec := h Vert counterG counterG_connected
    (by rw [card_vert]; exact Nat.lt_add_of_pos_right (Nat.succ_pos 158))
  dsimp only at hspec
  set A : Finset Vert :=
    Finset.univ.filter fun v => 2 * counterG.degree v ≤ Fintype.card Vert with hA_def
  have hA_empty : A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hle : 2 * counterG.degree v ≤ Fintype.card Vert := (Finset.mem_filter.mp hv).2
    have hge : 82 ≤ counterG.degree v := (degree_bounds v).1
    rw [card_vert] at hle
    have h164 : 164 ≤ 162 := le_trans (Nat.mul_le_mul_left 2 hge) hle
    exact Nat.not_succ_le_self 163 (Nat.le_trans h164 (Nat.le_succ 162))
  have hA_empty_set : (↑A : Set Vert) = ∅ := by
    rw [hA_empty, Finset.coe_empty]
  have hEmpty : IsEmpty (↑A : Set Vert) := by
    rw [hA_empty_set]
    infer_instance
  have hindep_zero : (counterG.induce (↑A : Set Vert)).indepNum = 0 :=
    @indepNum_empty _ hEmpty _
  have hmax_le : (counterG.induce (↑Aᶜ : Set Vert)).maxDegree ≤ 97 := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ 97 fun v => ?_
    exact (degree_induce_le counterG (↑Aᶜ : Set Vert) v).trans (degree_bounds v.1).2
  have hdiv_le : (counterG.induce (↑Aᶜ : Set Vert)).maxDegree / 3 ≤ 32 :=
    Nat.div_le_div_right hmax_le
  have hrhs_le :
      (counterG.induce (↑A : Set Vert)).indepNum +
        2 * ((counterG.induce (↑Aᶜ : Set Vert)).maxDegree / 3) ≤ 64 := by
    rw [hindep_zero, Nat.zero_add]
    exact Nat.mul_le_mul_left 2 hdiv_le
  have hcontra : 65 ≤ 64 := sixtyfive_le_indepDominationNumber.trans (hspec.trans hrhs_le)
  exact Nat.not_succ_le_self 64 hcontra

end WrittenOnTheWallII.GraphConjecture422c
