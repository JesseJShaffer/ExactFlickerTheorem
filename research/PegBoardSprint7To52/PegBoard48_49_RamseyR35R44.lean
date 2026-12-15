import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Peg Board Points #48 & #49 — Classical Ramsey Numbers `R(3, 5) = 14` and `R(4, 4) = 18`

Unconditional pure-discrete Lean 4.36 proofs matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`:
  - `SimpleGraph.graphRamsey`
  - `SimpleGraph.classicalRamsey`
- `FormalConjectures/Wikipedia/RamseyNumbers.lean`:
  - `RamseyNumbers.ramsey_number_three_five` (`R(3, 5) = 14`, Point #48)
  - `RamseyNumbers.ramsey_number_four_four` (`R(4, 4) = 18`, Point #49)

Proof overview:
1. Upper bounds follow from the general and parity-tight Ramsey recurrences:
   `R(3, 3) ≤ 6`, `R(3, 4) ≤ 4 + 6 - 1 = 9`, `R(3, 5) ≤ R(2, 5) + R(3, 4) = 5 + 9 = 14`,
   and `R(4, 4) ≤ R(3, 4) + R(4, 3) = 9 + 9 = 18`.
2. Lower bound `R(3, 5) > 13` uses the cubic-residue circulant graph `C_13(1, 5)` on
   `ZMod 13` (`u ~ v ↔ v - u ∈ {1, 5, 8, 12}`):
   - Shifting `v_0 ↦ 0` shows `0`'s neighbors `{1, 5, 8, 12}` are pairwise non-adjacent
     (triangle-free).
   - Shifting `v_0 ↦ 0` leaves 8 non-neighbors partitioned into the 5-cycle
     `A = {2, 3, 4, 9, 10}` (`α(A) ≤ 2`) and the path `B = {6, 7, 11}` (`7 - 6 - 11`).
     Any 4-independent set in `A ∪ B` must take `{7, 11}` from `B`, eliminating `{2, 3, 10}`
     from `A` and leaving only the edge `{4, 9}` (at most 1 vertex), a contradiction.
3. Lower bound `R(4, 4) > 17` uses the Paley graph `Paley(17)` on `ZMod 17`
   (`u ~ v ↔ v - u ∈ QR(17) = {1, 2, 4, 8, 9, 13, 15, 16}`):
   - Translation and scaling by the multiplicative subgroup `QR(17)` send any `K_4` edge
     `(v_0, v_1)` to `(0, 1)`. The common neighbors of `0` and `1` are `{2, 9, 16}`, which
     are pairwise non-adjacent, ruling out `K_4`.
   - Multiplication by the non-residue `3` gives a graph isomorphism `Paley(17)ᶜ ≅ Paley(17)`,
     ruling out 4-independent sets immediately.
-/

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace RamseyNumbers

open SimpleGraph

section RamseyCore

private def RamseyHolds (n k l : ℕ) : Prop :=
  ∀ C : SimpleGraph (Fin n),
    (completeGraph (Fin k)).IsContained C ∨ (completeGraph (Fin l)).IsContained Cᶜ

private lemma exists_finset_of_prop {α : Type*} [DecidableEq α]
    (S : Finset α) (P : α → Prop) :
    ∃ A : Finset α, A ⊆ S ∧ ∀ x ∈ S, x ∈ A ↔ P x := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s ha ih =>
    rcases ih with ⟨A, hAs, hA⟩
    rcases em (P a) with hPa | hPa
    · refine ⟨insert a A, Finset.insert_subset_insert a hAs, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact ⟨fun _ => hPa, fun _ => Finset.mem_insert_self _ A⟩
      · rw [Finset.mem_insert, hA x hxs]
        exact ⟨fun h => h.elim (fun heq => heq ▸ hPa) id, Or.inr⟩
    · refine ⟨A, hAs.trans (Finset.subset_insert a s), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact ⟨fun h => (ha (hAs h)).elim, fun h => (hPa h).elim⟩
      · exact hA x hxs

private lemma copy_complete_of_inj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (f : Fin k → V) (hinj : Function.Injective f)
    (hadj : ∀ i j : Fin k, i ≠ j → G.Adj (f i) (f j)) :
    (completeGraph (Fin k)).IsContained G :=
  ⟨{ toHom := ⟨f, fun {a b} hab => hadj a b hab⟩
     injective' := hinj }⟩

private lemma exists_inj_of_copy_complete {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : (completeGraph (Fin k)).IsContained G) :
    ∃ f : Fin k → V, Function.Injective f ∧ ∀ i j : Fin k, i ≠ j → G.Adj (f i) (f j) := by
  rcases h with ⟨φ⟩
  exact ⟨φ, φ.injective, fun i j hij => φ.toHom.map_rel hij⟩

private lemma copy_comap {U V : Type*} {G : SimpleGraph V} {k : ℕ}
    (e : U ↪ V) (h : (completeGraph (Fin k)).IsContained (G.comap e)) :
    (completeGraph (Fin k)).IsContained G := by
  rcases exists_inj_of_copy_complete h with ⟨f, hinj, hadj⟩
  exact copy_complete_of_inj (e ∘ f) (e.injective.comp hinj) (fun i j hij => hadj i j hij)

private lemma compl_comap_eq {U V : Type*} (G : SimpleGraph V) (e : U ↪ V) :
    (G.comap e)ᶜ = (Gᶜ).comap e := by
  ext u v
  simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj, ne_eq, e.injective.eq_iff]

private lemma ramseyHolds_mono {m n k l : ℕ} (hmn : m ≤ n) (hm : RamseyHolds m k l) :
    RamseyHolds n k l := by
  intro C
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  rcases hm (C.comap e) with hG | hGc
  · exact Or.inl (copy_comap e hG)
  · rw [compl_comap_eq] at hGc
    exact Or.inr (copy_comap e hGc)

private lemma ramseyHolds_symm {n k l : ℕ} (h : RamseyHolds n k l) :
    RamseyHolds n l k := by
  intro C
  rcases h Cᶜ with h1 | h2
  · exact Or.inr h1
  · rw [compl_compl] at h2
    exact Or.inl h2

private lemma ramseyHolds_two_left (l : ℕ) : RamseyHolds l 2 l := by
  intro C
  rcases em (∃ u v : Fin l, C.Adj u v) with ⟨u, v, huv⟩ | hno
  · left
    have hne : u ≠ v := C.ne_of_adj huv
    refine copy_complete_of_inj (fun i : Fin 2 => if i.val = 0 then u else v) ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa using huv
      · simpa using C.adj_symm huv
      · exact (hij rfl).elim
  · right
    refine copy_complete_of_inj id Function.injective_id ?_
    intro i j hij
    exact ⟨hij, fun hadj => hno ⟨i, j, hadj⟩⟩

private lemma ramseyHolds_two_right (k : ℕ) : RamseyHolds k k 2 :=
  ramseyHolds_symm (ramseyHolds_two_left k)

private lemma fin_emb_of_finset_card_ge {V : Type*} {S : Finset V} {m : ℕ}
    (hm : m ≤ S.card) :
    ∃ e : Fin m ↪ V, ∀ i : Fin m, e i ∈ S := by
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨⟨fun i => (eqv (Fin.castLE hm i)).val, ?_⟩, fun i => (eqv (Fin.castLE hm i)).property⟩
  intro i j hij
  have h1 : eqv (Fin.castLE hm i) = eqv (Fin.castLE hm j) := Subtype.ext hij
  have h2 : Fin.castLE hm i = Fin.castLE hm j := eqv.injective h1
  exact Fin.ext (by simpa using congrArg Fin.val h2)

private lemma extend_clique_with_vertex {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    (v : V) (S : Finset V) (hS : ∀ u ∈ S, G.Adj v u)
    (e : Fin m ↪ V) (he : ∀ i : Fin m, e i ∈ S)
    (hK : (completeGraph (Fin k)).IsContained (G.comap e)) :
    (completeGraph (Fin (k + 1))).IsContained G := by
  rcases exists_inj_of_copy_complete hK with ⟨f, hinj, hadj⟩
  let g : Fin (k + 1) → V := fun i =>
    if h : i.val < k then e (f ⟨i.val, h⟩) else v
  have hv_notin : ∀ j : Fin k, e (f j) ≠ v := fun j heq =>
    G.ne_of_adj (hS (e (f j)) (he (f j))) heq.symm
  refine copy_complete_of_inj g ?_ ?_
  · intro i j hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      have hf : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ := hinj (e.injective hij)
      exact Fin.ext (by simpa using congrArg Fin.val hf)
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      exact (hv_notin ⟨i.val, hi⟩ hij).elim
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      exact (hv_notin ⟨j.val, hj⟩ hij.symm).elim
    · have hik : i.val = k := le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)
      have hjk : j.val = k := le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj)
      exact Fin.ext (hik.trans hjk.symm)
  · intro i j hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [g, hi, hj, ↓reduceDIte]
      have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := by
        intro heq
        exact hij (Fin.ext (by simpa using congrArg Fin.val heq))
      exact hadj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne
    · simp only [g, hi, hj, ↓reduceDIte]
      exact G.adj_symm (hS (e (f ⟨i.val, hi⟩)) (he (f ⟨i.val, hi⟩)))
    · simp only [g, hi, hj, ↓reduceDIte]
      exact hS (e (f ⟨j.val, hj⟩)) (he (f ⟨j.val, hj⟩))
    · have hik : i.val = k := le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)
      have hjk : j.val = k := le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj)
      exact (hij (Fin.ext (hik.trans hjk.symm))).elim

private lemma split_neighbors {n : ℕ} (C : SimpleGraph (Fin n)) (v : Fin n) :
    ∃ R B : Finset (Fin n),
      (∀ u ∈ R, C.Adj v u) ∧
      (∀ u ∈ B, Cᶜ.Adj v u) ∧
      R.card + B.card = n - 1 := by
  let U : Finset (Fin n) := Finset.univ.erase v
  rcases exists_finset_of_prop U (fun u => C.Adj v u) with ⟨R, hRU, hR⟩
  let B : Finset (Fin n) := U \ R
  refine ⟨R, B, ?_, ?_, ?_⟩
  · intro u hu
    exact (hR u (hRU hu)).mp hu
  · intro u hu
    have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
    have huR : u ∉ R := (Finset.mem_sdiff.mp hu).2
    have hne : v ≠ u := (Finset.mem_erase.mp huU).1.symm
    have hnot : ¬ C.Adj v u := fun hadj => huR ((hR u huU).mpr hadj)
    exact ⟨hne, hnot⟩
  · have hsum : R.card + B.card = U.card := by
      have hdisj : Disjoint R B := disjoint_sdiff_self_right
      have hunion : R ∪ B = U := Finset.union_sdiff_of_subset hRU
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hU : U.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    exact hsum.trans hU

private lemma ramseyHolds_add {a b k l : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : RamseyHolds a k (l + 1)) (h2 : RamseyHolds b (k + 1) l) :
    RamseyHolds (a + b) (k + 1) (l + 1) := by
  intro C
  let v0 : Fin (a + b) := ⟨0, by linarith⟩
  rcases split_neighbors C v0 with ⟨R, B, hR, hB, hcard⟩
  rcases le_or_gt a R.card with haR | hRa
  · rcases fin_emb_of_finset_card_ge haR with ⟨e, he⟩
    rcases h1 (C.comap e) with hK | hKc
    · exact Or.inl (extend_clique_with_vertex v0 R hR e he hK)
    · rw [compl_comap_eq] at hKc
      exact Or.inr (copy_comap e hKc)
  · have hbB : b ≤ B.card := by
      have hRa' : R.card + 1 ≤ a := hRa
      have hcard' : R.card + B.card + 1 = a + b := by
        have hpos : 1 ≤ a + b := by linarith
        exact (congrArg (· + 1) hcard).trans (Nat.sub_add_cancel hpos)
      linarith
    rcases fin_emb_of_finset_card_ge hbB with ⟨e, he⟩
    rcases h2 (C.comap e) with hK | hKc
    · exact Or.inl (copy_comap e hK)
    · rw [compl_comap_eq] at hKc
      exact Or.inr (extend_clique_with_vertex v0 B hB e he hKc)

private lemma even_sum_adj_count {n : ℕ} (C : SimpleGraph (Fin n))
    (R : Fin n → Finset (Fin n)) (hR : ∀ v u, u ∈ R v ↔ C.Adj v u) :
    Even (∑ v : Fin n, (R v).card) := by
  rcases exists_finset_of_prop (Finset.univ : Finset (Fin n × Fin n))
      (fun p => C.Adj p.1 p.2) with ⟨E, _, hE⟩
  have hsum_eq : ∑ v : Fin n, (R v).card = E.card := by
    have hE_eq : E = Finset.univ.biUnion (fun v => (R v).image (fun u => (v, u))) := by
      ext ⟨v, u⟩
      simp only [hE (v, u) (Finset.mem_univ _), Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_image, true_and]
      constructor
      · intro hadj
        exact ⟨v, u, (hR v u).mpr hadj, rfl⟩
      · rintro ⟨v', u', hu', hpair⟩
        cases hpair
        exact (hR v u).mp hu'
    rw [hE_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      exact (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
    · intro v1 _ v2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨u2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  let Elt : Finset (Fin n × Fin n) := E.filter (fun p => p.1.val < p.2.val)
  let Egt : Finset (Fin n × Fin n) := E.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint Elt Egt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact Nat.lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : Elt ∪ Egt = E := by
    ext p
    simp only [Finset.mem_union, Elt, Egt, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hadj : C.Adj p.1 p.2 := (hE p (Finset.mem_univ _)).mp hp
      have hne : p.1.val ≠ p.2.val := fun h => C.ne_of_adj hadj (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hcard_eq : Egt.card = Elt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hlt⟩
      refine Finset.mem_filter.mpr ⟨?_, hlt⟩
      exact (hE (p.2, p.1) (Finset.mem_univ _)).mpr
        (C.adj_symm ((hE p (Finset.mem_univ _)).mp hpE))
    · intro p1 _ p2 _ heq
      exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqE, hlt⟩
      refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨?_, hlt⟩, rfl⟩
      exact (hE (q.2, q.1) (Finset.mem_univ _)).mpr
        (C.adj_symm ((hE q (Finset.mem_univ _)).mp hqE))
  refine ⟨Elt.card, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]

private lemma ramseyHolds_add_sub_one_of_even {p q k l : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h1 : RamseyHolds (2 * p) k (l + 1)) (h2 : RamseyHolds (2 * q) (k + 1) l) :
    RamseyHolds (2 * p + 2 * q - 1) (k + 1) (l + 1) := by
  set n := 2 * p + 2 * q - 1 with hn_def
  intro C
  have hn_pos : 1 ≤ n := by
    have : 2 * p + 2 * q - 1 + 1 = 2 * p + 2 * q := Nat.sub_add_cancel (by linarith)
    linarith
  have hn_sub : n - 1 = (2 * p - 1) + (2 * q - 1) := by
    have h1' : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel (by linarith)
    have h2' : 2 * q - 1 + 1 = 2 * q := Nat.sub_add_cancel (by linarith)
    have h3' : n + 1 = 2 * p + 2 * q := Nat.sub_add_cancel (by linarith)
    have h4' : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
    linarith
  let R : Fin n → Finset (Fin n) := fun v =>
    (exists_finset_of_prop (Finset.univ : Finset (Fin n)) (fun u => C.Adj v u)).choose
  have hR_spec : ∀ v u, u ∈ R v ↔ C.Adj v u := fun v u =>
    (exists_finset_of_prop (Finset.univ : Finset (Fin n)) (fun u => C.Adj v u)).choose_spec.2
      u (Finset.mem_univ u)
  let B : Fin n → Finset (Fin n) := fun v => (Finset.univ.erase v) \ R v
  have hR_sub : ∀ v, R v ⊆ Finset.univ.erase v := by
    intro v u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    exact (C.ne_of_adj ((hR_spec v u).mp hu)).symm
  have hB_spec : ∀ v u, u ∈ B v → Cᶜ.Adj v u := by
    intro v u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huE, huR⟩
    exact ⟨(Finset.mem_erase.mp huE).1.symm, fun hadj => huR ((hR_spec v u).mpr hadj)⟩
  have hRB_card : ∀ v, (R v).card + (B v).card = (2 * p - 1) + (2 * q - 1) := by
    intro v
    have hdisj : Disjoint (R v) (B v) := disjoint_sdiff_self_right
    have hunion : R v ∪ B v = Finset.univ.erase v := Finset.union_sdiff_of_subset (hR_sub v)
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, hn_sub]
  rcases em (∃ v : Fin n, 2 * p ≤ (R v).card) with ⟨v, hv⟩ | hnoR
  · rcases fin_emb_of_finset_card_ge hv with ⟨e, he⟩
    rcases h1 (C.comap e) with hK | hKc
    · exact Or.inl (extend_clique_with_vertex v (R v) (fun u hu => (hR_spec v u).mp hu) e he hK)
    · rw [compl_comap_eq] at hKc
      exact Or.inr (copy_comap e hKc)
  · rcases em (∃ v : Fin n, 2 * q ≤ (B v).card) with ⟨v, hv⟩ | hnoB
    · rcases fin_emb_of_finset_card_ge hv with ⟨e, he⟩
      rcases h2 (C.comap e) with hK | hKc
      · exact Or.inl (copy_comap e hK)
      · rw [compl_comap_eq] at hKc
        exact Or.inr (extend_clique_with_vertex v (B v) (hB_spec v) e he hKc)
    · exfalso
      have hdeg : ∀ v : Fin n, (R v).card = 2 * p - 1 := by
        intro v
        have hltR : (R v).card < 2 * p := lt_of_not_ge (fun h => hnoR ⟨v, h⟩)
        have hltB : (B v).card < 2 * q := lt_of_not_ge (fun h => hnoB ⟨v, h⟩)
        have h1' : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel (by linarith)
        have h2' : 2 * q - 1 + 1 = 2 * q := Nat.sub_add_cancel (by linarith)
        have hsum := hRB_card v
        linarith
      have heven : Even (∑ v : Fin n, (R v).card) := even_sum_adj_count C R hR_spec
      have hsum_val : ∑ v : Fin n, (R v).card = n * (2 * p - 1) := by
        simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hsum_val] at heven
      rcases heven with ⟨t, ht⟩
      have hodd_n : n = 2 * (p + q - 1) + 1 := by
        have h3' : n + 1 = 2 * p + 2 * q := Nat.sub_add_cancel (by linarith)
        have h4' : p + q - 1 + 1 = p + q := Nat.sub_add_cancel (by linarith)
        linarith
      have hodd_d : 2 * p - 1 = 2 * (p - 1) + 1 := by
        have h1' : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel (by linarith)
        have h2' : p - 1 + 1 = p := Nat.sub_add_cancel hp
        linarith
      rw [hodd_n, hodd_d] at ht
      set a := p + q - 1
      set b := p - 1
      have hmod : (2 * (2 * a * b + a + b) + 1) % 2 = (t + t) % 2 := by
        have hEq : 2 * (2 * a * b + a + b) + 1 = t + t := by linarith
        exact congrArg (· % 2) hEq
      have hlhs : (2 * (2 * a * b + a + b) + 1) % 2 = 1 := by
        rw [Nat.mul_add_mod]
      have hrhs : (t + t) % 2 = 0 := by
        have : t + t = 2 * t := by ring
        rw [this, Nat.mul_mod_right]
      linarith

private lemma classicalRamsey_eq_of_bounds {n k l : ℕ} (hn : 1 ≤ n)
    (hupper : RamseyHolds n k l) (hlower : ¬ RamseyHolds (n - 1) k l) :
    SimpleGraph.classicalRamsey k l = n := by
  change sInf { m : ℕ | RamseyHolds m k l } = n
  apply le_antisymm
  · exact Nat.sInf_le hupper
  · by_contra hlt
    have hlt' : sInf { m : ℕ | RamseyHolds m k l } < n := lt_of_not_ge hlt
    have hle : sInf { m : ℕ | RamseyHolds m k l } ≤ n - 1 := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      linarith
    have hmem : RamseyHolds (sInf { m : ℕ | RamseyHolds m k l }) k l :=
      Nat.sInf_mem (s := { m : ℕ | RamseyHolds m k l }) ⟨n, hupper⟩
    exact hlower (ramseyHolds_mono hle hmem)

private lemma ramseyHolds_6_3_3 : RamseyHolds 6 3 3 :=
  ramseyHolds_add (by norm_num) (by norm_num) (ramseyHolds_two_left 3) (ramseyHolds_two_right 3)

private lemma ramseyHolds_9_3_4 : RamseyHolds 9 3 4 :=
  ramseyHolds_add_sub_one_of_even (p := 2) (q := 3) (k := 2) (l := 3)
    (by norm_num) (by norm_num) (ramseyHolds_two_left 4) ramseyHolds_6_3_3

end RamseyCore

/-! ### Point #48: `R(3, 5) = 14` -/

section Ramsey35

private lemma ramseyHolds_14_3_5 : RamseyHolds 14 3 5 :=
  ramseyHolds_add (by norm_num) (by norm_num) (ramseyHolds_two_left 5) ramseyHolds_9_3_4

/-- Coercion `Fin 13 → ZMod 13` fixing the `CommRing` type. -/
private def toZ13 (x : Fin 13) : ZMod 13 := x

private lemma toZ13_inj : Function.Injective toZ13 := fun _ _ h => h

/-- Cubic-residue difference set `{1, 5, 8, 12}` in `ZMod 13`. -/
private def S13 (d : ZMod 13) : Prop :=
  d = 1 ∨ d = 5 ∨ d = 8 ∨ d = 12

private lemma S13_neg {d : ZMod 13} (h : S13 d) : S13 (-d) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

private lemma not_S13_zero : ¬ S13 0 := by
  rintro (h | h | h | h) <;> cases h

/-- Circulant graph `C_13(1, 5)` on `Fin 13`. -/
private def circ13 : SimpleGraph (Fin 13) where
  Adj u v := S13 (toZ13 v - toZ13 u)
  symm := ⟨fun u v h => by
    have hneg : toZ13 u - toZ13 v = -(toZ13 v - toZ13 u) := by ring
    rw [hneg]
    exact S13_neg h⟩
  loopless := ⟨fun u h => by
    have hsub : toZ13 u - toZ13 u = 0 := sub_self _
    rw [hsub] at h
    exact not_S13_zero h⟩

private lemma circ13_no_K3 : ¬ (completeGraph (Fin 3)).IsContained circ13 := by
  rintro h
  rcases exists_inj_of_copy_complete h with ⟨f, _, hadj⟩
  let g : Fin 3 → ZMod 13 := fun i => toZ13 (f i) - toZ13 (f 0)
  have hgadj : ∀ i j : Fin 3, i ≠ j → S13 (g j - g i) := by
    intro i j hij
    have heq : g j - g i = toZ13 (f j) - toZ13 (f i) := by
      dsimp [g]; ring
    rw [heq]
    exact hadj i j hij
  have hg0 : g 0 = 0 := sub_self _
  have h1 : S13 (g 1) := by
    have := hgadj 0 1 (by intro h; cases h)
    rwa [hg0, sub_zero] at this
  have h2 : S13 (g 2) := by
    have := hgadj 0 2 (by intro h; cases h)
    rwa [hg0, sub_zero] at this
  have h12 : S13 (g 2 - g 1) := hgadj 1 2 (by intro h; cases h)
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at h12 <;>
    rcases h12 with h12 | h12 | h12 | h12 <;> cases h12

private lemma zmod13_non_nb0 {x : ZMod 13} (hx0 : x ≠ 0) (hxS : ¬ S13 x) :
    x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by
  fin_cases x
  all_goals first
    | exact (hx0 rfl).elim
    | exact (hxS (Or.inl rfl)).elim
    | exact (hxS (Or.inr (Or.inl rfl))).elim
    | exact (hxS (Or.inr (Or.inr (Or.inl rfl)))).elim
    | exact (hxS (Or.inr (Or.inr (Or.inr rfl)))).elim
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private lemma card_inter_pair_le_one {S : Finset (ZMod 13)} {x y : ZMod 13}
    (hxy : ¬ (x ∈ S ∧ y ∈ S)) :
    (S ∩ ({x, y} : Finset (ZMod 13))).card ≤ 1 := by
  rcases em (x ∈ S) with hx | hx
  · have hy : y ∉ S := fun hy => hxy ⟨hx, hy⟩
    have hsub : S ∩ ({x, y} : Finset (ZMod 13)) ⊆ {x} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzS, hzpair⟩
      rcases Finset.mem_insert.mp hzpair with rfl | hzy
      · exact Finset.mem_singleton_self _
      · exact (hy (Finset.mem_singleton.mp hzy ▸ hzS)).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : S ∩ ({x, y} : Finset (ZMod 13)) ⊆ {y} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzS, hzpair⟩
      rcases Finset.mem_insert.mp hzpair with rfl | hzy
      · exact (hx hzS).elim
      · exact hzy
    exact (Finset.card_le_card hsub).trans (by simp)

private lemma circ13_no_I5 : ¬ (completeGraph (Fin 5)).IsContained circ13ᶜ := by
  rintro h
  rcases exists_inj_of_copy_complete h with ⟨f, hinj, hadj⟩
  let g : Fin 5 → ZMod 13 := fun i => toZ13 (f i) - toZ13 (f 0)
  have hginj : Function.Injective g := fun i j hij =>
    hinj (toZ13_inj (sub_left_injective hij))
  have hg0 : g 0 = 0 := sub_self _
  have hgnadj : ∀ i j : Fin 5, i ≠ j → ¬ S13 (g j - g i) := by
    intro i j hij
    have heq : g j - g i = toZ13 (f j) - toZ13 (f i) := by
      dsimp [g]; ring
    rw [heq]
    exact (hadj i j hij).2
  let S : Finset (ZMod 13) := Finset.univ.image (fun i : Fin 4 => g i.succ)
  have hScard : S.card = 4 := by
    have hinj' : Function.Injective (fun i : Fin 4 => g i.succ) :=
      fun i j hij => Fin.succ_injective _ (hginj hij)
    rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin]
  have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ S13 (y - x) := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rcases em (i = j) with rfl | hij
    · rw [sub_self]; exact not_S13_zero
    · exact hgnadj i.succ j.succ (fun heq => hij (Fin.succ_injective _ heq))
  let A : Finset (ZMod 13) := {2, 3, 4, 9, 10}
  let B : Finset (ZMod 13) := {6, 7, 11}
  have hS_sub : S ⊆ A ∪ B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    have hne : g i.succ ≠ 0 := by
      rw [← hg0]
      exact fun heq => Fin.succ_ne_zero i (hginj heq)
    have hna : ¬ S13 (g i.succ) := by
      have := hgnadj 0 i.succ (Fin.succ_ne_zero i).symm
      rwa [hg0, sub_zero] at this
    have hcases := zmod13_non_nb0 hne hna
    rcases hcases with heq | heq | heq | heq | heq | heq | heq | heq <;>
      rw [heq] <;> simp [A, B]
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have hA : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 9 ∨ x = 10 := by simpa [A] using hxA
    have hB : x = 6 ∨ x = 7 ∨ x = 11 := by simpa [B] using hxB
    rcases hA with rfl | rfl | rfl | rfl | rfl <;>
      rcases hB with h | h | h <;> cases h
  have hsum : (S ∩ A).card + (S ∩ B).card = 4 := by
    have hdisj : Disjoint (S ∩ A) (S ∩ B) := hAB_disj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : (S ∩ A) ∪ (S ∩ B) = S := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS_sub]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have h_not_pair : ∀ x y : ZMod 13, S13 (y - x) → ¬ (x ∈ S ∧ y ∈ S) :=
    fun x y hxy ⟨hx, hy⟩ => hS_indep x hx y hy hxy
  have h67 : ¬ ((6 : ZMod 13) ∈ S ∧ (7 : ZMod 13) ∈ S) := h_not_pair 6 7 (Or.inl rfl)
  have h611 : ¬ ((6 : ZMod 13) ∈ S ∧ (11 : ZMod 13) ∈ S) := h_not_pair 6 11 (Or.inr (Or.inl rfl))
  have h23 : ¬ ((2 : ZMod 13) ∈ S ∧ (3 : ZMod 13) ∈ S) := h_not_pair 2 3 (Or.inl rfl)
  have h34 : ¬ ((3 : ZMod 13) ∈ S ∧ (4 : ZMod 13) ∈ S) := h_not_pair 3 4 (Or.inl rfl)
  have h49 : ¬ ((4 : ZMod 13) ∈ S ∧ (9 : ZMod 13) ∈ S) := h_not_pair 4 9 (Or.inr (Or.inl rfl))
  have h910 : ¬ ((9 : ZMod 13) ∈ S ∧ (10 : ZMod 13) ∈ S) := h_not_pair 9 10 (Or.inl rfl)
  have h210 : ¬ ((2 : ZMod 13) ∈ S ∧ (10 : ZMod 13) ∈ S) := h_not_pair 2 10 (Or.inr (Or.inr (Or.inl rfl)))
  have h72 : ¬ ((2 : ZMod 13) ∈ S ∧ (7 : ZMod 13) ∈ S) := h_not_pair 2 7 (Or.inr (Or.inl rfl))
  have h311 : ¬ ((3 : ZMod 13) ∈ S ∧ (11 : ZMod 13) ∈ S) := h_not_pair 3 11 (Or.inr (Or.inr (Or.inl rfl)))
  have h1011 : ¬ ((10 : ZMod 13) ∈ S ∧ (11 : ZMod 13) ∈ S) := h_not_pair 10 11 (Or.inl rfl)
  have hA_le : (S ∩ A).card ≤ 2 := by
    rcases em ((2 : ZMod 13) ∈ S) with h2 | h2
    · have h3 : (3 : ZMod 13) ∉ S := fun h => h23 ⟨h2, h⟩
      have h10 : (10 : ZMod 13) ∉ S := fun h => h210 ⟨h2, h⟩
      have hsub : S ∩ A ⊆ insert 2 (S ∩ ({4, 9} : Finset (ZMod 13))) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzS, hzA⟩
        have hz_cases : z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 9 ∨ z = 10 := by
          simpa [A] using hzA
        rcases hz_cases with rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact (h3 hzS).elim
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hzS, by simp⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hzS, by simp⟩)
        · exact (h10 hzS).elim
      have hle1 : (S ∩ ({4, 9} : Finset (ZMod 13))).card ≤ 1 := card_inter_pair_le_one h49
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by linarith))
    · have hsub : S ∩ A ⊆ (S ∩ ({3, 4} : Finset (ZMod 13))) ∪ (S ∩ ({9, 10} : Finset (ZMod 13))) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzS, hzA⟩
        have hz_cases : z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 9 ∨ z = 10 := by
          simpa [A] using hzA
        rcases hz_cases with rfl | rfl | rfl | rfl | rfl
        · exact (h2 hzS).elim
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzS, by simp⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzS, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzS, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzS, by simp⟩)
      have h1 := card_inter_pair_le_one h34
      have h2' := card_inter_pair_le_one h910
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by linarith))
  have h6_imp : (6 : ZMod 13) ∈ S → (S ∩ B).card ≤ 1 := by
    intro h6
    have hsub : S ∩ B ⊆ {6} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzS, hzB⟩
      have hz_cases : z = 6 ∨ z = 7 ∨ z = 11 := by simpa [B] using hzB
      rcases hz_cases with rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact (h67 ⟨h6, hzS⟩).elim
      · exact (h611 ⟨h6, hzS⟩).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  have hnot6_sub : (6 : ZMod 13) ∉ S → S ∩ B ⊆ ({7, 11} : Finset (ZMod 13)) := by
    intro h6 z hz
    rcases Finset.mem_inter.mp hz with ⟨hzS, hzB⟩
    have hz_cases : z = 6 ∨ z = 7 ∨ z = 11 := by simpa [B] using hzB
    rcases hz_cases with rfl | rfl | rfl
    · exact (h6 hzS).elim
    · simp
    · simp
  have hB_le : (S ∩ B).card ≤ 2 := by
    rcases em ((6 : ZMod 13) ∈ S) with h6 | h6
    · exact (h6_imp h6).trans (by norm_num)
    · exact (Finset.card_le_card (hnot6_sub h6)).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hA_eq : (S ∩ A).card = 2 := by linarith
  have hB_eq : (S ∩ B).card = 2 := by linarith
  have h6_notin : (6 : ZMod 13) ∉ S := fun h6 => by have := h6_imp h6; linarith
  have h711_card : ({7, 11} : Finset (ZMod 13)).card = 2 := by
    rw [Finset.card_pair]; intro heq; cases heq
  have hSB_eq : S ∩ B = ({7, 11} : Finset (ZMod 13)) :=
    Finset.eq_of_subset_of_card_le (hnot6_sub h6_notin) (by linarith)
  have h7S : (7 : ZMod 13) ∈ S := by
    have h7B : (7 : ZMod 13) ∈ S ∩ B := by rw [hSB_eq]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_inter.mp h7B).1
  have h11S : (11 : ZMod 13) ∈ S := by
    have h11B : (11 : ZMod 13) ∈ S ∩ B := by
      rw [hSB_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_inter.mp h11B).1
  have hSA_sub : S ∩ A ⊆ S ∩ ({4, 9} : Finset (ZMod 13)) := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzS, hzA⟩
    have hz_cases : z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 9 ∨ z = 10 := by simpa [A] using hzA
    rcases hz_cases with rfl | rfl | rfl | rfl | rfl
    · exact (h72 ⟨hzS, h7S⟩).elim
    · exact (h311 ⟨hzS, h11S⟩).elim
    · exact Finset.mem_inter.mpr ⟨hzS, by simp⟩
    · exact Finset.mem_inter.mpr ⟨hzS, by simp⟩
    · exact (h1011 ⟨hzS, h11S⟩).elim
  have hSA_le1 : (S ∩ A).card ≤ 1 :=
    (Finset.card_le_card hSA_sub).trans (card_inter_pair_le_one h49)
  linarith

private lemma not_ramseyHolds_13_3_5 : ¬ RamseyHolds 13 3 5 := by
  intro h
  rcases h circ13 with h1 | h2
  · exact circ13_no_K3 h1
  · exact circ13_no_I5 h2

end Ramsey35

/-- $R(3,5) = 14$. -/
theorem ramsey_number_three_five : SimpleGraph.classicalRamsey 3 5 = 14 :=
  classicalRamsey_eq_of_bounds (by norm_num) ramseyHolds_14_3_5 not_ramseyHolds_13_3_5

/-! ### Point #49: `R(4, 4) = 18` -/

section Ramsey44

private lemma ramseyHolds_18_4_4 : RamseyHolds 18 4 4 :=
  ramseyHolds_add (by norm_num) (by norm_num) ramseyHolds_9_3_4 (ramseyHolds_symm ramseyHolds_9_3_4)

/-- Coercions between `Fin 17` and `ZMod 17` fixing the `CommRing` type. -/
private def toZ17 (x : Fin 17) : ZMod 17 := x
private def ofZ17 (x : ZMod 17) : Fin 17 := x

private lemma toZ17_inj : Function.Injective toZ17 := fun _ _ h => h

/-- Boolean indicator for nonzero quadratic residues `QR(17) = {1, 2, 4, 8, 9, 13, 15, 16}`. -/
private def isQR17 (d : ZMod 17) : Bool :=
  let v := d.val
  v == 1 || v == 2 || v == 4 || v == 8 || v == 9 || v == 13 || v == 15 || v == 16

/-- Nonzero quadratic residues `QR(17)` in `ZMod 17`. -/
private def QR17 (d : ZMod 17) : Prop := isQR17 d = true

private lemma qr17_neg {d : ZMod 17} (h : QR17 d) : QR17 (-d) := by
  fin_cases d <;> exact h

private lemma not_qr17_zero : ¬ QR17 0 := by
  intro h; cases h

private lemma qr17_mul_two (d : ZMod 17) : QR17 (2 * d) ↔ QR17 d := by
  fin_cases d <;> rfl

private lemma qr17_mul_pow_two (k : ℕ) (d : ZMod 17) : QR17 ((2 : ZMod 17) ^ k * d) ↔ QR17 d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, qr17_mul_two, ih]

private lemma qr17_exists_inv_scaler {a : ZMod 17} (ha : QR17 a) :
    ∃ b : ZMod 17, b * a = 1 ∧ ∀ d : ZMod 17, QR17 (b * d) ↔ QR17 d := by
  have hk : ∃ k : ℕ, (2 : ZMod 17) ^ k * a = 1 := by
    fin_cases a
    all_goals first | (cases ha; done) | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
      exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
  rcases hk with ⟨k, hk⟩
  exact ⟨(2 : ZMod 17) ^ k, hk, qr17_mul_pow_two k⟩

private lemma qr17_mul_three {d : ZMod 17} (hd : d ≠ 0) : QR17 (3 * d) ↔ ¬ QR17 d := by
  fin_cases d
  · exact (hd rfl).elim
  all_goals
    first
    | exact ⟨fun h => (by cases h), fun h => (h rfl).elim⟩
    | exact ⟨fun _ h => (by cases h), fun _ => rfl⟩

private lemma qr17_common_nb01 {x : ZMod 17} (h0 : QR17 x) (h1 : QR17 (x - 1)) :
    x = 2 ∨ x = 9 ∨ x = 16 := by
  fin_cases x
  all_goals first | (cases h0; done) | (cases h1; done) |
    exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- The Paley graph `Paley(17)` on `Fin 17`. -/
private def paley17 : SimpleGraph (Fin 17) where
  Adj u v := QR17 (toZ17 v - toZ17 u)
  symm := ⟨fun u v h => by
    have hneg : toZ17 u - toZ17 v = -(toZ17 v - toZ17 u) := by ring
    rw [hneg]
    exact qr17_neg h⟩
  loopless := ⟨fun u h => by
    have hsub : toZ17 u - toZ17 u = 0 := sub_self _
    rw [hsub] at h
    exact not_qr17_zero h⟩

private lemma paley17_no_K4 : ¬ (completeGraph (Fin 4)).IsContained paley17 := by
  rintro h
  rcases exists_inj_of_copy_complete h with ⟨f, _, hadj⟩
  let g : Fin 4 → ZMod 17 := fun i => toZ17 (f i) - toZ17 (f 0)
  have hg1 : QR17 (g 1) := hadj 0 1 (by intro h; cases h)
  rcases qr17_exists_inv_scaler hg1 with ⟨b, hba, hb_pres⟩
  let q : Fin 4 → ZMod 17 := fun i => b * g i
  have hq0 : q 0 = 0 := by simp only [q, g, sub_self, mul_zero]
  have hq1 : q 1 = 1 := hba
  have hqadj : ∀ i j : Fin 4, i ≠ j → QR17 (q j - q i) := by
    intro i j hij
    have heq : q j - q i = b * (toZ17 (f j) - toZ17 (f i)) := by
      dsimp [q, g]; ring
    rw [heq, hb_pres]
    exact hadj i j hij
  have h2_0 : QR17 (q 2) := by
    have := hqadj 0 2 (by intro h; cases h)
    rwa [hq0, sub_zero] at this
  have h2_1 : QR17 (q 2 - 1) := by
    have := hqadj 1 2 (by intro h; cases h)
    rwa [hq1] at this
  have h3_0 : QR17 (q 3) := by
    have := hqadj 0 3 (by intro h; cases h)
    rwa [hq0, sub_zero] at this
  have h3_1 : QR17 (q 3 - 1) := by
    have := hqadj 1 3 (by intro h; cases h)
    rwa [hq1] at this
  have h23 : QR17 (q 3 - q 2) := hqadj 2 3 (by intro h; cases h)
  have h2_mem := qr17_common_nb01 h2_0 h2_1
  have h3_mem := qr17_common_nb01 h3_0 h3_1
  rcases h2_mem with h2 | h2 | h2 <;> rcases h3_mem with h3 | h3 | h3 <;>
    rw [h2, h3] at h23 <;> cases h23

private lemma paley17_no_I4 : ¬ (completeGraph (Fin 4)).IsContained paley17ᶜ := by
  rintro h
  rcases exists_inj_of_copy_complete h with ⟨f, hinj, hadj⟩
  let g : Fin 4 → Fin 17 := fun i => ofZ17 ((3 : ZMod 17) * toZ17 (f i))
  have hto_g : ∀ i, toZ17 (g i) = (3 : ZMod 17) * toZ17 (f i) := fun _ => rfl
  have hginj : Function.Injective g := by
    intro i j hij
    have hmul : (6 : ZMod 17) * ((3 : ZMod 17) * toZ17 (f i)) =
        (6 : ZMod 17) * ((3 : ZMod 17) * toZ17 (f j)) :=
      congrArg ((6 : ZMod 17) * ·) (congrArg toZ17 hij)
    have h63 : (6 : ZMod 17) * 3 = 1 := rfl
    have hfi : toZ17 (f i) = toZ17 (f j) := by
      calc toZ17 (f i) = 1 * toZ17 (f i) := (one_mul _).symm
        _ = ((6 : ZMod 17) * 3) * toZ17 (f i) := by rw [h63]
        _ = (6 : ZMod 17) * ((3 : ZMod 17) * toZ17 (f i)) := by ring
        _ = (6 : ZMod 17) * ((3 : ZMod 17) * toZ17 (f j)) := hmul
        _ = ((6 : ZMod 17) * 3) * toZ17 (f j) := by ring
        _ = 1 * toZ17 (f j) := by rw [h63]
        _ = toZ17 (f j) := one_mul _
    exact hinj (toZ17_inj hfi)
  have hgadj : ∀ i j : Fin 4, i ≠ j → paley17.Adj (g i) (g j) := by
    intro i j hij
    rcases hadj i j hij with ⟨hne, hna⟩
    have hdiff_ne : toZ17 (f j) - toZ17 (f i) ≠ 0 :=
      sub_ne_zero.mpr (fun heq => hne (toZ17_inj heq.symm))
    have heq : toZ17 (g j) - toZ17 (g i) = (3 : ZMod 17) * (toZ17 (f j) - toZ17 (f i)) := by
      rw [hto_g j, hto_g i]; ring
    change QR17 (toZ17 (g j) - toZ17 (g i))
    rw [heq]
    exact (qr17_mul_three hdiff_ne).mpr hna
  exact paley17_no_K4 (copy_complete_of_inj g hginj hgadj)

private lemma not_ramseyHolds_17_4_4 : ¬ RamseyHolds 17 4 4 := by
  intro h
  rcases h paley17 with h1 | h2
  · exact paley17_no_K4 h1
  · exact paley17_no_I4 h2

end Ramsey44

/-- The diagonal Ramsey number $R(4,4) = 18$. -/
theorem ramsey_number_four_four : SimpleGraph.classicalRamsey 4 4 = 18 :=
  classicalRamsey_eq_of_bounds (by norm_num) ramseyHolds_18_4_4 not_ramseyHolds_17_4_4

end RamseyNumbers
