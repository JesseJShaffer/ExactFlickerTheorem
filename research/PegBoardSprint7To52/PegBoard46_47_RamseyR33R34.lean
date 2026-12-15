import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Peg Board Points #46 & #47 — Classical Ramsey Numbers `R(3, 3) = 6` and `R(3, 4) = 9`

Unconditional pure-discrete Lean 4.36 proofs matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`:
  - `SimpleGraph.graphRamsey`
  - `SimpleGraph.classicalRamsey`
- `FormalConjectures/Wikipedia/RamseyNumbers.lean`:
  - `RamseyNumbers.IsGraphRamsey`
  - `RamseyNumbers.ramsey_number_three_three` (`R(3, 3) = 6`, Point #46)
  - `RamseyNumbers.ramsey_number_three_four` (`R(3, 4) = 9`, Point #47)

Proof overview:
1. Establish the general Ramsey recurrence (`ramseyHolds_add`) and the parity-tight
   handshaking recurrence (`ramseyHolds_add_sub_one_of_even`) using finite-set partitions
   built directly via `Finset.induction_on` (zero non-constructive typeclass instances).
2. `R(3, 3) ≤ 6` follows from `R(2, 3) ≤ 3` and `R(3, 2) ≤ 3`; `R(3, 3) > 5` is witnessed
   by the 5-cycle `C_5` on `Fin 5` (differences `{1, 4} mod 5`), where vertex-transitivity
   reduces triangle-freeness and 3-independence-freeness to checking pairs in `{1, 4}` and
   `{2, 3}`.
3. `R(3, 4) ≤ 9` follows from `ramseyHolds_add_sub_one_of_even` applied to `R(2, 4) ≤ 4`
   and `R(3, 3) ≤ 6` (`4 + 6 - 1 = 9`); `R(3, 4) > 8` is witnessed by the circulant graph
   `C_8(1, 4)` on `Fin 8` (differences `{1, 4, 7} mod 8`), where shifting `v_0` to `0` leaves
   the 3 pairwise non-adjacent neighbors `{1, 4, 7}` (triangle-free) and 4 non-neighbors
   `{2, 3, 5, 6}` covered by the 2-edge matching `{2, 3}` and `{5, 6}` (no 4-independent set).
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

/--
`IsGraphRamsey n k l` means that for every simple graph `G` on `n` vertices, either
`G` contains a clique of size `k`, or the complement graph `Gᶜ` contains a clique of size `l`.
-/
def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

section RamseyCore

/-- Direct containment formulation matching `SimpleGraph.classicalRamsey`. -/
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

/-- General Ramsey recurrence: `R(k + 1, l + 1) ≤ a + b` from `R(k, l + 1) ≤ a` and `R(k + 1, l) ≤ b`. -/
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

/-- Handshaking parity: the sum of degrees of any graph on `Fin n` is even. -/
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

/-- Parity-tight Ramsey recurrence: when both bounds `2 * p` and `2 * q` are even,
`R(k + 1, l + 1) ≤ 2 * p + 2 * q - 1`. -/
private lemma ramseyHolds_add_sub_one_of_even {p q k l : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h1 : RamseyHolds (2 * p) k (l + 1)) (h2 : RamseyHolds (2 * q) (k + 1) l) :
    RamseyHolds (2 * p + 2 * q - 1) (k + 1) (l + 1) := by
  set n := 2 * p + 2 * q - 1 with hn_def
  intro C
  have hn_pos : 1 ≤ n := by
    have : 4 ≤ 2 * p + 2 * q := by linarith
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

end RamseyCore

/-! ### Point #46: `R(3, 3) = 6` -/

section Ramsey33

private lemma ramseyHolds_6_3_3 : RamseyHolds 6 3 3 :=
  ramseyHolds_add (by norm_num) (by norm_num) (ramseyHolds_two_left 3) (ramseyHolds_two_right 3)

/-- The 5-cycle `C_5` on `Fin 5`: `u ~ v ↔ (v - u) mod 5 ∈ {1, 4}`. -/
private def cycle5 : SimpleGraph (Fin 5) where
  Adj u v := (v.val + 5 - u.val) % 5 = 1 ∨ (v.val + 5 - u.val) % 5 = 4
  symm := ⟨fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h => by
    fin_cases u <;> simp_all⟩

private lemma cycle5_shift (u v w : Fin 5) :
    cycle5.Adj u v ↔ cycle5.Adj ⟨(u.val + 5 - w.val) % 5, Nat.mod_lt _ (by norm_num)⟩
      ⟨(v.val + 5 - w.val) % 5, Nat.mod_lt _ (by norm_num)⟩ := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [cycle5]

private lemma cycle5_no_K3 : ¬ (completeGraph (Fin 3)).IsContained cycle5 := by
  rintro h
  rcases exists_inj_of_copy_complete h with ⟨f, hinj, hadj⟩
  let g : Fin 3 → Fin 5 := fun i =>
    ⟨((f i).val + 5 - (f 0).val) % 5, Nat.mod_lt _ (by norm_num)⟩
  have hg0 : g 0 = 0 := by
    apply Fin.ext
    change ((f 0).val + 5 - (f 0).val) % 5 = 0
    have : (f 0).val + 5 - (f 0).val = 5 := Nat.add_sub_cancel_left (f 0).val 5
    rw [this]
  have hgadj : ∀ i j : Fin 3, i ≠ j → cycle5.Adj (g i) (g j) := fun i j hij =>
    (cycle5_shift (f i) (f j) (f 0)).mp (hadj i j hij)
  have h01 : cycle5.Adj 0 (g 1) := hg0 ▸ hgadj 0 1 (by intro h; cases h)
  have h02 : cycle5.Adj 0 (g 2) := hg0 ▸ hgadj 0 2 (by intro h; cases h)
  have h12 : cycle5.Adj (g 1) (g 2) := hgadj 1 2 (by intro h; cases h)
  have h1_mem : g 1 = 1 ∨ g 1 = 4 := by
    generalize g 1 = x at h01
    fin_cases x <;> simp [cycle5] at h01 ⊢
  have h2_mem : g 2 = 1 ∨ g 2 = 4 := by
    generalize g 2 = x at h02
    fin_cases x <;> simp [cycle5] at h02 ⊢
  rcases h1_mem with h1 | h1 <;> rcases h2_mem with h2 | h2 <;>
    rw [h1, h2] at h12 <;> simp [cycle5] at h12

private lemma cycle5_no_I3 : ¬ (completeGraph (Fin 3)).IsContained cycle5ᶜ := by
  rintro h
  rcases exists_inj_of_copy_complete h with ⟨f, hinj, hadj⟩
  let g : Fin 3 → Fin 5 := fun i =>
    ⟨((f i).val + 5 - (f 0).val) % 5, Nat.mod_lt _ (by norm_num)⟩
  have hg0 : g 0 = 0 := by
    apply Fin.ext
    change ((f 0).val + 5 - (f 0).val) % 5 = 0
    have : (f 0).val + 5 - (f 0).val = 5 := Nat.add_sub_cancel_left (f 0).val 5
    rw [this]
  have hgnadj : ∀ i j : Fin 3, i ≠ j → g i ≠ g j ∧ ¬ cycle5.Adj (g i) (g j) := by
    intro i j hij
    rcases hadj i j hij with ⟨hne, hna⟩
    refine ⟨?_, fun ha => hna ((cycle5_shift (f i) (f j) (f 0)).mpr ha)⟩
    intro heq
    apply hne
    have hval : ((f i).val + 5 - (f 0).val) % 5 = ((f j).val + 5 - (f 0).val) % 5 :=
      congrArg Fin.val heq
    have hf0 := (f 0).isLt
    have hfi := (f i).isLt
    have hfj := (f j).isLt
    generalize f 0 = x0 at hval hf0
    generalize f i = xi at hval hfi
    generalize f j = xj at hval hfj
    fin_cases x0 <;> fin_cases xi <;> fin_cases xj <;> simp_all
  have h01 := hgnadj 0 1 (by intro h; cases h)
  have h02 := hgnadj 0 2 (by intro h; cases h)
  have h12 := hgnadj 1 2 (by intro h; cases h)
  rw [hg0] at h01 h02
  have h1_mem : g 1 = 2 ∨ g 1 = 3 := by
    generalize g 1 = x at h01
    fin_cases x <;> simp [cycle5] at h01 ⊢
  have h2_mem : g 2 = 2 ∨ g 2 = 3 := by
    generalize g 2 = x at h02
    fin_cases x <;> simp [cycle5] at h02 ⊢
  rcases h1_mem with h1 | h1 <;> rcases h2_mem with h2 | h2 <;>
    rw [h1, h2] at h12 <;> simp [cycle5] at h12

private lemma not_ramseyHolds_5_3_3 : ¬ RamseyHolds 5 3 3 := by
  intro h
  rcases h cycle5 with h1 | h2
  · exact cycle5_no_K3 h1
  · exact cycle5_no_I3 h2

end Ramsey33

/-- $R(3,3) = 6$. -/
theorem ramsey_number_three_three : SimpleGraph.classicalRamsey 3 3 = 6 :=
  classicalRamsey_eq_of_bounds (by norm_num) ramseyHolds_6_3_3 not_ramseyHolds_5_3_3

/-! ### Point #47: `R(3, 4) = 9` -/

section Ramsey34

private lemma ramseyHolds_9_3_4 : RamseyHolds 9 3 4 := by
  have h := ramseyHolds_add_sub_one_of_even (p := 2) (q := 3) (k := 2) (l := 3)
    (by norm_num) (by norm_num) (ramseyHolds_two_left 4) ramseyHolds_6_3_3
  exact h

/-- Circulant graph `C_8(1, 4)` on `Fin 8`: `u ~ v ↔ (v - u) mod 8 ∈ {1, 4, 7}`. -/
private def circ8 : SimpleGraph (Fin 8) where
  Adj u v :=
    let d := (v.val + 8 - u.val) % 8
    d = 1 ∨ d = 4 ∨ d = 7
  symm := ⟨fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h => by
    fin_cases u <;> simp_all⟩

private lemma circ8_shift_adj (u v w : Fin 8) :
    circ8.Adj u v ↔
      circ8.Adj ⟨(u.val + 8 - w.val) % 8, Nat.mod_lt _ (by norm_num)⟩
        ⟨(v.val + 8 - w.val) % 8, Nat.mod_lt _ (by norm_num)⟩ := by
  have hdiff :
      (((v.val + 8 - w.val) % 8) + 8 - ((u.val + 8 - w.val) % 8)) % 8 =
      (v.val + 8 - u.val) % 8 := by
    have hu := u.isLt
    have hv := v.isLt
    have hw := w.isLt
    fin_cases u <;> fin_cases v <;> fin_cases w <;> rfl
  simp only [circ8, hdiff]

private lemma circ8_shift_inj (w : Fin 8) :
    Function.Injective (fun u : Fin 8 =>
      (⟨(u.val + 8 - w.val) % 8, Nat.mod_lt _ (by norm_num)⟩ : Fin 8)) := by
  intro u v h
  have hval : (u.val + 8 - w.val) % 8 = (v.val + 8 - w.val) % 8 := congrArg Fin.val h
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

private lemma circ8_no_K3 : ¬ (completeGraph (Fin 3)).IsContained circ8 := by
  rintro h
  rcases exists_inj_of_copy_complete h with ⟨f, _, hadj⟩
  let g : Fin 3 → Fin 8 := fun i =>
    ⟨((f i).val + 8 - (f 0).val) % 8, Nat.mod_lt _ (by norm_num)⟩
  have hg0 : g 0 = 0 := by
    apply Fin.ext
    change ((f 0).val + 8 - (f 0).val) % 8 = 0
    rw [Nat.add_sub_cancel_left]
  have hgadj : ∀ i j : Fin 3, i ≠ j → circ8.Adj (g i) (g j) := fun i j hij =>
    (circ8_shift_adj (f i) (f j) (f 0)).mp (hadj i j hij)
  have h01 : circ8.Adj 0 (g 1) := hg0 ▸ hgadj 0 1 (by intro h; cases h)
  have h02 : circ8.Adj 0 (g 2) := hg0 ▸ hgadj 0 2 (by intro h; cases h)
  have h12 : circ8.Adj (g 1) (g 2) := hgadj 1 2 (by intro h; cases h)
  have h1_mem : g 1 = 1 ∨ g 1 = 4 ∨ g 1 = 7 := by
    generalize g 1 = x at h01
    fin_cases x <;> simp [circ8] at h01 ⊢
  have h2_mem : g 2 = 1 ∨ g 2 = 4 ∨ g 2 = 7 := by
    generalize g 2 = x at h02
    fin_cases x <;> simp [circ8] at h02 ⊢
  rcases h1_mem with h1 | h1 | h1 <;> rcases h2_mem with h2 | h2 | h2 <;>
    rw [h1, h2] at h12 <;> simp [circ8] at h12

/-- Bucket map pairing the 4 non-neighbors `{2, 3, 5, 6}` of `0` in `C_8(1, 4)`
into two edges `{2, 3}` (bucket `0`) and `{5, 6}` (bucket `1`). -/
private def circ8Bucket (x : Fin 8) : Fin 2 :=
  if x.val ≤ 3 then 0 else 1

private lemma circ8_same_bucket_adj {x y : Fin 8}
    (hx : x ≠ 0 ∧ ¬ circ8.Adj 0 x) (hy : y ≠ 0 ∧ ¬ circ8.Adj 0 y)
    (hne : x ≠ y) (hb : circ8Bucket x = circ8Bucket y) :
    circ8.Adj x y := by
  have hx_mem : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 := by
    fin_cases x <;> simp [circ8] at hx ⊢
  have hy_mem : y = 2 ∨ y = 3 ∨ y = 5 ∨ y = 6 := by
    fin_cases y <;> simp [circ8] at hy ⊢
  rcases hx_mem with rfl | rfl | rfl | rfl <;>
    rcases hy_mem with rfl | rfl | rfl | rfl <;>
    simp [circ8Bucket, circ8] at hne hb ⊢

private lemma circ8_no_I4 : ¬ (completeGraph (Fin 4)).IsContained circ8ᶜ := by
  rintro h
  rcases exists_inj_of_copy_complete h with ⟨f, hinj, hadj⟩
  let g : Fin 4 → Fin 8 := fun i =>
    ⟨((f i).val + 8 - (f 0).val) % 8, Nat.mod_lt _ (by norm_num)⟩
  have hginj : Function.Injective g := (circ8_shift_inj (f 0)).comp hinj
  have hg0 : g 0 = 0 := by
    apply Fin.ext
    change ((f 0).val + 8 - (f 0).val) % 8 = 0
    rw [Nat.add_sub_cancel_left]
  have hgnadj : ∀ i j : Fin 4, i ≠ j → g i ≠ g j ∧ ¬ circ8.Adj (g i) (g j) := by
    intro i j hij
    rcases hadj i j hij with ⟨_, hna⟩
    exact ⟨fun heq => hij (hginj heq), fun ha => hna ((circ8_shift_adj (f i) (f j) (f 0)).mpr ha)⟩
  let b : Fin 3 → Fin 2 := fun i => circ8Bucket (g i.succ)
  have hninj : ¬ Function.Injective b := by
    intro hb
    have hle := Fintype.card_le_of_injective b hb
    simp only [Fintype.card_fin] at hle
    linarith
  have hex : ∃ i j : Fin 3, i ≠ j ∧ b i = b j := by
    by_contra hno
    apply hninj
    intro i j hij
    by_contra hne
    exact hno ⟨i, j, hne, hij⟩
  rcases hex with ⟨i, j, hij, hbij⟩
  have hi0 : g i.succ ≠ 0 ∧ ¬ circ8.Adj 0 (g i.succ) := by
    have := hgnadj 0 i.succ (Fin.succ_ne_zero i).symm
    rw [hg0] at this
    exact ⟨this.1.symm, this.2⟩
  have hj0 : g j.succ ≠ 0 ∧ ¬ circ8.Adj 0 (g j.succ) := by
    have := hgnadj 0 j.succ (Fin.succ_ne_zero j).symm
    rw [hg0] at this
    exact ⟨this.1.symm, this.2⟩
  have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
  have hne : g i.succ ≠ g j.succ := (hgnadj i.succ j.succ hij').1
  have hna : ¬ circ8.Adj (g i.succ) (g j.succ) := (hgnadj i.succ j.succ hij').2
  exact hna (circ8_same_bucket_adj hi0 hj0 hne hbij)

private lemma not_ramseyHolds_8_3_4 : ¬ RamseyHolds 8 3 4 := by
  intro h
  rcases h circ8 with h1 | h2
  · exact circ8_no_K3 h1
  · exact circ8_no_I4 h2

end Ramsey34

/-- $R(3,4) = 9$. -/
theorem ramsey_number_three_four : SimpleGraph.classicalRamsey 3 4 = 9 :=
  classicalRamsey_eq_of_bounds (by norm_num) ramseyHolds_9_3_4 not_ramseyHolds_8_3_4

end RamseyNumbers
