import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Peg Board Points #30 & #31 — Erdős Problem 1182 (Chvátal's Tree Ramsey Theorem & `F(n) ≥ n - 1`)

Unconditional pure-discrete Lean 4.36 proofs of BOTH unclaimed theorems in
`FormalConjectures/ErdosProblems/1182.lean` (with `SimpleGraph.graphRamsey` verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`):

1. `Erdos1182.erdos_1182.variants.chvatal`:
   `{n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) : IsTriangleGood T`
2. `Erdos1182.erdos_1182.variants.F_ge_pred`:
   `{n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n`

Proof summary:
- **Lower bound (`2 * n - 1 ≤ graphRamsey K_3 T`):** For any `m < 2 * n - 1`, colour edges
  between `{u | u < n - 1}` and `{u | n - 1 ≤ u}` red (`C`) and within each part blue (`Cᶜ`).
  Then `C` is bipartite (hence triangle-free), while any blue copy of connected `T` stays inside
  one part of size at most `n - 1`, impossible for `n` vertices.
- **Upper bound (`graphRamsey K_3 T ≤ 2 * n - 1`):** Given any red graph `C` on `2 * n - 1`
  vertices with no red `K_3`, either some vertex has red degree `≥ n` (whose red neighborhood
  is a blue clique of size `≥ n`, containing `T`), or every vertex has blue degree `≥ n - 1`,
  where an inductive leaf-removal embedding places any `k`-vertex tree into any nonempty graph
  of minimum degree `≥ k - 1`.
- **`F_ge_pred`:** Every connected graph `G` on `Fin n` (`n ≥ 2`) satisfies
  `n ≤ G.edgeSet.ncard + 1`, so `G.edgeSet.ncard ≤ n - 1` forces `G.IsTree`, hence
  `IsTriangleGood G` by Chvátal's theorem, and `le_F` yields `n - 1 ≤ F n`.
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

end SimpleGraph

namespace Erdos1182

open SimpleGraph

/-- A graph `G` on `n` vertices is *$3$-good* if $R(K_3,G)=2n-1$. -/
def IsTriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 2 * n - 1

/-- $F(n)$: the largest $q\le\binom n2$ such that every connected graph on $n$ vertices with at
most $q$ edges is $3$-good. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}

/-- If `q ≤ n.choose 2` and every connected graph on `n` vertices with at most `q` edges is
$3$-good, then `q ≤ F n`. -/
theorem le_F {n q : ℕ} (hq : q ≤ n.choose 2)
    (h : ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G) :
    q ≤ F n := by
  unfold F
  refine le_csSup ⟨n.choose 2, ?_⟩ ⟨hq, h⟩
  rintro p ⟨hp, -⟩
  exact hp

section ChvatalHelpers

/-- Bipartite red graph on `Fin m` separating `{u | u.val < k}` from `{u | k ≤ u.val}`. -/
private def splitGraph (m k : ℕ) : SimpleGraph (Fin m) where
  Adj u v := (u.val < k ∧ k ≤ v.val) ∨ (k ≤ u.val ∧ v.val < k)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact not_lt_of_ge h2 h1
    · exact not_lt_of_ge h1 h2⟩

private lemma splitGraph_not_contains_K3 (m k : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsContained (splitGraph m k) := by
  rintro ⟨f⟩
  have h01 : (splitGraph m k).Adj (f 0) (f 1) :=
    f.toHom.map_rel (by intro h; exact Fin.zero_ne_one h)
  have h02 : (splitGraph m k).Adj (f 0) (f 2) :=
    f.toHom.map_rel (by
      intro h
      have hval := congrArg Fin.val h
      exact Nat.zero_ne_add_one 1 hval)
  have h12 : (splitGraph m k).Adj (f 1) (f 2) :=
    f.toHom.map_rel (by
      intro h
      have hval := congrArg Fin.val h
      exact Nat.succ_ne_self 1 hval.symm)
  rcases lt_or_ge (f 0).val k with h0 | h0
  · have h1 : k ≤ (f 1).val := by
      rcases h01 with ⟨_, h1⟩ | ⟨hge, _⟩
      · exact h1
      · exact absurd h0 (not_lt_of_ge hge)
    have h2 : k ≤ (f 2).val := by
      rcases h02 with ⟨_, h2⟩ | ⟨hge, _⟩
      · exact h2
      · exact absurd h0 (not_lt_of_ge hge)
    rcases h12 with ⟨hlt, _⟩ | ⟨_, hlt⟩
    · exact not_lt_of_ge h1 hlt
    · exact not_lt_of_ge h2 hlt
  · have h1 : (f 1).val < k := by
      rcases h01 with ⟨hlt, _⟩ | ⟨_, h1⟩
      · exact absurd hlt (not_lt_of_ge h0)
      · exact h1
    have h2 : (f 2).val < k := by
      rcases h02 with ⟨hlt, _⟩ | ⟨_, h2⟩
      · exact absurd hlt (not_lt_of_ge h0)
      · exact h2
    rcases h12 with ⟨_, hge⟩ | ⟨hge, _⟩
    · exact not_lt_of_ge hge h2
    · exact not_lt_of_ge hge h1

private lemma splitGraph_compl_not_contains_connected {n m : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hm : m < 2 * n - 1) :
    ¬ G.IsContained (splitGraph m (n - 1))ᶜ := by
  rintro ⟨f⟩
  have hnPos : 0 < n := Fintype.card_pos_iff.mpr hG.nonempty |> fun h ↦ by
    simpa only [Fintype.card_fin] using h
  have hsame : ∀ {u v : Fin n}, G.Adj u v →
      ((f u).val < n - 1 ↔ (f v).val < n - 1) := by
    intro u v huv
    have hcompl : (splitGraph m (n - 1))ᶜ.Adj (f u) (f v) := f.toHom.map_rel huv
    have hnot : ¬ (splitGraph m (n - 1)).Adj (f u) (f v) := hcompl.2
    constructor
    · intro hlt
      by_contra hge
      exact hnot (Or.inl ⟨hlt, not_lt.mp hge⟩)
    · intro hlt
      by_contra hge
      exact hnot (Or.inr ⟨not_lt.mp hge, hlt⟩)
  have hwalk : ∀ {u v : Fin n}, G.Walk u v →
      ((f u).val < n - 1 ↔ (f v).val < n - 1) := by
    intro u v p
    induction p with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (hsame hadj).trans ih
  let u0 : Fin n := ⟨0, hnPos⟩
  have hall : ∀ v : Fin n, ((f u0).val < n - 1 ↔ (f v).val < n - 1) := by
    intro v
    obtain ⟨p⟩ := hG u0 v
    exact hwalk p
  rcases lt_or_ge (f u0).val (n - 1) with hleft | hright
  · have hlt_all : ∀ v : Fin n, (f v).val < n - 1 := fun v ↦ (hall v).mp hleft
    let g : Fin n → Fin (n - 1) := fun v ↦ ⟨(f v).val, hlt_all v⟩
    have hginj : Function.Injective g := by
      intro x y hxy
      apply f.injective
      exact Fin.ext (congrArg (fun z : Fin (n - 1) ↦ z.val) hxy)
    have hcard : n ≤ n - 1 := by
      have h := Fintype.card_le_of_injective g hginj
      simpa only [Fintype.card_fin] using h
    have hsub : n - 1 < n := Nat.sub_lt hnPos (Nat.succ_pos 0)
    exact not_lt_of_ge hcard hsub
  · have hge_all : ∀ v : Fin n, n - 1 ≤ (f v).val := by
      intro v
      by_contra hlt
      exact not_lt_of_ge hright ((hall v).mpr (not_le.mp hlt))
    have hm_le : m ≤ 2 * (n - 1) := by
      cases n with
      | zero => exact absurd hnPos (Nat.lt_irrefl 0)
      | succ k =>
        change m < 2 * (k + 1) - 1 at hm
        have hrew : 2 * (k + 1) - 1 = 2 * k + 1 := by
          rw [Nat.mul_add, Nat.mul_one]
          rfl
        rw [hrew] at hm
        exact Nat.le_of_lt_succ hm
    have hsub_lt : ∀ v : Fin n, (f v).val - (n - 1) < n - 1 := by
      intro v
      have hvm : (f v).val < 2 * (n - 1) := lt_of_lt_of_le (f v).isLt hm_le
      have htwo : 2 * (n - 1) = (n - 1) + (n - 1) := two_mul (n - 1)
      rw [htwo] at hvm
      exact Nat.sub_lt_left_of_lt_add (hge_all v) hvm
    let g : Fin n → Fin (n - 1) := fun v ↦ ⟨(f v).val - (n - 1), hsub_lt v⟩
    have hginj : Function.Injective g := by
      intro x y hxy
      have hval : (f x).val - (n - 1) = (f y).val - (n - 1) := congrArg Fin.val hxy
      have heq : (f x).val = (f y).val := by
        have hx := Nat.sub_add_cancel (hge_all x)
        have hy := Nat.sub_add_cancel (hge_all y)
        rw [← hx, ← hy, hval]
      exact f.injective (Fin.ext heq)
    have hcard : n ≤ n - 1 := by
      have h := Fintype.card_le_of_injective g hginj
      simpa only [Fintype.card_fin] using h
    have hsub : n - 1 < n := Nat.sub_lt hnPos (Nat.succ_pos 0)
    exact not_lt_of_ge hcard hsub

/-- Any `k`-vertex tree embeds into any nonempty finite graph of minimum degree at least `k - 1`. -/
private lemma tree_isContained_of_min_degree :
    ∀ (k : ℕ) {W V : Type} [Fintype W] [Fintype V] (T : SimpleGraph W) (H : SimpleGraph V)
      [DecidableRel H.Adj],
      T.IsTree → Fintype.card W = k → Nonempty V →
      (∀ x : V, k - 1 ≤ (H.neighborFinset x).card) → T.IsContained H := by
  intro k
  induction k with
  | zero =>
    intro W V _ _ T _ _ hT hcard _ _
    have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
    rw [hcard] at hpos
    exact absurd hpos (Nat.lt_irrefl 0)
  | succ m ih =>
    intro W V _ _ T H _ hT hcard hV hdeg
    cases m with
    | zero =>
      obtain ⟨v0⟩ := hV
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
      refine ⟨⟨⟨fun _ ↦ v0, fun {a b} hab ↦ ?_⟩, fun a b _ ↦ Subsingleton.elim a b⟩⟩
      exact absurd (Subsingleton.elim a b) (T.ne_of_adj hab)
    | succ r =>
      have : DecidableEq W := fun a b ↦ Classical.propDecidable (a = b)
      have : DecidableEq V := fun a b ↦ Classical.propDecidable (a = b)
      have : DecidableRel T.Adj := fun a b ↦ Classical.propDecidable (T.Adj a b)
      have hNontriv : Nontrivial W := by
        rw [← Fintype.one_lt_card_iff_nontrivial, hcard]
        exact Nat.succ_lt_succ (Nat.succ_pos r)
      obtain ⟨u, huDeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      have huCard : (T.neighborFinset u).card = 1 := huDeg
      obtain ⟨p, hpEq⟩ := Finset.card_eq_one.mp huCard
      have hup : T.Adj u p := by
        have hpMem : p ∈ T.neighborFinset u := by
          rw [hpEq]
          exact Finset.mem_singleton_self p
        exact (T.mem_neighborFinset u p).mp hpMem
      have huUnique : ∀ w : W, T.Adj u w → w = p := by
        intro w huw
        have hwMem : w ∈ T.neighborFinset u := (T.mem_neighborFinset u w).mpr huw
        rw [hpEq] at hwMem
        exact Finset.mem_singleton.mp hwMem
      have hpu : p ≠ u := (T.ne_of_adj hup).symm
      let W' : Type := ↑({u}ᶜ : Set W)
      let T' : SimpleGraph W' := T.induce ({u}ᶜ : Set W)
      have hT'tree : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one huDeg,
          hT.isAcyclic.induce ({u}ᶜ : Set W)⟩
      have hcard' : Fintype.card W' = r + 1 := by
        have hcomp : Fintype.card W' = Fintype.card W - 1 := by
          change Fintype.card {w : W // w ∈ ({u}ᶜ : Set W)} = Fintype.card W - 1
          have heq : Fintype.card {w : W // w ∈ ({u}ᶜ : Set W)} =
              Fintype.card {w : W // w ≠ u} := by
            refine Fintype.card_congr ?_
            exact
              { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (Set.mem_singleton_iff.mpr h)⟩
                invFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (Set.mem_singleton_iff.mp h)⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        rw [hcomp, hcard]
        rfl
      have hdeg' : ∀ x : V, (r + 1) - 1 ≤ (H.neighborFinset x).card := by
        intro x
        exact le_trans (Nat.le_succ r) (hdeg x)
      obtain ⟨f'⟩ := ih T' H hT'tree hcard' hV hdeg'
      let p' : W' := ⟨p, fun hp ↦ hpu (Set.mem_singleton_iff.mp hp)⟩
      let Sother : Finset V := (Finset.univ.erase p').image (fun x : W' ↦ f' x)
      have hSother_card : Sother.card ≤ r := by
        have h1 : Sother.card ≤ (Finset.univ.erase p').card := Finset.card_image_le
        have h2 : (Finset.univ.erase p').card = r := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p'), Finset.card_univ, hcard']
          rfl
        rw [h2] at h1
        exact h1
      have hNcard : r + 1 ≤ (H.neighborFinset (f' p')).card := hdeg (f' p')
      have hdiff_pos : 0 < (H.neighborFinset (f' p') \ Sother).card := by
        have hsub_le : (H.neighborFinset (f' p')).card - Sother.card ≤
            (H.neighborFinset (f' p') \ Sother).card := Finset.le_card_sdiff Sother _
        have hlt : Sother.card < (H.neighborFinset (f' p')).card :=
          lt_of_le_of_lt hSother_card (Nat.lt_of_succ_le hNcard)
        exact lt_of_lt_of_le (Nat.sub_pos_of_lt hlt) hsub_le
      obtain ⟨y, hyDiff⟩ := Finset.card_pos.mp hdiff_pos
      have hyN : y ∈ H.neighborFinset (f' p') := (Finset.mem_sdiff.mp hyDiff).1
      have hyNotS : y ∉ Sother := (Finset.mem_sdiff.mp hyDiff).2
      have hpy : H.Adj (f' p') y := (H.mem_neighborFinset (f' p') y).mp hyN
      have hyFresh : ∀ x : W', y ≠ f' x := by
        intro x hEq
        by_cases hxp : x = p'
        · rw [hxp] at hEq
          exact H.loopless.irrefl (f' p') (hEq ▸ hpy)
        · apply hyNotS
          exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ x⟩, hEq.symm⟩
      let g : W → V := fun w ↦
        if hw : w = u then y else f' ⟨w, fun h ↦ hw (Set.mem_singleton_iff.mp h)⟩
      have hginj : Function.Injective g := by
        intro a b hab
        by_cases ha : a = u
        · by_cases hb : b = u
          · exact ha.trans hb.symm
          · simp only [g, ha, hb, ↓reduceDIte] at hab
            exact absurd hab (hyFresh ⟨b, fun h ↦ hb (Set.mem_singleton_iff.mp h)⟩)
        · by_cases hb : b = u
          · simp only [g, ha, hb, ↓reduceDIte] at hab
            exact absurd hab.symm (hyFresh ⟨a, fun h ↦ ha (Set.mem_singleton_iff.mp h)⟩)
          · simp only [g, ha, hb, ↓reduceDIte] at hab
            have hsubEq := f'.injective hab
            exact congrArg Subtype.val hsubEq
      have hghom : ∀ {a b : W}, T.Adj a b → H.Adj (g a) (g b) := by
        intro a b hab
        by_cases ha : a = u
        · have hb : b ≠ u := by
            intro hbu
            exact T.ne_of_adj hab (ha.trans hbu.symm)
          have hbp : b = p := huUnique b (ha ▸ hab)
          have hsubp : (⟨b, fun h ↦ hb (Set.mem_singleton_iff.mp h)⟩ : W') = p' :=
            Subtype.ext hbp
          simp only [g, ha, hb, ↓reduceDIte, hsubp]
          exact hpy.symm
        · by_cases hb : b = u
          · have hap : a = p := huUnique a (hb ▸ hab.symm)
            have hsubp : (⟨a, fun h ↦ ha (Set.mem_singleton_iff.mp h)⟩ : W') = p' :=
              Subtype.ext hap
            simp only [g, ha, hb, ↓reduceDIte, hsubp]
            exact hpy
          · simp only [g, ha, hb, ↓reduceDIte]
            exact f'.toHom.map_rel hab
      exact ⟨⟨⟨g, hghom⟩, hginj⟩⟩

private lemma triangle_copy_of_adj {m : ℕ} {C : SimpleGraph (Fin m)} {x y z : Fin m}
    (hxy : C.Adj x y) (hyz : C.Adj y z) (hxz : C.Adj x z) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C := by
  let g : Fin 3 → Fin m := fun i ↦
    match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => z
  have hxy_ne : x ≠ y := C.ne_of_adj hxy
  have hyz_ne : y ≠ z := C.ne_of_adj hyz
  have hxz_ne : x ≠ z := C.ne_of_adj hxz
  have hginj : Function.Injective g := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    rcases i with _ | _ | _ | i
    · rcases j with _ | _ | _ | j
      · rfl
      · exact absurd hij hxy_ne
      · exact absurd hij hxz_ne
      · exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
    · rcases j with _ | _ | _ | j
      · exact absurd hij.symm hxy_ne
      · rfl
      · exact absurd hij hyz_ne
      · exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
    · rcases j with _ | _ | _ | j
      · exact absurd hij.symm hxz_ne
      · exact absurd hij.symm hyz_ne
      · rfl
      · exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
    · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 i))
  have hghom : ∀ {a b : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Adj a b → C.Adj (g a) (g b) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hab
    rcases i with _ | _ | _ | i
    · rcases j with _ | _ | _ | j
      · exact absurd rfl hab
      · exact hxy
      · exact hxz
      · exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
    · rcases j with _ | _ | _ | j
      · exact hxy.symm
      · exact absurd rfl hab
      · exact hyz
      · exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
    · rcases j with _ | _ | _ | j
      · exact hxz.symm
      · exact hyz.symm
      · exact absurd rfl hab
      · exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 j))
    · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 3 i))
  exact ⟨⟨⟨g, hghom⟩, hginj⟩⟩

private lemma chvatal_upper {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (C : SimpleGraph (Fin (2 * n - 1))) :
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ T.IsContained Cᶜ := by
  have hnPos : 0 < n := Fintype.card_pos_iff.mpr hT.connected.nonempty |> fun h ↦ by
    simpa only [Fintype.card_fin] using h
  by_cases htri : (⊤ : SimpleGraph (Fin 3)).IsContained C
  · exact Or.inl htri
  · right
    have : DecidableRel C.Adj := fun a b ↦ Classical.propDecidable (C.Adj a b)
    have : DecidableRel (Cᶜ).Adj := fun a b ↦ Classical.propDecidable ((Cᶜ).Adj a b)
    by_cases hbig : ∃ v : Fin (2 * n - 1), n ≤ (C.neighborFinset v).card
    · obtain ⟨v, hvCard⟩ := hbig
      have hcard_le : Fintype.card (Fin n) ≤ Fintype.card ↑(C.neighborFinset v) := by
        rw [Fintype.card_fin, Fintype.card_coe]
        exact hvCard
      obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
      let g : Fin n → Fin (2 * n - 1) := fun i ↦ (emb i).1
      have hginj : Function.Injective g := fun i j hij ↦ emb.injective (Subtype.ext hij)
      have hghom : ∀ {a b : Fin n}, T.Adj a b → (Cᶜ).Adj (g a) (g b) := by
        intro a b hab
        have hne : g a ≠ g b := fun h ↦ T.ne_of_adj hab (hginj h)
        refine ⟨hne, fun hadj ↦ htri ?_⟩
        have hva : C.Adj v (g a) := (C.mem_neighborFinset v (g a)).mp (emb a).2
        have hvb : C.Adj v (g b) := (C.mem_neighborFinset v (g b)).mp (emb b).2
        exact triangle_copy_of_adj hva hadj hvb
      exact ⟨⟨⟨g, hghom⟩, hginj⟩⟩
    · have hsmall : ∀ v : Fin (2 * n - 1), (C.neighborFinset v).card ≤ n - 1 := by
        intro v
        have hlt : (C.neighborFinset v).card < n := not_le.mp (fun h ↦ hbig ⟨v, h⟩)
        exact Nat.le_sub_one_of_lt hlt
      have h2nPos : 0 < 2 * n - 1 := by
        cases n with
        | zero => exact absurd hnPos (Nat.lt_irrefl 0)
        | succ k =>
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.succ_pos (2 * k)
      have hNonempty : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, h2nPos⟩⟩
      have hminDeg : ∀ v : Fin (2 * n - 1), n - 1 ≤ ((Cᶜ).neighborFinset v).card := by
        intro v
        have hdisj : Disjoint (C.neighborFinset v) ((Cᶜ).neighborFinset v) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact ((Cᶜ).mem_neighborFinset v w).mp hw2 |>.2 ((C.mem_neighborFinset v w).mp hw1)
        have hunion : C.neighborFinset v ∪ (Cᶜ).neighborFinset v = Finset.univ.erase v := by
          ext w
          simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
            Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro (h | ⟨hne, _⟩)
            · exact (C.ne_of_adj h).symm
            · exact hne.symm
          · intro hne
            by_cases h : C.Adj v w
            · exact Or.inl h
            · exact Or.inr ⟨hne.symm, h⟩
        have hsum : (C.neighborFinset v).card + ((Cᶜ).neighborFinset v).card = 2 * n - 2 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          exact Nat.sub_sub (2 * n) 1 1
        have htwice : (n - 1) + (n - 1) = 2 * n - 2 := by
          cases n with
          | zero => exact absurd hnPos (Nat.lt_irrefl 0)
          | succ k =>
            change k + k = 2 * (k + 1) - 2
            rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, two_mul]
        have hbound : (C.neighborFinset v).card + (n - 1) ≤
            (C.neighborFinset v).card + ((Cᶜ).neighborFinset v).card := by
          rw [hsum, ← htwice]
          exact Nat.add_le_add_right (hsmall v) (n - 1)
        exact Nat.le_of_add_le_add_left hbound
      exact tree_isContained_of_min_degree n T Cᶜ hT (Fintype.card_fin n) hNonempty hminDeg

end ChvatalHelpers

/--
By a result of Chvátal [Ch77], $R(K_3,T)=2n-1$ whenever $T$ is a tree on $n$ vertices (as stated
in [BEFRS80, p. 193]).
-/
theorem erdos_1182.variants.chvatal {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    IsTriangleGood T := by
  unfold IsTriangleGood SimpleGraph.graphRamsey
  apply le_antisymm
  · exact Nat.sInf_le (chvatal_upper T hT)
  · refine le_csInf ⟨2 * n - 1, chvatal_upper T hT⟩ fun m hm ↦ ?_
    by_contra hlt
    have hm_lt : m < 2 * n - 1 := not_le.mp hlt
    rcases hm (splitGraph m (n - 1)) with hK3 | hT'
    · exact splitGraph_not_contains_K3 m (n - 1) hK3
    · exact splitGraph_compl_not_contains_connected T hT.connected hm_lt hT'

/--
Every connected graph with at most $n-1$ edges is a tree, so Chvátal's theorem [Ch77] gives
$F(n)\geq n-1$ ([BEFRS80, p. 193]).
-/
theorem erdos_1182.variants.F_ge_pred {n : ℕ} (hn : 2 ≤ n) : n - 1 ≤ F n := by
  have hchoose : n - 1 ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hn
    have hdiv := Nat.div_le_div_right (c := 2) hmul
    rwa [Nat.mul_div_right (n - 1) (Nat.succ_pos 1)] at hdiv
  refine le_F hchoose fun G hconn hedge ↦ ?_
  have hTree : G.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hge : Nat.card (Fin n) ≤ Nat.card G.edgeSet + 1 :=
      hconn.card_vert_le_card_edgeSet_add_one
    have hfin : Nat.card (Fin n) = n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have hncard : G.edgeSet.ncard = Nat.card G.edgeSet := rfl
    rw [hfin] at hge ⊢
    rw [hncard] at hedge
    have hle : Nat.card G.edgeSet + 1 ≤ n := by
      have h1 : Nat.card G.edgeSet + 1 ≤ (n - 1) + 1 := Nat.add_le_add_right hedge 1
      have hpos : 1 ≤ n := le_trans (Nat.le_succ 1) hn
      rwa [Nat.sub_add_cancel hpos] at h1
    exact le_antisymm hle hge
  exact erdos_1182.variants.chvatal G hTree

end Erdos1182
