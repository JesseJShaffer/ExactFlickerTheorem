/-
Peg Board #151 — Erdős Problem 767 (Czipszer 1963, `erdos_767.variants.czipszer`)
Clean-Room Research Verification Module (`ExactFlickerTheorem/research/PegBoardSprint29_Cross150_CleanRoom/`)

Formalizes Czipszer's theorem on the extremal number of graphs without a cycle having `k`
chords incident to a single vertex:
  `∀ k n : ℕ, g k n ≤ (k + 1) * n`
via minimum-degree `(k + 2)` core peeling and a maximum-length simple path closing at its
farthest neighbor on the path.

Pure discrete graph theory (0 ℝ/ℂ imports, 0 forbidden tokens).
-/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Order.Lattice.Nat

namespace PegBoard151

open SimpleGraph

/-- `G` contains a cycle with `k` chords incident to a vertex on the cycle. -/
def HasCycleWithIncidentChords {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
    ∃ f : Fin k → V, Function.Injective f ∧ ∀ i, c.IsChord s(v, f i)

/-- `g k n` is the maximal number of edges possible on a graph with `n` vertices which does not
contain a cycle with `k` chords incident to a vertex on the cycle. -/
noncomputable def g (k n : ℕ) : ℕ :=
  sSup {m | ∃ G : SimpleGraph (Fin n),
    letI := Classical.decRel G.Adj
    ¬ HasCycleWithIncidentChords G k ∧ G.edgeFinset.card = m}

/-- If `l₁` is a prefix of a nodup list `l₂`, `a ∈ l₁`, `b ∈ l₂`, and
`l₂.idxOf b ≤ l₂.idxOf a`, then `b ∈ l₁`. -/
private lemma mem_prefix_of_idxOf_le {α : Type*} [DecidableEq α]
    {a b : α} {l₁ l₂ : List α} (hpref : l₁ <+: l₂) (ha : a ∈ l₁) (hb : b ∈ l₂)
    (hle : l₂.idxOf b ≤ l₂.idxOf a) : b ∈ l₁ := by
  obtain ⟨r, rfl⟩ := hpref
  have ha_lt : (l₁ ++ r).idxOf a < l₁.length := by
    rw [List.idxOf_append_of_mem ha]
    exact List.idxOf_lt_length_of_mem ha
  have hb_lt : (l₁ ++ r).idxOf b < l₁.length := lt_of_le_of_lt hle ha_lt
  have hget : (l₁ ++ r)[(l₁ ++ r).idxOf b]'(Nat.lt_of_lt_of_le hb_lt (by simp)) = b :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  have hget' : l₁[(l₁ ++ r).idxOf b]'hb_lt = b := by
    rw [← List.getElem_append_left hb_lt]
    exact hget
  rw [← hget']
  exact List.getElem_mem hb_lt

/-- If a vertex `v` does not belong to `q.support`, then no edge of `q` is of the form `s(v, u)`. -/
private lemma sym2_not_mem_edges_of_not_mem_support {V : Type*} {G : SimpleGraph V}
    {a b v u : V} {q : G.Walk a b} (hv : v ∉ q.support) :
    s(v, u) ∉ q.edges := by
  intro he
  exact hv (Walk.fst_mem_support_of_mem_edges q he)

/-- Edges of `G` with both endpoints in `S`. -/
private noncomputable def edgeSetOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  letI := Classical.decRel G.Adj
  G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)

/-- Neighbors of `v` in `G` that belong to `S`. -/
private noncomputable def degOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  letI := Classical.decRel G.Adj
  (G.neighborFinset v).filter (· ∈ S)

/-- Removing a single vertex `v ∈ S` removes at most `(degOn G S v).card` edges from `edgeSetOn`. -/
private lemma edgeSetOn_erase_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    (edgeSetOn G S).card ≤ (edgeSetOn G (S.erase v)).card + (degOn G S v).card := by
  classical
  have hsub : edgeSetOn G S ⊆
      edgeSetOn G (S.erase v) ∪ (degOn G S v).image (fun u => s(v, u)) := by
    intro e he
    simp only [edgeSetOn, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨heG, heS⟩ := he
    by_cases hv : v ∈ e
    · apply Finset.mem_union_right
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.mem_edgeSet] at heG
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
          simp only [degOn, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨heG, heS b (Sym2.mem_mk_right _ _)⟩
        · refine Finset.mem_image.mpr ⟨a, ?_, Sym2.eq_swap⟩
          simp only [degOn, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨heG.symm, heS a (Sym2.mem_mk_left _ _)⟩
    · apply Finset.mem_union_left
      simp only [edgeSetOn, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨heG, fun x hx => Finset.mem_erase.mpr ⟨?_, heS x hx⟩⟩
      intro hxv
      exact hv (hxv ▸ hx)
  calc (edgeSetOn G S).card
      ≤ (edgeSetOn G (S.erase v) ∪ (degOn G S v).image (fun u => s(v, u))).card :=
        Finset.card_le_card hsub
    _ ≤ (edgeSetOn G (S.erase v)).card + ((degOn G S v).image (fun u => s(v, u))).card :=
        Finset.card_union_le _ _
    _ ≤ (edgeSetOn G (S.erase v)).card + (degOn G S v).card :=
        Nat.add_le_add_left Finset.card_image_le _

/-- Any nonempty vertex set `S` in which every vertex has at least `k + 2` neighbors inside `S`
produces a cycle with `k` chords incident to a single vertex. -/
private theorem hasCycleWithIncidentChords_of_minDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (S : Finset V) (hSne : S.Nonempty)
    (hmin : ∀ v ∈ S, k + 2 ≤ (degOn G S v).card) :
    HasCycleWithIncidentChords G k := by
  classical
  let HasPathLen (ℓ : ℕ) : Prop :=
    ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ (∀ x ∈ p.support, x ∈ S) ∧ p.length = ℓ
  have hlen_le : ∀ ℓ, HasPathLen ℓ → ℓ ≤ S.card := by
    rintro ℓ ⟨u, w, p, hp, hpS, rfl⟩
    have hsub : p.support.toFinset ⊆ S := by
      intro x hx
      exact hpS x (List.mem_toFinset.mp hx)
    have hcard : p.length + 1 ≤ S.card := by
      calc p.length + 1
          = p.support.length := (Walk.length_support p).symm
        _ = p.support.toFinset.card := (List.toFinset_card_of_nodup hp.support_nodup).symm
        _ ≤ S.card := Finset.card_le_card hsub
    exact Nat.le_of_succ_le hcard
  let L : Finset ℕ := (Finset.range (S.card + 1)).filter HasPathLen
  have h0_mem : 0 ∈ L := by
    obtain ⟨v₀, hv₀⟩ := hSne
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩
    exact ⟨v₀, v₀, Walk.nil, Walk.IsPath.nil, fun x hx => by
      rcases List.mem_singleton.mp hx with rfl; exact hv₀, rfl⟩
  let ℓmax : ℕ := L.max' ⟨0, h0_mem⟩
  have hℓmax_mem : ℓmax ∈ L := Finset.max'_mem L ⟨0, h0_mem⟩
  obtain ⟨v, w, p, hp, hpS, hplen⟩ := (Finset.mem_filter.mp hℓmax_mem).2
  have hvS : v ∈ S := hpS v (Walk.start_mem_support p)
  -- Every neighbor of `v` in `S` must already lie on `p.support`.
  have hnb_on_p : ∀ u ∈ degOn G S v, u ∈ p.support := by
    intro u hu
    by_contra hu_not
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (Finset.mem_filter.mp hu).1
    have huS : u ∈ S := (Finset.mem_filter.mp hu).2
    let p' : G.Walk u w := Walk.cons huv.symm p
    have hp'_path : p'.IsPath := Walk.IsPath.cons hp hu_not
    have hp'_S : ∀ x ∈ p'.support, x ∈ S := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact huS
      · exact hpS x hx'
    have hsucc_has : HasPathLen (ℓmax + 1) := ⟨u, w, p', hp'_path, hp'_S, by simp [p', hplen]⟩
    have hsucc_mem : ℓmax + 1 ∈ L :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le _ hsucc_has)), hsucc_has⟩
    exact Nat.not_succ_le_self ℓmax (Finset.le_max' L (ℓmax + 1) hsucc_mem)
  -- Choose the neighbor `u_max` of `v` in `S` with largest index along `p.support`.
  have hdeg_pos : (degOn G S v).Nonempty := by
    apply Finset.card_pos.mp
    exact lt_of_lt_of_le (Nat.zero_lt_succ (k + 1)) (hmin v hvS)
  obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ :=
    Finset.exists_max_image (degOn G S v) (fun u => p.support.idxOf u) hdeg_pos
  have hv_umax : G.Adj v u_max :=
    (SimpleGraph.mem_neighborFinset G v u_max).mp (Finset.mem_filter.mp hu_max_mem).1
  let q : G.Walk v u_max := p.takeUntil u_max (hnb_on_p u_max hu_max_mem)
  have hq_path : q.IsPath := hp.takeUntil (hnb_on_p u_max hu_max_mem)
  have hnb_on_q : ∀ u ∈ degOn G S v, u ∈ q.support := by
    intro u hu
    exact mem_prefix_of_idxOf_le
      (Walk.support_takeUntil_prefix_support p (hnb_on_p u_max hu_max_mem))
      (Walk.end_mem_support q) (hnb_on_p u hu) (hu_max_ge u hu)
  -- Decompose `q` into its first edge `v ~ v₁` and remaining path `q₁ : G.Walk v₁ u_max`.
  cases hq_eq : q with
  | nil =>
    exact False.elim (hv_umax.ne rfl)
  | cons h1 q1 =>
    rename_i v₁
    have hq_nodup : (v :: q1.support).Nodup := by
      have := hq_path.support_nodup
      rwa [hq_eq, Walk.support_cons] at this
    have hv_not_q1 : v ∉ q1.support := (List.nodup_cons.mp hq_nodup).1
    have hq1_nodup : q1.support.Nodup := (List.nodup_cons.mp hq_nodup).2
    have hnb_on_q1 : ∀ u ∈ degOn G S v, u ∈ q1.support := by
      intro u hu
      have huq : u ∈ v :: q1.support := by
        have := hnb_on_q u hu
        rwa [hq_eq, Walk.support_cons] at this
      rcases List.mem_cons.mp huq with rfl | hu1
      · have huu : G.Adj u u := (SimpleGraph.mem_neighborFinset G u u).mp (Finset.mem_filter.mp hu).1
        exact False.elim (G.loopless.irrefl u huu)
      · exact hu1
    -- Since `degOn G S v` has at least `k + 2 ≥ 2` vertices inside `q1.support`, `q1` is not nil,
    -- hence `v₁ ≠ u_max`.
    have hv1_ne_umax : v₁ ≠ u_max := by
      intro heq
      subst heq
      have hq1_nil : q1 = Walk.nil := by
        cases q1 with
        | nil => rfl
        | cons hstep qrest =>
          have hmem_end : v₁ ∈ qrest.support := Walk.end_mem_support qrest
          have hdup := (List.nodup_cons.mp hq1_nodup).1
          exact False.elim (hdup hmem_end)
      have hcard_le1 : (degOn G S v).card ≤ 1 := by
        have hsub : degOn G S v ⊆ {v₁} := by
          intro u hu
          have := hnb_on_q1 u hu
          rw [hq1_nil, Walk.support_nil] at this
          simpa using this
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hge2 : 2 ≤ (degOn G S v).card := le_trans (Nat.le_add_left 2 k) (hmin v hvS)
      exact Nat.not_succ_le_self 1 (le_trans hge2 hcard_le1)
    -- Close the cycle `c = cons hv_umax q.reverse : G.Walk v v`.
    let c : G.Walk v v := Walk.cons hv_umax (Walk.cons h1 q1).reverse
    have hq_not_edge_umax : s(v, u_max) ∉ (Walk.cons h1 q1).edges := by
      rw [Walk.edges_cons, List.mem_cons]
      rintro (heq | hmem)
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1', _⟩
        · exact hv1_ne_umax h2.symm
        · exact h1.ne h1'
      · exact sym2_not_mem_edges_of_not_mem_support hv_not_q1 hmem
    have hc_cycle : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨(hq_eq ▸ hq_path).reverse, ?_⟩
      rw [Walk.edges_reverse, List.mem_reverse]
      exact hq_not_edge_umax
    -- Collect the remaining `≥ k` neighbors of `v` in `S` excluding `v₁` and `u_max`.
    let chords : Finset V := ((degOn G S v).erase v₁).erase u_max
    have hk_le_chords : k ≤ chords.card := by
      have h1_card : (degOn G S v).card - 1 ≤ ((degOn G S v).erase v₁).card :=
        Finset.pred_card_le_card_erase
      have h2_card : ((degOn G S v).erase v₁).card - 1 ≤ chords.card :=
        Finset.pred_card_le_card_erase
      have hstep1 : k + 1 ≤ ((degOn G S v).erase v₁).card :=
        le_trans (Nat.le_sub_of_add_le (hmin v hvS)) h1_card
      exact le_trans (Nat.le_sub_of_add_le hstep1) h2_card
    let eFin : Fin chords.card ≃ {x // x ∈ chords} := chords.equivFin.symm
    let f : Fin k → V := fun i => (eFin (Fin.castLE hk_le_chords i)).1
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hsub : eFin (Fin.castLE hk_le_chords i) = eFin (Fin.castLE hk_le_chords j) :=
        Subtype.ext hij
      have hcast : Fin.castLE hk_le_chords i = Fin.castLE hk_le_chords j :=
        eFin.injective hsub
      exact Fin.ext (by simpa using congrArg Fin.val hcast)
    refine ⟨v, c, hc_cycle, f, hf_inj, ?_⟩
    intro i
    have hfi_chords : f i ∈ chords := (eFin (Fin.castLE hk_le_chords i)).2
    have hfi_ne_umax : f i ≠ u_max := (Finset.mem_erase.mp hfi_chords).1
    have hfi_er1 : f i ∈ (degOn G S v).erase v₁ := (Finset.mem_erase.mp hfi_chords).2
    have hfi_ne_v1 : f i ≠ v₁ := (Finset.mem_erase.mp hfi_er1).1
    have hfi_deg : f i ∈ degOn G S v := (Finset.mem_erase.mp hfi_er1).2
    have hfi_adj : G.Adj v (f i) :=
      (SimpleGraph.mem_neighborFinset G v (f i)).mp (Finset.mem_filter.mp hfi_deg).1
    have hfi_q1 : f i ∈ q1.support := hnb_on_q1 (f i) hfi_deg
    rw [Walk.isChord_sym2Mk]
    refine ⟨hfi_adj, ?_, Walk.start_mem_support c, ?_⟩
    · -- `s(v, f i) ∉ c.edges`
      rw [Walk.edges_cons, List.mem_cons]
      rintro (heq | hmem)
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1', _⟩
        · exact hfi_ne_umax h2
        · exact hv_umax.ne h1'
      · rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem1
        · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1', _⟩
          · exact hfi_ne_v1 h2
          · exact h1.ne h1'
        · exact sym2_not_mem_edges_of_not_mem_support hv_not_q1 hmem1
    · -- `f i ∈ c.support`
      rw [Walk.support_cons, List.mem_cons]
      right
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons]
      exact Or.inr hfi_q1

/-- Inductive peeling bound: if `G` has no cycle with `k` incident chords, then every vertex
subset `S` spans at most `(k + 1) * S.card` edges. -/
private theorem edgeSetOn_card_le_of_not_hasCycleWithIncidentChords
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hno : ¬ HasCycleWithIncidentChords G k) :
    ∀ m : ℕ, ∀ S : Finset V, S.card = m → (edgeSetOn G S).card ≤ (k + 1) * m := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    have hempty : edgeSetOn G ∅ = ∅ := by
      ext e
      simp only [edgeSetOn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _
      induction e using Sym2.ind with
      | h a b =>
        intro hall
        exact hall a (Sym2.mem_mk_left a b)
    rw [hempty, Finset.card_empty, Nat.mul_zero]
  | succ m ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ Nat.zero_lt_succ m)
    by_cases hlow : ∃ v ∈ S, (degOn G S v).card ≤ k + 1
    · obtain ⟨v, hvS, hvdeg⟩ := hlow
      have hcard_er : (S.erase v).card = m := by
        rw [Finset.card_erase_of_mem hvS, hS]
        rfl
      have hih := ih (S.erase v) hcard_er
      calc (edgeSetOn G S).card
          ≤ (edgeSetOn G (S.erase v)).card + (degOn G S v).card :=
            edgeSetOn_erase_bound G S v
        _ ≤ (k + 1) * m + (k + 1) := Nat.add_le_add hih hvdeg
        _ = (k + 1) * (m + 1) := (Nat.mul_succ (k + 1) m).symm
    · have hmin : ∀ v ∈ S, k + 2 ≤ (degOn G S v).card := fun v hv =>
        Nat.succ_le_of_lt (lt_of_not_ge fun hle => hlow ⟨v, hv, hle⟩)
      exact False.elim (hno (hasCycleWithIncidentChords_of_minDeg G k S hSne hmin))

/-- Every graph on `Fin n` without a cycle having `k` incident chords has at most `(k + 1) * n`
edges. -/
theorem edgeFinset_card_le_of_not_hasCycleWithIncidentChords (k n : ℕ)
    (G : SimpleGraph (Fin n)) (hno : ¬ HasCycleWithIncidentChords G k) :
    letI := Classical.decRel G.Adj
    G.edgeFinset.card ≤ (k + 1) * n := by
  classical
  have huniv : edgeSetOn G (Finset.univ : Finset (Fin n)) = G.edgeFinset := by
    ext e
    simp [edgeSetOn]
  rw [← huniv]
  exact edgeSetOn_card_le_of_not_hasCycleWithIncidentChords G k hno n Finset.univ
    (by simp)

/--
**Peg Board #151 — Erdős Problem 767 (`erdos_767.variants.czipszer`, Czipszer 1963).**

For all `k n : ℕ`, `g k n ≤ (k + 1) * n`.
-/
theorem erdos_767_variants_czipszer (k n : ℕ) : g k n ≤ (k + 1) * n := by
  classical
  unfold g
  apply csSup_le
  · refine ⟨0, ⊥, ?_, by simp⟩
    rintro ⟨v, c, hc, _⟩
    exact hc.ne_bot rfl
  · rintro m ⟨G, hno, rfl⟩
    exact edgeFinset_card_le_of_not_hasCycleWithIncidentChords k n G hno

end PegBoard151
