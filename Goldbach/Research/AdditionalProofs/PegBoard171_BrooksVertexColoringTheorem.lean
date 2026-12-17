import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #171 — Brooks' Vertex-Coloring Theorem (1941)

Pure discrete (`ℕ` / `Finset` / `SimpleGraph`, zero `ℝ` / `ℂ`) formalization of
**Brooks' Vertex-Coloring Theorem (1941)** via Lovász's (1975) constructive proof, together with
sharpness on complete graphs and odd cycles:

1. **Reverse-ordering greedy coloring (`greedy_extend`):**
   Any connected subset `S` rooted at `r` has a vertex ordering where every non-root vertex
   has a later neighbor, yielding a proper `Δ`-coloring whenever `deg_S(r) < Δ` or two
   non-adjacent neighbors of `r` share a pre-assigned color.
2. **Cut-vertex gluing (`brooks_of_cut_vertex`) & Lovász's Cherry Lemma (`exists_cherry_connected_del`):**
   If `G` has a cut-vertex, color each block around it and glue by color transposition; if `G` is
   `2`-connected, `Δ`-regular (`Δ ≥ 3`), and not complete, extract a cherry `(a, b, c)` with
   `¬ G.Adj a b` and `G \ {a, b}` connected.
3. **Brooks' Theorem (`brooks_theorem`):**
   Every connected finite simple graph `G` with `G.maxDegree ≥ 3` that is not complete has a
   proper `G.maxDegree`-coloring (`Nonempty (G.Coloring (Fin G.maxDegree))`).
4. **Sharpness (`complete_graph_needs_succ_maxDegree_colors`, `odd_cycle_needs_three_vertex_colors`):**
   `K_{Δ+1}` (`maxDegree = Δ`) has no `Δ`-coloring and every odd cycle `C_{2k+1}` (`k ≥ 1`,
   `maxDegree = 2`) has no `2`-coloring.
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint34

open Finset SimpleGraph

section BrooksHelpers

variable {V : Type*}

/-! ### Restricted graphs, constructive connected components, and path separation -/

private def restrictGraph (G : SimpleGraph V) (T : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ T ∧ v ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private instance instDecidableRestrictGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) : DecidableRel (restrictGraph G T).Adj := by
  intro u v; unfold restrictGraph; infer_instance

private def IsSetConnected (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, (restrictGraph G S).Reachable a b

private def bReachStep [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (S : Finset V) : Finset V :=
  S ∪ S.biUnion (fun u => K.neighborFinset u)

private lemma bReachStep_fixpoint [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (s : V) :
    bReachStep K ((bReachStep K)^[Fintype.card V] {s}) = (bReachStep K)^[Fintype.card V] {s} := by
  have hmono : ∀ {S T : Finset V}, S ⊆ T → bReachStep K S ⊆ bReachStep K T := fun hST x hx =>
    (Finset.mem_union.mp hx).elim (fun h1 => Finset.mem_union_left _ (hST h1)) fun h2 =>
      let ⟨u, hu, hux⟩ := Finset.mem_biUnion.mp h2
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hST hu, hux⟩)
  have hsub : ∀ n : ℕ, (bReachStep K)^[n] {s} ⊆ (bReachStep K)^[n + 1] {s} := fun n => by
    induction n with
    | zero => exact Finset.subset_union_left
    | succ _ ih => simpa only [Function.iterate_succ_apply'] using hmono ih
  have hfix : ∀ {n : ℕ}, (bReachStep K)^[n + 1] {s} = (bReachStep K)^[n] {s} →
      ∀ m : ℕ, (bReachStep K)^[n + m] {s} = (bReachStep K)^[n] {s} := fun hEq m => by
    induction m with
    | zero => rfl
    | succ _ ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa only [Function.iterate_succ_apply'] using hEq
  by_contra hne
  have hstep : ∀ i ≤ Fintype.card V,
      ((bReachStep K)^[i] {s}).card < ((bReachStep K)^[i + 1] {s}).card := fun i hi => by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub i, fun hEq => hne ?_⟩)
    have h1 := hfix hEq.symm (Fintype.card V - i); rw [Nat.add_sub_of_le hi] at h1
    have h2 := hfix hEq.symm (Fintype.card V - i + 1)
    rw [← Nat.add_assoc, Nat.add_sub_of_le hi, Function.iterate_succ_apply'] at h2; exact h2.trans h1.symm
  have hgrow : ∀ i ≤ Fintype.card V, i + 1 ≤ ((bReachStep K)^[i] {s}).card := fun i => by
    induction i with
    | zero => intro _; simp
    | succ j ih =>
        exact fun hj => Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (ih (Nat.le_of_succ_le hj)) (hstep j (Nat.le_of_succ_le hj)))
  have htoo := hgrow (Fintype.card V) (le_refl _)
  have hle : ((bReachStep K)^[Fintype.card V] {s}).card ≤ Fintype.card V := Finset.card_le_univ _
  linarith

private def bComp [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (s : V) : Finset V := (bReachStep K)^[Fintype.card V] {s}

private lemma mem_bComp_self [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (s : V) : s ∈ bComp K s := by
  have h : ∀ n : ℕ, s ∈ (bReachStep K)^[n] {s} := by
    intro n; induction n with
    | zero => exact Finset.mem_singleton_self s
    | succ m ih => rw [Function.iterate_succ_apply']; exact Finset.mem_union_left _ ih
  exact h (Fintype.card V)

private lemma bComp_closed [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (s : V) {u v : V} (hu : u ∈ bComp K s) (huv : K.Adj u v) : v ∈ bComp K s := by
  rw [bComp, ← bReachStep_fixpoint K s]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, (K.mem_neighborFinset u v).mpr huv⟩)

private lemma mem_bComp_iff [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (s u : V) : u ∈ bComp K s ↔ K.Reachable s u := by
  constructor
  · intro hu
    have hgen : ∀ n : ℕ, ∀ x ∈ (bReachStep K)^[n] {s}, K.Reachable s x := by
      intro n; induction n with
      | zero => intro x hx; rw [Finset.mem_singleton.mp hx]
      | succ m ih =>
          intro x hx; rw [Function.iterate_succ_apply'] at hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact ih x hx1
          · rcases Finset.mem_biUnion.mp hx2 with ⟨y, hy, hyx⟩
            exact (ih y hy).trans (SimpleGraph.Adj.reachable ((K.mem_neighborFinset y x).mp hyx))
    exact hgen (Fintype.card V) u hu
  · rintro ⟨p⟩
    have hwalk : ∀ {a b : V} (w : K.Walk a b), a ∈ bComp K s → b ∈ bComp K s := by
      intro a b w; induction w with
      | nil => exact id
      | cons hab _ ih => intro ha; exact ih (bComp_closed K s ha hab)
    exact hwalk p (mem_bComp_self K s)

private def walkLiftRestrict {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T) :
    ∀ {a b : V}, (restrictGraph G S).Walk a b → (restrictGraph G T).Walk a b
  | _, _, .nil => .nil
  | _, _, .cons h q => .cons ⟨h.1, hST h.2.1, hST h.2.2⟩ (walkLiftRestrict hST q)

private lemma reachable_mono_restrict {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T)
    {a b : V} (h : (restrictGraph G S).Reachable a b) : (restrictGraph G T).Reachable a b :=
  h.elim fun w => ⟨walkLiftRestrict hST w⟩

private lemma isSetConnected_univ [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    IsSetConnected G Finset.univ := fun a _ b _ => by
  have hlift : ∀ {x y : V}, G.Walk x y → (restrictGraph G Finset.univ).Walk x y := fun w => by
    induction w with
    | nil => exact .nil
    | cons h _ ih => exact .cons ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩ ih
  exact (hconn a b).elim fun w => ⟨hlift w⟩

private lemma bComp_restrict_subset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {T : Finset V} {a : V} (ha : a ∈ T) :
    bComp (restrictGraph G T) a ⊆ T := by
  intro x hx
  rcases (mem_bComp_iff (restrictGraph G T) a x).mp hx with ⟨w⟩
  have hlast : ∀ {u v : V} (p : (restrictGraph G T).Walk u v), u ∈ T → v ∈ T := by
    intro u v p; induction p with
    | nil => exact id
    | cons h1 _ ih => intro _; exact ih h1.2.2
  exact hlast w ha

private lemma bComp_restrict_connected [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {T : Finset V} (a : V) :
    IsSetConnected G (bComp (restrictGraph G T) a) := by
  let A := bComp (restrictGraph G T) a
  have hlift : ∀ {u v : V} (w : (restrictGraph G T).Walk u v),
      u ∈ A → (restrictGraph G A).Reachable u v := by
    intro u v w; induction w with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | cons h _ ih =>
        intro hu
        have hv : _ ∈ A := bComp_closed (restrictGraph G T) a hu h
        have hadj : (restrictGraph G A).Adj _ _ := ⟨h.1, hu, hv⟩
        exact (SimpleGraph.Adj.reachable hadj).trans (ih hv)
  intro x hx y hy
  exact (((mem_bComp_iff (restrictGraph G T) a x).mp hx).elim
    fun w => hlift w (mem_bComp_self _ a)).symm.trans
    (((mem_bComp_iff (restrictGraph G T) a y).mp hy).elim fun w => hlift w (mem_bComp_self _ a))

private lemma neighbor_to_cut_of_connected [DecidableEq V] {G : SimpleGraph V} {T A : Finset V}
    {u : V} (hconn : IsSetConnected G T) (hu : u ∈ T) (hAsub : A ⊆ T.erase u)
    (hAne : A.Nonempty) (hAclosed : ∀ x ∈ A, ∀ y, (restrictGraph G (T.erase u)).Adj x y → y ∈ A) :
    ∃ y ∈ A, G.Adj u y := by
  obtain ⟨a, ha⟩ := hAne
  rcases hconn a (Finset.mem_of_mem_erase (hAsub ha)) u hu with ⟨w⟩
  have hstep : ∀ {x z : V} (p : (restrictGraph G T).Walk x z), x ∈ A → z ∉ A →
      ∃ y ∈ A, G.Adj u y := by
    intro x z p; induction p with
    | nil => intro hx hz; exact False.elim (hz hx)
    | @cons x v _ hxv _ ih =>
        intro hx hz
        by_cases hvA : v ∈ A
        · exact ih hvA hz
        · by_cases hvu : v = u
          · exact ⟨x, hx, hvu ▸ hxv.1.symm⟩
          · exact False.elim (hvA (hAclosed x hx v ⟨hxv.1, hAsub hx, Finset.mem_erase.mpr ⟨hvu, hxv.2.2⟩⟩))
  exact hstep w ha (fun huA => (Finset.mem_erase.mp (hAsub huA)).1 rfl)

private def walkInErase [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {u : V} :
    ∀ {a b : V} (w : (restrictGraph G T).Walk a b), u ∉ w.support →
      (restrictGraph G (T.erase u)).Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons (u := x) (v := y) hxy q, hu =>
      have hxne : x ≠ u := fun h => hu (by rw [SimpleGraph.Walk.support_cons, h]; exact List.mem_cons_self)
      have hyne : y ≠ u := fun h => hu (by
        rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support q))
      have huq : u ∉ q.support := fun h => hu (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h)
      .cons ⟨hxy.1, Finset.mem_erase.mpr ⟨hxne, hxy.2.1⟩, Finset.mem_erase.mpr ⟨hyne, hxy.2.2⟩⟩
        (walkInErase q huq)

private lemma support_walkInErase [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {u : V} :
    ∀ {a b : V} (w : (restrictGraph G T).Walk a b) (hu : u ∉ w.support),
      (walkInErase w hu).support = w.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => congrArg (List.cons _) (support_walkInErase q _)

private lemma path_avoids_separated_comp [DecidableEq V] {G : SimpleGraph V} {T A : Finset V}
    {u s t : V} (hAsub : A ⊆ T.erase u)
    (hAclosed : ∀ x ∈ A, ∀ y, (restrictGraph G (T.erase u)).Adj x y → y ∈ A)
    (p : (restrictGraph G T).Walk s t) (hp : p.IsPath) (hs : s ∉ A) (ht : t ∉ A) :
    ∀ v ∈ p.support, v ∉ A := by
  intro v hv hvA
  have hwalkA : ∀ {a b : V} (w : (restrictGraph G (T.erase u)).Walk a b), a ∈ A → b ∈ A := by
    intro a b w; induction w with
    | nil => exact id
    | cons h _ ih => intro ha; exact ih (hAclosed _ ha _ h)
  let p₁ := p.takeUntil v hv
  let p₂ := p.dropUntil v hv
  have hu1 : u ∈ p₁.support := by
    by_contra hu1
    exact hs (hwalkA (walkInErase p₁.reverse (by simpa [SimpleGraph.Walk.support_reverse] using hu1)) hvA)
  have hu2 : u ∈ p₂.support := by
    by_contra hu2; exact ht (hwalkA (walkInErase p₂ hu2) hvA)
  have huv : u ≠ v := fun hEq => (Finset.mem_erase.mp (hAsub (hEq ▸ hvA))).1 rfl
  have hu2_tail : u ∈ p₂.support.tail := by
    cases hsup : p₂.support with
    | nil => exact False.elim (SimpleGraph.Walk.support_ne_nil p₂ hsup)
    | cons a rest =>
        have hav : a = v := by have := SimpleGraph.Walk.head_support p₂; simp [hsup] at this; exact this
        rw [hsup] at hu2
        exact (List.mem_cons.mp hu2).resolve_left (fun h => huv (h.trans hav))
  have hnd : (p₁.support ++ p₂.support.tail).Nodup := by
    rw [← SimpleGraph.Walk.support_append, SimpleGraph.Walk.take_spec p hv]
    exact (SimpleGraph.Walk.isPath_def p).mp hp
  exact (List.nodup_append.mp hnd).2.2 u hu1 u hu2_tail rfl

/-! ### Reverse-ordering greedy coloring engine -/

private def IsPartialColoring (G : SimpleGraph V) (Δ : ℕ) (C : Finset V) (col : V → Fin Δ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → col u ≠ col v

private lemma partialColoring_insert [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} {C : Finset V} {col : V → Fin Δ} {v : V} {c : Fin Δ}
    (hcol : IsPartialColoring G Δ C col) (hvC : v ∉ C)
    (hc : c ∉ (G.neighborFinset v ∩ C).image col) :
    IsPartialColoring G Δ (insert v C) (Function.update col v c) := by
  intro u hu w hw huw
  rcases Finset.mem_insert.mp hu with rfl | huC <;>
  rcases Finset.mem_insert.mp hw with rfl | hwC
  · exact False.elim (huw.ne rfl)
  · rw [Function.update_self, Function.update_of_ne huw.ne.symm]
    exact fun hEq => hc (Finset.mem_image.mpr
      ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw, hwC⟩, hEq.symm⟩)
  · rw [Function.update_of_ne huw.ne, Function.update_self]
    exact fun hEq => hc (Finset.mem_image.mpr
      ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, huC⟩, hEq⟩)
  · rw [Function.update_of_ne (fun h : u = v => hvC (h ▸ huC)),
        Function.update_of_ne (fun h : w = v => hvC (h ▸ hwC))]
    exact hcol u huC w hwC huw

private inductive IsGoodOrder (G : SimpleGraph V) (r : V) : List V → Prop
  | single : IsGoodOrder G r [r]
  | cons {v : V} {rest : List V} (h : ∃ w ∈ rest, G.Adj v w) (hrest : IsGoodOrder G r rest) :
      IsGoodOrder G r (v :: rest)

private lemma exists_goodOrder [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {r : V} (hr : r ∈ S) (hconn : IsSetConnected G S) :
    ∃ L : List V, IsGoodOrder G r L ∧ L.Nodup ∧ (∀ v : V, v ∈ L ↔ v ∈ S) := by
  have haux : ∀ m : ℕ, ∀ L : List V, IsGoodOrder G r L → L.Nodup → r ∈ L →
      (∀ v ∈ L, v ∈ S) → S.card - L.length ≤ m →
      ∃ L' : List V, IsGoodOrder G r L' ∧ L'.Nodup ∧ (∀ v : V, v ∈ L' ↔ v ∈ S) := by
    intro m; induction m with
    | zero =>
        intro L hord hnd _ hsub hrem
        have hEq : L.toFinset = S := Finset.eq_of_subset_of_card_le
          (fun v hv => hsub v (List.mem_toFinset.mp hv))
          (by rw [List.toFinset_card_of_nodup hnd]
              exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hrem))
        exact ⟨L, hord, hnd, fun v => by rw [← List.mem_toFinset, hEq]⟩
    | succ m ih =>
        intro L hord hnd hrL hsub hrem
        let cands : Finset V := S.filter (fun v => v ∉ L ∧ ∃ w ∈ L, G.Adj v w)
        by_cases hc : cands.Nonempty
        · obtain ⟨v, hv⟩ := hc
          have hv' := Finset.mem_filter.mp hv
          have hnd' : (v :: L).Nodup := List.nodup_cons.mpr ⟨hv'.2.1, hnd⟩
          have hsub' : ∀ u ∈ v :: L, u ∈ S := fun u hu =>
            (List.mem_cons.mp hu).elim (fun h => h ▸ hv'.1) (hsub u)
          have hle' : L.length + 1 ≤ S.card := by
            have h1 : (v :: L).length = L.length + 1 := rfl
            rw [← h1, ← List.toFinset_card_of_nodup hnd']
            exact Finset.card_le_card (fun u hu => hsub' u (List.mem_toFinset.mp hu))
          have hrem' : S.card - (v :: L).length ≤ m := by
            change S.card - (L.length + 1) ≤ m
            have hsub1 : S.card - (L.length + 1) + 1 = S.card - L.length := by
              rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hle'))]
            linarith
          exact ih (v :: L) (.cons hv'.2.2 hord) hnd' (List.mem_cons_of_mem v hrL) hsub' hrem'
        · refine ⟨L, hord, hnd, fun v => ⟨hsub v, fun hvS => ?_⟩⟩
          rcases hconn r hr v hvS with ⟨w⟩
          have hwalk : ∀ {a b : V} (p : (restrictGraph G S).Walk a b), a ∈ L → b ∈ L := by
            intro a b p; induction p with
            | nil => exact id
            | @cons x y _ hxy _ ihw =>
                intro hxL; apply ihw; by_contra hy_not
                exact hc ⟨y, Finset.mem_filter.mpr ⟨hxy.2.2, hy_not, ⟨x, hxL, hxy.1.symm⟩⟩⟩
          exact hwalk w hrL
  exact haux S.card [r] .single (List.nodup_singleton r) (by simp)
    (fun v hv => by rw [List.mem_singleton.mp hv]; exact hr) (Nat.sub_le _ _)

private lemma greedy_extend [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} {S : Finset V} (hdeg : ∀ v ∈ S, (G.neighborFinset v ∩ S).card ≤ Δ) {r : V} :
    ∀ (L : List V) (C : Finset V) (col : V → Fin Δ),
      IsGoodOrder G r L → L.Nodup → C ⊆ S → IsPartialColoring G Δ C col →
      (∀ v ∈ L, v ∈ S ∧ v ∉ C) →
      ((G.neighborFinset r ∩ S).card < Δ ∨
        ∃ a b : V, a ∈ C ∧ b ∈ C ∧ a ≠ b ∧ G.Adj r a ∧ G.Adj r b ∧ col a = col b) →
      ∃ col' : V → Fin Δ, IsPartialColoring G Δ (C ∪ L.toFinset) col' := by
  intro L; induction L with
  | nil => intro _ _ hord; cases hord
  | cons v rest ih =>
      intro C col hord hnd hCS hcol hmem hroot
      cases hord with
      | single =>
          have hused_lt : ((G.neighborFinset r ∩ C).image col).card < Δ := by
            rcases hroot with hlt | ⟨a, b, haC, hbC, hab, hra, hrb, hcol_eq⟩
            · exact Finset.card_image_le.trans_lt
                ((Finset.card_le_card (Finset.inter_subset_inter_left hCS)).trans_lt hlt)
            · let N := G.neighborFinset r ∩ C
              have haN : a ∈ N := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r a).mpr hra, haC⟩
              have hbN : b ∈ N := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r b).mpr hrb, hbC⟩
              have himg : N.image col = (N.erase a).image col := by
                ext c; simp only [Finset.mem_image, Finset.mem_erase]
                constructor
                · rintro ⟨x, hx, hxc⟩
                  by_cases hxa : x = a
                  · exact ⟨b, ⟨hab.symm, hbN⟩, hcol_eq.symm.trans (hxa ▸ hxc)⟩
                  · exact ⟨x, ⟨hxa, hx⟩, hxc⟩
                · rintro ⟨x, ⟨-, hx⟩, hxc⟩; exact ⟨x, hx, hxc⟩
              calc (N.image col).card = ((N.erase a).image col).card := by rw [himg]
                _ ≤ (N.erase a).card := Finset.card_image_le
                _ < N.card := Finset.card_erase_lt_of_mem haN
                _ ≤ Δ := (Finset.card_le_card (Finset.inter_subset_inter_left hCS)).trans
                    (hdeg r (hmem r (by simp)).1)
          obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (by simpa [Fintype.card_fin] using hused_lt :
              ((G.neighborFinset r ∩ C).image col).card < (Finset.univ : Finset (Fin Δ)).card)
          have hset : C ∪ [r].toFinset = insert r C := by ext x; simp
          exact ⟨Function.update col r c, hset ▸ partialColoring_insert hcol (hmem r (by simp)).2 hc⟩
      | cons hw_ex hrest =>
          obtain ⟨w, hw_rest, hvw⟩ := hw_ex
          have hnd_cons := List.nodup_cons.mp hnd
          have hvS : v ∈ S := (hmem v (by simp)).1
          have hvC : v ∉ C := (hmem v (by simp)).2
          have hwS : w ∈ S := (hmem w (List.mem_cons_of_mem v hw_rest)).1
          have hwC : w ∉ C := (hmem w (List.mem_cons_of_mem v hw_rest)).2
          have hsub_erase : G.neighborFinset v ∩ C ⊆ (G.neighborFinset v ∩ S).erase w := fun x hx => by
            rcases Finset.mem_inter.mp hx with ⟨hvx, hxC⟩
            exact Finset.mem_erase.mpr ⟨fun hxw : x = w => hwC (hxw ▸ hxC), Finset.mem_inter.mpr ⟨hvx, hCS hxC⟩⟩
          have hused_lt : ((G.neighborFinset v ∩ C).image col).card < Δ :=
            Finset.card_image_le.trans_lt ((Finset.card_le_card hsub_erase).trans_lt
              ((Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset v w).mpr hvw, hwS⟩)).trans_le (hdeg v hvS)))
          obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (by simpa [Fintype.card_fin] using hused_lt :
              ((G.neighborFinset v ∩ C).image col).card < (Finset.univ : Finset (Fin Δ)).card)
          have hroot₁ : (G.neighborFinset r ∩ S).card < Δ ∨
              ∃ a b : V, a ∈ insert v C ∧ b ∈ insert v C ∧ a ≠ b ∧ G.Adj r a ∧ G.Adj r b ∧
                Function.update col v c a = Function.update col v c b := by
            rcases hroot with hlt | ⟨a, b, haC, hbC, hab, hra, hrb, hEq⟩
            · exact Or.inl hlt
            · refine Or.inr ⟨a, b, Finset.mem_insert_of_mem haC, Finset.mem_insert_of_mem hbC,
                hab, hra, hrb, ?_⟩
              rw [Function.update_of_ne (fun h : a = v => hvC (h ▸ haC)),
                  Function.update_of_ne (fun h : b = v => hvC (h ▸ hbC)), hEq]
          have hmem₁ : ∀ u ∈ rest, u ∈ S ∧ u ∉ insert v C := fun u hu =>
            ⟨(hmem u (List.mem_cons_of_mem v hu)).1, fun h =>
              (Finset.mem_insert.mp h).elim (fun huv => hnd_cons.1 (huv ▸ hu))
                (hmem u (List.mem_cons_of_mem v hu)).2⟩
          obtain ⟨col', hcol'⟩ := ih (insert v C) (Function.update col v c) hrest hnd_cons.2
            (Finset.insert_subset_iff.mpr ⟨hvS, hCS⟩) (partialColoring_insert hcol hvC hc) hmem₁ hroot₁
          have hset : C ∪ (v :: rest).toFinset = insert v C ∪ rest.toFinset := by
            ext x; simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]; tauto
          exact ⟨col', hset ▸ hcol'⟩

private lemma partial_coloring_of_deg_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} {S : Finset V}
    (hconn : IsSetConnected G S) (hdeg : ∀ v ∈ S, (G.neighborFinset v ∩ S).card ≤ Δ)
    {r : V} (hr : r ∈ S) (hdeg_r : (G.neighborFinset r ∩ S).card < Δ) :
    ∃ col : V → Fin Δ, IsPartialColoring G Δ S col := by
  have hΔpos : 0 < Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) hdeg_r
  obtain ⟨L, hord, hnd, hmem⟩ := exists_goodOrder hr hconn
  obtain ⟨col, hcol⟩ := greedy_extend hdeg L ∅ (fun _ => ⟨0, hΔpos⟩) hord hnd
    (Finset.empty_subset _) (fun _ h => False.elim (Finset.notMem_empty _ h))
    (fun v hv => ⟨(hmem v).mp hv, Finset.notMem_empty v⟩) (Or.inl hdeg_r)
  have hset : (∅ : Finset V) ∪ L.toFinset = S := by ext v; simp [hmem]
  exact ⟨col, hset ▸ hcol⟩

private lemma coloring_of_partial_univ [Fintype V] {G : SimpleGraph V} {Δ : ℕ} {col : V → Fin Δ}
    (hcol : IsPartialColoring G Δ Finset.univ col) : Nonempty (G.Coloring (Fin Δ)) :=
  ⟨SimpleGraph.Coloring.mk col (fun {u v} huv => hcol u (Finset.mem_univ u) v (Finset.mem_univ v) huv)⟩

/-! ### Case B1: Cut-vertex decomposition and color-transposition gluing -/

private def swapFin {Δ : ℕ} (a b x : Fin Δ) : Fin Δ :=
  if x = a then b else if x = b then a else x

private lemma swapFin_injective {Δ : ℕ} (a b : Fin Δ) : Function.Injective (swapFin a b) := by
  refine Function.Involutive.injective fun x => ?_
  unfold swapFin
  by_cases hxa : x = a
  · rcases hxa with rfl; by_cases hab : x = b <;> simp [hab, Ne.symm]
  · by_cases hxb : x = b
    · rcases hxb with rfl; simp [hxa]
    · simp [hxa, hxb]

private lemma brooks_of_cut_vertex [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hΔpos : 0 < Δ) {v : V} (hcut : ¬ IsSetConnected G (Finset.univ.erase v)) :
    Nonempty (G.Coloring (Fin Δ)) := by
  have huniv_conn := isSetConnected_univ hconn
  let Gv := restrictGraph G (Finset.univ.erase v)
  have hempty : IsPartialColoring G Δ (insert v ∅) (fun _ => (⟨0, hΔpos⟩ : Fin Δ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
    exact False.elim (hxy.ne rfl)
  have hglue : ∀ m : ℕ, ∀ U : Finset V, U ⊆ Finset.univ.erase v →
      (∀ x ∈ U, ∀ y, Gv.Adj x y → y ∈ U) → U.card ≤ m →
      ∃ col : V → Fin Δ, IsPartialColoring G Δ (insert v U) col ∧ col v = ⟨0, hΔpos⟩ := by
    intro m; induction m with
    | zero =>
        intro U _ _ hm
        exact ⟨fun _ => ⟨0, hΔpos⟩, (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)).symm ▸ hempty, rfl⟩
    | succ m ih =>
        intro U hUsub hUclosed hUcard
        by_cases hUne : U.Nonempty
        · obtain ⟨a, haU⟩ := hUne
          let K := bComp Gv a
          have hKU : K ⊆ U := fun x hx => by
            rcases (mem_bComp_iff Gv a x).mp hx with ⟨w⟩
            have hwalk : ∀ {p q : V} (p' : Gv.Walk p q), p ∈ U → q ∈ U := fun p' => by
              induction p' with | nil => exact id | cons h _ ihw => exact fun hp => ihw (hUclosed _ hp _ h)
            exact hwalk w haU
          have hKsub : K ⊆ Finset.univ.erase v := hKU.trans hUsub
          have hKclosed : ∀ x ∈ K, ∀ y, Gv.Adj x y → y ∈ K := fun _ hx _ hxy => bComp_closed Gv a hx hxy
          let R := (Finset.univ.erase v) \ K
          have hRne : R.Nonempty := by
            by_contra hRe
            exact hcut ((Finset.Subset.antisymm hKsub fun x hx => by
              by_contra hxK; exact hRe ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxK⟩⟩) ▸ bComp_restrict_connected a)
          have hRclosed : ∀ x ∈ R, ∀ y, Gv.Adj x y → y ∈ R := fun x hx y hxy =>
            Finset.mem_sdiff.mpr ⟨hxy.2.2, fun hyK => (Finset.mem_sdiff.mp hx).2 (hKclosed y hyK x hxy.symm)⟩
          obtain ⟨y_K, hyK, hvyK⟩ := neighbor_to_cut_of_connected huniv_conn (Finset.mem_univ v) hKsub ⟨a, mem_bComp_self Gv a⟩ hKclosed
          obtain ⟨y_R, hyR, hvyR⟩ := neighbor_to_cut_of_connected huniv_conn (Finset.mem_univ v) Finset.sdiff_subset hRne hRclosed
          have hSK_conn : IsSetConnected G (insert v K) := by
            have hKconn := bComp_restrict_connected (G := G) (T := Finset.univ.erase v) a
            have hreach_v : ∀ x ∈ insert v K, (restrictGraph G (insert v K)).Reachable v x := fun x hx =>
              (Finset.mem_insert.mp hx).elim (fun h => h ▸ SimpleGraph.Reachable.refl _) fun hxK =>
                (SimpleGraph.Adj.reachable (show (restrictGraph G (insert v K)).Adj v y_K from
                  ⟨hvyK, Finset.mem_insert_self v K, Finset.mem_insert_of_mem hyK⟩)).trans
                  (reachable_mono_restrict (Finset.subset_insert v K) (hKconn y_K hyK x hxK))
            exact fun x hx y hy => (hreach_v x hx).symm.trans (hreach_v y hy)
          have hdeg_v_lt : (G.neighborFinset v ∩ insert v K).card < Δ := by
            have hyR_not : y_R ∉ insert v K := fun h =>
              (Finset.mem_insert.mp h).elim (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyR).1).1 (Finset.mem_sdiff.mp hyR).2
            have hsub_er : G.neighborFinset v ∩ insert v K ⊆ (G.neighborFinset v).erase y_R := fun x hx =>
              Finset.mem_erase.mpr ⟨fun hEq : x = y_R => hyR_not (hEq ▸ (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩
            exact (Finset.card_le_card hsub_er).trans_lt
              ((Finset.card_erase_lt_of_mem ((G.mem_neighborFinset v y_R).mpr hvyR)).trans_le (hdeg v))
          obtain ⟨col2, hcol2⟩ := partial_coloring_of_deg_lt hSK_conn
            (fun u _ => (Finset.card_le_card Finset.inter_subset_left).trans (hdeg u)) (Finset.mem_insert_self v K) hdeg_v_lt
          let col2' : V → Fin Δ := fun u => swapFin (col2 v) ⟨0, hΔpos⟩ (col2 u)
          have hcol2' : IsPartialColoring G Δ (insert v K) col2' := fun x hx y hy hxy hEq =>
            hcol2 x hx y hy hxy (swapFin_injective _ _ hEq)
          have hcol2'_v : col2' v = ⟨0, hΔpos⟩ := by simp [col2', swapFin]
          let U' := U \ K
          have hU'closed : ∀ x ∈ U', ∀ y, Gv.Adj x y → y ∈ U' := fun x hx y hxy =>
            Finset.mem_sdiff.mpr ⟨hUclosed x (Finset.mem_sdiff.mp hx).1 y hxy,
              fun hyK => (Finset.mem_sdiff.mp hx).2 (hKclosed y hyK x hxy.symm)⟩
          have hU'card : U'.card ≤ m := by
            have hlt : U'.card < U.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun hEq => (Finset.mem_sdiff.mp (hEq ▸ haU)).2 (mem_bComp_self Gv a)⟩)
            linarith
          obtain ⟨col1, hcol1, hcol1_v⟩ := ih U' (Finset.sdiff_subset.trans hUsub) hU'closed hU'card
          have hv_notK : v ∉ K := fun hvK => (Finset.mem_erase.mp (hKsub hvK)).1 rfl
          refine ⟨fun u => if u ∈ K then col2' u else col1 u, ?_, by simp [hv_notK, hcol1_v]⟩
          intro x hx y hy hxy
          by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
          · simp only [hxK, hyK, ↓reduceIte]; exact hcol2' x (Finset.mem_insert_of_mem hxK) y (Finset.mem_insert_of_mem hyK) hxy
          · have hy_eq_v : y = v := by
              by_contra hyv; exact hyK (hKclosed x hxK y ⟨hxy, hKsub hxK, hUsub ((Finset.mem_insert.mp hy).resolve_left hyv)⟩)
            rcases hy_eq_v with rfl; simp only [hxK, hyK, ↓reduceIte, hcol1_v, ← hcol2'_v]
            exact hcol2' x (Finset.mem_insert_of_mem hxK) y (Finset.mem_insert_self y K) hxy
          · have hx_eq_v : x = v := by
              by_contra hxv; exact hxK (hKclosed y hyK x ⟨hxy.symm, hKsub hyK, hUsub ((Finset.mem_insert.mp hx).resolve_left hxv)⟩)
            rcases hx_eq_v with rfl; simp only [hxK, hyK, ↓reduceIte, hcol1_v, ← hcol2'_v]
            exact hcol2' x (Finset.mem_insert_self x K) y (Finset.mem_insert_of_mem hyK) hxy
          · simp only [hxK, hyK, ↓reduceIte]
            exact hcol1 x ((Finset.mem_insert.mp hx).elim (fun h => h ▸ Finset.mem_insert_self v U')
                (fun h => Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h, hxK⟩)))
              y ((Finset.mem_insert.mp hy).elim (fun h => h ▸ Finset.mem_insert_self v U')
                (fun h => Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h, hyK⟩))) hxy
        · exact ⟨fun _ => ⟨0, hΔpos⟩, (Finset.not_nonempty_iff_eq_empty.mp hUne).symm ▸ hempty, rfl⟩
  obtain ⟨col, hcol, -⟩ := hglue (Finset.univ.erase v).card (Finset.univ.erase v)
    (Finset.Subset.refl _) (fun _ _ _ hxy => hxy.2.2) (le_refl _)
  exact coloring_of_partial_univ (Finset.insert_erase (Finset.mem_univ v) ▸ hcol)

/-! ### Case B2: Lovász's Cherry Lemma for 2-connected `Δ`-regular non-complete graphs -/

private def cutCompPairs [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) : Finset (V × Finset V) :=
  T.biUnion fun u =>
    (((T.erase u).image fun a => bComp (restrictGraph G (T.erase u)) a).filter
      fun A => A.card < (T.erase u).card).image (fun A => (u, A))

private lemma mem_cutCompPairs [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset V} {u : V} {A : Finset V} :
    (u, A) ∈ cutCompPairs G T ↔
      u ∈ T ∧ (∃ a ∈ T.erase u, A = bComp (restrictGraph G (T.erase u)) a) ∧
      A.card < (T.erase u).card := by
  simp only [cutCompPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  exact ⟨fun ⟨_, hu', _, ⟨⟨a, ha, hA⟩, hlt⟩, rfl, hEq⟩ =>
      ⟨hu', ⟨a, ha, hEq.symm.trans hA.symm⟩, hEq ▸ hlt⟩,
    fun ⟨hu, ⟨a, ha, hA⟩, hlt⟩ => ⟨u, hu, A, ⟨⟨a, ha, hA.symm⟩, hlt⟩, rfl, rfl⟩⟩

private lemma non_cut_of_min_sep [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {T : Finset V} (hTconn : IsSetConnected G T)
    {u : V} {A : Finset V} (hu : u ∈ T) (ha_ex : ∃ a ∈ T.erase u, A = bComp (restrictGraph G (T.erase u)) a)
    (hmin : ∀ u' ∈ T, ∀ a' ∈ T.erase u',
      let A' := bComp (restrictGraph G (T.erase u')) a'
      A' ⊆ A → A'.card < (T.erase u').card → A.card ≤ A'.card) :
    ∀ y ∈ A, IsSetConnected G (T.erase y) ∧
      ∀ w ∈ A.erase y, (restrictGraph G ((insert u A).erase y)).Reachable w u := by
  obtain ⟨a, ha, rfl⟩ := ha_ex
  let A := bComp (restrictGraph G (T.erase u)) a
  have hAsub : A ⊆ T.erase u := bComp_restrict_subset ha
  have hAclosed : ∀ x ∈ A, ∀ z, (restrictGraph G (T.erase u)).Adj x z → z ∈ A :=
    fun _ hx _ hxz => bComp_closed _ a hx hxz
  intro y hyA
  have hyT : y ∈ T := Finset.mem_of_mem_erase (hAsub hyA)
  have huy : u ≠ y := (Finset.mem_erase.mp (hAsub hyA)).1.symm
  have hu_in_Ty : u ∈ T.erase y := Finset.mem_erase.mpr ⟨huy, hu⟩
  let Ku := bComp (restrictGraph G (T.erase y)) u
  have hTA_sub : T \ A ⊆ Ku := fun z hz => by
    rcases Finset.mem_sdiff.mp hz with ⟨hzT, hznotA⟩
    rcases hTconn z hzT u hu with ⟨w⟩
    let p := w.toPath
    have hy_not_p : y ∉ p.1.support := fun hy_p =>
      path_avoids_separated_comp hAsub hAclosed p.1 p.2 hznotA
        (fun huA => (Finset.mem_erase.mp (hAsub huA)).1 rfl) y hy_p hyA
    exact (mem_bComp_iff (restrictGraph G (T.erase y)) u z).mpr ⟨(walkInErase p.1 hy_not_p).reverse⟩
  have hKu_eq : Ku = T.erase y := by
    apply Finset.Subset.antisymm (bComp_restrict_subset hu_in_Ty)
    by_contra hnot
    obtain ⟨b, hbTy, hbnotKu⟩ : ∃ b ∈ T.erase y, b ∉ Ku := by
      have : ¬ ∀ b ∈ T.erase y, b ∈ Ku := hnot; push Not at this; exact this
    let B := bComp (restrictGraph G (T.erase y)) b
    have hBsub_A : B ⊆ A.erase y := fun x hx => by
      have hxTy : x ∈ T.erase y := bComp_restrict_subset hbTy hx
      have hxnotKu : x ∉ Ku := fun hxKu =>
        hbnotKu ((mem_bComp_iff (restrictGraph G (T.erase y)) u b).mpr
          (((mem_bComp_iff (restrictGraph G (T.erase y)) u x).mp hxKu).trans
            ((mem_bComp_iff (restrictGraph G (T.erase y)) b x).mp hx).symm))
      have hxA : x ∈ A := by
        by_contra hxnotA
        exact hxnotKu (hTA_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hxTy, hxnotA⟩))
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxTy).1, hxA⟩
    have hBltA : B.card < A.card :=
      (Finset.card_le_card hBsub_A).trans_lt (Finset.card_erase_lt_of_mem hyA)
    have hBltTy : B.card < (T.erase y).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨bComp_restrict_subset hbTy, fun hEq =>
        (Finset.mem_erase.mp (hAsub (Finset.mem_of_mem_erase (hBsub_A (hEq ▸ hu_in_Ty))))).1 rfl⟩)
    have hge := hmin y hyT b hbTy (hBsub_A.trans (Finset.erase_subset y A)) hBltTy
    linarith
  have hTy_conn : IsSetConnected G (T.erase y) := hKu_eq ▸ bComp_restrict_connected u
  refine ⟨hTy_conn, fun w hw => ?_⟩
  rcases hTy_conn w (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
    Finset.mem_of_mem_erase (hAsub (Finset.mem_of_mem_erase hw))⟩) u hu_in_Ty with ⟨q⟩
  have hind : ∀ {x u' : V} (p : (restrictGraph G (T.erase y)).Walk x u'), u' = u → x ∈ A.erase y →
      (restrictGraph G ((insert u A).erase y)).Reachable x u := by
    intro x u' p; induction p with
    | nil => intro hu' _; exact hu' ▸ SimpleGraph.Reachable.refl _
    | @cons x v _ hxv _ ihp =>
        intro hu' hxAy
        have hxA : x ∈ A := Finset.mem_of_mem_erase hxAy
        have hx_in : x ∈ (insert u A).erase y :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxAy).1, Finset.mem_insert_of_mem hxA⟩
        by_cases hvu : v = u
        · have hadj : (restrictGraph G ((insert u A).erase y)).Adj x u :=
            ⟨hvu ▸ hxv.1, hx_in, Finset.mem_erase.mpr ⟨huy, Finset.mem_insert_self u A⟩⟩
          exact SimpleGraph.Adj.reachable hadj
        · have hvA : v ∈ A := hAclosed x hxA v ⟨hxv.1, hAsub hxA,
            Finset.mem_erase.mpr ⟨hvu, Finset.mem_of_mem_erase hxv.2.2⟩⟩
          have hvAy : v ∈ A.erase y := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxv.2.2).1, hvA⟩
          have hadj : (restrictGraph G ((insert u A).erase y)).Adj x v :=
            ⟨hxv.1, hx_in, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hvAy).1, Finset.mem_insert_of_mem hvA⟩⟩
          exact (SimpleGraph.Adj.reachable hadj).trans (ihp hu' hvAy)
  exact hind q rfl hw

private lemma exists_cherry_connected_del [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = Δ)
    (hΔ : 3 ≤ Δ) (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (h2conn : ∀ v : V, IsSetConnected G (Finset.univ.erase v)) :
    ∃ a b c : V, G.Adj c a ∧ G.Adj c b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      IsSetConnected G ((Finset.univ.erase a).erase b) := by
  obtain ⟨x⟩ := hconn.nonempty
  let Vx := Finset.univ.erase x
  have hVx_conn : IsSetConnected G Vx := h2conn x
  let P := cutCompPairs G Vx
  by_cases hP : P.Nonempty
  · obtain ⟨⟨u₁, A₁⟩, h1P, h1min⟩ := Finset.exists_min_image P (fun p => p.2.card) hP
    obtain ⟨hu₁Vx, ⟨a₁, ha₁, rfl⟩, hA₁lt⟩ := mem_cutCompPairs.mp h1P
    let A₁ := bComp (restrictGraph G (Vx.erase u₁)) a₁
    have hA₁sub : A₁ ⊆ Vx.erase u₁ := bComp_restrict_subset ha₁
    have hA₁closed : ∀ v ∈ A₁, ∀ w, (restrictGraph G (Vx.erase u₁)).Adj v w → w ∈ A₁ :=
      fun _ hv _ hvw => bComp_closed _ a₁ hv hvw
    have h1prop := non_cut_of_min_sep hVx_conn hu₁Vx ⟨a₁, ha₁, rfl⟩
      (fun u' hu' a' ha' _ hlt => h1min (u', _) (mem_cutCompPairs.mpr ⟨hu', ⟨a', ha', rfl⟩, hlt⟩))
    let R := (Vx.erase u₁) \ A₁
    have hRne : R.Nonempty := by
      by_contra hRe
      have := Finset.card_le_card (fun z hz => by
        by_contra hzA; exact hRe ⟨z, Finset.mem_sdiff.mpr ⟨hz, hzA⟩⟩ : Vx.erase u₁ ⊆ A₁)
      linarith
    let P₂ := P.filter (fun p => p.2 ⊆ R)
    have hP₂ne : P₂.Nonempty := by
      obtain ⟨b₀, hb₀R⟩ := hRne
      have hb₀ : b₀ ∈ Vx.erase u₁ := (Finset.mem_sdiff.mp hb₀R).1
      let B₀ := bComp (restrictGraph G (Vx.erase u₁)) b₀
      have hB₀subR : B₀ ⊆ R := fun z hz => Finset.mem_sdiff.mpr ⟨bComp_restrict_subset hb₀ hz, fun hzA₁ =>
        (Finset.mem_sdiff.mp hb₀R).2 ((mem_bComp_iff (restrictGraph G (Vx.erase u₁)) a₁ b₀).mpr
          (((mem_bComp_iff (restrictGraph G (Vx.erase u₁)) a₁ z).mp hzA₁).trans
            ((mem_bComp_iff (restrictGraph G (Vx.erase u₁)) b₀ z).mp hz).symm))⟩
      have hB₀lt : B₀.card < (Vx.erase u₁).card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨bComp_restrict_subset hb₀,
          fun hEq => (Finset.mem_sdiff.mp (hB₀subR (hEq ▸ ha₁))).2 (mem_bComp_self _ a₁)⟩)
      exact ⟨(u₁, B₀), Finset.mem_filter.mpr
        ⟨mem_cutCompPairs.mpr ⟨hu₁Vx, ⟨b₀, hb₀, rfl⟩, hB₀lt⟩, hB₀subR⟩⟩
    obtain ⟨⟨u₂, A₂⟩, h2P₂, h2min⟩ := Finset.exists_min_image P₂ (fun p => p.2.card) hP₂ne
    have hA₂subR : A₂ ⊆ R := (Finset.mem_filter.mp h2P₂).2
    obtain ⟨hu₂Vx, ⟨a₂, ha₂, rfl⟩, hA₂lt⟩ := mem_cutCompPairs.mp (Finset.mem_filter.mp h2P₂).1
    let A₂ := bComp (restrictGraph G (Vx.erase u₂)) a₂
    have hA₂sub : A₂ ⊆ Vx.erase u₂ := bComp_restrict_subset ha₂
    have hA₂closed : ∀ v ∈ A₂, ∀ w, (restrictGraph G (Vx.erase u₂)).Adj v w → w ∈ A₂ :=
      fun _ hv _ hvw => bComp_closed _ a₂ hv hvw
    have h2prop := non_cut_of_min_sep hVx_conn hu₂Vx ⟨a₂, ha₂, rfl⟩
      (fun u' hu' a' ha' hsubA₂ hlt => h2min (u', _) (Finset.mem_filter.mpr
        ⟨mem_cutCompPairs.mpr ⟨hu', ⟨a', ha', rfl⟩, hlt⟩, hsubA₂.trans hA₂subR⟩))
    have hu₂_not_A₁ : u₂ ∉ A₁ := fun hu₂A₁ => by
      have hEq : A₂ = Vx.erase u₂ := Finset.Subset.antisymm hA₂sub fun z hz =>
        (mem_bComp_iff (restrictGraph G (Vx.erase u₂)) a₂ z).mpr ((h1prop u₂ hu₂A₁).1 a₂ ha₂ z hz)
      have hlt : A₂.card < (Vx.erase u₂).card := hA₂lt
      rw [hEq] at hlt; linarith
    have hu₁_not_A₂ : u₁ ∉ A₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hA₂subR h)).1).1 rfl
    have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun _ hv1 hv2 => (Finset.mem_sdiff.mp (hA₂subR hv2)).2 hv1
    have h_er_comm : ∀ u : V, (Finset.univ.erase u).erase x = Vx.erase u := fun u => by
      ext v; simp only [Vx, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    obtain ⟨y, hyA₁, hxy⟩ := neighbor_to_cut_of_connected (h2conn u₁)
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu₁Vx).1.symm, Finset.mem_univ x⟩)
      (by rw [h_er_comm u₁]; exact hA₁sub) ⟨a₁, mem_bComp_self _ a₁⟩
      (fun v hv w hvw => hA₁closed v hv w (by rwa [← h_er_comm u₁]))
    obtain ⟨z, hzA₂, hxz⟩ := neighbor_to_cut_of_connected (h2conn u₂)
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu₂Vx).1.symm, Finset.mem_univ x⟩)
      (by rw [h_er_comm u₂]; exact hA₂sub) ⟨a₂, mem_bComp_self _ a₂⟩
      (fun v hv w hvw => hA₂closed v hv w (by rwa [← h_er_comm u₂]))
    have hyz_ne : y ≠ z := fun hEq => Finset.disjoint_left.mp hdisj hyA₁ (hEq ▸ hzA₂)
    have hyz_nadj : ¬ G.Adj y z := fun hyz =>
      (Finset.mem_sdiff.mp (hA₂subR hzA₂)).2
        (hA₁closed y hyA₁ z ⟨hyz, hA₁sub hyA₁, (Finset.mem_sdiff.mp (hA₂subR hzA₂)).1⟩)
    let U := (Finset.univ.erase y).erase z
    have hreach_M : ∀ w ∈ Vx, w ∉ A₁ → w ∉ A₂ → (restrictGraph G U).Reachable w u₁ := by
      intro w hwVx hw1 hw2
      rcases hVx_conn w hwVx u₁ hu₁Vx with ⟨p0⟩
      let p := p0.toPath
      have hy_not : y ∉ p.1.support := fun hyp => path_avoids_separated_comp hA₁sub hA₁closed p.1 p.2
        hw1 (fun h => (Finset.mem_erase.mp (hA₁sub h)).1 rfl) y hyp hyA₁
      have hz_not : z ∉ p.1.support := fun hzp =>
        path_avoids_separated_comp hA₂sub hA₂closed p.1 p.2 hw2 hu₁_not_A₂ z hzp hzA₂
      have hsubU : (Vx.erase y).erase z ⊆ U := fun v hv => by
        simp only [U, Vx, Finset.mem_erase] at hv ⊢; exact ⟨hv.1, hv.2.1, Finset.mem_univ v⟩
      exact reachable_mono_restrict hsubU
        ⟨walkInErase (walkInErase p.1 hy_not) (by rw [support_walkInErase]; exact hz_not)⟩
    have hu₂_to_u₁ : (restrictGraph G U).Reachable u₂ u₁ :=
      hreach_M u₂ hu₂Vx hu₂_not_A₁ (fun h => (Finset.mem_erase.mp (hA₂sub h)).1 rfl)
    have hVx_reach : ∀ w ∈ U, w ≠ x → (restrictGraph G U).Reachable w u₁ := by
      intro w hwU hwx
      have hwVx : w ∈ Vx := Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩
      have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hwU).2).1
      have hwz : w ≠ z := (Finset.mem_erase.mp hwU).1
      by_cases hw1 : w ∈ A₁
      · have hsub1 : (insert u₁ A₁).erase y ⊆ U := fun v hv => by
          rcases Finset.mem_erase.mp hv with ⟨hvy, hv1⟩
          refine Finset.mem_erase.mpr ⟨fun hvz => ?_, Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ v⟩⟩
          exact (Finset.mem_insert.mp hv1).elim (fun h => hu₁_not_A₂ (h ▸ hvz ▸ hzA₂))
            (fun h => Finset.disjoint_left.mp hdisj h (hvz ▸ hzA₂))
        exact reachable_mono_restrict hsub1 ((h1prop y hyA₁).2 w (Finset.mem_erase.mpr ⟨hwy, hw1⟩))
      · by_cases hw2 : w ∈ A₂
        · have hsub2 : (insert u₂ A₂).erase z ⊆ U := fun v hv => by
            rcases Finset.mem_erase.mp hv with ⟨hvz, hv2⟩
            refine Finset.mem_erase.mpr ⟨hvz, Finset.mem_erase.mpr ⟨fun hvy => ?_, Finset.mem_univ v⟩⟩
            exact (Finset.mem_insert.mp hv2).elim (fun h => hu₂_not_A₁ (h ▸ hvy ▸ hyA₁))
              (fun h => Finset.disjoint_left.mp hdisj (hvy ▸ hyA₁) h)
          exact (reachable_mono_restrict hsub2
            ((h2prop z hzA₂).2 w (Finset.mem_erase.mpr ⟨hwz, hw2⟩))).trans hu₂_to_u₁
        · exact hreach_M w hwVx hw1 hw2
    have hU_conn : IsSetConnected G U := by
      have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hxz.ne, Finset.mem_erase.mpr ⟨hxy.ne, Finset.mem_univ x⟩⟩
      have hx_reach : (restrictGraph G U).Reachable x u₁ := by
        have hpos : 0 < (((G.neighborFinset x).erase y).erase z).card := by
          have h2 : ((G.neighborFinset x).erase y).card = Δ - 1 := by
            rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy), ← SimpleGraph.degree, hreg x]
          have h3 : (((G.neighborFinset x).erase y).erase z).card = Δ - 2 := by
            rw [Finset.card_erase_of_mem
              (Finset.mem_erase.mpr ⟨hyz_ne.symm, (G.mem_neighborFinset x z).mpr hxz⟩), h2]
            exact Nat.sub_sub Δ 1 1
          rw [h3]; exact Nat.sub_pos_of_lt (by linarith)
        obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
        have hw₀z := Finset.mem_erase.mp hw₀
        have hw₀y := Finset.mem_erase.mp hw₀z.2
        have hxw₀ : G.Adj x w₀ := (G.mem_neighborFinset x w₀).mp hw₀y.2
        have hadj : (restrictGraph G U).Adj x w₀ :=
          ⟨hxw₀, hxU, Finset.mem_erase.mpr ⟨hw₀z.1, Finset.mem_erase.mpr ⟨hw₀y.1, Finset.mem_univ w₀⟩⟩⟩
        exact (SimpleGraph.Adj.reachable hadj).trans (hVx_reach w₀ hadj.2.2 hxw₀.ne.symm)
      intro v₁ hv₁ v₂ hv₂
      have hr : ∀ v ∈ U, (restrictGraph G U).Reachable v u₁ := fun v hv => by
        by_cases h : v = x
        · exact h ▸ hx_reach
        · exact hVx_reach v hv h
      exact (hr v₁ hv₁).trans (hr v₂ hv₂).symm
    exact ⟨y, z, x, hxy, hxz, hyz_ne, hyz_nadj, hU_conn⟩
  · have hw_ex : ∃ w : V, w ≠ x ∧ ¬ G.Adj x w := by
      by_contra hAll; push Not at hAll
      have hdeg_x : G.degree x = Fintype.card V - 1 := by
        have hnf : G.neighborFinset x = Finset.univ.erase x := by
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.ne.symm, fun h => hAll w h⟩
        rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      obtain ⟨u, v, huv, hnadj⟩ := hnc
      have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := fun w hw => by
        have huw := (G.mem_neighborFinset u w).mp hw
        exact Finset.mem_erase.mpr ⟨fun h : w = v => hnadj (h ▸ huw),
          Finset.mem_erase.mpr ⟨huw.ne.symm, Finset.mem_univ w⟩⟩
      have hlt : G.degree u < Fintype.card V - 1 := by
        calc G.degree u ≤ ((Finset.univ.erase u).erase v).card := Finset.card_le_card hsub
          _ < (Finset.univ.erase u).card :=
              Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
          _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have := hreg x; have := hreg u; linarith
    obtain ⟨w, hwx, hxnadj⟩ := hw_ex
    rcases hconn x w with ⟨p0⟩
    let p := p0.toPath
    cases hp_eq : p.1 with
    | nil => exact False.elim (hwx rfl)
    | @cons _ x₁ _ hxx₁ q =>
        have hp' := (SimpleGraph.Walk.cons_isPath_iff hxx₁ q).mp (hp_eq ▸ p.2)
        have hfind : ∀ {u w' : V} (r : G.Walk u w'), ¬ G.Adj x w' → G.Adj x u → x ∉ r.support →
            ∃ c b : V, G.Adj x c ∧ G.Adj c b ∧ b ≠ x ∧ ¬ G.Adj x b := by
          intro u w' r; induction r with
          | nil => intro hwn hxu _; exact False.elim (hwn hxu)
          | @cons u v _ huv q' ihr =>
              intro hwn hxu hx_not
              by_cases hxv : G.Adj x v
              · exact ihr hwn hxv (fun h => hx_not (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u h))
              · exact ⟨u, v, hxu, huv, fun hEq => hx_not (by
                  rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u (hEq ▸ SimpleGraph.Walk.start_mem_support q')), hxv⟩
        obtain ⟨c, b, hxc, hcb, hbx, hxb_nadj⟩ := hfind q hxnadj hxx₁ hp'.2
        have hbVx : b ∈ Vx := Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ b⟩
        have hconn_del : IsSetConnected G (Vx.erase b) := fun v₁ hv₁ v₂ hv₂ => by
          let A := bComp (restrictGraph G (Vx.erase b)) v₁
          have hAge : (Vx.erase b).card ≤ A.card := by
            by_contra hlt
            exact hP ⟨(b, A), mem_cutCompPairs.mpr ⟨hbVx, ⟨v₁, hv₁, rfl⟩, Nat.lt_of_not_ge hlt⟩⟩
          have hAeq : A = Vx.erase b := Finset.eq_of_subset_of_card_le (bComp_restrict_subset hv₁) hAge
          have hv₂A : v₂ ∈ A := hAeq.symm ▸ hv₂
          exact (mem_bComp_iff (restrictGraph G (Vx.erase b)) v₁ v₂).mp hv₂A
        exact ⟨x, b, c, hxc.symm, hcb, hbx.symm, hxb_nadj, hconn_del⟩

end BrooksHelpers

/-! ### Main Theorem: Brooks' Vertex-Coloring Theorem (1941) -/

/-- **Brooks' Vertex-Coloring Theorem (1941):**
Every connected finite simple graph `G : SimpleGraph V` with `G.maxDegree ≥ 3` that is not
complete has a proper `G.maxDegree`-coloring. -/
theorem brooks_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : 3 ≤ G.maxDegree)
    (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) :
    Nonempty (G.Coloring (Fin G.maxDegree)) := by
  let Δ := G.maxDegree
  have hΔpos : 0 < Δ := by dsimp only [Δ]; linarith
  have hdeg_univ : ∀ v ∈ (Finset.univ : Finset V), (G.neighborFinset v ∩ Finset.univ).card ≤ Δ :=
    fun v _ => by rw [Finset.inter_univ]; exact G.degree_le_maxDegree v
  by_cases hlt : ∃ r : V, G.degree r < Δ
  · obtain ⟨r, hr⟩ := hlt
    obtain ⟨col, hcol⟩ := partial_coloring_of_deg_lt (isSetConnected_univ hconn) hdeg_univ
      (Finset.mem_univ r) (by rw [Finset.inter_univ]; exact hr)
    exact coloring_of_partial_univ hcol
  · have hreg : ∀ v : V, G.degree v = Δ := fun v =>
      le_antisymm (G.degree_le_maxDegree v) (Nat.le_of_not_lt fun h => hlt ⟨v, h⟩)
    by_cases hcut : ∃ v : V, ¬ IsSetConnected G (Finset.univ.erase v)
    · obtain ⟨v, hv⟩ := hcut
      exact brooks_of_cut_vertex hconn (fun u => G.degree_le_maxDegree u) hΔpos hv
    · have h2conn : ∀ v : V, IsSetConnected G (Finset.univ.erase v) := fun v => by
        by_contra hv; exact hcut ⟨v, hv⟩
      obtain ⟨a, b, c, hca, hcb, hab, hab_nadj, hSconn⟩ :=
        exists_cherry_connected_del hconn hreg hΔ hnc h2conn
      let S := (Finset.univ.erase a).erase b
      have hcS : c ∈ S :=
        Finset.mem_erase.mpr ⟨hcb.ne, Finset.mem_erase.mpr ⟨hca.ne, Finset.mem_univ c⟩⟩
      obtain ⟨L, hord, hnd, hLmem⟩ := exists_goodOrder hcS hSconn
      let C₀ : Finset V := {a, b}
      have hcol₀ : IsPartialColoring G Δ C₀ (fun _ => ⟨0, hΔpos⟩) := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact False.elim (huv.ne rfl)
        · rw [Finset.mem_singleton.mp hv'] at huv; exact False.elim (hab_nadj huv)
        · rw [Finset.mem_singleton.mp hu'] at huv; exact False.elim (hab_nadj huv.symm)
        · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at huv
          exact False.elim (huv.ne rfl)
      have hmemL : ∀ v ∈ L, v ∈ Finset.univ ∧ v ∉ C₀ := fun v hv => by
        have hvS := (hLmem v).mp hv
        exact ⟨Finset.mem_univ v, fun hvC => (Finset.mem_insert.mp hvC).elim
          (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hvS).2).1 h)
          (fun h => (Finset.mem_erase.mp hvS).1 (Finset.mem_singleton.mp h))⟩
      obtain ⟨col, hcol⟩ := greedy_extend hdeg_univ L C₀ (fun _ => ⟨0, hΔpos⟩) hord hnd
        (Finset.subset_univ C₀) hcol₀ hmemL
        (Or.inr ⟨a, b, Finset.mem_insert_self a {b},
          Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab, hca, hcb, rfl⟩)
      have hfull : C₀ ∪ L.toFinset = Finset.univ := by
        ext v; simp only [C₀, S, Finset.mem_union, List.mem_toFinset, hLmem,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
        tauto
      exact coloring_of_partial_univ (hfull ▸ hcol)

/-! ### Sharpness: Complete graphs `K_{Δ+1}` and odd cycles `C_{2k+1}` -/

/-- The complete graph `K_{Δ+1}` has `maxDegree = Δ`. -/
theorem complete_graph_maxDegree (Δ : ℕ) :
    (⊤ : SimpleGraph (Fin (Δ + 1))).maxDegree = Δ := by
  have hdeg : ∀ v : Fin (Δ + 1), (⊤ : SimpleGraph (Fin (Δ + 1))).degree v = Δ := fun v => by
    have hnf : (⊤ : SimpleGraph (Fin (Δ + 1))).neighborFinset v = Finset.univ.erase v := by
      ext w; simp [ne_comm]
    rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]; rfl
  exact le_antisymm
    (SimpleGraph.maxDegree_le_of_forall_degree_le _ Δ (fun v => le_of_eq (hdeg v)))
    ((hdeg ⟨0, Nat.succ_pos Δ⟩).symm.trans_le (SimpleGraph.degree_le_maxDegree _ _))

/-- **Sharpness of Brooks' Theorem (Complete Graphs):**
For every `Δ : ℕ`, the complete graph `K_{Δ+1}` (`maxDegree = Δ`) has no proper `Δ`-coloring. -/
theorem complete_graph_needs_succ_maxDegree_colors (Δ : ℕ) :
    ¬ Nonempty ((⊤ : SimpleGraph (Fin (Δ + 1))).Coloring (Fin Δ)) := by
  rintro ⟨C⟩
  have hinj : Function.Injective C := fun u v hEq => by by_contra hne; exact C.valid hne hEq
  have hle : Fintype.card (Fin (Δ + 1)) ≤ Fintype.card (Fin Δ) := Fintype.card_le_of_injective C hinj
  simp only [Fintype.card_fin] at hle; linarith

/-- **Sharpness of Brooks' Theorem (Odd Cycles):**
For every `k ≥ 1`, the odd cycle `C_{2k+1}` (`maxDegree = 2`) has no proper `2`-coloring. -/
theorem odd_cycle_needs_three_vertex_colors {k : ℕ} (hk : 1 ≤ k) :
    ¬ Nonempty ((SimpleGraph.cycleGraph (2 * k + 1)).Coloring (Fin 2)) := by
  cases k with
  | zero => linarith
  | succ j =>
      rintro ⟨C⟩
      let n : ℕ := 2 * j + 3
      have hadj : ∀ (i : ℕ) (hi : i + 1 < n),
          (SimpleGraph.cycleGraph n).Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ := fun i hi =>
        SimpleGraph.cycleGraph_adj.mpr (Or.inr (by simp [Fin.ext_iff, Fin.sub_val_of_le]))
      have hfin2 : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by
        intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
        have h2 : ∀ {x : ℕ}, x < 2 → x = 0 ∨ x = 1 := fun {x} hx => by
          cases x with | zero => left; rfl | succ x' => right; linarith
        apply Fin.ext
        rcases h2 ha with rfl | rfl <;> rcases h2 hb with rfl | rfl <;> rcases h2 hc with rfl | rfl <;>
          first | rfl | exact False.elim (hab rfl) | exact False.elim (hbc rfl)
      have heven : ∀ (m : ℕ) (hm : 2 * m < n), C ⟨2 * m, hm⟩ = C ⟨0, Nat.succ_pos _⟩ := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro hm
            have h1 := C.valid (hadj (2 * m) (by linarith))
            have h2 := C.valid (hadj (2 * m + 1) (by linarith))
            exact (hfin2 _ _ _ h1 h2).symm.trans (ih (by linarith))
      have hwrap : (SimpleGraph.cycleGraph n).Adj ⟨2 * j + 2, by dsimp only [n]; linarith⟩
          ⟨0, Nat.succ_pos _⟩ :=
        (show (SimpleGraph.cycleGraph (2 * j + 3)).Adj 0 (Fin.last (2 * j + 2)) by
          simp [SimpleGraph.cycleGraph_adj]).symm
      exact C.valid hwrap (heven (j + 1) (by dsimp only [n]; linarith))

end ExactFlickerTheorem.Research.PegBoardSprint34
