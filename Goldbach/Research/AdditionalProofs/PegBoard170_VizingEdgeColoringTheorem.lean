import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #170 — Vizing's Edge-Coloring Theorem (1964)

Pure discrete (`ℕ` / `Finset` / `SimpleGraph`, zero `ℝ` / `ℂ`) formalization of
**Vizing's Edge-Coloring Theorem (1964)** together with odd-cycle sharpness:

1. **Proper edge-coloring (`IsProperEdgeColoring`):**
   A function `f : Sym2 V → Fin k` assigns distinct colors to distinct edges of `G`
   sharing a common endpoint.
2. **Vizing's Theorem (`vizing_edge_coloring_theorem`):**
   Every finite simple graph `G : SimpleGraph V` has a proper edge-coloring using at most
   `G.maxDegree + 1` colors, proved constructively via edge-count induction, maximal Vizing fans,
   fan rotation, and alternating `(c, d)`-Kempe component swaps.
3. **Sharpness (`odd_cycle_maxDegree_eq_two` & `odd_cycle_needs_three_edge_colors`):**
   Every odd cycle `cycleGraph (2 * k + 1)` (`k ≥ 1`) has maximum degree `2` and has no
   proper `2`-edge-coloring, showing `G.maxDegree + 1` is tight.
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint34

open Finset SimpleGraph

/-- A function `f : Sym2 V → Fin k` is a proper `k`-edge-coloring of `G` if any two distinct
edges of `G` incident to a common vertex receive distinct colors. -/
def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) (f : Sym2 V → Fin k) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → f s(u, v) ≠ f s(u, w)

/-- Color `c` is free (unused) at vertex `v` in graph `G` under edge-coloring `f`. -/
def isFreeColor {V : Type*} (G : SimpleGraph V) {k : ℕ} (f : Sym2 V → Fin k)
    (v : V) (c : Fin k) : Prop :=
  ∀ w : V, G.Adj v w → f s(v, w) ≠ c

section BasicHelpers

variable {V : Type*}

private instance instDecidableIsFreeColor [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (f : Sym2 V → Fin k) (v : V) (c : Fin k) :
    Decidable (isFreeColor G f v c) := by
  unfold isFreeColor
  infer_instance

private lemma exists_free_color [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (f : Sym2 V → Fin k) {v : V} (hdeg : G.degree v < k) :
    ∃ c : Fin k, isFreeColor G f v c := by
  let used : Finset (Fin k) := (G.neighborFinset v).image (fun w => f s(v, w))
  have hlt : used.card < (Finset.univ : Finset (Fin k)).card := by
    calc
      used.card ≤ (G.neighborFinset v).card := Finset.card_image_le
      _ = G.degree v := rfl
      _ < k := hdeg
      _ = (Finset.univ : Finset (Fin k)).card := by simp
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, fun w hvw hEq => hc (Finset.mem_image.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw, hEq⟩)⟩

/-! ### Constructive connected components and 3-endpoint exclusion in max-degree `≤ 2` graphs -/

private def reachStep [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (S : Finset V) : Finset V :=
  S ∪ S.biUnion (fun u => K.neighborFinset u)

private lemma reachStep_mono [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    {S T : Finset V} (hST : S ⊆ T) : reachStep K S ⊆ reachStep K T := by
  intro x hx
  rcases Finset.mem_union.mp hx with hxS | hxN
  · exact Finset.mem_union_left _ (hST hxS)
  · rcases Finset.mem_biUnion.mp hxN with ⟨u, huS, hux⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hST huS, hux⟩)

private lemma reachStep_iterate_fixpoint [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (s : V) :
    reachStep K ((reachStep K)^[Fintype.card V] {s}) = (reachStep K)^[Fintype.card V] {s} := by
  have hsub : ∀ n : ℕ, (reachStep K)^[n] {s} ⊆ (reachStep K)^[n + 1] {s} := by
    intro n; induction n with
    | zero => exact Finset.subset_union_left
    | succ m ih =>
        simpa only [Function.iterate_succ_apply'] using reachStep_mono K ih
  have hfix : ∀ {n : ℕ}, (reachStep K)^[n + 1] {s} = (reachStep K)^[n] {s} →
      ∀ m : ℕ, (reachStep K)^[n + m] {s} = (reachStep K)^[n] {s} := by
    intro n hEq m; induction m with
    | zero => rfl
    | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
        simpa only [Function.iterate_succ_apply'] using hEq
  by_contra hne
  have hstep : ∀ i ≤ Fintype.card V,
      ((reachStep K)^[i] {s}).card < ((reachStep K)^[i + 1] {s}).card := by
    intro i hi
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub i, fun hEq => hne ?_⟩)
    have h1 := hfix hEq.symm (Fintype.card V - i); rw [Nat.add_sub_of_le hi] at h1
    have h2 := hfix hEq.symm (Fintype.card V - i + 1)
    rw [← Nat.add_assoc, Nat.add_sub_of_le hi, Function.iterate_succ_apply'] at h2
    exact h2.trans h1.symm
  have hgrow : ∀ i ≤ Fintype.card V, i + 1 ≤ ((reachStep K)^[i] {s}).card := by
    intro i; induction i with
    | zero => intro _; simp
    | succ j ih =>
        intro hj; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.le_of_succ_le hj))
          (hstep j (Nat.le_of_succ_le hj)))
  have htoo := hgrow (Fintype.card V) (le_refl _)
  have hle : ((reachStep K)^[Fintype.card V] {s}).card ≤ Fintype.card V := Finset.card_le_univ _
  linarith

private def compFinset [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (s : V) : Finset V :=
  (reachStep K)^[Fintype.card V] {s}

private lemma mem_compFinset_self [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (s : V) : s ∈ compFinset K s := by
  have hsub : ∀ n : ℕ, s ∈ (reachStep K)^[n] {s} := by
    intro n; induction n with
    | zero => exact Finset.mem_singleton_self s
    | succ m ih => rw [Function.iterate_succ_apply']; exact Finset.mem_union_left _ ih
  exact hsub (Fintype.card V)

private lemma compFinset_closed [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (s : V)
    {u v : V} (hu : u ∈ compFinset K s) (huv : K.Adj u v) : v ∈ compFinset K s := by
  rw [compFinset, ← reachStep_iterate_fixpoint K s]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, (K.mem_neighborFinset u v).mpr huv⟩)

private lemma mem_compFinset_iff_reachable [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (s u : V) :
    u ∈ compFinset K s ↔ K.Reachable s u := by
  constructor
  · intro hu
    have hgen : ∀ n : ℕ, ∀ x ∈ (reachStep K)^[n] {s}, K.Reachable s x := by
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
    have hwalk : ∀ {a b : V} (w : K.Walk a b), a ∈ compFinset K s → b ∈ compFinset K s := by
      intro a b w; induction w with
      | nil => exact id
      | cons hab _ ih => intro ha; exact ih (compFinset_closed K s ha hab)
    exact hwalk p (mem_compFinset_self K s)

private lemma path_neighbors_in_support {K : SimpleGraph V} :
    ∀ {u v : V} (p : K.Walk u v), p.IsPath → u ≠ v →
      (∃ u' ∈ p.support, K.Adj u u') ∧
      (∃ v' ∈ p.support, K.Adj v v') ∧
      (∀ m ∈ p.support, m ≠ u → m ≠ v →
        ∃ a b, a ∈ p.support ∧ b ∈ p.support ∧ a ≠ b ∧ K.Adj m a ∧ K.Adj m b)
  | _, _, .nil, _, hne => False.elim (hne rfl)
  | u, v, .cons (v := u₁) huu₁ q, hp, _ => by
      have hp' := (SimpleGraph.Walk.cons_isPath_iff huu₁ q).mp hp
      have hsup : (SimpleGraph.Walk.cons huu₁ q).support = u :: q.support := rfl
      by_cases hu₁v : u₁ = v
      · rcases hu₁v with rfl
        cases q with
        | nil =>
            refine ⟨⟨u₁, by simp [hsup], huu₁⟩, ⟨u, by simp [hsup], huu₁.symm⟩, ?_⟩
            intro m hm hmu hmv
            simp only [hsup, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hm
            rcases hm with rfl | rfl
            · exact False.elim (hmu rfl)
            · exact False.elim (hmv rfl)
        | cons h1 q1 =>
            have hnil : (SimpleGraph.Walk.cons h1 q1).Nil :=
              (SimpleGraph.Walk.isPath_iff_nil).mp hp'.1
            exact False.elim (by cases hnil)
      · obtain ⟨⟨u₂, hu₂q, hu₁u₂⟩, ⟨v', hv'q, hvv'⟩, hint⟩ :=
          path_neighbors_in_support q hp'.1 hu₁v
        refine ⟨⟨u₁, by simp [hsup], huu₁⟩, ⟨v', by simp [hsup, hv'q], hvv'⟩, ?_⟩
        intro m hm hmu hmv
        rw [hsup, List.mem_cons] at hm
        rcases hm with rfl | hmq
        · exact False.elim (hmu rfl)
        · by_cases hmu₁ : m = u₁
          · rcases hmu₁ with rfl
            exact ⟨u, u₂, by simp [hsup], by simp [hsup, hu₂q],
              fun hEq => hp'.2 (hEq ▸ hu₂q), huu₁.symm, hu₁u₂⟩
          · obtain ⟨a, b, ha, hb, hab, hma, hmb⟩ := hint m hmq hmu₁ hmv
            exact ⟨a, b, by simp [hsup, ha], by simp [hsup, hb], hab, hma, hmb⟩

private lemma not_three_deg_le_one_in_same_comp [Fintype V] [DecidableEq V]
    {K : SimpleGraph V} [DecidableRel K.Adj] (hdeg2 : ∀ v : V, K.degree v ≤ 2)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : K.degree a ≤ 1) (hdb : K.degree b ≤ 1) (hdc : K.degree c ≤ 1) :
    ¬ (K.Reachable a b ∧ K.Reachable a c) := by
  rintro ⟨⟨wab⟩, ⟨wac⟩⟩
  let p := wab.toPath
  obtain ⟨⟨a', ha'p, haa'⟩, ⟨b', hb'p, hbb'⟩, hint⟩ := path_neighbors_in_support p.1 p.2 hab
  have hclosed : ∀ x ∈ p.1.support, ∀ z : V, K.Adj x z → z ∈ p.1.support := by
    intro x hx z hxz
    by_cases hxa : x = a
    · rcases hxa with rfl
      have hEq := Finset.card_le_one.mp hda _ ((K.mem_neighborFinset x z).mpr hxz)
        _ ((K.mem_neighborFinset x a').mpr haa')
      exact hEq ▸ ha'p
    · by_cases hxb : x = b
      · rcases hxb with rfl
        have hEq := Finset.card_le_one.mp hdb _ ((K.mem_neighborFinset x z).mpr hxz)
          _ ((K.mem_neighborFinset x b').mpr hbb')
        exact hEq ▸ hb'p
      · obtain ⟨n₁, n₂, hn₁p, hn₂p, hne12, hxn₁, hxn₂⟩ := hint x hx hxa hxb
        have hpair : ({n₁, n₂} : Finset V) ⊆ K.neighborFinset x := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (K.mem_neighborFinset x y).mpr hxn₁
          · rw [Finset.mem_singleton.mp hy']; exact (K.mem_neighborFinset x n₂).mpr hxn₂
        have heq_set : ({n₁, n₂} : Finset V) = K.neighborFinset x :=
          Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hne12]; exact hdeg2 x)
        have hz_in : z ∈ ({n₁, n₂} : Finset V) :=
          heq_set ▸ (K.mem_neighborFinset x z).mpr hxz
        rcases Finset.mem_insert.mp hz_in with rfl | hz'
        · exact hn₁p
        · rw [Finset.mem_singleton.mp hz']; exact hn₂p
  have hc_in : c ∈ p.1.support := by
    have hwalk : ∀ {x y : V} (w : K.Walk x y), x ∈ p.1.support → y ∈ p.1.support := by
      intro x y w
      induction w with
      | nil => exact id
      | cons hxy _ ih => intro hx; exact ih (hclosed _ hx _ hxy)
    exact hwalk wac (SimpleGraph.Walk.start_mem_support p.1)
  obtain ⟨n₁, n₂, _, _, hne12, hcn₁, hcn₂⟩ := hint c hc_in hac.symm hbc.symm
  have hpair : ({n₁, n₂} : Finset V) ⊆ K.neighborFinset c := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (K.mem_neighborFinset c y).mpr hcn₁
    · rw [Finset.mem_singleton.mp hy']; exact (K.mem_neighborFinset c n₂).mpr hcn₂
  have h2 : 2 ≤ K.degree c := by
    calc
      2 = ({n₁, n₂} : Finset V).card := (Finset.card_pair hne12).symm
      _ ≤ (K.neighborFinset c).card := Finset.card_le_card hpair
  linarith

/-! ### Alternating `(c, d)`-Kempe subgraph and color swap -/

private def swapColor {k : ℕ} (c d a : Fin k) : Fin k :=
  if a = c then d else if a = d then c else a

private lemma swapColor_injective {k : ℕ} (c d : Fin k) : Function.Injective (swapColor c d) := by
  refine Function.Involutive.injective fun a => ?_
  unfold swapColor
  by_cases hac : a = c
  · rcases hac with rfl; by_cases hcd : a = d <;> simp [hcd, Ne.symm]
  · by_cases had : a = d
    · rcases had with rfl; simp [hac]
    · simp [hac, had]

private def kempeGraph (H : SimpleGraph V) {k : ℕ} (f : Sym2 V → Fin k)
    (c d : Fin k) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ (f s(u, v) = c ∨ f s(u, v) = d)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private instance instDecidableKempeGraph (H : SimpleGraph V) [DecidableRel H.Adj]
    {k : ℕ} (f : Sym2 V → Fin k) (c d : Fin k) : DecidableRel (kempeGraph H f c d).Adj := by
  intro u v; unfold kempeGraph; infer_instance

private lemma kempeGraph_degree_le_two [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} {f : Sym2 V → Fin k}
    (hf : IsProperEdgeColoring H k f) (c d : Fin k) (u : V) :
    (kempeGraph H f c d).degree u ≤ 2 := by
  have hinj : Set.InjOn (fun v => f s(u, v)) ((kempeGraph H f c d).neighborFinset u : Set V) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    have h1 := ((kempeGraph H f c d).mem_neighborFinset u v₁).mp (Finset.mem_coe.mp hv₁)
    have h2 := ((kempeGraph H f c d).mem_neighborFinset u v₂).mp (Finset.mem_coe.mp hv₂)
    by_contra hne; exact hf u v₁ v₂ h1.1 h2.1 hne hEq
  have hsub : ((kempeGraph H f c d).neighborFinset u).image (fun v => f s(u, v)) ⊆ {c, d} := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using
      (((kempeGraph H f c d).mem_neighborFinset u v).mp hv).2
  calc (kempeGraph H f c d).degree u = ((kempeGraph H f c d).neighborFinset u).card := rfl
    _ = (((kempeGraph H f c d).neighborFinset u).image (fun v => f s(u, v))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({c, d} : Finset (Fin k)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma kempeGraph_degree_le_one_of_free [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ} {f : Sym2 V → Fin k}
    (hf : IsProperEdgeColoring H k f) {c d : Fin k} {u : V}
    (hfree : isFreeColor H f u c ∨ isFreeColor H f u d) :
    (kempeGraph H f c d).degree u ≤ 1 := by
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
  have h1 := ((kempeGraph H f c d).mem_neighborFinset u v₁).mp hv₁
  have h2 := ((kempeGraph H f c d).mem_neighborFinset u v₂).mp hv₂
  by_contra hne
  rcases hfree with hfc | hfd
  · exact hf u v₁ v₂ h1.1 h2.1 hne
      ((h1.2.resolve_left (hfc v₁ h1.1)).trans (h2.2.resolve_left (hfc v₂ h2.1)).symm)
  · exact hf u v₁ v₂ h1.1 h2.1 hne
      ((h1.2.resolve_right (hfd v₁ h1.1)).trans (h2.2.resolve_right (hfd v₂ h2.1)).symm)

private def kempeSwap [DecidableEq V] {k : ℕ} (f : Sym2 V → Fin k) (c d : Fin k) (S : Finset V)
    (e : Sym2 V) : Fin k :=
  e.lift ⟨fun u v => if u ∈ S ∧ v ∈ S then swapColor c d (f s(u, v)) else f s(u, v), by
    intro u v; by_cases h : u ∈ S ∧ v ∈ S
    · simp [h, Sym2.eq_swap]
    · have h' : ¬ (v ∈ S ∧ u ∈ S) := fun ⟨hv, hu⟩ => h ⟨hu, hv⟩; simp [h, h', Sym2.eq_swap]⟩

private lemma kempeSwap_eq_of_mem [DecidableEq V] {H : SimpleGraph V} {k : ℕ} {f : Sym2 V → Fin k}
    {c d : Fin k} {S : Finset V} (hclosed : ∀ a ∈ S, ∀ b, (kempeGraph H f c d).Adj a b → b ∈ S)
    {u v : V} (huv : H.Adj u v) (hu : u ∈ S) :
    kempeSwap f c d S s(u, v) = swapColor c d (f s(u, v)) := by
  change (if u ∈ S ∧ v ∈ S then swapColor c d (f s(u, v)) else f s(u, v)) = _
  by_cases hv : v ∈ S
  · simp [hu, hv]
  · simp only [hu, hv, and_false, ↓reduceIte, swapColor]
    have hnc : f s(u, v) ≠ c := fun hc => hv (hclosed u hu v ⟨huv, Or.inl hc⟩)
    have hnd : f s(u, v) ≠ d := fun hd => hv (hclosed u hu v ⟨huv, Or.inr hd⟩)
    simp [hnc, hnd]

private lemma kempeSwap_eq_of_notMem [DecidableEq V] {k : ℕ} {f : Sym2 V → Fin k}
    {c d : Fin k} {S : Finset V} {u v : V} (hu : u ∉ S) :
    kempeSwap f c d S s(u, v) = f s(u, v) := by
  change (if u ∈ S ∧ v ∈ S then swapColor c d (f s(u, v)) else f s(u, v)) = _; simp [hu]

private lemma kempeSwap_proper [DecidableEq V] {H : SimpleGraph V} {k : ℕ} {f : Sym2 V → Fin k}
    (hf : IsProperEdgeColoring H k f) {c d : Fin k} {S : Finset V}
    (hclosed : ∀ a ∈ S, ∀ b, (kempeGraph H f c d).Adj a b → b ∈ S) :
    IsProperEdgeColoring H k (kempeSwap f c d S) := by
  intro u v w huv huw hvw; by_cases hu : u ∈ S
  · rw [kempeSwap_eq_of_mem hclosed huv hu, kempeSwap_eq_of_mem hclosed huw hu]
    exact fun hEq => hf u v w huv huw hvw (swapColor_injective c d hEq)
  · rw [kempeSwap_eq_of_notMem hu, kempeSwap_eq_of_notMem hu]; exact hf u v w huv huw hvw

private lemma kempeSwap_isFree_mem [DecidableEq V] {H : SimpleGraph V} {k : ℕ}
    {f : Sym2 V → Fin k} {c d : Fin k} {S : Finset V}
    (hclosed : ∀ a ∈ S, ∀ b, (kempeGraph H f c d).Adj a b → b ∈ S)
    {u : V} (hu : u ∈ S) {a : Fin k} (hfree : isFreeColor H f u a) :
    isFreeColor H (kempeSwap f c d S) u (swapColor c d a) := fun w huw hEq => by
  rw [kempeSwap_eq_of_mem hclosed huw hu] at hEq; exact hfree w huw (swapColor_injective c d hEq)

private lemma kempeSwap_isFree_notMem [DecidableEq V] {H : SimpleGraph V} {k : ℕ}
    {f : Sym2 V → Fin k} {c d : Fin k} {S : Finset V} {u : V} (hu : u ∉ S) {a : Fin k}
    (hfree : isFreeColor H f u a) : isFreeColor H (kempeSwap f c d S) u a := fun w huw hEq => by
  rw [kempeSwap_eq_of_notMem hu] at hEq; exact hfree w huw hEq

private lemma kempeSwap_isFree_of_ne [DecidableEq V] {H : SimpleGraph V} {k : ℕ}
    {f : Sym2 V → Fin k} {c d : Fin k} {S : Finset V}
    (hclosed : ∀ a ∈ S, ∀ b, (kempeGraph H f c d).Adj a b → b ∈ S)
    {u : V} {a : Fin k} (hac : a ≠ c) (had : a ≠ d) (hfree : isFreeColor H f u a) :
    isFreeColor H (kempeSwap f c d S) u a := by
  by_cases hu : u ∈ S
  · simpa [swapColor, hac, had] using kempeSwap_isFree_mem hclosed hu hfree
  · exact kempeSwap_isFree_notMem hu hfree

/-! ### Vizing fans, fan rotation, and maximal fan construction -/

private def IsFan (G : SimpleGraph V) (x y : V) {k : ℕ} (f : Sym2 V → Fin k)
    (L : List V) : Prop :=
  L.Nodup ∧
  L.head? = some y ∧
  (∀ v ∈ L, G.Adj x v) ∧
  List.IsChain (fun u v => isFreeColor (G.deleteEdges {s(x, y)}) f u (f s(x, v))) L

private lemma sym2_ne_of_adj_ne {G : SimpleGraph V} {u v w x y : V}
    (huv : G.Adj u v) (hvw : v ≠ w) (h1 : s(u, v) = s(x, y)) : s(u, w) ≠ s(x, y) := by
  intro h2
  rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · exact hvw rfl
  · exact huv.ne rfl

private lemma update_proper_on_delete [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {f : Sym2 V → Fin k} {e₀ : Sym2 V} {H : SimpleGraph V} {c : Fin k}
    (hH_sub : ∀ u v, H.Adj u v → G.Adj u v)
    (hf : IsProperEdgeColoring (G.deleteEdges {e₀}) k f)
    (hfree_e : ∀ u v w, H.Adj u v → H.Adj u w → v ≠ w → s(u, v) = e₀ → f s(u, w) ≠ c) :
    IsProperEdgeColoring H k (Function.update f e₀ c) := by
  intro u v w huv huw hvw
  by_cases h1 : s(u, v) = e₀
  · have h2 : s(u, w) ≠ e₀ := by
      intro h2'
      rcases Sym2.eq_iff.mp (h1.trans h2'.symm) with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvw rfl
      · exact (hH_sub _ _ huv).ne rfl
    rw [h1, Function.update_self, Function.update_of_ne h2]
    exact (hfree_e u v w huv huw hvw h1).symm
  · by_cases h2 : s(u, w) = e₀
    · rw [Function.update_of_ne h1, h2, Function.update_self]
      exact hfree_e u w v huw huv hvw.symm h2
    · rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hf u v w
        (by simp [SimpleGraph.deleteEdges_adj, hH_sub u v huv, h1])
        (by simp [SimpleGraph.deleteEdges_adj, hH_sub u w huw, h2]) hvw

private lemma rotateFan_colorable [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {x : V} :
    ∀ (L : List V) (y : V) (f : Sym2 V → Fin k) (c : Fin k),
    IsProperEdgeColoring (G.deleteEdges {s(x, y)}) k f →
    IsFan G x y f L →
    isFreeColor (G.deleteEdges {s(x, y)}) f x c →
    (hne : L ≠ []) →
    isFreeColor (G.deleteEdges {s(x, y)}) f (L.getLast hne) c →
    ∃ f₁ : Sym2 V → Fin k, IsProperEdgeColoring G k f₁
  | [], _, _, _, _, _, _, hne, _ => False.elim (hne rfl)
  | [y₀], y, f, c, hf, hfan, hcx, _, hcy => by
      rcases Option.some.inj hfan.2.1 with rfl
      have hcy' : isFreeColor (G.deleteEdges {s(x, y₀)}) f y₀ c := by simpa using hcy
      refine ⟨Function.update f s(x, y₀) c, update_proper_on_delete (fun _ _ h => h) hf ?_⟩
      intro u v w huv huw hvw h1
      have h2 := sym2_ne_of_adj_ne huv hvw h1
      have huw' : (G.deleteEdges {s(x, y₀)}).Adj u w := by
        simp [SimpleGraph.deleteEdges_adj, huw, h2]
      rcases Sym2.eq_iff.mp h1 with ⟨hux, -⟩ | ⟨huy, -⟩
      · rw [hux] at huw' ⊢; exact hcx w huw'
      · rw [huy] at huw' ⊢; exact hcy' w huw'
  | y₀ :: y₁ :: rest, y, f, c, hf, hfan, hcx, hne, hclast => by
      rcases Option.some.inj hfan.2.1 with rfl
      rcases hfan with ⟨hnodup, -, hadj, hchain⟩
      have hnd := List.nodup_cons.mp hnodup
      have hy_not_tail : y₀ ∉ y₁ :: rest := hnd.1
      have hsp := List.isChain_cons_cons.mp hchain
      have hxy0 : G.Adj x y₀ := hadj y₀ (by simp)
      have hxy1 : G.Adj x y₁ := hadj y₁ (by simp)
      have hxy1' : (G.deleteEdges {s(x, y₀)}).Adj x y₁ := by
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hxy1, ?_⟩
        rintro (⟨-, rfl⟩ | ⟨rfl, -⟩)
        · exact hy_not_tail (by simp)
        · exact hxy0.ne rfl
      let f' : Sym2 V → Fin k := Function.update f s(x, y₀) (f s(x, y₁))
      let G'' : SimpleGraph V := G.deleteEdges {s(x, y₁)}
      have hf'_proper : IsProperEdgeColoring G'' k f' := by
        refine update_proper_on_delete
          (fun _ _ h => (SimpleGraph.deleteEdges_adj.mp h).1) hf ?_
        intro u v w huv huw hvw h1
        have huvG := (SimpleGraph.deleteEdges_adj.mp huv).1
        have huwG := SimpleGraph.deleteEdges_adj.mp huw
        have h2 := sym2_ne_of_adj_ne huvG hvw h1
        have huw' : (G.deleteEdges {s(x, y₀)}).Adj u w := by
          simp [SimpleGraph.deleteEdges_adj, huwG.1, h2]
        rcases Sym2.eq_iff.mp h1 with ⟨hux, -⟩ | ⟨huy, -⟩
        · rw [hux] at huwG huw' ⊢
          have hwy1 : w ≠ y₁ := fun hEq => huwG.2 (by simp [hEq])
          exact hf x w y₁ huw' hxy1' hwy1
        · rw [huy] at huw' ⊢; exact hsp.1 w huw'
      have hnot_xy : ∀ u ∈ y₁ :: rest, ∀ z : V, s(u, z) ≠ s(x, y₀) := by
        intro u hu z heq
        rcases Sym2.eq_iff.mp heq with ⟨hux, -⟩ | ⟨huy, -⟩
        · exact (hadj u (List.mem_cons_of_mem y₀ hu)).ne hux.symm
        · exact hy_not_tail (huy ▸ hu)
      have hfan' : IsFan G x y₁ f' (y₁ :: rest) := by
        refine ⟨hnd.2, rfl, fun v hv => hadj v (List.mem_cons_of_mem y₀ hv), ?_⟩
        refine List.IsChain.imp_of_mem_imp ?_ hsp.2
        intro u v hu hv hfree_uv
        have hxv_ne : s(x, v) ≠ s(x, y₀) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨h1, -⟩
          · exact hy_not_tail hv
          · exact hxy0.ne h1
        rw [show f' s(x, v) = f s(x, v) from Function.update_of_ne hxv_ne _ _]
        intro z huz
        have hne_uz := hnot_xy u hu z
        rw [show f' s(u, z) = f s(u, z) from Function.update_of_ne hne_uz _ _]
        exact hfree_uv z (by
          simp [SimpleGraph.deleteEdges_adj, (SimpleGraph.deleteEdges_adj.mp huz).1, hne_uz])
      have hcx' : isFreeColor G'' f' x c := by
        intro z hxz
        have hxzG := (SimpleGraph.deleteEdges_adj.mp hxz).1
        by_cases hzy : z = y₀
        · rcases hzy with rfl
          rw [show f' s(x, z) = f s(x, y₁) from Function.update_self _ _ _]
          exact hcx y₁ hxy1'
        · have hne_xy : s(x, z) ≠ s(x, y₀) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩
            · exact hzy h
            · exact hxy0.ne h
          rw [show f' s(x, z) = f s(x, z) from Function.update_of_ne hne_xy _ _]
          exact hcx z (by simp [SimpleGraph.deleteEdges_adj, hxzG, hne_xy])
      have hne_tail : y₁ :: rest ≠ [] := List.cons_ne_nil _ _
      have hclast' : isFreeColor G'' f' ((y₁ :: rest).getLast hne_tail) c := by
        intro z hz
        have hne_xy := hnot_xy _ (List.getLast_mem hne_tail) z
        rw [show f' s((y₁ :: rest).getLast hne_tail, z) =
              f s((y₁ :: rest).getLast hne_tail, z) from Function.update_of_ne hne_xy _ _]
        have hz' : (G.deleteEdges {s(x, y₀)}).Adj ((y₁ :: rest).getLast hne_tail) z := by
          simp [SimpleGraph.deleteEdges_adj, (SimpleGraph.deleteEdges_adj.mp hz).1, hne_xy]
        rw [← List.getLast_cons hne_tail (a := y₀)] at hz' ⊢
        exact hclast z hz'
      exact rotateFan_colorable (y₁ :: rest) y₁ f' c hf'_proper hfan' hcx' hne_tail hclast'

private lemma isChain_append_singleton {α : Type*} {R : α → α → Prop} {L : List α} {z : α}
    (hne : L ≠ []) (hL : List.IsChain R L) (hlast : R (L.getLast hne) z) :
    List.IsChain R (L ++ [z]) := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [List.getLast_singleton] at hlast
          exact List.isChain_cons_cons.mpr ⟨hlast, List.isChain_singleton z⟩
      | cons b rest' =>
          have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
          have hsp := List.isChain_cons_cons.mp hL
          exact List.isChain_cons_cons.mpr
            ⟨hsp.1, ih hne' hsp.2 (by simpa [List.getLast_cons hne'] using hlast)⟩

private lemma exists_maximal_fan [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {x y : V} (hxy : G.Adj x y) (f : Sym2 V → Fin k) :
    ∃ (L : List V) (hne : L ≠ []),
      IsFan G x y f L ∧
      ∀ z : V, G.Adj x z →
        isFreeColor (G.deleteEdges {s(x, y)}) f (L.getLast hne) (f s(x, z)) → z ∈ L := by
  let G' := G.deleteEdges {s(x, y)}
  have haux : ∀ m : ℕ, ∀ (L : List V) (hne : L ≠ []),
      IsFan G x y f L → Fintype.card V - L.length ≤ m →
      ∃ (L' : List V) (hne' : L' ≠ []),
        IsFan G x y f L' ∧
        ∀ z : V, G.Adj x z → isFreeColor G' f (L'.getLast hne') (f s(x, z)) → z ∈ L' := by
    intro m
    induction m with
    | zero =>
        intro L hne hfan hrem
        have hlen_le : L.length ≤ Fintype.card V :=
          (List.toFinset_card_of_nodup hfan.1).symm ▸ Finset.card_le_univ _
        have hge : Fintype.card V ≤ L.length := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hrem)
        have hall : L.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hfan.1]; exact le_antisymm hlen_le hge)
        exact ⟨L, hne, hfan, fun z _ _ => List.mem_toFinset.mp (hall ▸ Finset.mem_univ z)⟩
    | succ m ih =>
        intro L hne hfan hrem
        let cands : Finset V :=
          (G.neighborFinset x).filter
            (fun z => z ∉ L ∧ isFreeColor G' f (L.getLast hne) (f s(x, z)))
        by_cases hcands : cands.Nonempty
        · obtain ⟨z, hz⟩ := hcands
          have hz' := Finset.mem_filter.mp hz
          have hne_ext : L ++ [z] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [z]
          have hfan_ext : IsFan G x y f (L ++ [z]) := by
            refine ⟨?_, ?_, ?_, isChain_append_singleton hne hfan.2.2.2 hz'.2.2⟩
            · rw [List.nodup_append]
              refine ⟨hfan.1, List.nodup_singleton z, fun a ha b hb hEq => ?_⟩
              have hbz : b = z := List.mem_singleton.mp hb
              exact hz'.2.1 (hbz ▸ hEq ▸ ha)
            · rw [List.head?_append_of_ne_nil _ hne]; exact hfan.2.1
            · intro v hv
              rcases List.mem_append.mp hv with hvL | hvz
              · exact hfan.2.2.1 v hvL
              · rw [List.mem_singleton.mp hvz]; exact (G.mem_neighborFinset x z).mp hz'.1
          have hrem_ext : Fintype.card V - (L ++ [z]).length ≤ m := by
            have hcard_ext : L.length + 1 ≤ Fintype.card V := by
              have h1 : (L ++ [z]).length = L.length + 1 := by simp
              rw [← h1, ← List.toFinset_card_of_nodup hfan_ext.1]
              exact Finset.card_le_univ _
            have h1 : (L ++ [z]).length = L.length + 1 := by simp
            rw [h1]
            have hsub1 : Fintype.card V - (L.length + 1) + 1 = Fintype.card V - L.length := by
              have hlt : 0 < Fintype.card V - L.length := Nat.sub_pos_of_lt (Nat.lt_of_succ_le hcard_ext)
              rw [Nat.sub_add_eq, Nat.sub_add_cancel hlt]
            linarith
          exact ih (L ++ [z]) hne_ext hfan_ext hrem_ext
        · refine ⟨L, hne, hfan, fun z hxz hfree_z => ?_⟩
          by_contra hz_not
          exact hcands ⟨z, Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset x z).mpr hxz, hz_not, hfree_z⟩⟩
  refine haux (Fintype.card V) [y] (List.cons_ne_nil _ _) ?_ (Nat.sub_le _ _)
  exact ⟨List.nodup_singleton y, rfl, fun v hv => by rw [List.mem_singleton.mp hv]; exact hxy,
    List.isChain_singleton y⟩

private lemma list_split_at_mem_of_ne_head {α : Type*} [DecidableEq α] {w : α} :
    ∀ {L : List α} {y : α}, L.head? = some y → w ∈ L → w ≠ y →
    ∃ (L₁ L₂ : List α), L₁ ≠ [] ∧ L = L₁ ++ (w :: L₂)
  | [], _, hhead, _, _ => by simp at hhead
  | a :: rest, y, hhead, hw, hwy => by
      rcases Option.some.inj hhead with rfl
      rcases List.mem_cons.mp hw with rfl | hw_rest
      · exact False.elim (hwy rfl)
      · cases rest with
        | nil => simp at hw_rest
        | cons b rest' =>
            by_cases hwb : w = b
            · rcases hwb with rfl
              exact ⟨[a], rest', List.cons_ne_nil _ _, rfl⟩
            · obtain ⟨L₁, L₂, _, hEq⟩ := list_split_at_mem_of_ne_head rfl hw_rest hwb
              exact ⟨a :: L₁, L₂, List.cons_ne_nil _ _, by simp [hEq]⟩

private lemma isChain_append_left {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α}
    (h : List.IsChain R (L₁ ++ L₂)) : List.IsChain R L₁ := by
  induction L₁ with
  | nil => exact List.IsChain.nil
  | cons a rest ih =>
      cases rest with
      | nil => exact List.isChain_singleton a
      | cons b rest' =>
          have hsp := List.isChain_cons_cons.mp h
          exact List.isChain_cons_cons.mpr ⟨hsp.1, ih hsp.2⟩

private lemma isChain_boundary {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α} {w : α}
    (hne : L₁ ≠ []) (h : List.IsChain R (L₁ ++ w :: L₂)) : R (L₁.getLast hne) w := by
  induction L₁ with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
      cases rest with
      | nil => exact (List.isChain_cons_cons.mp h).1
      | cons b rest' =>
          have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
          rw [List.getLast_cons hne']
          exact ih hne' (List.isChain_cons_cons.mp h).2

private lemma isChain_pred_eq_of_nodup {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α} {w : α}
    (hne : L₁ ≠ []) (hnodup : (L₁ ++ w :: L₂).Nodup)
    (h : List.IsChain R (L₁ ++ w :: L₂)) :
    List.IsChain (fun u v => R u v ∧ (v = w → u = L₁.getLast hne)) (L₁ ++ w :: L₂) := by
  induction L₁ with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
      cases rest with
      | nil =>
          have hsp := List.isChain_cons_cons.mp h
          have hw_not_L2 : w ∉ L₂ := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          refine List.isChain_cons_cons.mpr ⟨⟨hsp.1, fun _ => rfl⟩, ?_⟩
          exact List.IsChain.imp_of_mem_tail_imp
            (fun _ _ _ hv huv => ⟨huv, fun hvw => False.elim (hw_not_L2 (hvw ▸ hv))⟩) hsp.2
      | cons b rest' =>
          have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
          have hsp := List.isChain_cons_cons.mp h
          have hb_ne_w : b ≠ w :=
            (List.nodup_append.mp hnodup).2.2 b (by simp) w (by simp)
          rw [List.getLast_cons hne']
          exact List.isChain_cons_cons.mpr
            ⟨⟨hsp.1, fun hbw => False.elim (hb_ne_w hbw)⟩,
              ih hne' (List.nodup_cons.mp hnodup).2 hsp.2⟩

private lemma extend_edge_coloring [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {x y : V} (hxy : G.Adj x y)
    {f : Sym2 V → Fin (Δ + 1)}
    (hf : IsProperEdgeColoring (G.deleteEdges {s(x, y)}) (Δ + 1) f) :
    ∃ f₁ : Sym2 V → Fin (Δ + 1), IsProperEdgeColoring G (Δ + 1) f₁ := by
  let G' := G.deleteEdges {s(x, y)}
  have hdeg' : ∀ v : V, G'.degree v < Δ + 1 := fun v =>
    Nat.lt_succ_of_le ((Finset.card_le_card fun z hz =>
      (G.mem_neighborFinset v z).mpr
        (SimpleGraph.deleteEdges_adj.mp ((G'.mem_neighborFinset v z).mp hz)).1).trans (hdeg v))
  obtain ⟨L, hne, hfan, hmax⟩ := exists_maximal_fan hxy f
  let y_r := L.getLast hne
  obtain ⟨c, hcx⟩ := exists_free_color f (hdeg' x)
  obtain ⟨d, hdyr⟩ := exists_free_color f (hdeg' y_r)
  by_cases hdx : isFreeColor G' f x d
  · exact rotateFan_colorable L y f d hf hfan hdx hne hdyr
  · have hw_ex : ∃ w : V, G'.Adj x w ∧ f s(x, w) = d := by
      unfold isFreeColor at hdx; push Not at hdx; exact hdx
    obtain ⟨w, hxw', hfw⟩ := hw_ex
    have hxw : G.Adj x w := (SimpleGraph.deleteEdges_adj.mp hxw').1
    have hwy : w ≠ y := fun hEq => (SimpleGraph.deleteEdges_adj.mp hxw').2 (by simp [hEq])
    obtain ⟨L₁, L₂, hne1, hL_eq⟩ :=
      list_split_at_mem_of_ne_head hfan.2.1 (hmax w hxw (hfw.symm ▸ hdyr)) hwy
    let y_j := L₁.getLast hne1
    have hnodup_split : (L₁ ++ w :: L₂).Nodup := hL_eq ▸ hfan.1
    have hchain_split : List.IsChain (fun u v => isFreeColor G' f u (f s(x, v))) (L₁ ++ w :: L₂) :=
      hL_eq ▸ hfan.2.2.2
    have hdyj : isFreeColor G' f y_j d := by simpa [hfw] using isChain_boundary hne1 hchain_split
    have hfan_L1 : IsFan G x y f L₁ := by
      refine ⟨(List.nodup_append.mp hnodup_split).1, ?_,
        fun v hv => hfan.2.2.1 v (hL_eq.symm ▸ List.mem_append_left _ hv),
        isChain_append_left hchain_split⟩
      have := hfan.2.1; rw [hL_eq, List.head?_append_of_ne_nil _ hne1] at this; exact this
    let Hcd := kempeGraph G' f c d
    have hdeg2 : ∀ v : V, Hcd.degree v ≤ 2 := kempeGraph_degree_le_two hf c d
    have hdx1 : Hcd.degree x ≤ 1 := kempeGraph_degree_le_one_of_free hf (Or.inl hcx)
    have hdyj1 : Hcd.degree y_j ≤ 1 := kempeGraph_degree_le_one_of_free hf (Or.inr hdyj)
    have hdyr1 : Hcd.degree y_r ≤ 1 := kempeGraph_degree_le_one_of_free hf (Or.inr hdyr)
    have hx_ne_yj : x ≠ y_j := (hfan_L1.2.2.1 y_j (List.getLast_mem hne1)).ne
    have hx_ne_yr : x ≠ y_r := (hfan.2.2.1 y_r (List.getLast_mem hne)).ne
    have hyj_ne_yr : y_j ≠ y_r := by
      have hyr_in : y_r ∈ w :: L₂ := by
        have hlast_eq : y_r = (w :: L₂).getLast (List.cons_ne_nil _ _) := by
          change L.getLast hne = _
          simp only [hL_eq]
          exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil w L₂)
        rw [hlast_eq]; exact List.getLast_mem _
      exact (List.nodup_append.mp hnodup_split).2.2 y_j (List.getLast_mem hne1) y_r hyr_in
    have htail_adj : ∀ {M : List V}, M.Nodup → M.head? = some y →
        (∀ v ∈ M, G.Adj x v) → ∀ v ∈ M.tail, G'.Adj x v := by
      intro M hMnd hMhd hMadj v hv
      cases M with
      | nil => simp at hv
      | cons a rest =>
          rcases Option.some.inj hMhd with rfl
          have hvy : v ≠ a := fun hEq => (List.nodup_cons.mp hMnd).1 (hEq ▸ hv)
          simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          refine ⟨hMadj v (List.mem_cons_of_mem a hv), ?_⟩
          rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact hvy h
          · exact hxy.ne h
    by_cases hreach : y_j ∈ compFinset Hcd x
    · have hreach_xyj : Hcd.Reachable x y_j :=
        (mem_compFinset_iff_reachable Hcd x y_j).mp hreach
      have hnot_xyr : ¬ Hcd.Reachable x y_r := fun h =>
        not_three_deg_le_one_in_same_comp hdeg2 hx_ne_yj hx_ne_yr hyj_ne_yr
          hdx1 hdyj1 hdyr1 ⟨hreach_xyj, h⟩
      have hnot_yjyr : ¬ Hcd.Reachable y_j y_r := fun h => hnot_xyr (hreach_xyj.trans h)
      let S := compFinset Hcd y_r
      have hclosed : ∀ a ∈ S, ∀ b, Hcd.Adj a b → b ∈ S := fun _ ha _ hab =>
        compFinset_closed Hcd y_r ha hab
      have hx_not_S : x ∉ S := fun hxS =>
        hnot_xyr ((mem_compFinset_iff_reachable Hcd y_r x).mp hxS).symm
      have hyj_not_S : y_j ∉ S := fun hyjS =>
        hnot_yjyr ((mem_compFinset_iff_reachable Hcd y_r y_j).mp hyjS).symm
      let f' := kempeSwap f c d S
      have hfan' : IsFan G x y f' L := by
        refine ⟨hfan.1, hfan.2.1, hfan.2.2.1, ?_⟩
        rw [hL_eq]
        refine List.IsChain.imp_of_mem_tail_imp ?_
          (isChain_pred_eq_of_nodup hne1 hnodup_split hchain_split)
        intro u v _ hv ⟨hfree_uv, hpred_w⟩
        have hxv_adj : G'.Adj x v := htail_adj hnodup_split (hL_eq ▸ hfan.2.1)
          (fun z hz => hfan.2.2.1 z (hL_eq.symm ▸ hz)) v hv
        have hf'xv : f' s(x, v) = f s(x, v) := kempeSwap_eq_of_notMem hx_not_S
        rw [hf'xv]
        by_cases hvw : v = w
        · rw [hpred_w hvw] at hfree_uv ⊢
          exact kempeSwap_isFree_notMem hyj_not_S hfree_uv
        · exact kempeSwap_isFree_of_ne hclosed (hcx v hxv_adj)
            (fun hEq => hf x v w hxv_adj hxw' hvw (hEq.trans hfw.symm)) hfree_uv
      exact rotateFan_colorable L y f' c (kempeSwap_proper hf hclosed) hfan'
        (kempeSwap_isFree_notMem hx_not_S hcx) hne
        (by simpa [swapColor, show d ≠ c from fun h => hcx w hxw' (hfw.trans h)] using
          kempeSwap_isFree_mem hclosed (mem_compFinset_self Hcd y_r) hdyr)
    · have hnot_xyj : ¬ Hcd.Reachable x y_j := fun h =>
        hreach ((mem_compFinset_iff_reachable Hcd x y_j).mpr h)
      let S := compFinset Hcd y_j
      have hclosed : ∀ a ∈ S, ∀ b, Hcd.Adj a b → b ∈ S := fun _ ha _ hab =>
        compFinset_closed Hcd y_j ha hab
      have hx_not_S : x ∉ S := fun hxS =>
        hnot_xyj ((mem_compFinset_iff_reachable Hcd y_j x).mp hxS).symm
      let f' := kempeSwap f c d S
      have hfan_L1' : IsFan G x y f' L₁ := by
        refine ⟨hfan_L1.1, hfan_L1.2.1, hfan_L1.2.2.1, ?_⟩
        refine List.IsChain.imp_of_mem_tail_imp ?_ hfan_L1.2.2.2
        intro u v _ hv hfree_uv
        have hxv_adj : G'.Adj x v := htail_adj hfan_L1.1 hfan_L1.2.1 hfan_L1.2.2.1 v hv
        have hv_ne_w : v ≠ w :=
          (List.nodup_append.mp hnodup_split).2.2 v (List.mem_of_mem_tail hv) w (by simp)
        rw [show f' s(x, v) = f s(x, v) from kempeSwap_eq_of_notMem hx_not_S]
        exact kempeSwap_isFree_of_ne hclosed (hcx v hxv_adj)
          (fun hEq => hf x v w hxv_adj hxw' hv_ne_w (hEq.trans hfw.symm)) hfree_uv
      exact rotateFan_colorable L₁ y f' c (kempeSwap_proper hf hclosed) hfan_L1'
        (kempeSwap_isFree_notMem hx_not_S hcx) hne1
        (by simpa [swapColor, show d ≠ c from fun h => hcx w hxw' (hfw.trans h)] using
          kempeSwap_isFree_mem hclosed (mem_compFinset_self Hcd y_j) hdyj)

private lemma vizing_of_degree_le [Fintype V] [DecidableEq V] (Δ : ℕ) :
    ∀ n : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = n → (∀ v : V, G.degree v ≤ Δ) →
      ∃ f : Sym2 V → Fin (Δ + 1), IsProperEdgeColoring G (Δ + 1) f := by
  intro n
  induction n with
  | zero =>
      intro G _ hcard _
      refine ⟨fun _ => ⟨0, Nat.zero_lt_succ Δ⟩, fun u v _ huv _ _ => False.elim ?_⟩
      exact (Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩).ne' hcard
  | succ m ih =>
      intro G _ hcard hdeg
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos m)
      obtain ⟨x, y, hxy, rfl⟩ : ∃ x y : V, G.Adj x y ∧ e = s(x, y) := by
        induction e using Sym2.ind with
        | _ a b => exact ⟨a, b, G.mem_edgeFinset.mp he, rfl⟩
      let G' := G.deleteEdges {s(x, y)}
      have hcard' : G'.edgeFinset.card = m := by
        have hset : G'.edgeFinset = G.edgeFinset.erase s(x, y) := by
          ext e'
          simp only [G', SimpleGraph.mem_edgeFinset, Finset.mem_erase,
            SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
          exact and_comm
        rw [hset, Finset.card_erase_of_mem he, hcard]; rfl
      have hdeg' : ∀ v : V, G'.degree v ≤ Δ := fun v =>
        (Finset.card_le_card fun z hz =>
          (G.mem_neighborFinset v z).mpr
            (SimpleGraph.deleteEdges_adj.mp ((G'.mem_neighborFinset v z).mp hz)).1).trans (hdeg v)
      obtain ⟨f, hf⟩ := ih G' hcard' hdeg'
      exact extend_edge_coloring hdeg hxy hf

end BasicHelpers

/-! ### Main Theorem: Vizing's Edge-Coloring Theorem (1964) -/

/-- **Vizing's Edge-Coloring Theorem (1964):**
Every finite simple graph `G : SimpleGraph V` has a proper edge-coloring using at most
`G.maxDegree + 1` colors. -/
theorem vizing_edge_coloring_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : Sym2 V → Fin (G.maxDegree + 1), IsProperEdgeColoring G (G.maxDegree + 1) f :=
  vizing_of_degree_le G.maxDegree G.edgeFinset.card G rfl (fun v => G.degree_le_maxDegree v)

/-! ### Sharpness: Odd cycles `C_{2k+1}` (`k ≥ 1`) have `maxDegree = 2` and need `3` edge colors -/

/-- Every odd cycle `cycleGraph (2 * k + 1)` with `k ≥ 1` has `maxDegree = 2`. -/
theorem odd_cycle_maxDegree_eq_two {k : ℕ} (hk : 1 ≤ k) :
    (SimpleGraph.cycleGraph (2 * k + 1)).maxDegree = 2 := by
  cases k with
  | zero => linarith
  | succ j =>
      apply le_antisymm
      · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ 2
          (fun v => le_of_eq (SimpleGraph.cycleGraph_degree_three_le (n := 2 * j) (v := v)))
      · have h0 := SimpleGraph.degree_le_maxDegree (SimpleGraph.cycleGraph (2 * j + 3))
          (0 : Fin (2 * j + 3))
        rwa [SimpleGraph.cycleGraph_degree_three_le (n := 2 * j)] at h0

/-- **Sharpness of Vizing's Theorem:**
For every `k ≥ 1`, the odd cycle `C_{2k+1}` (`maxDegree = 2`) has no proper `2`-edge-coloring;
hence `G.maxDegree + 1 = 3` colors are strictly necessary. -/
theorem odd_cycle_needs_three_edge_colors {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ f : Sym2 (Fin (2 * k + 1)) → Fin 2,
      IsProperEdgeColoring (SimpleGraph.cycleGraph (2 * k + 1)) 2 f := by
  cases k with
  | zero => linarith
  | succ j =>
      rintro ⟨f, hf⟩
      let n : ℕ := 2 * j + 3
      let v : ℕ → Fin n := fun i => ⟨i % n, Nat.mod_lt i (Nat.succ_pos _)⟩
      have hadj_wrap : (SimpleGraph.cycleGraph n).Adj (Fin.last (2 * j + 2)) (0 : Fin n) :=
        (show (SimpleGraph.cycleGraph (2 * j + 3)).Adj 0 (Fin.last (2 * j + 2)) by
          simp [SimpleGraph.cycleGraph_adj]).symm
      have hadj_all : ∀ i : ℕ, (SimpleGraph.cycleGraph n).Adj (v i) (v (i + 1)) := by
        intro i
        have hlt : i % n < n := Nat.mod_lt i (Nat.succ_pos _)
        by_cases hwrap : i % n + 1 < n
        · have hmod : (i + 1) % n = i % n + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by dsimp only [n]; linarith),
              Nat.mod_eq_of_lt hwrap]
          have h2 : v (i + 1) = ⟨i % n + 1, hwrap⟩ := Fin.ext hmod
          rw [h2]
          exact SimpleGraph.cycleGraph_adj.mpr (Or.inr
            (by simp [v, Fin.ext_iff, Fin.sub_val_of_le]))
        · have heq : i % n + 1 = n := le_antisymm hlt (Nat.le_of_not_lt hwrap)
          have h1 : v i = Fin.last (2 * j + 2) :=
            Fin.ext (by dsimp only [v, Fin.last, n] at heq ⊢; linarith)
          have h2 : v (i + 1) = (0 : Fin n) := Fin.ext (by
            change (i + 1) % n = 0
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by dsimp only [n]; linarith),
              heq, Nat.mod_self])
          rw [h1, h2]; exact hadj_wrap
      have hne2 : ∀ i : ℕ, v i ≠ v (i + 2) := by
        intro i hEq
        have hval : i % n = (i + 2) % n := congrArg Fin.val hEq
        have hlt : i % n < n := Nat.mod_lt i (Nat.succ_pos _)
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 2 < n by dsimp only [n]; linarith)] at hval
        by_cases hlt2 : i % n + 2 < n
        · rw [Nat.mod_eq_of_lt hlt2] at hval; linarith
        · have hge : n ≤ i % n + 2 := Nat.le_of_not_lt hlt2
          have hsub_lt : i % n + 2 - n < n :=
            Nat.sub_lt_left_of_lt_add hge (by dsimp only [n] at hlt ⊢; linarith)
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hval
          have := Nat.sub_add_cancel hge
          dsimp only [n] at this hval; linarith
      have hfin2 : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by
        intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc
        have ha' : a = 0 ∨ a = 1 := by cases a with | zero => left; rfl | succ a' => right; linarith
        have hb' : b = 0 ∨ b = 1 := by cases b with | zero => left; rfl | succ b' => right; linarith
        have hc' : c = 0 ∨ c = 1 := by cases c with | zero => left; rfl | succ c' => right; linarith
        apply Fin.ext
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hc' with rfl | rfl <;>
          first | rfl | exact False.elim (hab rfl) | exact False.elim (hbc rfl)
      let e : ℕ → Fin 2 := fun i => f s(v i, v (i + 1))
      have hstep : ∀ i : ℕ, e i ≠ e (i + 1) := fun i => by
        simpa [e, Sym2.eq_swap] using
          hf (v (i + 1)) (v i) (v (i + 2)) (hadj_all i).symm (hadj_all (i + 1)) (hne2 i)
      have heven : ∀ m : ℕ, e (2 * m) = e 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => exact (hfin2 _ _ _ (hstep (2 * m)) (hstep (2 * m + 1))).symm.trans ih
      have hv_n : v n = v 0 := Fin.ext (by simp [v])
      have hne_end : v (2 * j + 2) ≠ v 1 := by
        intro hEq
        have hval : (2 * j + 2) % n = 1 % n := congrArg Fin.val hEq
        rw [Nat.mod_eq_of_lt (show 2 * j + 2 < n by dsimp only [n]; linarith),
          Nat.mod_eq_of_lt (show 1 < n by dsimp only [n]; linarith)] at hval
        linarith
      have hadj_end : (SimpleGraph.cycleGraph n).Adj (v 0) (v (2 * j + 2)) := by
        have h := hadj_all (2 * j + 2)
        have h3 : (2 * j + 2) + 1 = n := rfl
        rw [h3, hv_n] at h; exact h.symm
      have hne_last : e (2 * j + 2) ≠ e 0 := by
        have h := hf (v 0) (v (2 * j + 2)) (v 1) hadj_end (hadj_all 0) hne_end
        have h3 : (2 * j + 2) + 1 = n := rfl
        simpa [e, h3, hv_n, Sym2.eq_swap] using h
      exact hne_last (heven (j + 1))

end ExactFlickerTheorem.Research.PegBoardSprint34
