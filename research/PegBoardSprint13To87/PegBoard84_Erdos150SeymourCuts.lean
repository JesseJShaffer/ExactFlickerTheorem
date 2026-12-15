import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-!
# Peg Board Point #84 — Erdős Problem 150 (Seymour Minimal Cuts Lower Bound)

Unconditional Lean 4.36 proof of `Erdos150.erdos_150.variants.seymour` from
`FormalConjectures/ErdosProblems/150.lean`:

  `theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2)`

Proof outline (Seymour's parallel-paths construction, uniform for all `m : ℕ`):
1. Build the graph `seymourGraph m` on `V := Bool ⊕ (Fin m × Fin 3)` consisting of two poles
   `s = inl false` and `t = inl true` joined by `m` internally disjoint paths of length `4`:
   `s — (i, 0) — (i, 1) — (i, 2) — t` for each `i : Fin m`.
2. For each choice `f : Fin m → Fin 3`, let `cutSet f` pick `(i, f i)` from each path.
   - `f ↦ cutSet f` is injective, producing `3 ^ m` distinct subsets of `V`.
   - Removing `cutSet f` disconnects `s` from `t`: the predicate `onLeft f` is invariant across
     every surviving edge while `onLeft f s` holds and `¬ onLeft f t`.
   - Removing any proper subset `S ⊂ cutSet f` leaves at least one path `i₀` intact from `s` to
     `t`, and every surviving vertex on every other path connects to either `s` (below `f i`) or
     `t` (above `f i`), so the induced graph on `Sᶜ` is preconnected.
3. Transport `seymourGraph m` along an equivalence `V ≃ Fin (3 * m + 2)` to obtain
   `3 ^ m ≤ {T | IsMinimalCut G T}.ncard ≤ maxMinimalCuts (3 * m + 2)`.
-/

namespace Erdos150

/-- A *minimal cut* of a graph `G` is a minimal set `T` of vertices whose removal disconnects
`G`, that is, `G - T` fails to be preconnected while `G - S` is preconnected for every `S ⊂ T`. -/
def IsMinimalCut {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected

/-- The maximum number $c(n)$ of minimal cuts a graph on $n$ vertices can have. -/
noncomputable def maxMinimalCuts (n : ℕ) : ℕ :=
  sSup {k | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k}

section SeymourConstruction

private abbrev Vert (m : ℕ) := Bool ⊕ (Fin m × Fin 3)

private def dirAdj {m : ℕ} : Vert m → Vert m → Prop
  | Sum.inl false, Sum.inr (_, j) => j.val = 0
  | Sum.inr (i, j), Sum.inr (i', j') => i = i' ∧ j.val + 1 = j'.val
  | Sum.inr (_, j), Sum.inl true => j.val = 2
  | _, _ => False

private def seymourGraph (m : ℕ) : SimpleGraph (Vert m) where
  Adj u v := dirAdj u v ∨ dirAdj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro v h
    rcases h with h | h <;> cases v with
    | inl b => cases b <;> exact h
    | inr p =>
      rcases p with ⟨i, j⟩
      exact Nat.succ_ne_self j.val h.2⟩

private def cutSet {m : ℕ} (f : Fin m → Fin 3) : Set (Vert m) :=
  Set.range fun i : Fin m => Sum.inr (i, f i)

private lemma cutSet_injective (m : ℕ) : Function.Injective (@cutSet m) := by
  intro f g hfg
  funext i
  have hmem : Sum.inr (i, f i) ∈ cutSet g := hfg ▸ ⟨i, rfl⟩
  rcases hmem with ⟨i', hi'⟩
  have hpair : (i', g i') = (i, f i) := Sum.inr.inj hi'
  have hi : i' = i := congrArg Prod.fst hpair
  have hv : g i' = f i := congrArg Prod.snd hpair
  exact (hi ▸ hv).symm

private def onLeft {m : ℕ} (f : Fin m → Fin 3) : Vert m → Prop
  | Sum.inl false => True
  | Sum.inl true => False
  | Sum.inr (i, j) => j.val < (f i).val

private lemma onLeft_iff_of_dirAdj {m : ℕ} (f : Fin m → Fin 3) {u v : Vert m}
    (huv : dirAdj u v) (hu : u ∉ cutSet f) (hv : v ∉ cutSet f) :
    onLeft f u ↔ onLeft f v := by
  cases u with
  | inl b =>
    cases b with
    | false =>
      cases v with
      | inl _ => cases huv
      | inr p =>
        rcases p with ⟨i, j⟩
        change j.val = 0 at huv
        have hne : j ≠ f i := fun h => hv ⟨i, by rw [h]⟩
        have hpos : 0 < (f i).val := Nat.pos_of_ne_zero fun h0 =>
          hne (Fin.ext (huv.trans h0.symm))
        show True ↔ j.val < (f i).val
        rw [huv]
        exact ⟨fun _ => hpos, fun _ => trivial⟩
    | true => cases huv
  | inr p =>
    rcases p with ⟨i, j⟩
    cases v with
    | inl b =>
      cases b with
      | false => cases huv
      | true =>
        change j.val = 2 at huv
        show j.val < (f i).val ↔ False
        rw [huv]
        exact ⟨fun h => Nat.not_lt.mpr (Nat.le_of_lt_succ (f i).isLt) h, False.elim⟩
    | inr p' =>
      rcases p' with ⟨i', j'⟩
      change i = i' ∧ j.val + 1 = j'.val at huv
      rcases huv with ⟨rfl, hj⟩
      have hne' : j' ≠ f i := fun h => hv ⟨i, by rw [h]⟩
      have hvalne' : j'.val ≠ (f i).val := fun h => hne' (Fin.ext h)
      show j.val < (f i).val ↔ j'.val < (f i).val
      constructor
      · intro hlt
        have hle : j'.val ≤ (f i).val := hj ▸ Nat.succ_le_of_lt hlt
        exact Nat.lt_of_le_of_ne hle hvalne'
      · intro hlt
        exact Nat.lt_trans (hj ▸ Nat.lt_succ_self j.val) hlt

private lemma not_preconnected_cutSet {m : ℕ} (f : Fin m → Fin 3) :
    ¬ ((seymourGraph m).induce (cutSet f)ᶜ).Preconnected := by
  intro hconn
  have hs : Sum.inl false ∈ (cutSet f)ᶜ := by
    rintro ⟨i, hi⟩
    cases hi
  have ht : Sum.inl true ∈ (cutSet f)ᶜ := by
    rintro ⟨i, hi⟩
    cases hi
  have hreach : ((seymourGraph m).induce (cutSet f)ᶜ).Reachable ⟨Sum.inl false, hs⟩ ⟨Sum.inl true, ht⟩ :=
    hconn ⟨Sum.inl false, hs⟩ ⟨Sum.inl true, ht⟩
  have hinv : ∀ {a b : ↑(cutSet f)ᶜ},
      ((seymourGraph m).induce (cutSet f)ᶜ).Reachable a b → (onLeft f a.1 ↔ onLeft f b.1) := by
    intro a b hr
    rcases hr with ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | @cons x y z hxy _ ih =>
      have hstep : onLeft f x.1 ↔ onLeft f y.1 := by
        rcases hxy with hdir | hdir
        · exact onLeft_iff_of_dirAdj f hdir x.2 y.2
        · exact (onLeft_iff_of_dirAdj f hdir y.2 x.2).symm
      exact hstep.trans ih
  exact (hinv hreach).mp trivial

private lemma preconnected_of_ssubset_cutSet {m : ℕ} (f : Fin m → Fin 3) {S : Set (Vert m)}
    (hS : S ⊂ cutSet f) : ((seymourGraph m).induce Sᶜ).Preconnected := by
  have hsub : S ⊆ cutSet f := hS.1
  have hs : Sum.inl false ∈ Sᶜ := fun h => by
    rcases hsub h with ⟨i, hi⟩
    cases hi
  have ht : Sum.inl true ∈ Sᶜ := fun h => by
    rcases hsub h with ⟨i, hi⟩
    cases hi
  have hne_mem : ∀ (i : Fin m) (j : Fin 3), j ≠ f i → Sum.inr (i, j) ∈ Sᶜ := by
    intro i j hne hmem
    rcases hsub hmem with ⟨i', hi'⟩
    have hpair : (i', f i') = (i, j) := Sum.inr.inj hi'
    have hi : i' = i := congrArg Prod.fst hpair
    have hj : f i' = j := congrArg Prod.snd hpair
    exact hne (hi ▸ hj).symm
  obtain ⟨x, hx_cut, hx_notS⟩ := Set.exists_of_ssubset hS
  rcases hx_cut with ⟨i₀, rfl⟩
  have hfree : ∀ j : Fin 3, Sum.inr (i₀, j) ∈ Sᶜ := by
    intro j
    by_cases hEq : j = f i₀
    · exact hEq ▸ hx_notS
    · exact hne_mem i₀ j hEq
  let sV : ↑Sᶜ := ⟨Sum.inl false, hs⟩
  let tV : ↑Sᶜ := ⟨Sum.inl true, ht⟩
  let mkP : (i : Fin m) → (j : Fin 3) → (h : Sum.inr (i, j) ∈ Sᶜ) → ↑Sᶜ :=
    fun i j h => ⟨Sum.inr (i, j), h⟩
  have hst : ((seymourGraph m).induce Sᶜ).Reachable sV tV := by
    let p0 : ↑Sᶜ := mkP i₀ ⟨0, by simp⟩ (hfree ⟨0, by simp⟩)
    let p1 : ↑Sᶜ := mkP i₀ ⟨1, by simp⟩ (hfree ⟨1, by simp⟩)
    let p2 : ↑Sᶜ := mkP i₀ ⟨2, by simp⟩ (hfree ⟨2, by simp⟩)
    have e0 : ((seymourGraph m).induce Sᶜ).Adj sV p0 := Or.inl rfl
    have e1 : ((seymourGraph m).induce Sᶜ).Adj p0 p1 := Or.inl ⟨rfl, rfl⟩
    have e2 : ((seymourGraph m).induce Sᶜ).Adj p1 p2 := Or.inl ⟨rfl, rfl⟩
    have e3 : ((seymourGraph m).induce Sᶜ).Adj p2 tV := Or.inl rfl
    exact (((e0.reachable.trans e1.reachable).trans e2.reachable).trans e3.reachable)
  have hall : ∀ u : ↑Sᶜ, ((seymourGraph m).induce Sᶜ).Reachable sV u := by
    intro u
    rcases u with ⟨v, hv⟩
    cases v with
    | inl b =>
      cases b with
      | false => exact SimpleGraph.Reachable.refl sV
      | true => exact hst
    | inr p =>
      rcases p with ⟨i, j⟩
      rcases j with ⟨jv, hjv⟩
      match jv, hjv with
      | 0, _ =>
        have e0 : ((seymourGraph m).induce Sᶜ).Adj sV ⟨Sum.inr (i, ⟨0, by simp⟩), hv⟩ :=
          Or.inl rfl
        exact e0.reachable
      | 1, _ =>
        by_cases h0 : (f i).val = 0
        · have h2 : Sum.inr (i, ⟨2, by simp⟩) ∈ Sᶜ :=
            hne_mem i ⟨2, by simp⟩ fun h => by
              have hval : (2 : ℕ) = (f i).val := congrArg Fin.val h
              rw [h0] at hval
              cases hval
          let p2 : ↑Sᶜ := ⟨Sum.inr (i, ⟨2, by simp⟩), h2⟩
          have e2 : ((seymourGraph m).induce Sᶜ).Adj ⟨Sum.inr (i, ⟨1, by simp⟩), hv⟩ p2 :=
            Or.inl ⟨rfl, rfl⟩
          have e3 : ((seymourGraph m).induce Sᶜ).Adj p2 tV := Or.inl rfl
          exact hst.trans (e2.reachable.trans e3.reachable).symm
        · have h0m : Sum.inr (i, ⟨0, by simp⟩) ∈ Sᶜ :=
            hne_mem i ⟨0, by simp⟩ fun h => h0 (congrArg Fin.val h).symm
          let p0 : ↑Sᶜ := ⟨Sum.inr (i, ⟨0, by simp⟩), h0m⟩
          have e0 : ((seymourGraph m).induce Sᶜ).Adj sV p0 := Or.inl rfl
          have e1 : ((seymourGraph m).induce Sᶜ).Adj p0 ⟨Sum.inr (i, ⟨1, by simp⟩), hv⟩ :=
            Or.inl ⟨rfl, rfl⟩
          exact e0.reachable.trans e1.reachable
      | 2, _ =>
        have e3 : ((seymourGraph m).induce Sᶜ).Adj ⟨Sum.inr (i, ⟨2, by simp⟩), hv⟩ tV :=
          Or.inl rfl
        exact hst.trans e3.reachable.symm
  intro u v
  exact (hall u).symm.trans (hall v)

private lemma isMinimalCut_cutSet {m : ℕ} (f : Fin m → Fin 3) :
    IsMinimalCut (seymourGraph m) (cutSet f) :=
  ⟨not_preconnected_cutSet f, fun _ hS => preconnected_of_ssubset_cutSet f hS⟩

private lemma preconnected_induce_image_iff {V W : Type*} (G : SimpleGraph V) (e : V ≃ W)
    (T : Set V) :
    ((G.map e.toEmbedding).induce (e '' T)ᶜ).Preconnected ↔ (G.induce Tᶜ).Preconnected := by
  have himg : ∀ v : V, e v ∈ (e '' T)ᶜ ↔ v ∈ Tᶜ := by
    intro v
    simp
  let φ : ↑Tᶜ ≃ ↑(e '' T)ᶜ :=
    { toFun := fun x => ⟨e x.1, (himg x.1).mpr x.2⟩
      invFun := fun y => ⟨e.symm y.1, (himg (e.symm y.1)).mp (by simp [y.2])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  let iso : G.induce Tᶜ ≃g (G.map e.toEmbedding).induce (e '' T)ᶜ :=
    { toEquiv := φ
      map_rel_iff' := by
        intro a b
        change ((G.map e.toEmbedding).Adj (e a.1) (e b.1)) ↔ G.Adj a.1 b.1
        constructor
        · rintro ⟨_, u, v, huv, hu, hv⟩
          have hau : u = a.1 := e.injective hu
          have hbv : v = b.1 := e.injective hv
          exact hau ▸ hbv ▸ huv
        · intro hab
          exact ⟨fun h => G.ne_of_adj hab (e.injective h), a.1, b.1, hab, rfl, rfl⟩ }
  constructor
  · intro hconn a b
    have hr := hconn (iso a) (iso b)
    rcases hr with ⟨w⟩
    exact ⟨w.map iso.symm.toHom |>.copy (iso.symm_apply_apply a) (iso.symm_apply_apply b)⟩
  · intro hconn a b
    have hr := hconn (iso.symm a) (iso.symm b)
    rcases hr with ⟨w⟩
    exact ⟨w.map iso.toHom |>.copy (iso.apply_symm_apply a) (iso.apply_symm_apply b)⟩

private lemma isMinimalCut_map_image {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) {T : Set V}
    (hT : IsMinimalCut G T) : IsMinimalCut (G.map e.toEmbedding) (e '' T) := by
  refine ⟨?_, ?_⟩
  · rw [preconnected_induce_image_iff]
    exact hT.1
  · intro S hS
    have hpre : e ⁻¹' S ⊂ T := by
      refine ⟨fun x hx => ?_, fun hsub => hS.2 ?_⟩
      · rcases hS.1 hx with ⟨y, hyT, hyx⟩
        exact e.injective hyx ▸ hyT
      · intro y hy
        have hy' : e.symm y ∈ T := by
          rcases hy with ⟨x, hxT, rfl⟩
          simpa using hxT
        have hmem : e.symm y ∈ e ⁻¹' S := hsub hy'
        simpa using hmem
    have hEq : e '' (e ⁻¹' S) = S := e.image_preimage S
    rw [← hEq, preconnected_induce_image_iff]
    exact hT.2 (e ⁻¹' S) hpre

end SeymourConstruction

/--
Seymour observed that $c(3m+2)\geq 3^m$, as seen by the graph of $m$ independent paths of length
$4$ joining two vertices.
-/
theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2) := by
  have hcard : Fintype.card (Vert m) = 3 * m + 2 := by
    simp [Vert, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm, Nat.add_comm]
  let e : Vert m ≃ Fin (3 * m + 2) := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin (3 * m + 2)) := (seymourGraph m).map e.toEmbedding
  let cuts : Set (Set (Fin (3 * m + 2))) := {T : Set (Fin (3 * m + 2)) | IsMinimalCut G T}
  let witness : (Fin m → Fin 3) → Set (Fin (3 * m + 2)) := fun f => e '' cutSet f
  have hwinj : Function.Injective witness :=
    (Set.image_injective.mpr e.injective).comp (cutSet_injective m)
  have hwsub : Set.range witness ⊆ cuts := by
    rintro _ ⟨f, rfl⟩
    exact isMinimalCut_map_image (seymourGraph m) e (isMinimalCut_cutSet f)
  have h3m : 3 ^ m ≤ cuts.ncard := by
    have hrange : (Set.range witness).ncard = 3 ^ m := by
      rw [Set.ncard_range_of_injective hwinj, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    rw [← hrange]
    exact Set.ncard_le_ncard hwsub (Set.toFinite cuts)
  have hbdd : BddAbove {k | ∃ H : SimpleGraph (Fin (3 * m + 2)),
      {T : Set (Fin (3 * m + 2)) | IsMinimalCut H T}.ncard = k} := by
    refine ⟨Nat.card (Set (Fin (3 * m + 2))), ?_⟩
    rintro k ⟨H, rfl⟩
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)
  exact h3m.trans (le_csSup hbdd ⟨G, rfl⟩)

end Erdos150
