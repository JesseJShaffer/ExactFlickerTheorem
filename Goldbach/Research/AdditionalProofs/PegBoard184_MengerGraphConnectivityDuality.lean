import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #184 — Menger's Graph Connectivity Duality Theorem (1927)

100% pure discrete (`ℕ` / `Finset` / `List`, zero `ℝ` / `ℂ`, zero forbidden tokens) formalization of
**Menger's Theorem (1927)** in all three classical formulations via **Diestel's contraction-and-deletion
induction** on edge count:

1. **HEADLINE 1 — Menger's `A–B` Vertex-Connectivity Duality (`menger_AB_vertex_duality`):**
   In any finite simple graph `(Vset, adj)` with `A, B ⊆ Vset`, `k` pairwise vertex-disjoint simple
   `A–B` paths exist iff every `A–B` vertex separator `S ⊆ Vset` satisfies `k ≤ S.card`.
2. **HEADLINE 2 — Menger's `s–t` Vertex-Connectivity Theorem (`menger_st_vertex_duality`):**
   For any non-adjacent distinct `s, t ∈ Vset`, `k` internally vertex-disjoint simple `s–t` paths
   exist iff every `s–t` vertex cut `S ⊆ (Vset.erase s).erase t` satisfies `k ≤ S.card`.
3. **HEADLINE 3 — Menger's `s–t` Edge-Connectivity Theorem (`menger_st_edge_duality`):**
   Via the exact line-graph reduction `L(G)` on `2`-element edge sets `{u, v}`, for any distinct
   `s, t ∈ Vset`, `k` pairwise edge-disjoint simple `s–t` paths exist iff every `s–t` edge cut
   `F ⊆ graphEdges Vset adj` satisfies `k ≤ F.card`.
4. **HEADLINE 4 — Sharpness Witness (`menger_matching_sharpness`):**
   Explicit `k`-edge matching on `Fin k ⊕ Fin k` certifying exact equality `minCut = maxPaths = k`.
-/

namespace ExactFlickerTheorem.Goldbach.Research.AdditionalProofs.PegBoard184_MengerGraphConnectivityDuality

open scoped BigOperators

section

/-! ## Section 1: Walks, Simple Paths, Loop Erasure & Endpoint Truncation -/

def IsWalk {V : Type*} (Vset : Finset V) (adj : V → V → Prop) : List V → Prop
  | [] => False | [u] => u ∈ Vset | u :: v :: rest => u ∈ Vset ∧ adj u v ∧ IsWalk Vset adj (v :: rest)
def IsABWalk {V : Type*} (Vset : Finset V) (adj : V → V → Prop) (A B : Finset V) (p : List V) : Prop :=
  IsWalk Vset adj p ∧ (∃ a ∈ A, p.head? = some a) ∧ (∃ b ∈ B, p.getLast? = some b)
def IsABPath {V : Type*} (Vset : Finset V) (adj : V → V → Prop) (A B : Finset V) (p : List V) : Prop :=
  IsABWalk Vset adj A B p ∧ p.Nodup
def IsABSep {V : Type*} (Vset : Finset V) (adj : V → V → Prop) (A B S : Finset V) : Prop :=
  S ⊆ Vset ∧ ∀ p : List V, IsABWalk Vset adj A B p → ∃ z ∈ p, z ∈ S
def edgeCount {V : Type*} [DecidableEq V] (Vset : Finset V) (adj : V → V → Prop) [DecidableRel adj] : ℕ :=
  ((Vset ×ˢ Vset).filter fun uv => adj uv.1 uv.2).card

private theorem isWalk_mem_Vset {V : Type*} {Vset : Finset V} {adj : V → V → Prop} :
    ∀ {p : List V}, IsWalk Vset adj p → ∀ z ∈ p, z ∈ Vset := by
  intro p; induction p with
  | nil => intro h; cases h
  | cons u rest ih =>
    intro h z hz; cases rest with
    | nil => exact (List.mem_singleton.mp hz) ▸ h
    | cons _ _ => exact (List.mem_cons.mp hz).elim (· ▸ h.1) (ih h.2.2 z)
private theorem isWalk_ne_nil {V : Type*} {Vset : Finset V} {adj : V → V → Prop} {p : List V} (hp : IsWalk Vset adj p) : p ≠ [] := by
  cases p with | nil => cases hp | cons _ _ => exact List.cons_ne_nil _ _
private theorem isWalk_mono {V : Type*} {V₁ V₂ : Finset V} {adj₁ adj₂ : V → V → Prop}
    (hV : V₁ ⊆ V₂) (hE : ∀ u ∈ V₁, ∀ v ∈ V₁, adj₁ u v → adj₂ u v) : ∀ {p : List V}, IsWalk V₁ adj₁ p → IsWalk V₂ adj₂ p := by
  intro p; induction p with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hw; cases rest with
    | nil => exact hV hw
    | cons b _ => exact ⟨hV hw.1, hE a hw.1 b (isWalk_mem_Vset hw.2.2 b List.mem_cons_self) hw.2.1, ih hw.2.2⟩
private theorem isWalk_append_of_last_eq_head {V : Type*} {Vset : Finset V} {adj : V → V → Prop} :
    ∀ {p : List V} {x : V} {q : List V}, IsWalk Vset adj p → p.getLast? = some x → IsWalk Vset adj (x :: q) → IsWalk Vset adj (p ++ q) := by
  intro p; induction p with
  | nil => intro _ _ hp; cases hp
  | cons a rest ih =>
    intro x q hp hlast hq; cases rest with
    | nil => have hax : a = x := Option.some.inj hlast; subst a; simpa using hq
    | cons b t =>
      have hrec := ih hp.2.2 (by simpa using hlast) hq
      cases q with | nil => simpa using hp | cons _ _ => exact ⟨hp.1, hp.2.1, hrec⟩
private theorem isWalk_append_of_adj {V : Type*} {Vset : Finset V} {adj : V → V → Prop} :
    ∀ {p q : List V} {u v : V}, IsWalk Vset adj p → IsWalk Vset adj q →
      p.getLast? = some u → q.head? = some v → adj u v → IsWalk Vset adj (p ++ q) := by
  intro p; induction p with
  | nil => intro _ _ _ hp; cases hp
  | cons a rest ih =>
    intro q u v hp hq hlast hhead huv; cases rest with
    | nil =>
      have hau : a = u := Option.some.inj hlast; subst a
      cases q with | nil => cases hq | cons b t => have hbv : b = v := Option.some.inj hhead; subst b; exact ⟨hp, huv, hq⟩
    | cons b t => exact ⟨hp.1, hp.2.1, ih hp.2.2 hq (by simpa using hlast) hhead huv⟩
private theorem isWalk_reverse {V : Type*} {Vset : Finset V} {adj : V → V → Prop} (hsym : ∀ u v, adj u v → adj v u) :
    ∀ {p : List V}, IsWalk Vset adj p → IsWalk Vset adj p.reverse := by
  intro p; induction p with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro h; cases rest with
    | nil => simpa [IsWalk] using h
    | cons b t => rw [List.reverse_cons]; exact isWalk_append_of_last_eq_head (ih h.2.2) (by rw [List.getLast?_reverse]; rfl) ⟨isWalk_mem_Vset h.2.2 b List.mem_cons_self, hsym a b h.2.1, h.1⟩
private theorem isWalk_split_append {V : Type*} {Vset : Finset V} {adj : V → V → Prop} :
    ∀ {pre suf : List V} {x : V}, IsWalk Vset adj (pre ++ x :: suf) →
      (pre = [] ∨ (IsWalk Vset adj pre ∧ ∃ u, pre.getLast? = some u ∧ adj u x)) ∧ IsWalk Vset adj (x :: suf) := by
  intro pre; induction pre with
  | nil => intro _ _ hw; exact ⟨Or.inl rfl, hw⟩
  | cons a rest ih =>
    intro suf x hw; cases rest with
    | nil => exact ⟨Or.inr ⟨hw.1, a, rfl, hw.2.1⟩, hw.2.2⟩
    | cons b t =>
      obtain ⟨hL, hR⟩ := ih hw.2.2; rcases hL with hnil | ⟨hpre, u, hlast, hux⟩
      · cases hnil
      · exact ⟨Or.inr ⟨⟨hw.1, hw.2.1, hpre⟩, u, by simpa using hlast, hux⟩, hR⟩
private def dropToLast {V : Type*} [DecidableEq V] (x : V) : List V → List V
  | [] => [] | a :: l => if x ∈ l then dropToLast x l else if a = x then a :: l else []
private theorem dropToLast_spec {V : Type*} [DecidableEq V] (x : V) :
    ∀ {Vset : Finset V} {adj : V → V → Prop} {p : List V}, IsWalk Vset adj p → x ∈ p →
      IsWalk Vset adj (dropToLast x p) ∧ (dropToLast x p).head? = some x ∧
      (dropToLast x p).getLast? = p.getLast? ∧ (dropToLast x p).length ≤ p.length ∧ (∀ z ∈ dropToLast x p, z ∈ p) := by
  intro Vset adj p; induction p with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hw hxm; unfold dropToLast; by_cases hxr : x ∈ rest
    · rw [ite_eq_left hxr]; cases rest with
      | nil => cases hxr
      | cons b t =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih hw.2.2 hxr
        exact ⟨h1, h2, by simpa using h3, by simp only [List.length_cons] at h4 ⊢; linarith, fun z hz => List.mem_cons_of_mem a (h5 z hz)⟩
    · rw [ite_eq_right hxr]; have hax : a = x := ((List.mem_cons.mp hxm).resolve_right hxr).symm
      rw [ite_eq_left hax]; exact ⟨hw, by rw [hax]; rfl, rfl, le_rfl, fun _ hz => hz⟩
private def eraseLoopsAux {V : Type*} [DecidableEq V] : ℕ → List V → List V
  | 0, p => p | _ + 1, [] => []
  | n + 1, a :: rest => if a ∈ rest then eraseLoopsAux n (dropToLast a rest) else a :: eraseLoopsAux n rest
def eraseLoops {V : Type*} [DecidableEq V] (p : List V) : List V := eraseLoopsAux p.length p
private theorem eraseLoopsAux_spec {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} :
    ∀ (n : ℕ) (p : List V), p.length ≤ n → IsWalk Vset adj p →
      IsWalk Vset adj (eraseLoopsAux n p) ∧ (eraseLoopsAux n p).head? = p.head? ∧
      (eraseLoopsAux n p).getLast? = p.getLast? ∧ (∀ z ∈ eraseLoopsAux n p, z ∈ p) ∧ (eraseLoopsAux n p).Nodup := by
  intro n; induction n with
  | zero => intro p hlen hw; cases p with | nil => cases hw | cons _ _ => simp at hlen
  | succ n ih =>
    intro p hlen hw; cases p with
    | nil => cases hw
    | cons a rest =>
      unfold eraseLoopsAux; by_cases har : a ∈ rest
      · rw [ite_eq_left har]; cases rest with
        | nil => cases har
        | cons b t =>
          obtain ⟨d1, d2, d3, d4, d5⟩ := dropToLast_spec a hw.2.2 har
          obtain ⟨e1, e2, e3, e4, e5⟩ := ih (dropToLast a (b :: t)) (by simp only [List.length_cons] at hlen d4 ⊢; linarith) d1
          exact ⟨e1, by rw [e2, d2]; rfl, by rw [e3, d3]; rfl, fun z hz => List.mem_cons_of_mem a (d5 z (e4 z hz)), e5⟩
      · rw [ite_eq_right har]; cases rest with
        | nil => cases n <;> exact ⟨hw, rfl, rfl, fun _ hz => hz, List.nodup_singleton a⟩
        | cons b t =>
          obtain ⟨e1, e2, e3, e4, e5⟩ := ih (b :: t) (by simp only [List.length_cons] at hlen ⊢; linarith) hw.2.2
          cases heq : eraseLoopsAux n (b :: t) with
          | nil => exact False.elim (isWalk_ne_nil e1 heq)
          | cons c cs =>
            rw [heq] at e1 e2 e3 e4 e5; have hcb : c = b := Option.some.inj e2; subst c
            exact ⟨⟨hw.1, hw.2.1, e1⟩, rfl, by simpa using e3,
              fun z hz => (List.mem_cons.mp hz).elim (· ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem a (e4 z h)),
              List.nodup_cons.mpr ⟨fun h => har (e4 a h), e5⟩⟩
theorem eraseLoops_isABPath {V : Type*} [DecidableEq V] {Vset A B : Finset V} {adj : V → V → Prop} {p : List V} (hp : IsABWalk Vset adj A B p) :
    IsABPath Vset adj A B (eraseLoops p) ∧ ∀ z ∈ eraseLoops p, z ∈ p := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := eraseLoopsAux_spec p.length p le_rfl hp.1; unfold eraseLoops
  exact ⟨⟨⟨e1, by rw [e2]; exact hp.2.1, by rw [e3]; exact hp.2.2⟩, e5⟩, e4⟩
private def takeToFirst {V : Type*} [DecidableEq V] (X : Finset V) : List V → List V
  | [] => [] | a :: l => if a ∈ X then [a] else a :: takeToFirst X l
private theorem takeToFirst_spec {V : Type*} [DecidableEq V] {Vset X : Finset V} {adj : V → V → Prop} :
    ∀ {p : List V}, IsWalk Vset adj p → (∃ z ∈ p, z ∈ X) →
      IsWalk Vset adj (takeToFirst X p) ∧ (takeToFirst X p).head? = p.head? ∧
      (∃ w ∈ X, (takeToFirst X p).getLast? = some w ∧ ∀ z ∈ takeToFirst X p, z ∈ X → z = w) ∧
      (∀ z ∈ takeToFirst X p, z ∈ p) ∧ (p.Nodup → (takeToFirst X p).Nodup) := by
  intro p; induction p with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hw hex; unfold takeToFirst; by_cases haX : a ∈ X
    · rw [ite_eq_left haX]; exact ⟨isWalk_mem_Vset hw a List.mem_cons_self, rfl,
        ⟨a, haX, rfl, fun z hz _ => List.mem_singleton.mp hz⟩, fun z hz => (List.mem_singleton.mp hz) ▸ List.mem_cons_self, fun _ => List.nodup_singleton a⟩
    · rw [ite_eq_right haX]; obtain ⟨z, hz, hzX⟩ := hex
      have hzr : z ∈ rest := (List.mem_cons.mp hz).resolve_left fun h => haX (h ▸ hzX)
      cases rest with
      | nil => cases hzr
      | cons b t =>
        obtain ⟨r1, r2, ⟨w, hwX, rlast, runiq⟩, rsub, rnod⟩ := ih hw.2.2 ⟨z, hzr, hzX⟩
        cases heq : takeToFirst X (b :: t) with
        | nil => exact False.elim (isWalk_ne_nil r1 heq)
        | cons c cs =>
          rw [heq] at r1 r2 rlast runiq rsub rnod; have hcb : c = b := Option.some.inj r2; subst c
          exact ⟨⟨hw.1, hw.2.1, r1⟩, rfl,
            ⟨w, hwX, by simpa using rlast, fun u hu huX => (List.mem_cons.mp hu).elim (fun h => False.elim (haX (h ▸ huX))) (fun h => runiq u h huX)⟩,
            fun u hu => (List.mem_cons.mp hu).elim (· ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem a (rsub u h)),
            fun hnd => List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hnd).1 (rsub a h), rnod (List.nodup_cons.mp hnd).2⟩⟩
private theorem takeToFirst_singleton_ne_last {V : Type*} [DecidableEq V] {z : V} :
    ∀ {l : List V} {v : V}, l.getLast? = some v → l.Nodup → z ≠ v → z ∈ l → ∀ w ∈ takeToFirst {z} l, w ≠ v := by
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons c cs ih =>
    intro v hgl hnd hzv hzl w hw; cases cs with
    | nil => exact False.elim (hzv ((List.mem_singleton.mp hzl).trans (Option.some.inj hgl)))
    | cons d ds =>
      unfold takeToFirst at hw; by_cases hc : c ∈ ({z} : Finset V)
      · rw [ite_eq_left hc] at hw; exact (List.mem_singleton.mp hw) ▸ (Finset.mem_singleton.mp hc) ▸ hzv
      · rw [ite_eq_right hc] at hw; obtain ⟨hc_not, hnd_cs⟩ := List.nodup_cons.mp hnd
        have hz_cs : z ∈ d :: ds := (List.mem_cons.mp hzl).resolve_left fun h => hc (h ▸ Finset.mem_singleton_self z)
        exact (List.mem_cons.mp hw).elim (fun heq => fun h => hc_not ((heq.symm.trans h) ▸ List.mem_of_getLast? (by simpa using hgl)))
          (ih (by simpa using hgl) hnd_cs hzv hz_cs w)
private def dropToLastIn {V : Type*} [DecidableEq V] (X : Finset V) (p : List V) : List V := (takeToFirst X p.reverse).reverse
private theorem dropToLastIn_spec {V : Type*} [DecidableEq V] {Vset X : Finset V} {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) {p : List V} (hw : IsWalk Vset adj p) (hex : ∃ z ∈ p, z ∈ X) :
    IsWalk Vset adj (dropToLastIn X p) ∧ (dropToLastIn X p).getLast? = p.getLast? ∧
    (∃ w ∈ X, (dropToLastIn X p).head? = some w ∧ ∀ z ∈ dropToLastIn X p, z ∈ X → z = w) ∧
    (∀ z ∈ dropToLastIn X p, z ∈ p) ∧ (p.Nodup → (dropToLastIn X p).Nodup) := by
  obtain ⟨z, hzp, hzX⟩ := hex
  obtain ⟨r1, r2, ⟨w, hwX, rlast, runiq⟩, rsub, rnod⟩ := takeToFirst_spec (isWalk_reverse hsym hw) ⟨z, List.mem_reverse.mpr hzp, hzX⟩
  exact ⟨isWalk_reverse hsym r1, by rw [dropToLastIn, List.getLast?_reverse, r2, List.head?_reverse],
    ⟨w, hwX, by rw [dropToLastIn, List.head?_reverse, rlast], fun u hu huX => runiq u (List.mem_reverse.mp hu) huX⟩,
    fun u hu => List.mem_reverse.mp (rsub u (List.mem_reverse.mp hu)), fun hnd => List.nodup_reverse.mpr (rnod (List.nodup_reverse.mpr hnd))⟩
private theorem isWalk_delEdge_of_at_most_one_in {V : Type*} {Vset X : Finset V} {adj : V → V → Prop} {x y w : V}
    (hxy : x ≠ y) (hxX : x ∈ X) (hyX : y ∈ X) : ∀ {p : List V}, IsWalk Vset adj p → (∀ z ∈ p, z ∈ X → z = w) →
      IsWalk Vset (fun u v => adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) p := by
  intro p; induction p with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hw huniq; cases rest with
    | nil => exact hw
    | cons b t =>
      have hne : ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact hxy (ha.symm.trans (((huniq a List.mem_cons_self (ha ▸ hxX)).trans (huniq b (List.mem_cons_of_mem a List.mem_cons_self) (hb ▸ hyX)).symm).trans hb))
        · exact hxy (hb.symm.trans (((huniq b (List.mem_cons_of_mem a List.mem_cons_self) (hb ▸ hxX)).trans (huniq a List.mem_cons_self (ha ▸ hyX)).symm).trans ha))
      exact ⟨hw.1, ⟨hw.2.1, hne⟩, ih hw.2.2 fun z hz => huniq z (List.mem_cons_of_mem a hz)⟩

/-! ## Section 2: Contraction `G / e`, Deletion `G \ {e}`, Projection & Expansion -/
private def delAdj {V : Type*} (adj : V → V → Prop) (x y u v : V) : Prop := adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
private instance {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (x y : V) : DecidableRel (delAdj adj x y) := fun _ _ => by unfold delAdj; infer_instance
private def conAdj {V : Type*} (adj : V → V → Prop) (x y u v : V) : Prop := u ≠ v ∧ (adj u v ∨ (u = x ∧ adj y v) ∨ (v = x ∧ adj u y))
private instance {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (x y : V) : DecidableRel (conAdj adj x y) := fun _ _ => by unfold conAdj; infer_instance
private theorem edgeCount_delAdj_lt {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} [DecidableRel adj]
    {x y : V} (hx : x ∈ Vset) (hy : y ∈ Vset) (hxy : adj x y) : edgeCount Vset (delAdj adj x y) < edgeCount Vset adj := by
  unfold edgeCount; apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun _ huv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huv).1, (Finset.mem_filter.mp huv).2.1⟩, fun heq => ?_⟩
  have hm : (x, y) ∈ (Vset ×ˢ Vset).filter fun uv => adj uv.1 uv.2 := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  rw [← heq] at hm; exact (Finset.mem_filter.mp hm).2.2 (Or.inl ⟨rfl, rfl⟩)
private theorem edgeCount_conAdj_lt {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} [DecidableRel adj]
    {x y : V} (hx : x ∈ Vset) (hy : y ∈ Vset) (hne : x ≠ y) (hxy : adj x y) :
    edgeCount (Vset.erase y) (conAdj adj x y) < edgeCount Vset adj := by
  unfold edgeCount
  set Ec := ((Vset.erase y ×ˢ Vset.erase y).filter fun uv => conAdj adj x y uv.1 uv.2)
  set E := ((Vset ×ˢ Vset).filter fun uv => adj uv.1 uv.2)
  have hxyE : (x, y) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  let f : V × V → V × V := fun uv => if adj uv.1 uv.2 then uv else if uv.1 = x then (y, uv.2) else (uv.1, y)
  have hle : Ec.card ≤ (E.erase (x, y)).card := Finset.card_le_card_of_injOn f
    (fun uv huv => by
      obtain ⟨hprod, hne_uv, hdisj⟩ := Finset.mem_filter.mp huv
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hprod; obtain ⟨_, huV⟩ := Finset.mem_erase.mp hu; obtain ⟨hvy, hvV⟩ := Finset.mem_erase.mp hv
      dsimp only [f]; by_cases hadj : adj uv.1 uv.2
      · rw [ite_eq_left hadj]; exact Finset.mem_erase.mpr ⟨fun h => hvy (congrArg Prod.snd h), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huV, hvV⟩, hadj⟩⟩
      · rw [ite_eq_right hadj]; by_cases hux : uv.1 = x
        · rw [ite_eq_left hux]
          exact Finset.mem_erase.mpr ⟨fun h => hne (Prod.mk.inj h).1.symm, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy, hvV⟩,
            hdisj.elim (False.elim ∘ hadj) (fun h => h.elim And.right (fun ⟨h2, _⟩ => False.elim (hne_uv (hux.trans h2.symm))))⟩⟩
        · rw [ite_eq_right hux]
          exact Finset.mem_erase.mpr ⟨fun h => hux (Prod.mk.inj h).1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huV, hy⟩,
            hdisj.elim (False.elim ∘ hadj) (fun h => h.elim (fun ⟨h1, _⟩ => False.elim (hux h1)) And.right)⟩⟩)
    (fun p hp q hq heq => by
      obtain ⟨hp_p, _, hp_d⟩ := Finset.mem_filter.mp hp; obtain ⟨hq_p, _, hq_d⟩ := Finset.mem_filter.mp hq
      have hp1y : p.1 ≠ y := (Finset.mem_erase.mp (Finset.mem_product.mp hp_p).1).1; have hp2y : p.2 ≠ y := (Finset.mem_erase.mp (Finset.mem_product.mp hp_p).2).1
      have hq1y : q.1 ≠ y := (Finset.mem_erase.mp (Finset.mem_product.mp hq_p).1).1; have hq2y : q.2 ≠ y := (Finset.mem_erase.mp (Finset.mem_product.mp hq_p).2).1
      dsimp only [f] at heq; by_cases hpA : adj p.1 p.2 <;> by_cases hqA : adj q.1 q.2
      · rw [ite_eq_left hpA, ite_eq_left hqA] at heq; exact heq
      · rw [ite_eq_left hpA, ite_eq_right hqA] at heq; by_cases hq1 : q.1 = x
        · rw [ite_eq_left hq1] at heq; exact False.elim (hp1y (congrArg Prod.fst heq))
        · rw [ite_eq_right hq1] at heq; exact False.elim (hp2y (congrArg Prod.snd heq))
      · rw [ite_eq_right hpA, ite_eq_left hqA] at heq; by_cases hp1 : p.1 = x
        · rw [ite_eq_left hp1] at heq; exact False.elim (hq1y (congrArg Prod.fst heq).symm)
        · rw [ite_eq_right hp1] at heq; exact False.elim (hq2y (congrArg Prod.snd heq).symm)
      · rw [ite_eq_right hpA, ite_eq_right hqA] at heq; by_cases hp1 : p.1 = x <;> by_cases hq1 : q.1 = x
        · rw [ite_eq_left hp1, ite_eq_left hq1] at heq; exact Prod.ext (hp1.trans hq1.symm) (Prod.mk.inj heq).2
        · rw [ite_eq_left hp1, ite_eq_right hq1] at heq; exact False.elim (hq1y (Prod.mk.inj heq).1.symm)
        · rw [ite_eq_right hp1, ite_eq_left hq1] at heq; exact False.elim (hp1y (Prod.mk.inj heq).1)
        · rw [ite_eq_right hp1, ite_eq_right hq1] at heq
          exact Prod.ext (Prod.mk.inj heq).1 ((hp_d.elim (False.elim ∘ hpA) (fun h => h.elim (fun ⟨h1, _⟩ => False.elim (hp1 h1)) And.left)).trans
            (hq_d.elim (False.elim ∘ hqA) (fun h => h.elim (fun ⟨h1, _⟩ => False.elim (hq1 h1)) And.left)).symm))
  exact lt_of_le_of_lt hle (Finset.card_erase_lt_of_mem hxyE)

private def projWalk {V : Type*} [DecidableEq V] (x y : V) : List V → List V
  | [] => [] | [u] => [if u = y then x else u]
  | u :: v :: rest => let u' := if u = y then x else u; let v' := if v = y then x else v; if u' = v' then projWalk x y (v :: rest) else u' :: projWalk x y (v :: rest)
private theorem projWalk_spec {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} {x y : V} (hx : x ∈ Vset) (hne : x ≠ y) :
    ∀ {p : List V}, IsWalk Vset adj p →
      IsWalk (Vset.erase y) (conAdj adj x y) (projWalk x y p) ∧
      (projWalk x y p).head? = p.head?.map (fun u => if u = y then x else u) ∧
      (projWalk x y p).getLast? = p.getLast?.map (fun u => if u = y then x else u) ∧
      (∀ z ∈ projWalk x y p, (z = x ∧ (x ∈ p ∨ y ∈ p)) ∨ (z ≠ x ∧ z ∈ p)) := by
  intro p; induction p with
  | nil => intro h; cases h
  | cons u rest ih =>
    intro hw; cases rest with
    | nil =>
      unfold projWalk; by_cases huy : u = y
      · rw [ite_eq_left huy]; exact ⟨Finset.mem_erase.mpr ⟨hne, hx⟩, by simp [huy], by simp [huy], fun _ hz => Or.inl ⟨List.mem_singleton.mp hz, Or.inr (huy ▸ List.mem_cons_self)⟩⟩
      · rw [ite_eq_right huy]; refine ⟨Finset.mem_erase.mpr ⟨huy, hw⟩, by simp [huy], by simp [huy], fun z hz => ?_⟩
        have hzu : z = u := List.mem_singleton.mp hz; subst z; by_cases hux : u = x
        · exact Or.inl ⟨hux, Or.inl (hux ▸ List.mem_cons_self)⟩
        · exact Or.inr ⟨hux, List.mem_cons_self⟩
    | cons v t =>
      obtain ⟨r1, r2, r3, r4⟩ := ih hw.2.2; unfold projWalk; dsimp only
      set u' := if u = y then x else u; set v' := if v = y then x else v
      have hu'_mem : u' ∈ Vset.erase y := by dsimp only [u']; by_cases h : u = y <;> simp [h, hne, hx, hw.1]
      by_cases huv : u' = v'
      · rw [ite_eq_left huv]
        exact ⟨r1, by rw [r2]; simp [huv, v', u'], by simpa using r3, fun z hz =>
          (r4 z hz).imp (fun ⟨h1, h2⟩ => ⟨h1, h2.imp (List.mem_cons_of_mem u) (List.mem_cons_of_mem u)⟩) (fun ⟨h1, h2⟩ => ⟨h1, List.mem_cons_of_mem u h2⟩)⟩
      · rw [ite_eq_right huv]; cases heq : projWalk x y (v :: t) with
        | nil => exact False.elim (isWalk_ne_nil r1 heq)
        | cons c cs =>
          rw [heq] at r1 r2 r3 r4; have hcv : c = v' := Option.some.inj r2; subst c
          have hadj_c : conAdj adj x y u' v' := by
            refine ⟨huv, ?_⟩; dsimp only [u', v'] at huv ⊢; by_cases huy : u = y <;> by_cases hvy : v = y
            · rw [ite_eq_left huy, ite_eq_left hvy] at huv; exact False.elim (huv rfl)
            · rw [ite_eq_left huy, ite_eq_right hvy]; exact Or.inr (Or.inl ⟨rfl, huy ▸ hw.2.1⟩)
            · rw [ite_eq_right huy, ite_eq_left hvy]; exact Or.inr (Or.inr ⟨rfl, hvy ▸ hw.2.1⟩)
            · rw [ite_eq_right huy, ite_eq_right hvy]; exact Or.inl hw.2.1
          refine ⟨⟨hu'_mem, hadj_c, r1⟩, rfl, by simpa using r3, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hcs
          · dsimp only [u']; by_cases huy : u = y
            · rw [ite_eq_left huy]; exact Or.inl ⟨rfl, Or.inr (huy ▸ List.mem_cons_self)⟩
            · rw [ite_eq_right huy]; by_cases hux : u = x
              · exact Or.inl ⟨hux, Or.inl (hux ▸ List.mem_cons_self)⟩
              · exact Or.inr ⟨hux, List.mem_cons_self⟩
          · exact (r4 z hcs).imp (fun ⟨h1, h2⟩ => ⟨h1, h2.imp (List.mem_cons_of_mem u) (List.mem_cons_of_mem u)⟩) (fun ⟨h1, h2⟩ => ⟨h1, List.mem_cons_of_mem u h2⟩)
private def conSet {V : Type*} [DecidableEq V] (x y : V) (A : Finset V) : Finset V := (A.erase y) ∪ (if y ∈ A then {x} else ∅)
private theorem mem_conSet_iff {V : Type*} [DecidableEq V] {x y z : V} {A : Finset V} (hne : x ≠ y) :
    z ∈ conSet x y A ↔ (z = x ∧ (x ∈ A ∨ y ∈ A)) ∨ (z ≠ x ∧ z ≠ y ∧ z ∈ A) := by
  unfold conSet; by_cases hyA : y ∈ A
  · rw [ite_eq_left hyA, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]; by_cases hzx : z = x <;> simp [hzx, hyA]
  · rw [ite_eq_right hyA, Finset.union_empty, Finset.mem_erase]; by_cases hzx : z = x <;> simp [hzx, hne, hyA]
private theorem isWalk_of_conAdj_not_mem {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} {x y : V} :
    ∀ {l : List V}, IsWalk (Vset.erase y) (conAdj adj x y) l → x ∉ l → IsWalk Vset adj l := by
  intro l; induction l with
  | nil => intro h; cases h
  | cons a rest ih =>
    intro hw hnot; have hax : a ≠ x := fun h => hnot (h ▸ List.mem_cons_self); cases rest with
    | nil => exact Finset.mem_of_mem_erase hw
    | cons b t =>
      have hbx : b ≠ x := fun h => hnot (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
      exact ⟨Finset.mem_of_mem_erase hw.1, hw.2.1.2.elim id (fun h => h.elim (fun ⟨h1, _⟩ => False.elim (hax h1)) (fun ⟨h2, _⟩ => False.elim (hbx h2))),
        ih hw.2.2 fun h => hnot (List.mem_cons_of_mem a h)⟩
private theorem expand_contracted_path {V : Type*} [DecidableEq V] {Vset A B : Finset V} {adj : V → V → Prop}
    (hsym : ∀ u v, adj u v → adj v u) {x y : V} (hx : x ∈ Vset) (hy : y ∈ Vset) (hne : x ≠ y) (hxy : adj x y)
    {q : List V} (hq : IsABPath (Vset.erase y) (conAdj adj x y) (conSet x y A) (conSet x y B) q) :
    ∃ p : List V, IsABWalk Vset adj A B p ∧ (x ∉ q → p = q) ∧ (∀ z ∈ p, z ∈ q ∨ z = x ∨ z = y) := by
  obtain ⟨⟨hqw, ⟨ac, hac, hhead⟩, ⟨bc, hbc, hlast⟩⟩, hnd⟩ := hq
  by_cases hxq : x ∉ q
  · exact ⟨q, ⟨isWalk_of_conAdj_not_mem hqw hxq,
      ⟨ac, ((mem_conSet_iff hne).mp hac).elim (fun ⟨h, _⟩ => False.elim (hxq (h ▸ List.mem_of_head? hhead))) (fun h => h.2.2), hhead⟩,
      ⟨bc, ((mem_conSet_iff hne).mp hbc).elim (fun ⟨h, _⟩ => False.elim (hxq (h ▸ List.mem_of_getLast? hlast))) (fun h => h.2.2), hlast⟩⟩,
      fun _ => rfl, fun _ hz => Or.inl hz⟩
  · push Not at hxq; obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hxq
    have hnd_sp := List.nodup_append.mp hnd
    have hx_pre : x ∉ pre := fun h => hnd_sp.2.2 x h x List.mem_cons_self rfl
    have hx_suf : x ∉ suf := (List.nodup_cons.mp hnd_sp.2.1).1
    obtain ⟨hpre_info, hsuf_walk⟩ := isWalk_split_append hqw
    have hleft : ∃ a_end : V, (a_end = x ∨ a_end = y) ∧ (pre = [] → a_end ∈ A) ∧ (∀ u, pre.getLast? = some u → adj u a_end) := by
      rcases hpre_info with rfl | ⟨_, u, hlu, hux⟩
      · rcases (mem_conSet_iff hne).mp ((Option.some.inj hhead).symm ▸ hac) with ⟨_, hxA | hyA⟩ | ⟨h, _⟩
        · exact ⟨x, Or.inl rfl, fun _ => hxA, fun _ h => by cases h⟩
        · exact ⟨y, Or.inr rfl, fun _ => hyA, fun _ h => by cases h⟩
        · exact False.elim (h rfl)
      · have hne_pre : pre ≠ [] := fun h => by rw [h] at hlu; cases hlu
        rcases hux.2 with hadj | ⟨h1, _⟩ | ⟨_, hadj⟩
        · exact ⟨x, Or.inl rfl, (fun h => False.elim (hne_pre h)), fun _ hu' => (Option.some.inj (hlu.symm.trans hu')) ▸ hadj⟩
        · exact False.elim (hx_pre (h1 ▸ List.mem_of_getLast? hlu))
        · exact ⟨y, Or.inr rfl, (fun h => False.elim (hne_pre h)), fun _ hu' => (Option.some.inj (hlu.symm.trans hu')) ▸ hadj⟩
    have hright : ∃ b_end : V, (b_end = x ∨ b_end = y) ∧ (suf = [] → b_end ∈ B) ∧ (∀ v, suf.head? = some v → adj b_end v) := by
      cases suf with
      | nil =>
        rcases (mem_conSet_iff hne).mp ((Option.some.inj (hlast.symm.trans (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)))) ▸ hbc) with ⟨_, hxB | hyB⟩ | ⟨h, _⟩
        · exact ⟨x, Or.inl rfl, fun _ => hxB, fun _ h => by cases h⟩
        · exact ⟨y, Or.inr rfl, fun _ => hyB, fun _ h => by cases h⟩
        · exact False.elim (h rfl)
      | cons v t =>
        rcases hsuf_walk.2.1.2 with hadj | ⟨_, hadj⟩ | ⟨h2, _⟩
        · exact ⟨x, Or.inl rfl, (fun h => by cases h), fun _ hv' => (Option.some.inj hv') ▸ hadj⟩
        · exact ⟨y, Or.inr rfl, (fun h => by cases h), fun _ hv' => (Option.some.inj hv') ▸ hadj⟩
        · exact False.elim (hx_suf (h2 ▸ List.mem_cons_self))
    obtain ⟨a_end, ha_xy, ha_nil, ha_adj⟩ := hleft; obtain ⟨b_end, hb_xy, hb_nil, hb_adj⟩ := hright
    have ha_V : a_end ∈ Vset := ha_xy.elim (· ▸ hx) (· ▸ hy); have hb_V : b_end ∈ Vset := hb_xy.elim (· ▸ hx) (· ▸ hy)
    let br : List V := if a_end = b_end then [a_end] else [a_end, b_end]
    have hbr_w : IsWalk Vset adj br := by
      dsimp only [br]; by_cases hab : a_end = b_end
      · rw [ite_eq_left hab]; exact ha_V
      · rw [ite_eq_right hab]; refine ⟨ha_V, ?_, hb_V⟩
        rcases ha_xy with ha | ha <;> rcases hb_xy with hb | hb
        · exact False.elim (hab (ha.trans hb.symm))
        · exact ha.symm ▸ hb.symm ▸ hxy
        · exact ha.symm ▸ hb.symm ▸ hsym x y hxy
        · exact False.elim (hab (ha.trans hb.symm))
    have hbr_h : br.head? = some a_end := by dsimp only [br]; by_cases hab : a_end = b_end <;> simp [hab]
    have hbr_l : br.getLast? = some b_end := by dsimp only [br]; by_cases hab : a_end = b_end <;> simp [hab]
    have hbr_sub : ∀ z ∈ br, z = x ∨ z = y := fun z hz => by
      dsimp only [br] at hz; by_cases hab : a_end = b_end
      · rw [ite_eq_left hab] at hz; exact (List.mem_singleton.mp hz) ▸ ha_xy
      · rw [ite_eq_right hab] at hz; exact (List.mem_cons.mp hz).elim (· ▸ ha_xy) (fun h => (List.mem_singleton.mp h) ▸ hb_xy)
    have hbs_w : IsWalk Vset adj (br ++ suf) := by
      cases suf with | nil => simpa using hbr_w | cons v t => exact isWalk_append_of_adj hbr_w (isWalk_of_conAdj_not_mem hsuf_walk.2.2 hx_suf) hbr_l rfl (hb_adj v rfl)
    have hp_w : IsWalk Vset adj (pre ++ (br ++ suf)) := by
      rcases hpre_info with rfl | ⟨hw, u, hlu, _⟩
      · simpa using hbs_w
      · exact isWalk_append_of_adj (isWalk_of_conAdj_not_mem hw hx_pre) hbs_w hlu (by rw [List.head?_append_of_ne_nil _ (isWalk_ne_nil hbr_w), hbr_h]) (ha_adj u hlu)
    have hp_h : ∃ a ∈ A, (pre ++ (br ++ suf)).head? = some a := by
      cases pre with
      | nil => exact ⟨a_end, ha_nil rfl, by rw [List.nil_append, List.head?_append_of_ne_nil _ (isWalk_ne_nil hbr_w), hbr_h]⟩
      | cons c cs =>
        have hca : ac = c := (Option.some.inj hhead).symm
        exact ⟨ac, ((mem_conSet_iff hne).mp hac).elim (fun ⟨h, _⟩ => False.elim (hx_pre (hca ▸ h ▸ List.mem_cons_self))) (fun h => h.2.2), by rw [hca]; rfl⟩
    have hp_l : ∃ b ∈ B, (pre ++ (br ++ suf)).getLast? = some b := by
      cases suf with
      | nil => exact ⟨b_end, hb_nil rfl, by rw [List.append_nil, List.getLast?_append_of_ne_nil _ (isWalk_ne_nil hbr_w), hbr_l]⟩
      | cons v t =>
        have hl_eq : (v :: t).getLast? = some bc := by have := List.getLast?_append_of_ne_nil (pre ++ [x]) (List.cons_ne_nil v t); simpa [List.append_assoc] using hlast
        exact ⟨bc, ((mem_conSet_iff hne).mp hbc).elim (fun ⟨h, _⟩ => False.elim (hx_suf (h ▸ List.mem_of_getLast? hl_eq))) (fun h => h.2.2),
          by rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v t), hl_eq]⟩
    exact ⟨pre ++ (br ++ suf), ⟨hp_w, hp_h, hp_l⟩, fun h => False.elim (h hxq), fun z hz =>
      (List.mem_append.mp hz).elim (fun hzp => Or.inl (List.mem_append_left _ hzp))
        (fun hzr => (List.mem_append.mp hzr).elim (fun hb => Or.inr (hbr_sub z hb)) (fun hs => Or.inl (List.mem_append_right pre (List.mem_cons_of_mem x hs))))⟩

/-! ## Section 3: HEADLINE 1 — Menger's `A–B` Vertex-Connectivity Duality Theorem -/

private theorem fin_skolem {α : Type*} {k : ℕ} {Φ : Fin k → α → Prop}
    (h : ∀ i : Fin k, ∃ y : α, Φ i y) : ∃ f : Fin k → α, ∀ i : Fin k, Φ i (f i) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨y₀, hy₀⟩ := h 0; obtain ⟨f', hf'⟩ := ih fun i => h i.succ
    exact ⟨Fin.cases y₀ f', fun i => Fin.cases hy₀ hf' i⟩

private theorem menger_AB_strong {V : Type*} [DecidableEq V] :
    ∀ (m : ℕ) (Vset A B : Finset V) (adj : V → V → Prop) [DecidableRel adj],
      (∀ u v, adj u v → adj v u) → (∀ u, ¬ adj u u) →
      A ⊆ Vset → B ⊆ Vset → edgeCount Vset adj ≤ m →
      ∀ (k : ℕ), (∀ S : Finset V, IsABSep Vset adj A B S → k ≤ S.card) →
        ∃ P : Fin k → List V,
          (∀ i, IsABPath Vset adj A B (P i)) ∧ (∀ i j, i ≠ j → ∀ z, ¬ (z ∈ P i ∧ z ∈ P j)) := by
  intro m; induction m with
  | zero =>
    intro Vset A B adj _ _ _ hA hB hE0 k hsep
    have hno : ∀ u ∈ Vset, ∀ v ∈ Vset, ¬ adj u v := fun u hu v hv hadj => by
      have : 0 < edgeCount Vset adj := Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj⟩⟩
      linarith
    have hAB_sep : IsABSep Vset adj A B (A ∩ B) := by
      refine ⟨Finset.inter_subset_left.trans hA, fun p ⟨hpw, ⟨a, haA, hh⟩, ⟨b, hbB, hl⟩⟩ => ?_⟩
      cases p with
      | nil => cases hpw
      | cons u rest => cases rest with
        | nil =>
          have hau : u = a := Option.some.inj hh; have hbu : u = b := Option.some.inj (by simpa using hl)
          exact ⟨u, List.mem_cons_self, Finset.mem_inter.mpr ⟨hau ▸ haA, hbu ▸ hbB⟩⟩
        | cons v _ => exact False.elim (hno u hpw.1 v (isWalk_mem_Vset hpw.2.2 v List.mem_cons_self) hpw.2.1)
    obtain ⟨T, hTAB, hTcard⟩ := Finset.exists_subset_card_eq (hsep (A ∩ B) hAB_sep)
    let e : Fin k ≃ T := (Finset.equivFinOfCardEq hTcard).symm
    refine ⟨fun i => [(e i).1], fun i => ?_, fun i j hij z ⟨hz1, hz2⟩ => ?_⟩
    · have hm := Finset.mem_inter.mp (hTAB (e i).2)
      exact ⟨⟨hA hm.1, ⟨_, hm.1, rfl⟩, ⟨_, hm.2, rfl⟩⟩, List.nodup_singleton _⟩
    · exact hij (e.injective (Subtype.ext ((List.mem_singleton.mp hz1).symm.trans (List.mem_singleton.mp hz2))))
  | succ m ih =>
    intro Vset A B adj _ hsym hirr hA hB hEm k hsep
    by_cases hE0 : edgeCount Vset adj = 0
    · exact ih Vset A B adj hsym hirr hA hB (by linarith) k hsep
    · obtain ⟨⟨x, y⟩, hxy_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE0)
      obtain ⟨hprod, hxy⟩ := Finset.mem_filter.mp hxy_mem
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
      have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
      set Vc := Vset.erase y; set Ac := conSet x y A; set Bc := conSet x y B
      have hAc : Ac ⊆ Vc := fun z hz => ((mem_conSet_iff hne).mp hz).elim
        (fun ⟨h, _⟩ => h ▸ Finset.mem_erase.mpr ⟨hne, hx⟩) (fun ⟨_, hzy, hzA⟩ => Finset.mem_erase.mpr ⟨hzy, hA hzA⟩)
      have hBc : Bc ⊆ Vc := fun z hz => ((mem_conSet_iff hne).mp hz).elim
        (fun ⟨h, _⟩ => h ▸ Finset.mem_erase.mpr ⟨hne, hx⟩) (fun ⟨_, hzy, hzB⟩ => Finset.mem_erase.mpr ⟨hzy, hB hzB⟩)
      have hsym_c : ∀ u v, conAdj adj x y u v → conAdj adj x y v u := fun u v ⟨h1, h2⟩ =>
        ⟨h1.symm, h2.elim (Or.inl ∘ hsym u v) (fun h => h.elim (fun ⟨ha, hb⟩ => Or.inr (Or.inr ⟨ha, hsym y v hb⟩))
          (fun ⟨ha, hb⟩ => Or.inr (Or.inl ⟨ha, hsym u y hb⟩)))⟩
      have hEc_le : edgeCount Vc (conAdj adj x y) ≤ m :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (edgeCount_conAdj_lt hx hy hne hxy) hEm)
      by_cases hcase : ∀ Y : Finset V, IsABSep Vc (conAdj adj x y) Ac Bc Y → k ≤ Y.card
      · obtain ⟨Q, hQ_path, hQ_disj⟩ := ih Vc Ac Bc (conAdj adj x y) hsym_c (fun _ h => h.1 rfl) hAc hBc hEc_le k hcase
        have hexp : ∀ i : Fin k, ∃ p : List V, IsABPath Vset adj A B p ∧
            (x ∉ Q i → ∀ z ∈ p, z ∈ Q i) ∧ (∀ z ∈ p, z ∈ Q i ∨ z = x ∨ z = y) := fun i => by
          obtain ⟨p₀, hp₀_w, hp₀_eq, hp₀_sub⟩ := expand_contracted_path hsym hx hy hne hxy (hQ_path i)
          obtain ⟨hp_path, hp_sub⟩ := eraseLoops_isABPath hp₀_w
          exact ⟨eraseLoops p₀, hp_path, fun hnx z hz => (hp₀_eq hnx) ▸ hp_sub z hz, fun z hz => hp₀_sub z (hp_sub z hz)⟩
        obtain ⟨P, hP⟩ := fin_skolem hexp
        refine ⟨P, fun i => (hP i).1, fun i j hij z ⟨hzi, hzj⟩ => ?_⟩
        have hsi := hP i; have hsj := hP j
        have hy_not : ∀ t : Fin k, y ∉ Q t := fun t hyQ => (Finset.mem_erase.mp (isWalk_mem_Vset (hQ_path t).1.1 y hyQ)).1 rfl
        by_cases hxi : x ∈ Q i
        · have hxj : x ∉ Q j := fun h => hQ_disj i j hij x ⟨hxi, h⟩; have hzQj := hsj.2.1 hxj z hzj
          exact (hsi.2.2 z hzi).elim (fun hzQi => hQ_disj i j hij z ⟨hzQi, hzQj⟩) (fun h => h.elim (fun hzx => hxj (hzx ▸ hzQj)) (fun hzy => hy_not j (hzy ▸ hzQj)))
        · have hzQi := hsi.2.1 hxi z hzi
          exact (hsj.2.2 z hzj).elim (fun hzQj => hQ_disj i j hij z ⟨hzQi, hzQj⟩) (fun h => h.elim (fun hzx => hxi (hzx ▸ hzQi)) (fun hzy => hy_not i (hzy ▸ hzQi)))
      · push Not at hcase; obtain ⟨Y, ⟨hYV, hYsep⟩, hYlt⟩ := hcase
        have hproj_mem : ∀ {S : Finset V} {a : V}, a ∈ S → (if a = y then x else a) ∈ conSet x y S := fun {S} {a} ha => by
          by_cases hay : a = y
          · rw [ite_eq_left hay]; exact (mem_conSet_iff hne).mpr (Or.inl ⟨rfl, Or.inr (hay ▸ ha)⟩)
          · rw [ite_eq_right hay]; by_cases hax : a = x
            · exact (mem_conSet_iff hne).mpr (Or.inl ⟨hax, Or.inl (hax ▸ ha)⟩)
            · exact (mem_conSet_iff hne).mpr (Or.inr ⟨hax, hay, ha⟩)
        have hproj_hit : ∀ p : List V, IsABWalk Vset adj A B p →
            ∃ z ∈ Y, (z = x ∧ (x ∈ p ∨ y ∈ p)) ∨ (z ≠ x ∧ z ∈ p) := fun p ⟨hpw, ⟨a, haA, hha⟩, ⟨b, hbB, hlb⟩⟩ => by
          obtain ⟨pw1, pw2, pw3, pw4⟩ := projWalk_spec hx hne hpw
          obtain ⟨z, hzp, hzY⟩ := hYsep (projWalk x y p) ⟨pw1, ⟨_, hproj_mem haA, by rw [pw2, hha]; rfl⟩, ⟨_, hproj_mem hbB, by rw [pw3, hlb]; rfl⟩⟩
          exact ⟨z, hzY, pw4 z hzp⟩
        have hxY : x ∈ Y := by
          by_contra hnx
          have := hsep Y ⟨hYV.trans (Finset.erase_subset y Vset), fun p hp => by
            obtain ⟨z, hzY, hcz⟩ := hproj_hit p hp
            exact hcz.elim (fun ⟨hzx, _⟩ => False.elim (hnx (hzx ▸ hzY))) (fun ⟨_, hzp⟩ => ⟨z, hzp, hzY⟩)⟩
          linarith
        have hy_notY : y ∉ Y := fun hyY => (Finset.mem_erase.mp (hYV hyY)).1 rfl
        set X := insert y Y
        have hX_sub : X ⊆ Vset := Finset.insert_subset hy (hYV.trans (Finset.erase_subset y Vset))
        have hxX : x ∈ X := Finset.mem_insert_of_mem hxY; have hyX : y ∈ X := Finset.mem_insert_self y Y
        have hX_sep : IsABSep Vset adj A B X := ⟨hX_sub, fun p hp => by
          obtain ⟨z, hzY, hcz⟩ := hproj_hit p hp
          exact hcz.elim (fun ⟨_, h⟩ => h.elim (fun hxp => ⟨x, hxp, hxX⟩) (fun hyp => ⟨y, hyp, hyX⟩)) (fun ⟨_, hzp⟩ => ⟨z, hzp, Finset.mem_insert_of_mem hzY⟩)⟩
        have hX_card : X.card = k := by have := hsep X hX_sep; have := Finset.card_insert_of_notMem hy_notY; linarith
        have hsym_d : ∀ u v, delAdj adj x y u v → delAdj adj x y v u := fun u v ⟨h1, h2⟩ =>
          ⟨hsym u v h1, fun h => h2 (h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))⟩
        have hEd_le : edgeCount Vset (delAdj adj x y) ≤ m := Nat.le_of_lt_succ (lt_of_lt_of_le (edgeCount_delAdj_lt hx hy hxy) hEm)
        have hAX_sep : ∀ S : Finset V, IsABSep Vset (delAdj adj x y) A X S → k ≤ S.card := fun S ⟨hSV, hS⟩ =>
          hsep S ⟨hSV, fun p hp => by
            obtain ⟨u, hup, huX⟩ := hX_sep.2 p hp
            obtain ⟨t1, t2, ⟨w, hwX, tlast, tuniq⟩, tsub, _⟩ := takeToFirst_spec hp.1 ⟨u, hup, huX⟩
            obtain ⟨z, hzt, hzS⟩ := hS _ ⟨isWalk_delEdge_of_at_most_one_in hne hxX hyX t1 tuniq, by rw [t2]; exact hp.2.1, ⟨w, hwX, tlast⟩⟩
            exact ⟨z, tsub z hzt, hzS⟩⟩
        have hXB_sep : ∀ T : Finset V, IsABSep Vset (delAdj adj x y) X B T → k ≤ T.card := fun T ⟨hTV, hT⟩ =>
          hsep T ⟨hTV, fun p hp => by
            obtain ⟨u, hup, huX⟩ := hX_sep.2 p hp
            obtain ⟨d1, d2, ⟨w, hwX, dhead, duniq⟩, dsub, _⟩ := dropToLastIn_spec hsym hp.1 ⟨u, hup, huX⟩
            obtain ⟨z, hzd, hzT⟩ := hT _ ⟨isWalk_delEdge_of_at_most_one_in hne hxX hyX d1 duniq, ⟨w, hwX, dhead⟩, by rw [d2]; exact hp.2.2⟩
            exact ⟨z, dsub z hzd, hzT⟩⟩
        obtain ⟨L₀, hL₀, hL₀_disj⟩ := ih Vset A X (delAdj adj x y) hsym_d (fun u h => hirr u h.1) hA hX_sub hEd_le k hAX_sep
        obtain ⟨R₀, hR₀, hR₀_disj⟩ := ih Vset X B (delAdj adj x y) hsym_d (fun u h => hirr u h.1) hX_sub hB hEd_le k hXB_sep
        let L : Fin k → List V := fun i => takeToFirst X (L₀ i); let R : Fin k → List V := fun j => dropToLastIn X (R₀ j)
        have hL_sp : ∀ i, IsABPath Vset adj A X (L i) ∧ (∃ w ∈ X, (L i).getLast? = some w ∧ ∀ z ∈ L i, z ∈ X → z = w) ∧ (∀ z ∈ L i, z ∈ L₀ i) := fun i => by
          obtain ⟨⟨hw, ha, ⟨b, hbX, hlb⟩⟩, hnd⟩ := hL₀ i
          obtain ⟨t1, t2, ⟨w, hwX, tlast, tuniq⟩, tsub, tnod⟩ := takeToFirst_spec (isWalk_mono Finset.Subset.rfl (fun _ _ _ _ h => h.1) hw) ⟨b, List.mem_of_getLast? hlb, hbX⟩
          exact ⟨⟨⟨t1, by rw [t2]; exact ha, ⟨w, hwX, tlast⟩⟩, tnod hnd⟩, ⟨w, hwX, tlast, tuniq⟩, tsub⟩
        have hR_sp : ∀ j, IsABPath Vset adj X B (R j) ∧ (∃ w ∈ X, (R j).head? = some w ∧ ∀ z ∈ R j, z ∈ X → z = w) ∧ (∀ z ∈ R j, z ∈ R₀ j) := fun j => by
          obtain ⟨⟨hw, ⟨a, haX, hha⟩, hb⟩, hnd⟩ := hR₀ j
          obtain ⟨d1, d2, ⟨w, hwX, dhead, duniq⟩, dsub, dnod⟩ := dropToLastIn_spec hsym (isWalk_mono Finset.Subset.rfl (fun _ _ _ _ h => h.1) hw) ⟨a, List.mem_of_head? hha, haX⟩
          exact ⟨⟨⟨d1, ⟨w, hwX, dhead⟩, by rw [d2]; exact hb⟩, dnod hnd⟩, ⟨w, hwX, dhead, duniq⟩, dsub⟩
        obtain ⟨fL, hfL⟩ := fin_skolem fun i => (hL_sp i).2.1
        obtain ⟨fR, hfR⟩ := fin_skolem fun j => (hR_sp j).2.1
        have hfL_inj : Function.Injective fL := fun i j heq => by
          by_contra hij; exact hL₀_disj i j hij (fL i) ⟨(hL_sp i).2.2 _ (List.mem_of_getLast? (hfL i).2.1), (hL_sp j).2.2 _ (List.mem_of_getLast? (heq ▸ (hfL j).2.1))⟩
        have hfR_inj : Function.Injective fR := fun i j heq => by
          by_contra hij; exact hR₀_disj i j hij (fR i) ⟨(hR_sp i).2.2 _ (List.mem_of_head? (hfR i).2.1), (hR_sp j).2.2 _ (List.mem_of_head? (heq ▸ (hfR j).2.1))⟩
        have himg_eq : (Finset.univ : Finset (Fin k)).image fR = X :=
          Finset.eq_of_subset_of_card_le (fun _ hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hfR j).1) (by rw [Finset.card_image_of_injective _ hfR_inj, Finset.card_fin, hX_card])
        have hmatch : ∀ i : Fin k, ∃ j : Fin k, fR j = fL i := fun i => by obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (himg_eq.symm ▸ (hfL i).1); exact ⟨j, hj⟩
        obtain ⟨π, hπ_eq⟩ := fin_skolem hmatch
        have hπ_inj : Function.Injective π := fun i j heq => hfL_inj (by rw [← hπ_eq i, heq, hπ_eq j])
        have hstitch : ∀ i : Fin k, IsABWalk Vset adj A B (L i ++ (R (π i)).tail) := fun i => by
          cases heqR : R (π i) with
          | nil => exact False.elim (isWalk_ne_nil (hR_sp (π i)).1.1.1 heqR)
          | cons rh rt =>
            have hrh : rh = fL i := by have h1 := (hfR (π i)).2.1; rw [heqR] at h1; exact (Option.some.inj h1).trans (hπ_eq i)
            refine ⟨isWalk_append_of_last_eq_head (hL_sp i).1.1.1 (hfL i).2.1 (hrh ▸ heqR ▸ (hR_sp (π i)).1.1.1),
              by rw [List.head?_append_of_ne_nil _ (isWalk_ne_nil (hL_sp i).1.1.1)]; exact (hL_sp i).1.1.2.1, ?_⟩
            obtain ⟨b, hbB, hlb⟩ := (hR_sp (π i)).1.1.2.2; rw [heqR] at hlb
            cases rt with
            | nil => exact ⟨b, hbB, by simp only [List.tail_cons, List.append_nil]; rw [(hfL i).2.1, hrh.symm.trans (Option.some.inj (by simpa using hlb))]⟩
            | cons c cs => exact ⟨b, hbB, by simp only [List.tail_cons]; rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs)]; simpa using hlb⟩
        have hcross : ∀ i j : Fin k, i ≠ j → ∀ z, ¬ (z ∈ L i ∧ z ∈ R (π j)) := fun i j hij z ⟨hzL, hzR⟩ => by
          by_cases hzf : z = fL i
          · exact hij (hfL_inj ((hπ_eq j) ▸ (hfR (π j)).2.2 z hzR (hzf ▸ (hfL i).1) |> fun h => hzf.symm.trans h))
          · by_cases hzf' : z = fL j
            · exact hij (hfL_inj (((hfL i).2.2 z hzL (hzf' ▸ (hfL j).1)).symm.trans hzf'))
            · obtain ⟨t1, t2, ⟨w1, hw1, tlast, _⟩, tsub, _⟩ := takeToFirst_spec (hL_sp i).1.1.1 ⟨z, hzL, Finset.mem_singleton_self z⟩
              have hw1z : w1 = z := Finset.mem_singleton.mp hw1; subst w1
              obtain ⟨d1, d2, ⟨w2, hw2, dhead, _⟩, dsub, _⟩ := dropToLastIn_spec hsym (hR_sp (π j)).1.1.1 ⟨z, hzR, Finset.mem_singleton_self z⟩
              have hw2z : w2 = z := Finset.mem_singleton.mp hw2; subst w2
              cases heqD : dropToLastIn {z} (R (π j)) with
              | nil => exact False.elim (isWalk_ne_nil d1 heqD)
              | cons dh dt =>
                rw [heqD] at d1 d2 dhead dsub; have hdh : dh = z := Option.some.inj dhead; subst dh
                have hwalk_ab : IsABWalk Vset adj A B (takeToFirst {z} (L i) ++ dt) := by
                  refine ⟨isWalk_append_of_last_eq_head t1 tlast d1, by rw [List.head?_append_of_ne_nil _ (isWalk_ne_nil t1), t2]; exact (hL_sp i).1.1.2.1, ?_⟩
                  obtain ⟨b, hbB, hlb⟩ := (hR_sp (π j)).1.1.2.2; cases dt with
                  | nil => exact ⟨b, hbB, by have hzb : z = b := Option.some.inj (by simpa [hlb] using d2); rw [List.append_nil, tlast, hzb]⟩
                  | cons c cs => exact ⟨b, hbB, by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs)]; simpa [hlb] using d2⟩
                obtain ⟨u, hu_mem, huX⟩ := hX_sep.2 _ hwalk_ab
                rcases List.mem_append.mp hu_mem with huL | huR
                · exact takeToFirst_singleton_ne_last (hfL i).2.1 (hL_sp i).1.2 hzf hzL u huL ((hfL i).2.2 u (tsub u huL) huX)
                · have huf : u = fL j := by have := (hfR (π j)).2.2 u (dsub u (List.mem_cons_of_mem z huR)) huX; rwa [hπ_eq j] at this
                  have hu_rev : u ∈ takeToFirst {z} (R (π j)).reverse :=
                    List.mem_reverse.mp (by rw [show (takeToFirst {z} (R (π j)).reverse).reverse = dropToLastIn {z} (R (π j)) from rfl, heqD]; exact List.mem_cons_of_mem z huR)
                  exact takeToFirst_singleton_ne_last (by rw [List.getLast?_reverse, (hfR (π j)).2.1, hπ_eq j]) (List.nodup_reverse.mpr (hR_sp (π j)).1.2) hzf' (List.mem_reverse.mpr hzR) u hu_rev huf
        refine ⟨fun i => eraseLoops (L i ++ (R (π i)).tail), fun i => (eraseLoops_isABPath (hstitch i)).1, fun i j hij z ⟨hzi, hzj⟩ => ?_⟩
        have hzi0 := (eraseLoops_isABPath (hstitch i)).2 z hzi; have hzj0 := (eraseLoops_isABPath (hstitch j)).2 z hzj
        have hts : ∀ {l : List V} {u : V}, u ∈ l.tail → u ∈ l := fun {l} _ h => by cases l with | nil => cases h | cons a _ => exact List.mem_cons_of_mem a h
        rcases List.mem_append.mp hzi0 with hLi | hRi <;> rcases List.mem_append.mp hzj0 with hLj | hRj
        · exact hL₀_disj i j hij z ⟨(hL_sp i).2.2 z hLi, (hL_sp j).2.2 z hLj⟩
        · exact hcross i j hij z ⟨hLi, hts hRj⟩
        · exact hcross j i hij.symm z ⟨hLj, hts hRi⟩
        · exact hR₀_disj (π i) (π j) (fun h => hij (hπ_inj h)) z ⟨(hR_sp (π i)).2.2 z (hts hRi), (hR_sp (π j)).2.2 z (hts hRj)⟩

/-- **HEADLINE 1 — Menger's `A–B` Vertex-Connectivity Duality Theorem (1927):**
    `k` pairwise vertex-disjoint simple `A–B` paths exist iff every `A–B` separator `S ⊆ Vset` has `k ≤ S.card`. -/
theorem menger_AB_vertex_duality {V : Type*} [DecidableEq V]
    (Vset A B : Finset V) (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    (hA : A ⊆ Vset) (hB : B ⊆ Vset) (k : ℕ) :
    (∃ P : Fin k → List V,
      (∀ i, IsABPath Vset adj A B (P i)) ∧ (∀ i j, i ≠ j → ∀ z, ¬ (z ∈ P i ∧ z ∈ P j))) ↔
    (∀ S : Finset V, IsABSep Vset adj A B S → k ≤ S.card) := by
  constructor
  · rintro ⟨P, hP, hdisj⟩ S ⟨_, hS⟩
    have hpick : ∀ i : Fin k, ∃ z ∈ S, z ∈ P i := fun i => by obtain ⟨z, hzp, hzS⟩ := hS (P i) (hP i).1; exact ⟨z, hzS, hzp⟩
    obtain ⟨φ, hφ⟩ := fin_skolem hpick
    have hφ_inj : Function.Injective φ := fun i j heq => by
      by_contra hij; exact hdisj i j hij (φ i) ⟨(hφ i).2, heq ▸ (hφ j).2⟩
    calc k = ((Finset.univ : Finset (Fin k)).image φ).card := by rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) hφ_inj, Finset.card_fin]
      _ ≤ S.card := Finset.card_le_card fun _ hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (hφ i).1
  · exact menger_AB_strong (edgeCount Vset adj) Vset A B adj hsym hirr hA hB le_rfl k

/-! ## Section 4: HEADLINE 2 — Classical `s–t` Vertex-Connectivity Theorem (1927) -/

def InternallyDisjoint {V : Type*} (s t : V) (p q : List V) : Prop :=
  ∀ z : V, z ≠ s → z ≠ t → ¬ (z ∈ p ∧ z ∈ q)

/-- **HEADLINE 2 — Menger's Classical `s–t` Vertex-Connectivity Theorem (1927):**
    For non-adjacent distinct `s, t ∈ Vset`, `k` internally vertex-disjoint simple `s–t` paths exist
    iff every `s–t` vertex cut `S ⊆ (Vset.erase s).erase t` satisfies `k ≤ S.card`. -/
theorem menger_st_vertex_duality {V : Type*} [DecidableEq V]
    (Vset : Finset V) (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u)
    {s t : V} (hs : s ∈ Vset) (ht : t ∈ Vset) (hst : s ≠ t) (hnadj : ¬ adj s t) (k : ℕ) :
    (∃ P : Fin k → List V,
      (∀ i, IsABPath Vset adj {s} {t} (P i)) ∧ (∀ i j, i ≠ j → InternallyDisjoint s t (P i) (P j))) ↔
    (∀ S : Finset V, S ⊆ (Vset.erase s).erase t →
      (∀ p : List V, IsABWalk Vset adj {s} {t} p → ∃ z ∈ p, z ∈ S) → k ≤ S.card) := by
  set V' := (Vset.erase s).erase t
  set Ns := V'.filter fun u => adj s u; set Nt := V'.filter fun u => adj u t
  have hs_not : s ∉ V' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have ht_not : t ∉ V' := fun h => (Finset.mem_erase.mp h).1 rfl
  constructor
  · rintro ⟨P, hP, hdisj⟩ S hSV hS
    have hpick : ∀ i : Fin k, ∃ z ∈ S, z ∈ P i := fun i => by obtain ⟨z, hzp, hzS⟩ := hS (P i) (hP i).1; exact ⟨z, hzS, hzp⟩
    obtain ⟨φ, hφ⟩ := fin_skolem hpick
    have hφ_inj : Function.Injective φ := fun i j heq => by
      by_contra hij; have hmV' := hSV (hφ i).1
      exact hdisj i j hij (φ i) (fun h => hs_not (h ▸ hmV')) (fun h => ht_not (h ▸ hmV'))
        ⟨(hφ i).2, heq ▸ (hφ j).2⟩
    calc k = ((Finset.univ : Finset (Fin k)).image φ).card := by rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) hφ_inj, Finset.card_fin]
      _ ≤ S.card := Finset.card_le_card fun _ hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (hφ i).1
  · intro hcut
    have hsep' : ∀ S : Finset V, IsABSep V' adj Ns Nt S → k ≤ S.card := fun S ⟨hSV', hS⟩ => hcut S hSV' fun p hp => by
      obtain ⟨⟨⟨hw, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩, hnd⟩, hsub⟩ := eraseLoops_isABPath hp
      have has : a = s := Finset.mem_singleton.mp ha; subst a; have hbt : b = t := Finset.mem_singleton.mp hb; subst b
      cases hpeq : eraseLoops p with
      | nil => rw [hpeq] at hw; cases hw
      | cons c cs =>
        rw [hpeq] at hw hha hlb hnd; have hcs : c = s := Option.some.inj hha; subst c
        cases cs with
        | nil => exact False.elim (hst (Option.some.inj hlb))
        | cons d ds =>
          have hne_s : ∀ z ∈ d :: ds, z ≠ s := fun z hz heq => (List.nodup_cons.mp hnd).1 (heq ▸ hz)
          cases hrev : (d :: ds).reverse with
          | nil => exact False.elim (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil d ds) hrev)
          | cons e es =>
            have het : e = t := by have h1 := List.head?_reverse (l := d :: ds); rw [hrev] at h1; exact Option.some.inj (h1.trans (by simpa using hlb))
            subst e; cases es with
            | nil => exact False.elim (hnadj ((List.cons.inj (by have := congrArg List.reverse hrev; simpa using this)).1 ▸ hw.2.1))
            | cons f fs =>
              set mid := (f :: fs).reverse
              have hdd_eq : d :: ds = mid ++ [t] := by have := congrArg List.reverse hrev; rwa [List.reverse_reverse, List.reverse_cons] at this
              have hmid_sub : ∀ z ∈ mid, z ∈ d :: ds := fun z hz => hdd_eq ▸ List.mem_append_left [t] hz
              have hmid_ne_t : ∀ z ∈ mid, z ≠ t := fun z hz heq => (List.nodup_append.mp (hdd_eq ▸ (List.nodup_cons.mp hnd).2)).2.2 z hz t List.mem_cons_self heq
              have hmid_G : IsWalk Vset adj mid ∧ ∃ u, mid.getLast? = some u ∧ adj u t :=
                (isWalk_split_append (pre := mid) (suf := []) (x := t) (hdd_eq ▸ hw.2.2)).1.resolve_left (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil f fs))
              have hwalk_sub : ∀ {l : List V}, IsWalk Vset adj l → (∀ z ∈ l, z ∈ V') → IsWalk V' adj l := by
                intro l; induction l with
                | nil => intro h; cases h
                | cons x xs ihl =>
                  intro hl hsubV; cases xs with | nil => exact hsubV x List.mem_cons_self | cons _ _ => exact ⟨hsubV x List.mem_cons_self, hl.2.1, ihl hl.2.2 fun z hz => hsubV z (List.mem_cons_of_mem x hz)⟩
              have hmid_w' : IsWalk V' adj mid := hwalk_sub hmid_G.1 fun z hzm => Finset.mem_erase.mpr ⟨hmid_ne_t z hzm, Finset.mem_erase.mpr ⟨hne_s z (hmid_sub z hzm), isWalk_mem_Vset hmid_G.1 z hzm⟩⟩
              have hmid_head : mid.head? = some d := by have := List.head?_append_of_ne_nil (l₁ := mid) (l₂ := [t]) (isWalk_ne_nil hmid_G.1); rw [← hdd_eq] at this; exact this.symm
              obtain ⟨u, hlu, hut⟩ := hmid_G.2
              obtain ⟨z, hzm, hzS⟩ := hS mid ⟨hmid_w', ⟨d, Finset.mem_filter.mpr ⟨isWalk_mem_Vset hmid_w' d (List.mem_of_head? hmid_head), hw.2.1⟩, hmid_head⟩,
                ⟨u, Finset.mem_filter.mpr ⟨isWalk_mem_Vset hmid_w' u (List.mem_of_getLast? hlu), hut⟩, hlu⟩⟩
              exact ⟨z, hsub z (by rw [hpeq]; exact List.mem_cons_of_mem s (hmid_sub z hzm)), hzS⟩
    obtain ⟨Q, hQ_path, hQ_disj⟩ := (menger_AB_vertex_duality V' Ns Nt adj hsym hirr (Finset.filter_subset _ V') (Finset.filter_subset _ V') k).mpr hsep'
    refine ⟨fun i => s :: (Q i ++ [t]), fun i => ?_, fun i j hij z hzs hzt ⟨hzi, hzj⟩ => ?_⟩
    · obtain ⟨⟨hQw, ⟨a, haNs, hha⟩, ⟨b, hbNt, hlb⟩⟩, hQnd⟩ := hQ_path i
      have hQt : IsWalk Vset adj (Q i ++ [t]) := isWalk_append_of_adj (isWalk_mono ((Finset.erase_subset t _).trans (Finset.erase_subset s Vset)) (fun _ _ _ _ h => h) hQw) ht hlb rfl (Finset.mem_filter.mp hbNt).2
      have hfull : IsWalk Vset adj (s :: (Q i ++ [t])) := by
        cases hQeq : Q i with
        | nil => exact False.elim (isWalk_ne_nil hQw hQeq)
        | cons q0 qs => rw [hQeq] at hha hQt; have hq0a : q0 = a := Option.some.inj hha; subst q0; exact ⟨hs, (Finset.mem_filter.mp haNs).2, hQt⟩
      exact ⟨⟨hfull, ⟨s, Finset.mem_singleton_self s, rfl⟩,
        ⟨t, Finset.mem_singleton_self t, by rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (List.cons_ne_nil t [])]; rfl⟩⟩,
        List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim (fun h1 => hs_not (isWalk_mem_Vset hQw s h1)) (fun h2 => hst (List.mem_singleton.mp h2)),
          List.nodup_append.mpr ⟨hQnd, List.nodup_singleton t, fun x hx y hy hxy => ht_not (isWalk_mem_Vset hQw t ((List.mem_singleton.mp hy ▸ hxy) ▸ hx))⟩⟩⟩
    · have hmem : ∀ {r : List V}, z ∈ s :: (r ++ [t]) → z ∈ r := fun h =>
        (List.mem_append.mp ((List.mem_cons.mp h).resolve_left hzs)).resolve_right fun h2 => hzt (List.mem_singleton.mp h2)
      exact hQ_disj i j hij z ⟨hmem hzi, hmem hzj⟩

/-! ## Section 5: HEADLINE 3 — Menger's `s–t` Edge-Connectivity Theorem (1927) -/

def walkEdges {V : Type*} [DecidableEq V] : List V → List (Finset V)
  | [] => [] | [_] => [] | u :: v :: rest => ({u, v} : Finset V) :: walkEdges (v :: rest)
def graphEdges {V : Type*} [DecidableEq V] (Vset : Finset V) (adj : V → V → Prop) [DecidableRel adj] : Finset (Finset V) :=
  (Vset.powersetCard 2).filter fun e => ∃ u ∈ e, ∃ v ∈ e, adj u v
private def lineAdj {V : Type*} [DecidableEq V] (e₁ e₂ : Finset V) : Prop := e₁ ≠ e₂ ∧ (e₁ ∩ e₂).Nonempty
private instance {V : Type*} [DecidableEq V] : DecidableRel (@lineAdj V _) := fun _ _ => by unfold lineAdj; infer_instance
private theorem mem_graphEdges_pair {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} [DecidableRel adj]
    (hirr : ∀ u, ¬ adj u u) {u v : V} (hu : u ∈ Vset) (hv : v ∈ Vset) (huv : adj u v) : ({u, v} : Finset V) ∈ graphEdges Vset adj :=
  Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun _ hz => (Finset.mem_insert.mp hz).elim (· ▸ hu) (fun h => (Finset.mem_singleton.mp h) ▸ hv),
    Finset.card_pair fun h => hirr u (h ▸ huv)⟩, u, Finset.mem_insert_self u {v}, v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv⟩
private theorem edge_adj_of_mem_graphEdges {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) {e : Finset V} (he : e ∈ graphEdges Vset adj) {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : u ∈ Vset ∧ v ∈ Vset ∧ adj u v := by
  obtain ⟨hpc, a, ha, b, hb, hab⟩ := Finset.mem_filter.mp he; obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpc
  have he_uv : ({u, v} : Finset V) = e := Finset.eq_of_subset_of_card_le
    (fun _ hz => (Finset.mem_insert.mp hz).elim (· ▸ hu) (fun h => (Finset.mem_singleton.mp h) ▸ hv)) (by rw [Finset.card_pair hne, hcard])
  rw [← he_uv] at ha hb
  refine ⟨hsub hu, hsub hv, ?_⟩
  rcases Finset.mem_insert.mp ha with ha1 | ha2 <;> rcases Finset.mem_insert.mp hb with hb1 | hb2
  · rw [ha1, hb1] at hab; exact False.elim (hirr u hab)
  · rw [ha1, Finset.mem_singleton.mp hb2] at hab; exact hab
  · rw [Finset.mem_singleton.mp ha2, hb1] at hab; exact hsym v u hab
  · rw [Finset.mem_singleton.mp ha2, Finset.mem_singleton.mp hb2] at hab; exact False.elim (hirr v hab)
private theorem walkEdges_dropToLast_sub {V : Type*} [DecidableEq V] (u : V) :
    ∀ {m : List V}, ∀ g ∈ walkEdges (dropToLast u m), g ∈ walkEdges m := by
  intro m; induction m with
  | nil => intro _ h; cases h
  | cons c cs ihm =>
    intro g hg; unfold dropToLast at hg; by_cases huc : u ∈ cs
    · rw [ite_eq_left huc] at hg; cases cs with | nil => cases huc | cons d _ => exact List.mem_cons_of_mem {c, d} (ihm g hg)
    · rw [ite_eq_right huc] at hg; by_cases hcu : c = u
      · rw [ite_eq_left hcu] at hg; exact hg
      · rw [ite_eq_right hcu] at hg; cases hg
private theorem walkEdges_eraseLoops_sub {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} :
    ∀ {n : ℕ} {l : List V}, l.length ≤ n → IsWalk Vset adj l → ∀ f ∈ walkEdges (eraseLoopsAux n l), f ∈ walkEdges l := by
  intro n; induction n with
  | zero => intro _ _ _ _ hf; exact hf
  | succ n ihn =>
    intro l hlen hl f hf; cases l with
    | nil => cases hl
    | cons a rest =>
      unfold eraseLoopsAux at hf; by_cases har : a ∈ rest
      · rw [ite_eq_left har] at hf; cases rest with
        | nil => cases har
        | cons b t =>
          obtain ⟨d1, _, _, d4, _⟩ := dropToLast_spec a hl.2.2 har
          exact List.mem_cons_of_mem {a, b} (walkEdges_dropToLast_sub a f (ihn (by simp only [List.length_cons] at hlen d4 ⊢; linarith) d1 f hf))
      · rw [ite_eq_right har] at hf; cases rest with
        | nil => cases n <;> cases hf
        | cons b t =>
          have hlen' : (b :: t).length ≤ n := by simp only [List.length_cons] at hlen ⊢; linarith
          obtain ⟨_, e2, _, _, _⟩ := eraseLoopsAux_spec n (b :: t) hlen' hl.2.2
          cases heqE : eraseLoopsAux n (b :: t) with
          | nil => rw [heqE] at hf; cases hf
          | cons c cs =>
            rw [heqE] at e2 hf; have hcb : c = b := Option.some.inj e2; subst c
            exact (List.mem_cons.mp hf).elim (· ▸ List.mem_cons_self) (fun hr => List.mem_cons_of_mem {a, b} (ihn hlen' hl.2.2 f (heqE ▸ hr)))
private theorem physical_walk_of_line_walk {V : Type*} [DecidableEq V] {Vset : Finset V} {adj : V → V → Prop} [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) :
    ∀ {Q : List (Finset V)} {a b : V}, IsWalk (graphEdges Vset adj) lineAdj Q →
      (∃ e1, Q.head? = some e1 ∧ a ∈ e1) → (∃ e2, Q.getLast? = some e2 ∧ b ∈ e2) →
      ∃ p : List V, IsABWalk Vset adj {a} {b} p ∧ ∀ e ∈ walkEdges p, e ∈ Q := by
  intro Q; induction Q with
  | nil => intro _ _ h; cases h
  | cons e rest ih =>
    intro a b hw ⟨e1, hh, hae1⟩ ⟨e2, hl, hbe2⟩; have he1 : e1 = e := (Option.some.inj hh).symm; subst e1
    cases rest with
    | nil =>
      have he2 : e2 = e := (Option.some.inj hl).symm; subst e2; by_cases hab : a = b
      · exact ⟨[a], ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hw).1).1 hae1,
          ⟨a, Finset.mem_singleton_self a, rfl⟩, ⟨b, Finset.mem_singleton_self b, by rw [hab]; rfl⟩⟩, fun _ h => by cases h⟩
      · obtain ⟨haV, hbV, hadj⟩ := edge_adj_of_mem_graphEdges hsym hirr hw hae1 hbe2 hab
        have hpeq : ({a, b} : Finset V) = e := Finset.eq_of_subset_of_card_le
          (fun _ hz => (Finset.mem_insert.mp hz).elim (· ▸ hae1) (fun h => (Finset.mem_singleton.mp h) ▸ hbe2))
          (by rw [Finset.card_pair hab, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hw).1).2])
        exact ⟨[a, b], ⟨⟨haV, hadj, hbV⟩, ⟨a, Finset.mem_singleton_self a, rfl⟩, ⟨b, Finset.mem_singleton_self b, rfl⟩⟩,
          fun _ hf => (List.mem_singleton.mp hf) ▸ hpeq ▸ List.mem_cons_self⟩
    | cons e' ts =>
      obtain ⟨c, hc_i⟩ := hw.2.1.2; obtain ⟨hce, hce'⟩ := Finset.mem_inter.mp hc_i
      obtain ⟨p', hp', hp'_e⟩ := ih hw.2.2 ⟨e', rfl, hce'⟩ ⟨e2, by simpa using hl, hbe2⟩; by_cases hac : a = c
      · exact ⟨p', ⟨hp'.1, ⟨a, Finset.mem_singleton_self a, by obtain ⟨c0, hc0, hh0⟩ := hp'.2.1; rw [hh0, Finset.mem_singleton.mp hc0, hac]⟩, hp'.2.2⟩,
          fun f hf => List.mem_cons_of_mem e (hp'_e f hf)⟩
      · obtain ⟨haV, _, hadj⟩ := edge_adj_of_mem_graphEdges hsym hirr hw.1 hae1 hce hac
        have hpeq : ({a, c} : Finset V) = e := Finset.eq_of_subset_of_card_le
          (fun _ hz => (Finset.mem_insert.mp hz).elim (· ▸ hae1) (fun h => (Finset.mem_singleton.mp h) ▸ hce))
          (by rw [Finset.card_pair hac, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hw.1).1).2])
        obtain ⟨hp'w, ⟨c₀, hc₀, hhp'⟩, hb_end⟩ := hp'; have hc0 : c₀ = c := Finset.mem_singleton.mp hc₀; subst c₀
        cases hp'eq : p' with
        | nil => exact False.elim (isWalk_ne_nil hp'w hp'eq)
        | cons x xs =>
          rw [hp'eq] at hp'w hhp' hb_end hp'_e; have hxc : x = c := Option.some.inj hhp'; subst x
          exact ⟨a :: c :: xs, ⟨⟨haV, hadj, hp'w⟩, ⟨a, Finset.mem_singleton_self a, rfl⟩,
            by rcases hb_end with ⟨b₀, hb₀, hlb₀⟩; exact ⟨b₀, hb₀, by simpa using hlb₀⟩⟩,
            fun f hf => (List.mem_cons.mp hf).elim (· ▸ hpeq ▸ List.mem_cons_self) (fun hr => List.mem_cons_of_mem e (hp'_e f hr))⟩

/-- **HEADLINE 3 — Menger's `s–t` Edge-Connectivity Duality Theorem (1927):**
    For distinct `s, t ∈ Vset`, `k` edge-disjoint simple `s–t` paths exist iff every `s–t` edge cut
    `F ⊆ graphEdges Vset adj` satisfies `k ≤ F.card`. -/
theorem menger_st_edge_duality {V : Type*} [DecidableEq V]
    (Vset : Finset V) (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ u, ¬ adj u u) {s t : V} (hst : s ≠ t) (k : ℕ) :
    (∃ P : Fin k → List V,
      (∀ i, IsABPath Vset adj {s} {t} (P i)) ∧
      (∀ i j, i ≠ j → ∀ e : Finset V, ¬ (e ∈ walkEdges (P i) ∧ e ∈ walkEdges (P j)))) ↔
    (∀ F : Finset (Finset V), F ⊆ graphEdges Vset adj →
      (∀ p : List V, IsABWalk Vset adj {s} {t} p → ∃ e ∈ walkEdges p, e ∈ F) → k ≤ F.card) := by
  set Eset := graphEdges Vset adj; set As := Eset.filter fun e => s ∈ e; set Bt := Eset.filter fun e => t ∈ e
  have hsymL : ∀ e₁ e₂ : Finset V, lineAdj e₁ e₂ → lineAdj e₂ e₁ := fun e₁ e₂ ⟨h1, h2⟩ => ⟨h1.symm, Finset.inter_comm e₁ e₂ ▸ h2⟩
  constructor
  · rintro ⟨P, hP, hdisj⟩ F _ hF
    have hpick : ∀ i : Fin k, ∃ e ∈ F, e ∈ walkEdges (P i) := fun i => by obtain ⟨e, hep, heF⟩ := hF (P i) (hP i).1; exact ⟨e, heF, hep⟩
    obtain ⟨φ, hφ⟩ := fin_skolem hpick
    have hφ_inj : Function.Injective φ := fun i j heq => by
      by_contra hij; exact hdisj i j hij (φ i) ⟨(hφ i).2, heq ▸ (hφ j).2⟩
    calc k = ((Finset.univ : Finset (Fin k)).image φ).card := by rw [Finset.card_image_of_injective (Finset.univ : Finset (Fin k)) hφ_inj, Finset.card_fin]
      _ ≤ F.card := Finset.card_le_card fun _ he => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he; exact (hφ i).1
  · intro hcut
    have hsepL : ∀ F : Finset (Finset V), IsABSep Eset lineAdj As Bt F → k ≤ F.card := fun F ⟨hFE, hF⟩ => by
      refine hcut F hFE fun p hp => ?_
      obtain ⟨⟨⟨hw, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩, hnd⟩, _⟩ := eraseLoops_isABPath hp
      have has : a = s := Finset.mem_singleton.mp ha; subst a
      have hbt : b = t := Finset.mem_singleton.mp hb; subst b
      have hlift : ∀ {q : List V} {u v : V}, IsWalk Vset adj q → q.Nodup → q.head? = some u → q.getLast? = some v → u ≠ v →
          IsABWalk Eset lineAdj (Eset.filter fun e => u ∈ e) (Eset.filter fun e => v ∈ e) (walkEdges q) := by
        intro q; induction q with
        | nil => intro _ _ h; cases h
        | cons x rest ihq =>
          intro u v hqw hqnd hqh hql huv; have hxu : x = u := Option.some.inj hqh; subst x
          cases rest with
          | nil => exact False.elim (huv (Option.some.inj hql))
          | cons y ys =>
            have he_m : ({u, y} : Finset V) ∈ Eset := mem_graphEdges_pair hirr hqw.1 (isWalk_mem_Vset hqw.2.2 y List.mem_cons_self) hqw.2.1
            cases ys with
            | nil =>
              have hyv : y = v := Option.some.inj hql; subst y
              exact ⟨he_m, ⟨{u, v}, Finset.mem_filter.mpr ⟨he_m, Finset.mem_insert_self u _⟩, rfl⟩,
                ⟨{u, v}, Finset.mem_filter.mpr ⟨he_m, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, rfl⟩⟩
            | cons z zs =>
              have hyv : y ≠ v := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hqnd).2).1 (heq ▸ List.mem_of_getLast? (by simpa using hql))
              obtain ⟨rw1, _, ⟨e', he', hle'⟩⟩ := ihq hqw.2.2 (List.nodup_cons.mp hqnd).2 rfl (by simpa using hql) hyv
              have hne_e : ({u, y} : Finset V) ≠ {y, z} := fun heq => by
                have hz_in : z ∈ ({u, y} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
                rcases Finset.mem_insert.mp hz_in with h1 | h2
                · exact (List.nodup_cons.mp hqnd).1 (h1 ▸ List.mem_cons_of_mem y List.mem_cons_self)
                · exact (List.nodup_cons.mp (List.nodup_cons.mp hqnd).2).1 ((Finset.mem_singleton.mp h2) ▸ List.mem_cons_self)
              exact ⟨⟨he_m, ⟨hne_e, ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self y), Finset.mem_insert_self y _⟩⟩⟩, rw1⟩,
                ⟨{u, y}, Finset.mem_filter.mpr ⟨he_m, Finset.mem_insert_self u _⟩, rfl⟩,
                ⟨e', he', by rw [walkEdges]; exact (List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)).trans hle'⟩⟩
      obtain ⟨e, heq, heF⟩ := hF (walkEdges (eraseLoops p)) (hlift hw hnd hha hlb hst)
      exact ⟨e, walkEdges_eraseLoops_sub le_rfl hp.1 e heq, heF⟩
    obtain ⟨Q, hQ_path, hQ_disj⟩ := (menger_AB_vertex_duality Eset As Bt lineAdj hsymL (fun _ h => h.1 rfl)
      (Finset.filter_subset _ Eset) (Finset.filter_subset _ Eset) k).mpr hsepL
    have hextract : ∀ i : Fin k, ∃ p : List V, IsABPath Vset adj {s} {t} p ∧ ∀ e ∈ walkEdges p, e ∈ Q i := fun i => by
      obtain ⟨⟨hQw, ⟨e1, he1, hhe1⟩, ⟨e2, he2, hle2⟩⟩, _⟩ := hQ_path i
      obtain ⟨p₀, hp₀, hp₀_e⟩ := physical_walk_of_line_walk hsym hirr hQw
        ⟨e1, hhe1, (Finset.mem_filter.mp he1).2⟩ ⟨e2, hle2, (Finset.mem_filter.mp he2).2⟩
      exact ⟨eraseLoops p₀, (eraseLoops_isABPath hp₀).1, fun e he => hp₀_e e (walkEdges_eraseLoops_sub le_rfl hp₀.1 e he)⟩
    obtain ⟨P, hP⟩ := fin_skolem hextract
    exact ⟨P, fun i => (hP i).1,
      fun i j hij e ⟨hei, hej⟩ => hQ_disj i j hij e ⟨(hP i).2 e hei, (hP j).2 e hej⟩⟩

/-! ## Section 6: HEADLINE 4 — Exact Sharpness Witness (`k`-Edge Matching `Fin k ⊕ Fin k`) -/

/-- **HEADLINE 4 — Exact Sharpness of Menger's Duality on the `k`-Edge Matching (`minCut = maxPaths = k`).** -/
theorem menger_matching_sharpness (k : ℕ) :
    let Vset : Finset (Fin k ⊕ Fin k) := Finset.univ
    let A : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inl
    let B : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inr
    let adj : (Fin k ⊕ Fin k) → (Fin k ⊕ Fin k) → Prop :=
      fun u v => (∃ i, u = Sum.inl i ∧ v = Sum.inr i) ∨ (∃ i, u = Sum.inr i ∧ v = Sum.inl i)
    A.card = k ∧ IsABSep Vset adj A B A ∧
    (∃ P : Fin k → List (Fin k ⊕ Fin k),
      (∀ i, IsABPath Vset adj A B (P i)) ∧ (∀ i j, i ≠ j → ∀ z, ¬ (z ∈ P i ∧ z ∈ P j))) := by
  dsimp only
  refine ⟨by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin],
    ⟨Finset.subset_univ _, fun p ⟨_, ⟨a, haA, hha⟩, _⟩ => ⟨a, List.mem_of_head? hha, haA⟩⟩,
    ⟨fun i => [Sum.inl i, Sum.inr i], fun i => ?_, fun i j hij z ⟨hz1, hz2⟩ => ?_⟩⟩
  · refine ⟨⟨⟨Finset.mem_univ _, Or.inl ⟨i, rfl, rfl⟩, Finset.mem_univ _⟩,
      ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩,
      ⟨Sum.inr i, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩⟩,
      List.nodup_cons.mpr ⟨(fun h => by cases (List.mem_singleton.mp h)), List.nodup_singleton _⟩⟩
  · rcases List.mem_cons.mp hz1 with rfl | h1
    · rcases List.mem_cons.mp hz2 with h2 | h2
      · exact hij (Sum.inl.inj h2)
      · cases (List.mem_singleton.mp h2)
    · rcases List.mem_singleton.mp h1 with rfl; rcases List.mem_cons.mp hz2 with h2 | h2
      · cases h2
      · exact hij (Sum.inr.inj (List.mem_singleton.mp h2))

end

end ExactFlickerTheorem.Goldbach.Research.AdditionalProofs.PegBoard184_MengerGraphConnectivityDuality
