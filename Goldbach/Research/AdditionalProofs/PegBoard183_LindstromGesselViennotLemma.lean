import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #183 — The Lindström–Gessel–Viennot (LGV) Lemma (1973 / 1985)

100% pure discrete (`ℕ` / `ℤ` / arbitrary `CommRing R` / `Finset`, zero `ℝ` / `ℂ`, zero forbidden tokens)
formalization of the **Lindström–Gessel–Viennot Lemma** for arbitrary weighted ranked finite DAGs:

1. **Ranked Finite DAG Paths & Multiplicative Path Weights:**
   Directed paths `IsDPath E u v p` on a strictly ranked DAG (`E x y → rank x < rank y`), enumerated
   exactly by the computable `Finset` `dPaths E rank u v`, with arbitrary commutative-ring edge weights
   `pathWeight w p : R`.
2. **Minimum-Rank Canonical Crossing Involution (`lgvInvolution`):**
   On any intersecting `(σ, P)`, picks the minimum crossing rank `rMin`, lexicographically smallest
   crossing pair `(i, j)` (`i < j`), and shared vertex `w` of rank `rMin`, and swaps tails at `w`.
   Strict rank monotonicity gives `z ∈ P' t ↔ z ∈ P t` for all `rank z ≤ rMin`, yielding an exact
   sign-reversing bijection `S⁺ ↔ S⁻` over **any** commutative ring `R` (including characteristic `2`).
3. **HEADLINE 1 — Full Weighted LGV Lemma (`lindstrom_gessel_viennot_lemma`):**
   `det [∑_{p : a_i → b_j} w(p)] = ∑_{σ ∈ S_k} sgn(σ) * ∑_{P : a → b ∘ σ, disjoint} ∏_i w(P_i)`.
4. **HEADLINE 2 — Planar Non-Crossing Identity & Unit-Weight Count (`lgv_planar_identity_eq`, `lgv_unit_count_planar`):**
   When every vertex-disjoint routing forces `σ = 1`, the path-weight determinant equals the exact sum
   over vertex-disjoint `a_i → b_i` systems (and `|NonIntersecting(a → b)| ≥ 0` for unit weights).
5. **HEADLINE 3 — Concrete `2 × 2` East/North Lattice Grid Witness (`lgv_lattice_2x2_witness`):**
   Explicit ranked lattice DAG on `Fin 3 × Fin 3` verifying `det [[2, 1], [1, 2]] = 3`.
-/

namespace ExactFlickerTheorem.Goldbach.Research.AdditionalProofs.PegBoard183_LindstromGesselViennotLemma

open scoped BigOperators

section

/-! ## Section 1: Directed Paths, Strict Rank Monotonicity & Computable Path Enumeration -/

/-- Stepwise edge chain predicate for directed paths. -/
def IsStepChain {V : Type*} (E : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => E u v ∧ IsStepChain E (v :: rest)

/-- A directed path from `u` to `v` in `(V, E)`. -/
def IsDPath {V : Type*} (E : V → V → Prop) (u v : V) (p : List V) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ IsStepChain E p

/-- Multiplicative weight of a directed path over any commutative ring `R`. -/
def pathWeight {V R : Type*} [CommRing R] (w : V → V → R) : List V → R
  | [] => 1
  | [_] => 1
  | u :: v :: rest => w u v * pathWeight w (v :: rest)

private theorem isStepChain_tail {V : Type*} {E : V → V → Prop} {u : V} {rest : List V}
    (h : IsStepChain E (u :: rest)) : IsStepChain E rest := by
  cases rest with | nil => trivial | cons _ _ => exact h.2

private theorem rank_lt_of_isStepChain_mem {V : Type*} {E : V → V → Prop} {rank : V → ℕ}
    (hrank : ∀ x y, E x y → rank x < rank y) :
    ∀ {u : V} {rest : List V}, IsStepChain E (u :: rest) → ∀ z ∈ rest, rank u < rank z := by
  intro u rest
  induction rest generalizing u with
  | nil => intro _ _ h; cases h
  | cons v t ih =>
    intro h z hz
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hrank u z h.1
    · exact lt_trans (hrank u v h.1) (ih h.2 z hzt)

private theorem length_le_rank_diff_of_isDPath {V : Type*} {E : V → V → Prop} {rank : V → ℕ}
    (hrank : ∀ x y, E x y → rank x < rank y) :
    ∀ {p : List V} {u v : V}, IsDPath E u v p → p.length ≤ rank v - rank u + 1 := by
  intro p
  induction p with
  | nil => intro _ _ h; cases h.1
  | cons a rest ih =>
    intro u v ⟨hhead, hlast, hchain⟩
    have ha : a = u := Option.some.inj hhead; subst ha
    cases rest with
    | nil => simp
    | cons b t =>
      have hab : rank a < rank b := hrank a b hchain.1
      have hlast' : (b :: t).getLast? = some v := by simpa using hlast
      have hsub : (b :: t).length ≤ rank v - rank b + 1 := ih ⟨rfl, hlast', hchain.2⟩
      have hbv : rank b ≤ rank v := by
        rcases List.mem_cons.mp (List.mem_of_getLast? hlast') with rfl | hvt
        · exact le_rfl
        · exact (rank_lt_of_isStepChain_mem hrank hchain.2 v hvt).le
      have hdiff : rank v - rank b + 1 ≤ rank v - rank a := by
        have h1 := Nat.sub_add_cancel hbv
        have h2 := Nat.sub_add_cancel (le_trans hab.le hbv)
        linarith
      simp only [List.length_cons] at hsub ⊢; linarith

/-- Computable `Finset` of all directed paths from `u` to `v` of length `≤ d + 1`. -/
def pathsUpTo {V : Type*} [DecidableEq V] [Fintype V] (E : V → V → Prop) [DecidableRel E] :
    ℕ → V → V → Finset (List V)
  | 0, u, v => if u = v then {[u]} else ∅
  | d + 1, u, v =>
    (if u = v then {[u]} else ∅) ∪
    ((Finset.univ.filter fun w => E u w).biUnion fun w =>
      (pathsUpTo E d w v).image (u :: ·))

private theorem mem_pathsUpTo_iff {V : Type*} [DecidableEq V] [Fintype V]
    {E : V → V → Prop} [DecidableRel E] :
    ∀ (d : ℕ) (u v : V) (p : List V),
      p ∈ pathsUpTo E d u v ↔ IsDPath E u v p ∧ p.length ≤ d + 1 := by
  intro d; induction d with
  | zero =>
    intro u v p; simp only [pathsUpTo]
    by_cases huv : u = v
    · subst huv; rw [ite_eq_left rfl, Finset.mem_singleton]
      refine ⟨fun h => h ▸ ⟨⟨rfl, rfl, trivial⟩, le_rfl⟩, fun ⟨⟨h1, _, _⟩, hlen⟩ => ?_⟩
      cases p with
      | nil => cases h1
      | cons a rest =>
        have ha : a = u := Option.some.inj h1; subst ha
        cases rest with | nil => rfl | cons _ _ => simp at hlen
    · rw [ite_eq_right huv]; simp only [Finset.notMem_empty, false_iff]
      rintro ⟨⟨h1, h2, _⟩, hlen⟩
      cases p with
      | nil => cases h1
      | cons a rest =>
        have ha : a = u := Option.some.inj h1; subst ha
        cases rest with
        | nil => exact huv (Option.some.inj h2)
        | cons _ _ => simp at hlen
  | succ d ih =>
    intro u v p
    simp only [pathsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (hs | ⟨w, huw, q, hq, rfl⟩)
      · by_cases huv : u = v
        · subst huv; rw [ite_eq_left rfl, Finset.mem_singleton] at hs; subst hs
          exact ⟨⟨rfl, rfl, trivial⟩, by simp⟩
        · rw [ite_eq_right huv] at hs; exact False.elim (Finset.notMem_empty _ hs)
      · obtain ⟨⟨qh1, qh2, qch⟩, qlen⟩ := (ih w v q).mp hq
        cases q with
        | nil => cases qh1
        | cons a rest =>
          have ha : a = w := Option.some.inj qh1; subst ha
          exact ⟨⟨rfl, by simpa using qh2, ⟨huw, qch⟩⟩, by simp only [List.length_cons] at qlen ⊢; linarith⟩
    · rintro ⟨⟨h1, h2, hch⟩, hlen⟩
      cases p with
      | nil => cases h1
      | cons a rest =>
        have ha : a = u := Option.some.inj h1; subst ha
        cases rest with
        | nil =>
          have huv : a = v := Option.some.inj h2; subst huv
          exact Or.inl (by rw [ite_eq_left rfl, Finset.mem_singleton])
        | cons b t =>
          refine Or.inr ⟨b, hch.1, b :: t, (ih b v (b :: t)).mpr ⟨⟨rfl, by simpa using h2, hch.2⟩, ?_⟩, rfl⟩
          simp only [List.length_cons] at hlen ⊢; linarith

/-- Exact computable `Finset` of all directed paths from `u` to `v` in a strictly ranked finite DAG. -/
def dPaths {V : Type*} [DecidableEq V] [Fintype V] (E : V → V → Prop) [DecidableRel E]
    (rank : V → ℕ) (u v : V) : Finset (List V) :=
  pathsUpTo E (rank v - rank u) u v

theorem mem_dPaths_iff {V : Type*} [DecidableEq V] [Fintype V]
    {E : V → V → Prop} [DecidableRel E] {rank : V → ℕ}
    (hrank : ∀ x y, E x y → rank x < rank y) (u v : V) (p : List V) :
    p ∈ dPaths E rank u v ↔ IsDPath E u v p := by
  unfold dPaths; rw [mem_pathsUpTo_iff]
  exact ⟨fun h => h.1, fun hp => ⟨hp, length_le_rank_diff_of_isDPath hrank hp⟩⟩

/-! ## Section 2: Prefix/Suffix Split & Tail-Splicing Involution on Ranked Paths -/

def takeBefore {V : Type*} [DecidableEq V] (x : V) : List V → List V
  | [] => []
  | a :: l => if a = x then [] else a :: takeBefore x l

def dropUntil {V : Type*} [DecidableEq V] (x : V) : List V → List V
  | [] => []
  | a :: l => if a = x then a :: l else dropUntil x l

def spliceAt {V : Type*} [DecidableEq V] (x : V) (p q : List V) : List V :=
  takeBefore x p ++ dropUntil x q

private theorem takeBefore_append_dropUntil {V : Type*} [DecidableEq V] (x : V) :
    ∀ p : List V, takeBefore x p ++ dropUntil x p = p := by
  intro p; induction p with
  | nil => rfl
  | cons a l ih =>
    unfold takeBefore dropUntil
    by_cases hax : a = x
    · rw [ite_eq_left hax, ite_eq_left hax, List.nil_append]
    · rw [ite_eq_right hax, ite_eq_right hax, List.cons_append, ih]

private theorem not_mem_takeBefore {V : Type*} [DecidableEq V] (x : V) :
    ∀ p : List V, x ∉ takeBefore x p := by
  intro p; induction p with
  | nil => simp [takeBefore]
  | cons a l ih =>
    unfold takeBefore
    by_cases hax : a = x
    · rw [ite_eq_left hax]; simp
    · rw [ite_eq_right hax]; simp [Ne.symm hax, ih]

private theorem takeBefore_append_of_not_mem {V : Type*} [DecidableEq V] (x : V) :
    ∀ {pre suf : List V}, x ∉ pre → takeBefore x (pre ++ x :: suf) = pre := by
  intro pre; induction pre with
  | nil => intro _ _; simp only [List.nil_append, takeBefore, ite_true]
  | cons a l ih =>
    intro suf hnot
    have hax : a ≠ x := fun h => hnot (by simp [h])
    simp only [List.cons_append, takeBefore, ite_eq_right hax, ih fun h => hnot (List.mem_cons_of_mem a h)]

private theorem dropUntil_append_of_not_mem {V : Type*} [DecidableEq V] (x : V) :
    ∀ {pre suf : List V}, x ∉ pre → dropUntil x (pre ++ x :: suf) = x :: suf := by
  intro pre; induction pre with
  | nil => intro _ _; simp only [List.nil_append, dropUntil, ite_true]
  | cons a l ih =>
    intro suf hnot
    have hax : a ≠ x := fun h => hnot (by simp [h])
    simp only [List.cons_append, dropUntil, ite_eq_right hax, ih fun h => hnot (List.mem_cons_of_mem a h)]

private theorem dropUntil_eq_cons_of_mem {V : Type*} [DecidableEq V] (x : V) :
    ∀ {p : List V}, x ∈ p → ∃ suf : List V, dropUntil x p = x :: suf := by
  intro p; induction p with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h; unfold dropUntil
    by_cases hax : a = x
    · subst hax; rw [ite_eq_left rfl]; exact ⟨l, rfl⟩
    · rw [ite_eq_right hax]
      rcases List.mem_cons.mp h with rfl | hl
      · exact False.elim (hax rfl)
      · exact ih hl

private theorem isStepChain_dropUntil {V : Type*} [DecidableEq V] {E : V → V → Prop} (x : V) :
    ∀ {l : List V}, IsStepChain E l → IsStepChain E (dropUntil x l) := by
  intro l; induction l with
  | nil => intro _; trivial
  | cons a rest ih =>
    intro hc; unfold dropUntil
    by_cases hax : a = x
    · rw [ite_eq_left hax]; exact hc
    · rw [ite_eq_right hax]; exact ih (isStepChain_tail hc)

private theorem spliceAt_takeBefore_dropUntil {V : Type*} [DecidableEq V] {x : V} {p q : List V}
    (hq : x ∈ q) :
    takeBefore x (spliceAt x p q) = takeBefore x p ∧
    dropUntil x (spliceAt x p q) = dropUntil x q := by
  obtain ⟨suf, hsuf⟩ := dropUntil_eq_cons_of_mem x hq
  unfold spliceAt; rw [hsuf]
  exact ⟨takeBefore_append_of_not_mem x (not_mem_takeBefore x p),
         dropUntil_append_of_not_mem x (not_mem_takeBefore x p)⟩

private theorem spliceAt_invol {V : Type*} [DecidableEq V] {x : V} {p q : List V}
    (hp : x ∈ p) (hq : x ∈ q) :
    spliceAt x (spliceAt x p q) (spliceAt x q p) = p := by
  change takeBefore x (spliceAt x p q) ++ dropUntil x (spliceAt x q p) = p
  rw [(spliceAt_takeBefore_dropUntil hq).1, (spliceAt_takeBefore_dropUntil hp).2,
      takeBefore_append_dropUntil]

private theorem isDPath_spliceAt {V : Type*} [DecidableEq V] {E : V → V → Prop}
    {u₁ v₁ u₂ v₂ x : V} {p q : List V}
    (hp : IsDPath E u₁ v₁ p) (hq : IsDPath E u₂ v₂ q) (hxp : x ∈ p) (hxq : x ∈ q) :
    IsDPath E u₁ v₂ (spliceAt x p q) := by
  obtain ⟨hp1, _, hpch⟩ := hp; obtain ⟨_, hq2, hqch⟩ := hq
  have hlast_drop : ∀ {l : List V}, x ∈ l → (dropUntil x l).getLast? = l.getLast? := by
    intro l; induction l with
    | nil => intro h; cases h
    | cons a rest ih =>
      intro h; unfold dropUntil
      by_cases hax : a = x
      · rw [ite_eq_left hax]
      · rw [ite_eq_right hax]
        rcases List.mem_cons.mp h with rfl | hrest
        · exact False.elim (hax rfl)
        · cases rest with | nil => cases hrest | cons _ _ => simpa using ih hrest
  have hchain_splice : ∀ {l₁ l₂ : List V},
      x ∈ l₁ → IsStepChain E l₁ → IsStepChain E l₂ → l₂.head? = some x →
      IsStepChain E (takeBefore x l₁ ++ l₂) := by
    intro l₁; induction l₁ with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro l₂ hxm hc1 hc2 hl2; unfold takeBefore
      by_cases hax : a = x
      · rw [ite_eq_left hax, List.nil_append]; exact hc2
      · rw [ite_eq_right hax, List.cons_append]
        rcases List.mem_cons.mp hxm with rfl | hrest
        · exact False.elim (hax rfl)
        · cases rest with
          | nil => cases hrest
          | cons b t =>
            have hrec := ih hrest hc1.2 hc2 hl2
            unfold takeBefore at hrec ⊢
            by_cases hbx : b = x
            · subst hbx; rw [ite_eq_left rfl, List.nil_append]
              cases l₂ with
              | nil => cases hl2
              | cons y ys => have hy : y = b := Option.some.inj hl2; subst hy; exact ⟨hc1.1, hc2⟩
            · rw [ite_eq_right hbx] at hrec ⊢; exact ⟨hc1.1, hrec⟩
  obtain ⟨suf, hsuf⟩ := dropUntil_eq_cons_of_mem x hxq
  have hdrop_head : (dropUntil x q).head? = some x := by rw [hsuf]; rfl
  have hhead_splice : (spliceAt x p q).head? = some u₁ := by
    unfold spliceAt
    cases htb : takeBefore x p with
    | nil =>
      have hdrop_p : dropUntil x p = p := by
        have := takeBefore_append_dropUntil x p; rwa [htb, List.nil_append] at this
      obtain ⟨sp, hsp⟩ := dropUntil_eq_cons_of_mem x hxp; rw [hdrop_p] at hsp
      have hxu : x = u₁ := by rw [hsp] at hp1; exact Option.some.inj hp1
      rw [List.nil_append, hdrop_head, hxu]
    | cons a l =>
      have hp_eq := takeBefore_append_dropUntil x p; rw [htb, List.cons_append] at hp_eq
      rw [← hp_eq] at hp1; exact hp1
  have hlast_splice : (spliceAt x p q).getLast? = some v₂ := by
    unfold spliceAt
    rw [List.getLast?_append_of_ne_nil _ (by rw [hsuf]; exact List.cons_ne_nil x suf),
        hlast_drop hxq, hq2]
  exact ⟨hhead_splice, hlast_splice, hchain_splice hxp hpch (isStepChain_dropUntil x hqch) hdrop_head⟩

private theorem pathWeight_splice_split {V R : Type*} [DecidableEq V] [CommRing R]
    (w : V → V → R) {x : V} :
    ∀ {p l : List V}, x ∈ p → l.head? = some x →
      pathWeight w (takeBefore x p ++ l) = pathWeight w (takeBefore x p ++ [x]) * pathWeight w l := by
  intro p; induction p with
  | nil => intro _ h; cases h
  | cons a rest ih =>
    intro l hxm hl; unfold takeBefore
    by_cases hax : a = x
    · rw [ite_eq_left hax, List.nil_append, List.nil_append]; simp [pathWeight]
    · rw [ite_eq_right hax, List.cons_append, List.cons_append]
      rcases List.mem_cons.mp hxm with rfl | hrest
      · exact False.elim (hax rfl)
      · cases rest with
        | nil => cases hrest
        | cons b t =>
          have hrec := ih hrest hl; unfold takeBefore at hrec ⊢
          by_cases hbx : b = x
          · subst hbx; rw [ite_eq_left rfl, List.nil_append, List.nil_append]
            cases l with
            | nil => cases hl
            | cons y ys => have hy : y = b := Option.some.inj hl; subst hy; simp [pathWeight]
          · rw [ite_eq_right hbx, List.cons_append, List.cons_append] at hrec ⊢
            simp only [pathWeight, hrec, mul_assoc]

private theorem pathWeight_spliceAt_mul {V R : Type*} [DecidableEq V] [CommRing R] (w : V → V → R)
    {x : V} {p q : List V} (hxp : x ∈ p) (hxq : x ∈ q) :
    pathWeight w (spliceAt x p q) * pathWeight w (spliceAt x q p) =
      pathWeight w p * pathWeight w q := by
  obtain ⟨sp, hsp⟩ := dropUntil_eq_cons_of_mem x hxp
  obtain ⟨sq, hsq⟩ := dropUntil_eq_cons_of_mem x hxq
  have hdp : (dropUntil x p).head? = some x := by rw [hsp]; rfl
  have hdq : (dropUntil x q).head? = some x := by rw [hsq]; rfl
  unfold spliceAt
  rw [pathWeight_splice_split w hxp hdq, pathWeight_splice_split w hxq hdp]
  have hp_eq : pathWeight w p = pathWeight w (takeBefore x p ++ [x]) * pathWeight w (dropUntil x p) := by
    conv_lhs => rw [← takeBefore_append_dropUntil x p]
    exact pathWeight_splice_split w hxp hdp
  have hq_eq : pathWeight w q = pathWeight w (takeBefore x q ++ [x]) * pathWeight w (dropUntil x q) := by
    conv_lhs => rw [← takeBefore_append_dropUntil x q]
    exact pathWeight_splice_split w hxq hdq
  rw [hp_eq, hq_eq]; ring

private theorem mem_spliceAt_iff_of_rank_le {V : Type*} [DecidableEq V] {E : V → V → Prop}
    {rank : V → ℕ} (hrank : ∀ a b, E a b → rank a < rank b)
    {x : V} {p q : List V} (hpch : IsStepChain E p) (hqch : IsStepChain E q)
    (hxp : x ∈ p) (hxq : x ∈ q) {z : V} (hz : rank z ≤ rank x) :
    z ∈ spliceAt x p q ↔ z ∈ p := by
  obtain ⟨sp, hsp⟩ := dropUntil_eq_cons_of_mem x hxp
  obtain ⟨sq, hsq⟩ := dropUntil_eq_cons_of_mem x hxq
  have hcp : IsStepChain E (x :: sp) := hsp ▸ isStepChain_dropUntil x hpch
  have hcq : IsStepChain E (x :: sq) := hsq ▸ isStepChain_dropUntil x hqch
  have hnot_sp : z ∉ sp := fun h => by have := rank_lt_of_isStepChain_mem hrank hcp z h; linarith
  have hnot_sq : z ∉ sq := fun h => by have := rank_lt_of_isStepChain_mem hrank hcq z h; linarith
  have hp_split : p = takeBefore x p ++ x :: sp := by rw [← hsp, takeBefore_append_dropUntil]
  unfold spliceAt; rw [hsq]
  conv_rhs => rw [hp_split]
  simp only [List.mem_append, List.mem_cons, hnot_sp, hnot_sq, or_false]

/-! ## Section 3: Canonical Minimum-Rank Crossing Involution & HEADLINE 1 (LGV Lemma) -/

/-- A path tuple `P : Fin k → List V` is vertex-disjoint if no two distinct paths share a vertex. -/
def IsVertexDisjoint {k : ℕ} {V : Type*} (P : Fin k → List V) : Prop :=
  ∀ i j : Fin k, i < j → ∀ z : V, ¬ (z ∈ P i ∧ z ∈ P j)

instance {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V] (P : Fin k → List V) :
    Decidable (IsVertexDisjoint P) := by unfold IsVertexDisjoint; infer_instance

def routedTuples {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    (E : V → V → Prop) [DecidableRel E] (rank : V → ℕ)
    (a b : Fin k → V) (σ : Equiv.Perm (Fin k)) : Finset (Fin k → List V) :=
  Fintype.piFinset fun i => dPaths E rank (a i) (b (σ i))

def allConfigs {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    (E : V → V → Prop) [DecidableRel E] (rank : V → ℕ)
    (a b : Fin k → V) : Finset (Equiv.Perm (Fin k) × (Fin k → List V)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin k))).biUnion fun σ =>
    (routedTuples E rank a b σ).image fun P => (σ, P)

def crossingVerts {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V] (P : Fin k → List V) : Finset V :=
  Finset.univ.filter fun z => ∃ i j : Fin k, i < j ∧ z ∈ P i ∧ z ∈ P j

def crossingPairsAtRank {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    (rank : V → ℕ) (P : Fin k → List V) (r : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun ij => ij.1 < ij.2 ∧ ∃ z : V, rank z = r ∧ z ∈ P ij.1 ∧ z ∈ P ij.2

private def pairLex {k : ℕ} (ij : Fin k × Fin k) : ℕ := ij.1.val * k + ij.2.val

private theorem pairLex_inj {k : ℕ} {p q : Fin k × Fin k} (h : pairLex p = pairLex q) : p = q := by
  unfold pairLex at h
  have hp2 : p.2.val < k := p.2.isLt; have hq2 : q.2.val < k := q.2.isLt
  have h1 : p.1.val = q.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : p.1.val + 1 ≤ q.1.val := hlt; nlinarith
    · have : q.1.val + 1 ≤ p.1.val := hgt; nlinarith
  exact Prod.ext (Fin.ext h1) (Fin.ext (by nlinarith))

def swapTupleTails {k : ℕ} {V : Type*} [DecidableEq V]
    (P : Fin k → List V) (i j : Fin k) (w : V) : Fin k → List V :=
  fun t => if t = i then spliceAt w (P i) (P j) else if t = j then spliceAt w (P j) (P i) else P t

private def findCrossingVertex {V : Type*} [DecidableEq V] (rank : V → ℕ) (rMin : ℕ) (q : List V) :
    (l : List V) → (∃ z ∈ l, rank z = rMin ∧ z ∈ q) → V
  | [], h => absurd h (by rintro ⟨_, hm, _⟩; cases hm)
  | z :: zs, h =>
    if hok : rank z = rMin ∧ z ∈ q then z
    else findCrossingVertex rank rMin q zs (by
      obtain ⟨u, hu, hru, huq⟩ := h
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact False.elim (hok ⟨hru, huq⟩)
      · exact ⟨u, hu', hru, huq⟩)

private theorem findCrossingVertex_spec {V : Type*} [DecidableEq V] (rank : V → ℕ) (rMin : ℕ)
    (q : List V) : ∀ (l : List V) (h : ∃ z ∈ l, rank z = rMin ∧ z ∈ q),
    findCrossingVertex rank rMin q l h ∈ l ∧
    rank (findCrossingVertex rank rMin q l h) = rMin ∧
    findCrossingVertex rank rMin q l h ∈ q
  | [], h => absurd h (by rintro ⟨_, hm, _⟩; cases hm)
  | z :: zs, h => by
    unfold findCrossingVertex
    split_ifs with hok
    · exact ⟨List.mem_cons_self, hok.1, hok.2⟩
    · have h' : ∃ u ∈ zs, rank u = rMin ∧ u ∈ q := by
        obtain ⟨u, hu, hru, huq⟩ := h
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact False.elim (hok ⟨hru, huq⟩)
        · exact ⟨u, hu', hru, huq⟩
      have ih := findCrossingVertex_spec rank rMin q zs h'
      exact ⟨List.mem_cons_of_mem z ih.1, ih.2.1, ih.2.2⟩

/-- Canonical computable `(rMin, ij, v0)` selector for any intersecting path tuple `P`. -/
def lgvChoice {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    (rank : V → ℕ) (P : Fin k → List V) (hne : (crossingVerts P).Nonempty) :
    (Fin k × Fin k) × V :=
  let rMin := ((crossingVerts P).image rank).min' (hne.image rank)
  have hpr : (crossingPairsAtRank rank P rMin).Nonempty := by
    obtain ⟨z, hz, hrz⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image rank))
    obtain ⟨_, i, j, hij, hzi, hzj⟩ := Finset.mem_filter.mp hz
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, z, hrz, hzi, hzj⟩⟩
  let minCode := ((crossingPairsAtRank rank P rMin).image pairLex).min' (hpr.image pairLex)
  have hex : ∃ ij ∈ crossingPairsAtRank rank P rMin, pairLex ij = minCode :=
    Finset.mem_image.mp (Finset.min'_mem _ (hpr.image pairLex))
  have hkpos : 0 < k := by
    obtain ⟨p, _, _⟩ := hex; exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have hi_lt : minCode / k < k := by
    obtain ⟨p, _, hp⟩ := hex
    rw [← hp, pairLex, Nat.mul_comm p.1.val k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    exact p.1.isLt
  have hj_lt : minCode % k < k := Nat.mod_lt minCode hkpos
  let ij : Fin k × Fin k := (⟨minCode / k, hi_lt⟩, ⟨minCode % k, hj_lt⟩)
  have hij_mem : ij ∈ crossingPairsAtRank rank P rMin := by
    obtain ⟨p, hp_mem, hp_eq⟩ := hex
    have hpeq : ij = p := pairLex_inj (by
      unfold pairLex
      dsimp only [ij]
      rw [Nat.div_add_mod' minCode k]
      exact hp_eq.symm)
    exact hpeq ▸ hp_mem
  have hw_ex : ∃ z ∈ P ij.1, rank z = rMin ∧ z ∈ P ij.2 := by
    obtain ⟨z, hrz, hz1, hz2⟩ := (Finset.mem_filter.mp hij_mem).2.2
    exact ⟨z, hz1, hrz, hz2⟩
  (ij, findCrossingVertex rank rMin (P ij.2) (P ij.1) hw_ex)

/-- Canonical computable LGV sign-reversing involution on intersecting configurations `(σ, P)`. -/
def lgvInvolution {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    (rank : V → ℕ) (cfg : Equiv.Perm (Fin k) × (Fin k → List V)) :
    Equiv.Perm (Fin k) × (Fin k → List V) :=
  if hne : (crossingVerts cfg.2).Nonempty then
    let ch := lgvChoice rank cfg.2 hne
    (cfg.1 * Equiv.swap ch.1.1 ch.1.2, swapTupleTails cfg.2 ch.1.1 ch.1.2 ch.2)
  else cfg

private theorem lgvChoice_spec {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    (rank : V → ℕ) (P : Fin k → List V) (hne : (crossingVerts P).Nonempty) :
    let rMin := ((crossingVerts P).image rank).min' (hne.image rank)
    let ch := lgvChoice rank P hne
    ch.1 ∈ crossingPairsAtRank rank P rMin ∧
    (∀ p ∈ crossingPairsAtRank rank P rMin, pairLex ch.1 ≤ pairLex p) ∧
    ch.1.1 < ch.1.2 ∧ rank ch.2 = rMin ∧ ch.2 ∈ P ch.1.1 ∧ ch.2 ∈ P ch.1.2 := by
  dsimp only [lgvChoice]
  set rMin := ((crossingVerts P).image rank).min' (hne.image rank)
  have hpr : (crossingPairsAtRank rank P rMin).Nonempty := by
    obtain ⟨z, hz, hrz⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image rank))
    obtain ⟨_, i, j, hij, hzi, hzj⟩ := Finset.mem_filter.mp hz
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, z, hrz, hzi, hzj⟩⟩
  set minCode := ((crossingPairsAtRank rank P rMin).image pairLex).min' (hpr.image pairLex)
  have hex : ∃ ij ∈ crossingPairsAtRank rank P rMin, pairLex ij = minCode :=
    Finset.mem_image.mp (Finset.min'_mem _ (hpr.image pairLex))
  have hkpos : 0 < k := by
    obtain ⟨p, _, _⟩ := hex; exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
  have hi_lt : minCode / k < k := by
    obtain ⟨p, _, hp⟩ := hex
    rw [← hp, pairLex, Nat.mul_comm p.1.val k, Nat.mul_add_div hkpos, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    exact p.1.isLt
  have hj_lt : minCode % k < k := Nat.mod_lt minCode hkpos
  set ij : Fin k × Fin k := (⟨minCode / k, hi_lt⟩, ⟨minCode % k, hj_lt⟩)
  have hij_lex : pairLex ij = minCode := by
    unfold pairLex; dsimp only [ij]; exact Nat.div_add_mod' minCode k
  have hij_mem : ij ∈ crossingPairsAtRank rank P rMin := by
    obtain ⟨p, hp_mem, hp_eq⟩ := hex
    exact (pairLex_inj (hij_lex.trans hp_eq.symm)) ▸ hp_mem
  have h2 := findCrossingVertex_spec rank rMin (P ij.2) (P ij.1) (by
    obtain ⟨z, hrz, hz1, hz2⟩ := (Finset.mem_filter.mp hij_mem).2.2
    exact ⟨z, hz1, hrz, hz2⟩)
  refine ⟨hij_mem, fun p hp => ?_, (Finset.mem_filter.mp hij_mem).2.1, h2.2.1, h2.1, h2.2.2⟩
  rw [hij_lex]
  exact Finset.min'_le _ (pairLex p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

private theorem eq_of_rank_eq_of_isStepChain {V : Type*} {E : V → V → Prop} {rank : V → ℕ}
    (hrank : ∀ a b, E a b → rank a < rank b) :
    ∀ {p : List V}, IsStepChain E p → ∀ {x y : V}, x ∈ p → y ∈ p → rank x = rank y → x = y := by
  intro p; induction p with
  | nil => intro _ _ _ h; cases h
  | cons a rest ih =>
    intro hc x y hx hy hr
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · have := rank_lt_of_isStepChain_mem hrank hc y hy'; linarith
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have := rank_lt_of_isStepChain_mem hrank hc x hx'; linarith
      · exact ih (isStepChain_tail hc) hx' hy' hr

private theorem lgvInvolution_props {k : ℕ} {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]
    {E : V → V → Prop} [DecidableRel E] {rank : V → ℕ}
    (hrank : ∀ x y, E x y → rank x < rank y) (w : V → V → R) (a b : Fin k → V)
    {cfg : Equiv.Perm (Fin k) × (Fin k → List V)}
    (hcfg : cfg ∈ allConfigs E rank a b) (hnot : ¬ IsVertexDisjoint cfg.2) :
    let cfg' := lgvInvolution rank cfg
    cfg' ∈ allConfigs E rank a b ∧ ¬ IsVertexDisjoint cfg'.2 ∧
    Equiv.Perm.sign cfg'.1 = -Equiv.Perm.sign cfg.1 ∧
    (∏ i : Fin k, pathWeight w (cfg'.2 i)) = ∏ i : Fin k, pathWeight w (cfg.2 i) ∧
    lgvInvolution rank cfg' = cfg := by
  rcases cfg with ⟨σ, P⟩
  have hP_dpath : ∀ i : Fin k, IsDPath E (a i) (b (σ i)) (P i) := by
    simp only [allConfigs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hcfg
    obtain ⟨σ₀, P₀, hP₀, heq⟩ := hcfg; cases heq
    intro i; exact (mem_dPaths_iff hrank (a i) (b (σ i)) (P i)).mp (Fintype.mem_piFinset.mp hP₀ i)
  have hne : (crossingVerts P).Nonempty := by
    unfold IsVertexDisjoint at hnot; push Not at hnot
    obtain ⟨i, j, hij, z, hzi, hzj⟩ := hnot
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, i, j, hij, hzi, hzj⟩⟩
  set rMin := ((crossingVerts P).image rank).min' (hne.image rank)
  set ch := lgvChoice rank P hne
  have hspec := lgvChoice_spec rank P hne
  have hij_ne : ch.1.1 ≠ ch.1.2 := ne_of_lt hspec.2.2.1
  set σ' := σ * Equiv.swap ch.1.1 ch.1.2
  set P' := swapTupleTails P ch.1.1 ch.1.2 ch.2
  have hlgv_eq : lgvInvolution rank (σ, P) = (σ', P') := by
    unfold lgvInvolution; rw [dite_eq_left hne]
  have hP'_dpath : ∀ t : Fin k, IsDPath E (a t) (b (σ' t)) (P' t) := fun t => by
    dsimp only [P', σ', swapTupleTails, Equiv.Perm.mul_apply]
    by_cases hti : t = ch.1.1
    · subst hti; rw [ite_eq_left rfl, Equiv.swap_apply_left]
      exact isDPath_spliceAt (hP_dpath ch.1.1) (hP_dpath ch.1.2) hspec.2.2.2.2.1 hspec.2.2.2.2.2
    · rw [ite_eq_right hti]
      by_cases htj : t = ch.1.2
      · subst htj; rw [ite_eq_left rfl, Equiv.swap_apply_right]
        exact isDPath_spliceAt (hP_dpath ch.1.2) (hP_dpath ch.1.1) hspec.2.2.2.2.2 hspec.2.2.2.2.1
      · rw [ite_eq_right htj, Equiv.swap_apply_of_ne_of_ne hti htj]; exact hP_dpath t
  have hcfg'_mem : (σ', P') ∈ allConfigs E rank a b := by
    simp only [allConfigs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨σ', P', Fintype.mem_piFinset.mpr fun t => (mem_dPaths_iff hrank _ _ _).mpr (hP'_dpath t), rfl⟩
  have hmem_le : ∀ (t : Fin k) (z : V), rank z ≤ rMin → (z ∈ P' t ↔ z ∈ P t) := fun t z hz => by
    have hz' : rank z ≤ rank ch.2 := by rw [hspec.2.2.2.1]; exact hz
    dsimp only [P', swapTupleTails]
    by_cases hti : t = ch.1.1
    · subst hti; rw [ite_eq_left rfl]
      exact mem_spliceAt_iff_of_rank_le hrank (hP_dpath ch.1.1).2.2 (hP_dpath ch.1.2).2.2
        hspec.2.2.2.2.1 hspec.2.2.2.2.2 hz'
    · rw [ite_eq_right hti]
      by_cases htj : t = ch.1.2
      · subst htj; rw [ite_eq_left rfl]
        exact mem_spliceAt_iff_of_rank_le hrank (hP_dpath ch.1.2).2.2 (hP_dpath ch.1.1).2.2
          hspec.2.2.2.2.2 hspec.2.2.2.2.1 hz'
      · rw [ite_eq_right htj]
  have hv0_P'1 : ch.2 ∈ P' ch.1.1 := (hmem_le ch.1.1 ch.2 hspec.2.2.2.1.le).mpr hspec.2.2.2.2.1
  have hv0_P'2 : ch.2 ∈ P' ch.1.2 := (hmem_le ch.1.2 ch.2 hspec.2.2.2.1.le).mpr hspec.2.2.2.2.2
  have hnot' : ¬ IsVertexDisjoint P' := fun h => h ch.1.1 ch.1.2 hspec.2.2.1 ch.2 ⟨hv0_P'1, hv0_P'2⟩
  have hne' : (crossingVerts P').Nonempty :=
    ⟨ch.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ch.1.1, ch.1.2, hspec.2.2.1, hv0_P'1, hv0_P'2⟩⟩
  have hsign : Equiv.Perm.sign σ' = -Equiv.Perm.sign σ := by
    dsimp only [σ']; rw [map_mul, Equiv.Perm.sign_swap hij_ne, mul_neg_one]
  have hwt : (∏ t : Fin k, pathWeight w (P' t)) = ∏ t : Fin k, pathWeight w (P t) := by
    have h1' := Finset.mul_prod_erase (Finset.univ : Finset (Fin k)) (fun t => pathWeight w (P' t)) (Finset.mem_univ ch.1.1)
    have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin k)) (fun t => pathWeight w (P t)) (Finset.mem_univ ch.1.1)
    have hj_mem : ch.1.2 ∈ (Finset.univ : Finset (Fin k)).erase ch.1.1 :=
      Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ _⟩
    have h2' := Finset.mul_prod_erase _ (fun t => pathWeight w (P' t)) hj_mem
    have h2 := Finset.mul_prod_erase _ (fun t => pathWeight w (P t)) hj_mem
    have hrest : (∏ t ∈ ((Finset.univ : Finset (Fin k)).erase ch.1.1).erase ch.1.2, pathWeight w (P' t)) =
        ∏ t ∈ ((Finset.univ : Finset (Fin k)).erase ch.1.1).erase ch.1.2, pathWeight w (P t) :=
      Finset.prod_congr rfl fun t ht => by
        dsimp only [P', swapTupleTails]
        rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1,
            ite_eq_right (Finset.mem_erase.mp ht).1]
    have hpair : pathWeight w (P' ch.1.1) * pathWeight w (P' ch.1.2) =
        pathWeight w (P ch.1.1) * pathWeight w (P ch.1.2) := by
      dsimp only [P', swapTupleTails]
      rw [ite_eq_left rfl, ite_eq_right hij_ne.symm, ite_eq_left rfl]
      exact pathWeight_spliceAt_mul w hspec.2.2.2.2.1 hspec.2.2.2.2.2
    rw [← h1', ← h2', ← mul_assoc, hpair, hrest, mul_assoc, h2, h1]
  have hrMin_eq : ((crossingVerts P').image rank).min' (hne'.image rank) = rMin := by
    apply le_antisymm
    · exact Finset.min'_le _ rMin (Finset.mem_image.mpr ⟨ch.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ch.1.1, ch.1.2, hspec.2.2.1, hv0_P'1, hv0_P'2⟩, hspec.2.2.2.1⟩)
    · refine Finset.le_min' _ _ _ fun r hr => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      by_contra hlt
      have hle : rank z ≤ rMin := (Nat.lt_of_not_ge hlt).le
      obtain ⟨_, a', b', hab', hza', hzb'⟩ := Finset.mem_filter.mp hz
      exact hlt (Finset.min'_le _ (rank z) (Finset.mem_image.mpr ⟨z,
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, a', b', hab',
          (hmem_le a' z hle).mp hza', (hmem_le b' z hle).mp hzb'⟩, rfl⟩))
  have hpairs_eq : crossingPairsAtRank rank P' rMin = crossingPairsAtRank rank P rMin := by
    ext p; simp only [crossingPairsAtRank, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => exists_congr fun z => and_congr_right fun hrz => ?_
    rw [hmem_le p.1 z hrz.le, hmem_le p.2 z hrz.le]
  have hchoice_eq : lgvChoice rank P' hne' = ch := by
    have hsp' := lgvChoice_spec rank P' hne'
    set ch' := lgvChoice rank P' hne'
    have hmem1 : ch'.1 ∈ crossingPairsAtRank rank P rMin := by rw [← hpairs_eq, ← hrMin_eq]; exact hsp'.1
    have hmem2 : ch.1 ∈ crossingPairsAtRank rank P' ((crossingVerts P').image rank |>.min' (hne'.image rank)) := by
      rw [hrMin_eq, hpairs_eq]; exact hspec.1
    have hpair_eq : ch'.1 = ch.1 := pairLex_inj (le_antisymm (hsp'.2.1 ch.1 hmem2) (hspec.2.1 ch'.1 hmem1))
    have hv_eq : ch'.2 = ch.2 := by
      have h1 : ch'.2 ∈ P' ch.1.1 := hpair_eq ▸ hsp'.2.2.2.2.1
      have hr : rank ch'.2 = rank ch.2 := by rw [hsp'.2.2.2.1, hrMin_eq, hspec.2.2.2.1]
      exact eq_of_rank_eq_of_isStepChain hrank (hP'_dpath ch.1.1).2.2 h1 hv0_P'1 hr
    exact Prod.ext hpair_eq hv_eq
  have hinvol : lgvInvolution rank (σ', P') = (σ, P) := by
    unfold lgvInvolution; rw [dite_eq_left hne', hchoice_eq]
    refine Prod.ext (by dsimp only [σ']; rw [mul_assoc, Equiv.swap_mul_self, mul_one]) (funext fun t => ?_)
    dsimp only [P', swapTupleTails]
    by_cases hti : t = ch.1.1
    · subst hti; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij_ne.symm, ite_eq_left rfl]
      exact spliceAt_invol hspec.2.2.2.2.1 hspec.2.2.2.2.2
    · rw [ite_eq_right hti]
      by_cases htj : t = ch.1.2
      · subst htj; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij_ne.symm, ite_eq_left rfl]
        exact spliceAt_invol hspec.2.2.2.2.2 hspec.2.2.2.2.1
      · rw [ite_eq_right htj, ite_eq_right hti, ite_eq_right htj]
  rw [hlgv_eq]; exact ⟨hcfg'_mem, hnot', hsign, hwt, hinvol⟩

/-- **HEADLINE 1 — Full Weighted Lindström–Gessel–Viennot (LGV) Lemma (1973 / 1985):**
    For ANY strictly ranked finite DAG `(V, E, rank)`, ANY commutative ring `R` with edge weights
    `w : V → V → R`, and ANY `k` sources `a : Fin k → V` and `k` sinks `b : Fin k → V`:
    the Leibniz determinant of the path-weight matrix equals the signed sum strictly over
    **vertex-disjoint** routed path tuples! -/
theorem lindstrom_gessel_viennot_lemma {k : ℕ} {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]
    (E : V → V → Prop) [DecidableRel E] (rank : V → ℕ)
    (hrank : ∀ x y, E x y → rank x < rank y) (w : V → V → R) (a b : Fin k → V) :
    (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ i : Fin k, ∑ p ∈ dPaths E rank (a i) (b (σ i)), pathWeight w p) =
    ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ P ∈ (routedTuples E rank a b σ).filter IsVertexDisjoint,
          ∏ i : Fin k, pathWeight w (P i) := by
  have hexpand : ∀ σ : Equiv.Perm (Fin k),
      (∏ i : Fin k, ∑ p ∈ dPaths E rank (a i) (b (σ i)), pathWeight w p) =
      ∑ P ∈ routedTuples E rank a b σ, ∏ i : Fin k, pathWeight w (P i) := fun σ =>
    Finset.prod_univ_sum (t := fun i => dPaths E rank (a i) (b (σ i)))
      (f := fun _ p => pathWeight w p)
  have hsplit : ∀ σ : Equiv.Perm (Fin k),
      (∑ P ∈ routedTuples E rank a b σ, ∏ i : Fin k, pathWeight w (P i)) =
      (∑ P ∈ (routedTuples E rank a b σ).filter IsVertexDisjoint, ∏ i : Fin k, pathWeight w (P i)) +
      (∑ P ∈ (routedTuples E rank a b σ).filter (fun P => ¬ IsVertexDisjoint P),
        ∏ i : Fin k, pathWeight w (P i)) := fun σ =>
    (Finset.sum_filter_add_sum_filter_not (routedTuples E rank a b σ) IsVertexDisjoint _).symm
  simp_rw [hexpand, hsplit, mul_add, Finset.sum_add_distrib]
  suffices hcancel :
      (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ P ∈ (routedTuples E rank a b σ).filter (fun P => ¬ IsVertexDisjoint P),
          ∏ i : Fin k, pathWeight w (P i)) = 0 by rw [hcancel, add_zero]
  set S := (allConfigs E rank a b).filter fun cfg => ¬ IsVertexDisjoint cfg.2
  have hrewrite :
      (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∑ P ∈ (routedTuples E rank a b σ).filter (fun P => ¬ IsVertexDisjoint P),
          ∏ i : Fin k, pathWeight w (P i)) =
      ∑ cfg ∈ S, ((Equiv.Perm.sign cfg.1 : ℤ) : R) * ∏ i : Fin k, pathWeight w (cfg.2 i) := by
    have hdisj : ∀ σ₁ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
        ∀ σ₂ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), σ₁ ≠ σ₂ →
        Disjoint (((routedTuples E rank a b σ₁).filter (fun P => ¬ IsVertexDisjoint P)).image fun P => (σ₁, P))
                 (((routedTuples E rank a b σ₂).filter (fun P => ¬ IsVertexDisjoint P)).image fun P => (σ₂, P)) := by
      intro σ₁ _ σ₂ _ hne; rw [Finset.disjoint_left]; intro _ hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
      exact hne (congrArg Prod.fst heq).symm
    have hSeq : S = (Finset.univ : Finset (Equiv.Perm (Fin k))).biUnion fun σ =>
        ((routedTuples E rank a b σ).filter (fun P => ¬ IsVertexDisjoint P)).image fun P => (σ, P) := by
      ext ⟨σ, P⟩
      simp only [S, allConfigs, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨σ', P', hP', h1, h2⟩, hn⟩ => ⟨σ', P', ⟨hP', h2 ▸ hn⟩, h1, h2⟩,
             fun ⟨σ', P', ⟨hP', hn⟩, h1, h2⟩ => ⟨⟨σ', P', hP', h1, h2⟩, h2 ▸ hn⟩⟩
    rw [hSeq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  rw [hrewrite]
  set Spos := S.filter fun cfg => Equiv.Perm.sign cfg.1 = 1
  set Sneg := S.filter fun cfg => Equiv.Perm.sign cfg.1 = -1
  have hpart : (∑ cfg ∈ S, ((Equiv.Perm.sign cfg.1 : ℤ) : R) * ∏ i : Fin k, pathWeight w (cfg.2 i)) =
      (∑ cfg ∈ Spos, ∏ i : Fin k, pathWeight w (cfg.2 i)) -
      (∑ cfg ∈ Sneg, ∏ i : Fin k, pathWeight w (cfg.2 i)) := by
    rw [(Finset.sum_filter_add_sum_filter_not S (fun cfg => Equiv.Perm.sign cfg.1 = 1) _).symm]
    have hnot_eq : S.filter (fun cfg => ¬ Equiv.Perm.sign cfg.1 = 1) = Sneg := by
      ext cfg; simp only [Sneg, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign cfg.1) with h1 | hm1
      · rw [h1]; simp only [not_true_eq_false, false_iff]
        intro h; exact absurd (congrArg Units.val h) (by norm_num)
      · rw [hm1]; simp only [iff_true]
        intro h; exact absurd (congrArg Units.val h) (by norm_num)
    rw [hnot_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun cfg hcfg => by rw [(Finset.mem_filter.mp hcfg).2]; simp
    · exact Finset.sum_congr rfl fun cfg hcfg => by rw [(Finset.mem_filter.mp hcfg).2]; simp
  rw [hpart]
  have hbij : (∑ cfg ∈ Spos, ∏ i : Fin k, pathWeight w (cfg.2 i)) =
      ∑ cfg ∈ Sneg, ∏ i : Fin k, pathWeight w (cfg.2 i) := by
    refine Finset.sum_nbij (lgvInvolution rank) ?_ ?_ ?_ ?_
    · intro cfg hcfg
      obtain ⟨hS, hsign⟩ := Finset.mem_filter.mp hcfg
      obtain ⟨hall, hnot⟩ := Finset.mem_filter.mp hS
      have hp := lgvInvolution_props hrank w a b hall hnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2.1⟩, by rw [hp.2.2.1, hsign]⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨hall₁, hnot₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1
      obtain ⟨hall₂, hnot₂⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1
      rw [← (lgvInvolution_props hrank w a b hall₁ hnot₁).2.2.2.2, heq,
          (lgvInvolution_props hrank w a b hall₂ hnot₂).2.2.2.2]
    · intro cfg hcfg
      obtain ⟨hS, hsign⟩ := Finset.mem_filter.mp hcfg
      obtain ⟨hall, hnot⟩ := Finset.mem_filter.mp hS
      have hp := lgvInvolution_props hrank w a b hall hnot
      exact ⟨lgvInvolution rank cfg,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2.1⟩, by rw [hp.2.2.1, hsign]; simp⟩,
        hp.2.2.2.2⟩
    · intro cfg hcfg
      obtain ⟨hall, hnot⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hcfg).1
      exact (lgvInvolution_props hrank w a b hall hnot).2.2.2.1.symm
  rw [hbij, sub_self]

/-! ## Section 4: HEADLINE 2 — Planar Non-Crossing Identity & Unit-Weight Count Positivity -/

/-- **HEADLINE 2 — Planar Non-Crossing LGV Corollary:**
    If every vertex-disjoint path system from `a` to `b ∘ σ` forces `σ = 1`, the path-weight
    determinant equals the exact sum over vertex-disjoint `a_i → b_i` path systems. -/
theorem lgv_planar_identity_eq {k : ℕ} {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R]
    (E : V → V → Prop) [DecidableRel E] (rank : V → ℕ)
    (hrank : ∀ x y, E x y → rank x < rank y) (w : V → V → R) (a b : Fin k → V)
    (hplanar : ∀ σ : Equiv.Perm (Fin k),
      ((routedTuples E rank a b σ).filter IsVertexDisjoint).Nonempty → σ = 1) :
    (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ i : Fin k, ∑ p ∈ dPaths E rank (a i) (b (σ i)), pathWeight w p) =
    ∑ P ∈ (routedTuples E rank a b 1).filter IsVertexDisjoint,
      ∏ i : Fin k, pathWeight w (P i) := by
  rw [lindstrom_gessel_viennot_lemma E rank hrank w a b, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp
  · intro σ _ hne
    have hempty : (routedTuples E rank a b σ).filter IsVertexDisjoint = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun P hP => hne (hplanar σ ⟨P, hP⟩)
    rw [hempty, Finset.sum_empty, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ 1))

/-- **HEADLINE 2b — Unit-Weight Path Count Determinant = Non-Intersecting Count (`≥ 0`):**
    Under non-crossing, `det [|P(a_i → b_j)|] = |NonIntersecting(a → b)| ≥ 0`. -/
theorem lgv_unit_count_planar {k : ℕ} {V : Type*} [DecidableEq V] [Fintype V]
    (E : V → V → Prop) [DecidableRel E] (rank : V → ℕ)
    (hrank : ∀ x y, E x y → rank x < rank y) (a b : Fin k → V)
    (hplanar : ∀ σ : Equiv.Perm (Fin k),
      ((routedTuples E rank a b σ).filter IsVertexDisjoint).Nonempty → σ = 1) :
    (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin k, ((dPaths E rank (a i) (b (σ i))).card : ℤ)) =
      (((routedTuples E rank a b 1).filter IsVertexDisjoint).card : ℤ) ∧
    (0 : ℤ) ≤ ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin k, ((dPaths E rank (a i) (b (σ i))).card : ℤ) := by
  have hwt1 : ∀ p : List V, pathWeight (fun _ _ => (1 : ℤ)) p = 1 := by
    intro p; induction p with
    | nil => rfl
    | cons _ rest ih => cases rest with | nil => rfl | cons _ _ => simp [pathWeight, ih]
  have hmain := lgv_planar_identity_eq E rank hrank (fun _ _ => (1 : ℤ)) a b hplanar
  have hL : ∀ σ : Equiv.Perm (Fin k),
      (∏ i : Fin k, ∑ p ∈ dPaths E rank (a i) (b (σ i)), pathWeight (fun _ _ => (1 : ℤ)) p) =
      ∏ i : Fin k, ((dPaths E rank (a i) (b (σ i))).card : ℤ) := fun σ =>
    Finset.prod_congr rfl fun i _ => by simp_rw [hwt1]; simp
  have hR : (∑ P ∈ (routedTuples E rank a b 1).filter IsVertexDisjoint,
      ∏ i : Fin k, pathWeight (fun _ _ => (1 : ℤ)) (P i)) =
      (((routedTuples E rank a b 1).filter IsVertexDisjoint).card : ℤ) := by simp_rw [hwt1]; simp
  simp_rw [hL, Int.cast_id] at hmain
  rw [hR] at hmain
  exact ⟨hmain, by rw [hmain]; exact Nat.cast_nonneg _⟩

/-! ## Section 5: HEADLINE 3 — Concrete `2 × 2` East/North Lattice Grid LGV Witness -/

def gridEdge (u v : Fin 3 × Fin 3) : Prop :=
  (v.1.val = u.1.val + 1 ∧ v.2 = u.2) ∨ (v.1 = u.1 ∧ v.2.val = u.2.val + 1)

instance : DecidableRel gridEdge := fun u v => by unfold gridEdge; infer_instance

def gridRank (u : Fin 3 × Fin 3) : ℕ := u.1.val + u.2.val

theorem gridEdge_rank_lt (u v : Fin 3 × Fin 3) (h : gridEdge u v) : gridRank u < gridRank v := by
  unfold gridRank; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> linarith

/-- **HEADLINE 3 — Concrete `2 × 2` East/North Lattice Grid LGV Witness:**
    From `a₀ = (0, 1), a₁ = (1, 0)` to `b₀ = (1, 2), b₁ = (2, 1)`, the exact path-count matrix is
    `[[2, 1], [1, 2]]` (`det = 2·2 - 1·1 = 3` non-intersecting pairs of lattice paths). -/
theorem lgv_lattice_2x2_witness :
    (dPaths gridEdge gridRank (0, 1) (1, 2)).card = 2 ∧
    (dPaths gridEdge gridRank (0, 1) (2, 1)).card = 1 ∧
    (dPaths gridEdge gridRank (1, 0) (1, 2)).card = 1 ∧
    (dPaths gridEdge gridRank (1, 0) (2, 1)).card = 2 ∧
    ((dPaths gridEdge gridRank (0, 1) (1, 2)).card : ℤ) *
      ((dPaths gridEdge gridRank (1, 0) (2, 1)).card : ℤ) -
    ((dPaths gridEdge gridRank (0, 1) (2, 1)).card : ℤ) *
      ((dPaths gridEdge gridRank (1, 0) (1, 2)).card : ℤ) = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end ExactFlickerTheorem.Goldbach.Research.AdditionalProofs.PegBoard183_LindstromGesselViennotLemma
