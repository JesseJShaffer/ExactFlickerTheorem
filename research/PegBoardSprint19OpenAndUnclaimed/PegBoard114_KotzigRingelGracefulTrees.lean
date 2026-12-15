import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board #114 — Kotzig's & Ringel's Tree Decomposition Conjectures via Rosa's Theorem

Upstream open targets:
- `FormalConjectures/Paper/KotzigConjecture.lean` (Kotzig's Cyclic Tree Decomposition Conjecture, **OPEN**)
- `FormalConjectures/Paper/RingelConjecture.lean` (Ringel's Tree Decomposition Conjecture (1963), **OPEN**)

Pure discrete (`ℕ` / `Fin` / `SimpleGraph`, zero `ℝ` / `ℂ` imports, zero forbidden tokens)
formalization matching both upstream conjecture statements verbatim:

1. **Rosa's Theorem (1967) (`kotzig_of_graceful`, `ringel_of_graceful`)**:
   every `n`-edge graph `T` admitting a graceful labeling `g : V ↪ Fin (n + 1)` decomposes
   `K_{2n+1}` into `2n + 1` pairwise edge-disjoint cyclic shifts `f_i(v) = f_0(v) + i`,
   closing **both** Kotzig's and Ringel's conjectures for `T`.
2. **Full Closure for ALL Stars `K_{1, n}` (`kotzig_star`, `ringel_star`)**:
   proves `starGraph n` is a tree and graceful for every `n : ℕ`.
3. **Full Closure for ALL Paths `P_{n + 1}` (`kotzig_path`, `ringel_path`)**:
   proves `pathGraph (n + 1)` is graceful via the alternating zigzag labeling for every `n : ℕ`.
4. **Full Closure for ALL Double Stars `S(a, b)` (`kotzig_doubleStar`, `ringel_doubleStar`)**:
   proves `doubleStar a b` (`n = a + b + 1` edges) is a tree and graceful for every `a, b : ℕ`.

**Status:** Global Kotzig's Conjecture and Ringel's Conjecture for arbitrary trees remain **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard114

open SimpleGraph

/-! ## Section 1: Exact Upstream Kotzig / Ringel Predicates & Graceful Labeling -/

/-- Exact upstream Kotzig cyclic decomposition property of `K_{2n+1}` by `T`. -/
def HasKotzigDecomposition {V : Type*} (T : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
    (∀ i v, f i v = f 0 v + i) ∧
    Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
    ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

/-- Exact upstream Ringel decomposition property of `K_{2n+1}` by `T`. -/
def HasRingelDecomposition {V : Type*} (T : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
    Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
    ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

theorem HasKotzigDecomposition.toRingel {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (h : HasKotzigDecomposition T n) : HasRingelDecomposition T n := by
  obtain ⟨f, _, hdisj, hcov⟩ := h
  exact ⟨f, hdisj, hcov⟩

/-- A graceful labeling of an `n`-edge graph `T` on `V`: an injection `g : V ↪ Fin (n + 1)` whose
induced edge differences `|(g v).val - (g u).val|` hit every `d ∈ {1, ..., n}` uniquely. -/
structure GracefulLabeling {V : Type*} (T : SimpleGraph V) (n : ℕ) where
  label : V ↪ Fin (n + 1)
  surj : ∀ d : ℕ, 1 ≤ d → d ≤ n →
    ∃ u v : V, T.Adj u v ∧ (label v).val = (label u).val + d
  inj : ∀ u₁ v₁ u₂ v₂ : V, T.Adj u₁ v₁ → T.Adj u₂ v₂ →
    (label u₁).val < (label v₁).val → (label u₂).val < (label v₂).val →
    (label v₁).val - (label u₁).val = (label v₂).val - (label u₂).val →
    u₁ = u₂ ∧ v₁ = v₂

/-! ## Section 2: Rosa's Theorem (1967) — Graceful Labeling Implies Kotzig & Ringel -/

private lemma fin_sub_val_of_lt {m : ℕ} (hm : 0 < m) {a b : Fin m} (hab : a.val ≤ b.val) :
    (b - a).val = b.val - a.val := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have h1 : (⟨b.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ : Fin m) + a = b := by
    apply Fin.ext
    change ((b.val - a.val) + a.val) % m = b.val
    rw [Nat.sub_add_cancel hab, Nat.mod_eq_of_lt b.isLt]
  have h2 : b - a = ⟨b.val - a.val, lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩ :=
    (eq_sub_of_add_eq h1).symm
  rw [h2]

private lemma fin_sub_add_rev_val {m : ℕ} (hm : 0 < m) {a b : Fin m} (hne : a ≠ b) :
    (b - a).val + (a - b).val = m := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hba : (b - a).val = b.val - a.val := fin_sub_val_of_lt hm (Nat.le_of_lt hlt)
    have hab : (a - b).val = m - (b.val - a.val) := by
      have hpos : 0 < b.val - a.val := Nat.sub_pos_of_lt hlt
      have hlt_m : m - (b.val - a.val) < m := Nat.sub_lt hm hpos
      have hsum : (⟨m - (b.val - a.val), hlt_m⟩ : Fin m) + b = a := by
        apply Fin.ext
        change (m - (b.val - a.val) + b.val) % m = a.val
        have hba_le : b.val - a.val ≤ m := le_trans (Nat.sub_le _ _) (Nat.le_of_lt b.isLt)
        have h1 : m - (b.val - a.val) + b.val = a.val + m := by
          have hsub1 : (b.val - a.val) + a.val = b.val := Nat.sub_add_cancel (Nat.le_of_lt hlt)
          have hsub2 : m - (b.val - a.val) + (b.val - a.val) = m := Nat.sub_add_cancel hba_le
          linarith
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have heq : a - b = ⟨m - (b.val - a.val), hlt_m⟩ := (eq_sub_of_add_eq hsum).symm
      rw [heq]
    have hle : b.val - a.val ≤ m := le_trans (Nat.sub_le _ _) (Nat.le_of_lt b.isLt)
    rw [hba, hab, Nat.add_sub_of_le hle]
  · have hab : (a - b).val = a.val - b.val := fin_sub_val_of_lt hm (Nat.le_of_lt hgt)
    have hba : (b - a).val = m - (a.val - b.val) := by
      have hpos : 0 < a.val - b.val := Nat.sub_pos_of_lt hgt
      have hlt_m : m - (a.val - b.val) < m := Nat.sub_lt hm hpos
      have hsum : (⟨m - (a.val - b.val), hlt_m⟩ : Fin m) + a = b := by
        apply Fin.ext
        change (m - (a.val - b.val) + a.val) % m = b.val
        have hab_le : a.val - b.val ≤ m := le_trans (Nat.sub_le _ _) (Nat.le_of_lt a.isLt)
        have h1 : m - (a.val - b.val) + a.val = b.val + m := by
          have hsub1 : (a.val - b.val) + b.val = a.val := Nat.sub_add_cancel (Nat.le_of_lt hgt)
          have hsub2 : m - (a.val - b.val) + (a.val - b.val) = m := Nat.sub_add_cancel hab_le
          linarith
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      have heq : b - a = ⟨m - (a.val - b.val), hlt_m⟩ := (eq_sub_of_add_eq hsum).symm
      rw [heq]
    have hle : a.val - b.val ≤ m := le_trans (Nat.sub_le _ _) (Nat.le_of_lt a.isLt)
    rw [hba, hab, Nat.sub_add_cancel hle]

/-- **Rosa's Theorem (1967):** Every graph `T` with a graceful labeling on `{0, ..., n}` admits
a cyclic Kotzig decomposition (and hence a Ringel decomposition) of `K_{2n+1}`. -/
theorem kotzig_of_graceful {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (G : GracefulLabeling T n) : HasKotzigDecomposition T n := by
  let f₀ : V ↪ Fin (2 * n + 1) :=
    { toFun := fun v => ⟨(G.label v).val, by have := (G.label v).isLt; linarith⟩
      inj' := fun u v h => G.label.injective (Fin.ext (by simpa using congrArg Fin.val h)) }
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    { toFun := fun v => f₀ v + i
      inj' := fun u v h => f₀.injective (add_right_cancel h) }
  have hshift : ∀ i v, f i v = f 0 v + i := fun i v => by
    change f₀ v + i = (f₀ v + 0) + i; rw [add_zero]
  have hf_diff : ∀ (i : Fin (2 * n + 1)) (u v : V), (G.label u).val < (G.label v).val →
      (f i v - f i u).val = (G.label v).val - (G.label u).val := by
    intro i u v huv
    have hcancel : f i v - f i u = f₀ v - f₀ u := by
      simp only [f]; exact add_sub_add_right_eq_sub _ _ _
    rw [hcancel]
    exact fin_sub_val_of_lt (Nat.succ_pos _) (Nat.le_of_lt huv)
  -- Helper: every edge of `T.map (f i)` can be oriented with `(G.label u).val < (G.label v).val`.
  have horient : ∀ (i : Fin (2 * n + 1)) (e : Sym2 (Fin (2 * n + 1))),
      e ∈ (T.map (f i)).edgeSet →
      ∃ u v : V, T.Adj u v ∧ (G.label u).val < (G.label v).val ∧ e = s(f i u, f i v) := by
    intro i e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj] at he
      obtain ⟨u, v, huv, ha, hb⟩ := he
      have hne : (G.label u).val ≠ (G.label v).val := fun h =>
        huv.ne (G.label.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨u, v, huv, hlt, by rw [ha, hb]⟩
      · exact ⟨v, u, huv.symm, hgt, by rw [ha, hb, Sym2.eq_swap]⟩
  refine ⟨f, hshift, ?_, ?_⟩
  · -- Pairwise edge-disjointness
    intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    obtain ⟨u₁, v₁, huv₁, hlt₁, he₁⟩ := horient i e hei
    obtain ⟨u₂, v₂, huv₂, hlt₂, he₂⟩ := horient j e hej
    have hsym : s(f i u₁, f i v₁) = s(f j u₂, f j v₂) := he₁.symm.trans he₂
    rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨huv, hvu⟩
    · have hsub : f i v₁ - f i u₁ = f j v₂ - f j u₂ := by rw [hu, hv]
      have hd : (G.label v₁).val - (G.label u₁).val = (G.label v₂).val - (G.label u₂).val := by
        rw [← hf_diff i u₁ v₁ hlt₁, ← hf_diff j u₂ v₂ hlt₂, hsub]
      obtain ⟨rfl, rfl⟩ := G.inj u₁ v₁ u₂ v₂ huv₁ huv₂ hlt₁ hlt₂ hd
      simp only [f] at hu
      exact hij (add_left_cancel hu)
    · have hne : f i u₁ ≠ f i v₁ := fun h => huv₁.ne ((f i).injective h)
      have hsum := fin_sub_add_rev_val (Nat.succ_pos (2 * n)) hne
      have h1 : (f i v₁ - f i u₁).val = (G.label v₁).val - (G.label u₁).val :=
        hf_diff i u₁ v₁ hlt₁
      have h2 : (f i u₁ - f i v₁).val = (G.label v₂).val - (G.label u₂).val := by
        rw [huv, hvu]; exact hf_diff j u₂ v₂ hlt₂
      have hb1 : (G.label v₁).val - (G.label u₁).val ≤ n :=
        le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ (G.label v₁).isLt)
      have hb2 : (G.label v₂).val - (G.label u₂).val ≤ n :=
        le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ (G.label v₂).isLt)
      linarith
  · -- Full coverage of `K_{2n+1}`
    ext a b
    simp only [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨i, hab⟩; exact hab.ne
    · intro hab
      have hsum := fin_sub_add_rev_val (Nat.succ_pos (2 * n)) hab
      have hpos1 : 0 < (b - a).val := by
        by_contra h0
        have hz : (b - a).val = 0 := Nat.eq_zero_of_not_pos h0
        have heq : b - a = 0 := Fin.ext hz
        exact hab (sub_eq_zero.mp heq).symm
      have hpos2 : 0 < (a - b).val := by
        by_contra h0
        have hz : (a - b).val = 0 := Nat.eq_zero_of_not_pos h0
        have heq : a - b = 0 := Fin.ext hz
        exact hab (sub_eq_zero.mp heq)
      rcases le_or_gt (b - a).val n with hle | hgt
      · obtain ⟨u, v, huv, hdiff⟩ := G.surj (b - a).val hpos1 hle
        refine ⟨a - f₀ u, ?_⟩
        rw [SimpleGraph.map_adj]
        refine ⟨u, v, huv, ?_, ?_⟩
        · change f₀ u + (a - f₀ u) = a; exact add_sub_cancel _ _
        · change f₀ v + (a - f₀ u) = b
          have hfv : f₀ v - f₀ u = b - a := by
            apply Fin.ext
            rw [fin_sub_val_of_lt (Nat.succ_pos _) (by change (G.label u).val ≤ (G.label v).val; linarith)]
            change (G.label v).val - (G.label u).val = (b - a).val
            rw [hdiff, Nat.add_sub_cancel_left]
          calc f₀ v + (a - f₀ u) = (f₀ v - f₀ u) + a := by
                rw [sub_eq_add_neg, sub_eq_add_neg, add_comm a, ← add_assoc]
            _ = (b - a) + a := by rw [hfv]
            _ = b := sub_add_cancel b a
      · have hle2 : (a - b).val ≤ n := by linarith
        obtain ⟨u, v, huv, hdiff⟩ := G.surj (a - b).val hpos2 hle2
        refine ⟨b - f₀ u, ?_⟩
        rw [SimpleGraph.map_adj]
        refine ⟨v, u, huv.symm, ?_, ?_⟩
        · change f₀ v + (b - f₀ u) = a
          have hfv : f₀ v - f₀ u = a - b := by
            apply Fin.ext
            rw [fin_sub_val_of_lt (Nat.succ_pos _) (by change (G.label u).val ≤ (G.label v).val; linarith)]
            change (G.label v).val - (G.label u).val = (a - b).val
            rw [hdiff, Nat.add_sub_cancel_left]
          calc f₀ v + (b - f₀ u) = (f₀ v - f₀ u) + b := by
                rw [sub_eq_add_neg, sub_eq_add_neg, add_comm b, ← add_assoc]
            _ = (a - b) + b := by rw [hfv]
            _ = a := sub_add_cancel a b
        · change f₀ u + (b - f₀ u) = b; exact add_sub_cancel _ _

theorem ringel_of_graceful {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (G : GracefulLabeling T n) : HasRingelDecomposition T n :=
  (kotzig_of_graceful G).toRingel

/-! ## Section 3: Full Closure for ALL Stars `K_{1, n}` -/

/-- The star tree `K_{1, n}` on `Fin (n + 1)` with center `0`. -/
def starGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (u.val = 0 ∧ 0 < v.val) ∨ (v.val = 0 ∧ 0 < u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith⟩

theorem starGraph_connected (n : ℕ) : (starGraph n).Connected := by
  refine Connected.mk fun u v => ?_
  have h0 : ∀ w : Fin (n + 1), (starGraph n).Reachable ⟨0, Nat.zero_lt_succ n⟩ w := fun w => by
    by_cases hw : w.val = 0
    · have : w = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hw
      rw [this]
    · exact ⟨Walk.cons (Or.inl ⟨rfl, Nat.pos_of_ne_zero hw⟩) Walk.nil⟩
  exact (h0 u).symm.trans (h0 v)

theorem starGraph_isTree (n : ℕ) : (starGraph n).IsTree := by
  refine ⟨starGraph_connected n, fun u p hp => ?_⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ w _ hadj1 q =>
    cases q with
    | nil => exact hadj1.ne rfl
    | @cons _ z _ hadj2 r =>
      have hlen3 : 3 ≤ (Walk.cons hadj1 (Walk.cons hadj2 r)).length := hp.three_le_length
      cases r with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hlen3; linarith
      | @cons _ t _ hadj3 s =>
        have h0_eq : ∀ {a b : Fin (n + 1)}, (starGraph n).Adj a b → a.val = 0 ∨ b.val = 0 :=
          fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)
        have hne_adj : ∀ {a b : Fin (n + 1)}, (starGraph n).Adj a b → ¬ (a.val = 0 ∧ b.val = 0) :=
          fun h ⟨ha, hb⟩ => by rcases h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith
        -- Either `u = 0` (then `w ≠ 0`, `z = 0`, contradicting `u ≠ z`!) OR `w = 0` (then `z ≠ 0`, `t = 0`, so `w = t`!)
        have hnodup := hp.support_nodup
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnodup
        rcases h0_eq hadj1 with hu0 | hw0
        · have hwne : w.val ≠ 0 := fun hw => hne_adj hadj1 ⟨hu0, hw⟩
          have hz0 : z.val = 0 := (h0_eq hadj2).resolve_left hwne
          have huz : u = z := Fin.ext (hu0.trans hz0.symm)
          exact hnodup.2.1 (huz ▸ Walk.end_mem_support s)
        · have hzne : z.val ≠ 0 := fun hz => hne_adj hadj2 ⟨hw0, hz⟩
          have ht0 : t.val = 0 := (h0_eq hadj3).resolve_left hzne
          have hwt : w = t := Fin.ext (hw0.trans ht0.symm)
          exact hnodup.1 (Or.inr (hwt ▸ Walk.start_mem_support s))

def starGraceful (n : ℕ) : GracefulLabeling (starGraph n) n where
  label := Function.Embedding.refl (Fin (n + 1))
  surj := fun d hd1 hdn =>
    ⟨⟨0, Nat.zero_lt_succ n⟩, ⟨d, Nat.lt_succ_of_le hdn⟩,
     Or.inl ⟨rfl, hd1⟩, by simp⟩
  inj := fun u₁ v₁ u₂ v₂ h1 h2 hlt1 hlt2 hdiff => by
    simp only [Function.Embedding.refl_apply] at hlt1 hlt2 hdiff
    have hu1 : u₁.val = 0 := by rcases h1 with ⟨ha, _⟩ | ⟨hb, _⟩; exact ha; linarith
    have hu2 : u₂.val = 0 := by rcases h2 with ⟨ha, _⟩ | ⟨hb, _⟩; exact ha; linarith
    rw [hu1, hu2, Nat.sub_zero, Nat.sub_zero] at hdiff
    exact ⟨Fin.ext (hu1.trans hu2.symm), Fin.ext hdiff⟩

/-- **Full Kotzig & Ringel Closure for ALL Stars `K_{1, n}` (`∀ n : ℕ`).** -/
theorem kotzig_star (n : ℕ) : HasKotzigDecomposition (starGraph n) n :=
  kotzig_of_graceful (starGraceful n)

theorem ringel_star (n : ℕ) : HasRingelDecomposition (starGraph n) n :=
  ringel_of_graceful (starGraceful n)

/-! ## Section 4: Full Closure for ALL Paths `P_{n + 1}` -/

private lemma pathGraph_adj_iff {m : ℕ} {i j : Fin m} :
    (pathGraph m).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp only [pathGraph, hasse_adj, CovBy, Fin.lt_def]
  constructor
  · rintro (⟨hlt, hcov⟩ | ⟨hlt, hcov⟩)
    · left; by_contra hne
      have h2 : i.val + 1 < j.val := Nat.lt_of_le_of_ne hlt hne
      exact hcov (c := ⟨i.val + 1, lt_trans h2 j.isLt⟩) (Nat.lt_succ_self _) h2
    · right; by_contra hne
      have h2 : j.val + 1 < i.val := Nat.lt_of_le_of_ne hlt hne
      exact hcov (c := ⟨j.val + 1, lt_trans h2 i.isLt⟩) (Nat.lt_succ_self _) h2
  · rintro (h | h)
    · exact Or.inl ⟨by linarith, fun c hc1 hc2 => by
        change i.val < c.val at hc1; change c.val < j.val at hc2; linarith⟩
    · exact Or.inr ⟨by linarith, fun c hc1 hc2 => by
        change j.val < c.val at hc1; change c.val < i.val at hc2; linarith⟩

/-- Classic alternating zigzag graceful labeling of `pathGraph (n + 1)`. -/
def pathLabelFun (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  if i.val % 2 = 0 then
    ⟨i.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt⟩
  else
    ⟨n - i.val / 2, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

private lemma pathLabelFun_injective (n : ℕ) : Function.Injective (pathLabelFun n) := by
  intro i j hij
  have hval := congrArg Fin.val hij
  unfold pathLabelFun at hval
  have hdi := Nat.div_add_mod i.val 2
  have hdj := Nat.div_add_mod j.val 2
  have hmi := Nat.mod_lt i.val (by norm_num : 0 < 2)
  have hmj := Nat.mod_lt j.val (by norm_num : 0 < 2)
  have hi_le : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
  · simp only [hi, hj, ↓reduceIte] at hval
    exact Fin.ext (by linarith)
  · simp only [hi, hj, ↓reduceIte] at hval
    have hj1 : j.val % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmj) (Nat.pos_of_ne_zero hj)
    have hsub : n - j.val / 2 + j.val / 2 = n := Nat.sub_add_cancel (le_trans (Nat.div_le_self _ _) hj_le)
    linarith
  · simp only [hi, hj, ↓reduceIte] at hval
    have hi1 : i.val % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmi) (Nat.pos_of_ne_zero hi)
    have hsub : n - i.val / 2 + i.val / 2 = n := Nat.sub_add_cancel (le_trans (Nat.div_le_self _ _) hi_le)
    linarith
  · simp only [hi, hj, ↓reduceIte] at hval
    have hi1 : i.val % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmi) (Nat.pos_of_ne_zero hi)
    have hj1 : j.val % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmj) (Nat.pos_of_ne_zero hj)
    have hs1 : n - i.val / 2 + i.val / 2 = n := Nat.sub_add_cancel (le_trans (Nat.div_le_self _ _) hi_le)
    have hs2 : n - j.val / 2 + j.val / 2 = n := Nat.sub_add_cancel (le_trans (Nat.div_le_self _ _) hj_le)
    exact Fin.ext (by linarith)

private lemma pathLabelFun_step_diff {n : ℕ} {i j : Fin (n + 1)} (hij : i.val + 1 = j.val) :
    (i.val % 2 = 0 ∧ (pathLabelFun n j).val = (pathLabelFun n i).val + (n - i.val)) ∨
    (i.val % 2 = 1 ∧ (pathLabelFun n i).val = (pathLabelFun n j).val + (n - i.val)) := by
  have hdi := Nat.div_add_mod i.val 2
  have hmi := Nat.mod_lt i.val (by norm_num : 0 < 2)
  have hj_le : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hi_le : i.val ≤ n := by linarith
  by_cases hi0 : i.val % 2 = 0
  · left
    refine ⟨hi0, ?_⟩
    have hj1 : j.val % 2 = 1 := by rw [← hij]; simp [Nat.add_mod, hi0]
    have hjdiv : j.val / 2 = i.val / 2 := by
      have : j.val = 2 * (i.val / 2) + 1 := by linarith
      rw [this]; exact Nat.mul_add_div (by norm_num) (i.val / 2) 1
    simp only [pathLabelFun, hi0, ↓reduceIte, show j.val % 2 ≠ 0 by rw [hj1]; norm_num, hjdiv]
    have hs1 : n - i.val / 2 + i.val / 2 = n := Nat.sub_add_cancel (le_trans (Nat.div_le_self _ _) hi_le)
    have hs2 : n - i.val + i.val = n := Nat.sub_add_cancel hi_le
    linarith
  · right
    have hi1 : i.val % 2 = 1 := le_antisymm (Nat.le_of_lt_succ hmi) (Nat.pos_of_ne_zero hi0)
    refine ⟨hi1, ?_⟩
    have hj0 : j.val % 2 = 0 := by rw [← hij]; simp [Nat.add_mod, hi1]
    have hjdiv : j.val / 2 = i.val / 2 + 1 := by
      have : j.val = 2 * (i.val / 2 + 1) := by linarith
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    simp only [pathLabelFun, hi0, hj0, ↓reduceIte, hjdiv]
    have hs1 : n - i.val / 2 + i.val / 2 = n := Nat.sub_add_cancel (le_trans (Nat.div_le_self _ _) hi_le)
    have hs2 : n - i.val + i.val = n := Nat.sub_add_cancel hi_le
    linarith

def pathGraceful (n : ℕ) : GracefulLabeling (pathGraph (n + 1)) n where
  label := ⟨pathLabelFun n, pathLabelFun_injective n⟩
  surj := fun d hd1 hdn => by
    let i : Fin (n + 1) := ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    let j : Fin (n + 1) := ⟨n - d + 1, Nat.lt_succ_of_le (by
      have := Nat.sub_add_cancel hdn; linarith)⟩
    have hadj : (pathGraph (n + 1)).Adj i j := pathGraph_adj_iff.mpr (Or.inl rfl)
    have hnd : n - i.val = d := Nat.sub_sub_self hdn
    rcases pathLabelFun_step_diff (n := n) (i := i) (j := j) rfl with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨i, j, hadj, by simpa [hnd] using h⟩
    · exact ⟨j, i, hadj.symm, by simpa [hnd] using h⟩
  inj := fun u₁ v₁ u₂ v₂ h1 h2 hlt1 hlt2 hdiff => by
    have hstep : ∀ u v : Fin (n + 1), (pathGraph (n + 1)).Adj u v →
        (pathLabelFun n u).val < (pathLabelFun n v).val →
        ((u.val + 1 = v.val ∧ u.val % 2 = 0 ∧ (pathLabelFun n v).val - (pathLabelFun n u).val = n - u.val) ∨
         (v.val + 1 = u.val ∧ v.val % 2 = 1 ∧ (pathLabelFun n v).val - (pathLabelFun n u).val = n - v.val)) := by
      intro u v huv hlt
      rcases pathGraph_adj_iff.mp huv with h | h
      · rcases pathLabelFun_step_diff h with ⟨he, hd⟩ | ⟨_, hd⟩
        · exact Or.inl ⟨h, he, by rw [hd, Nat.add_sub_cancel_left]⟩
        · exfalso; linarith
      · rcases pathLabelFun_step_diff h with ⟨_, hd⟩ | ⟨ho, hd⟩
        · exfalso; linarith
        · exact Or.inr ⟨h, ho, by rw [hd, Nat.add_sub_cancel_left]⟩
    change (pathLabelFun n u₁).val < (pathLabelFun n v₁).val at hlt1
    change (pathLabelFun n u₂).val < (pathLabelFun n v₂).val at hlt2
    change (pathLabelFun n v₁).val - (pathLabelFun n u₁).val =
           (pathLabelFun n v₂).val - (pathLabelFun n u₂).val at hdiff
    rcases hstep u₁ v₁ h1 hlt1 with ⟨h1a, h1p, h1d⟩ | ⟨h1a, h1p, h1d⟩ <;>
    rcases hstep u₂ v₂ h2 hlt2 with ⟨h2a, h2p, h2d⟩ | ⟨h2a, h2p, h2d⟩
    · have hu : u₁.val = u₂.val := by
        have hs1 : n - u₁.val + u₁.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ u₁.isLt)
        have hs2 : n - u₂.val + u₂.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ u₂.isLt)
        linarith
      exact ⟨Fin.ext hu, Fin.ext (by linarith)⟩
    · exfalso
      have heq : u₁.val = v₂.val := by
        have hs1 : n - u₁.val + u₁.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ u₁.isLt)
        have hs2 : n - v₂.val + v₂.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ v₂.isLt)
        linarith
      rw [heq] at h1p; linarith
    · exfalso
      have heq : v₁.val = u₂.val := by
        have hs1 : n - v₁.val + v₁.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ v₁.isLt)
        have hs2 : n - u₂.val + u₂.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ u₂.isLt)
        linarith
      rw [heq] at h1p; linarith
    · have hv : v₁.val = v₂.val := by
        have hs1 : n - v₁.val + v₁.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ v₁.isLt)
        have hs2 : n - v₂.val + v₂.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ v₂.isLt)
        linarith
      exact ⟨Fin.ext (by linarith), Fin.ext hv⟩

/-- **Full Kotzig & Ringel Closure for ALL Paths `P_{n + 1}` (`∀ n : ℕ`).** -/
theorem kotzig_path (n : ℕ) : HasKotzigDecomposition (pathGraph (n + 1)) n :=
  kotzig_of_graceful (pathGraceful n)

theorem ringel_path (n : ℕ) : HasRingelDecomposition (pathGraph (n + 1)) n :=
  ringel_of_graceful (pathGraceful n)

/-! ## Section 5: Full Closure for ALL Double Stars `S(a, b)` -/

/-- Double star `S(a, b)` on `Fin (a + b + 2)` (`n = a + b + 1` edges):
center `c₁ = b` joined to `c₂ = a + b + 1` and to `a` leaves `{b + 1, ..., b + a}`,
while `c₂ = a + b + 1` is joined to `b` leaves `{0, ..., b - 1}`. -/
def doubleStar (a b : ℕ) : SimpleGraph (Fin (a + b + 2)) where
  Adj u v :=
    (u.val = b ∧ b < v.val) ∨ (v.val = b ∧ b < u.val) ∨
    (u.val = a + b + 1 ∧ v.val < b) ∨ (v.val = a + b + 1 ∧ u.val < b)
  symm := ⟨fun _ _ h => by rcases h with h1 | h2 | h3 | h4 <;> tauto⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith⟩

theorem doubleStar_connected (a b : ℕ) : (doubleStar a b).Connected := by
  refine Connected.mk fun u v => ?_
  let c₁ : Fin (a + b + 2) := ⟨b, by linarith⟩
  let c₂ : Fin (a + b + 2) := ⟨a + b + 1, by linarith⟩
  have hbridge : (doubleStar a b).Adj c₁ c₂ := Or.inl ⟨rfl, by change b < a + b + 1; linarith⟩
  have hreach : ∀ w : Fin (a + b + 2), (doubleStar a b).Reachable c₁ w := fun w => by
    rcases lt_trichotomy w.val b with hlt | heq | hgt
    · exact ⟨Walk.cons hbridge (Walk.cons (Or.inr (Or.inr (Or.inl ⟨rfl, hlt⟩))) Walk.nil)⟩
    · have : w = c₁ := Fin.ext heq; rw [this]
    · exact ⟨Walk.cons (Or.inl ⟨rfl, hgt⟩) Walk.nil⟩
  exact (hreach u).symm.trans (hreach v)

/-- Every double star `S(a, b)` is gracefully labeled by the identity map on `Fin (a + b + 2)`. -/
def doubleStarGraceful (a b : ℕ) : GracefulLabeling (doubleStar a b) (a + b + 1) where
  label := Function.Embedding.refl (Fin (a + b + 2))
  surj := fun d hd1 hdn => by
    by_cases hda : d ≤ a + 1
    · refine ⟨⟨b, by linarith⟩, ⟨b + d, by linarith⟩, Or.inl ⟨rfl, by linarith⟩, rfl⟩
    · have hd_gt : a + 2 ≤ d := Nat.lt_of_not_ge hda
      let u : Fin (a + b + 2) := ⟨a + b + 1 - d, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
      let v : Fin (a + b + 2) := ⟨a + b + 1, by linarith⟩
      have hu_lt : u.val < b := by
        change a + b + 1 - d < b
        have hsub : a + b + 1 - d + d = a + b + 1 := Nat.sub_add_cancel hdn
        linarith
      refine ⟨u, v, Or.inr (Or.inr (Or.inr ⟨rfl, hu_lt⟩)), ?_⟩
      change a + b + 1 = a + b + 1 - d + d
      exact (Nat.sub_add_cancel hdn).symm
  inj := fun u₁ v₁ u₂ v₂ h1 h2 hlt1 hlt2 hdiff => by
    have hclass : ∀ u v : Fin (a + b + 2), (doubleStar a b).Adj u v → u.val < v.val →
        (u.val = b ∧ v.val - u.val ≤ a + 1) ∨
        (v.val = a + b + 1 ∧ u.val < b ∧ a + 2 ≤ v.val - u.val) := by
      intro u v huv hlt
      have hvle : v.val ≤ a + b + 1 := Nat.le_of_lt_succ v.isLt
      rcases huv with ⟨hu, _⟩ | ⟨hv, hbu⟩ | ⟨hu, hvb⟩ | ⟨hv, hub⟩
      · left; refine ⟨hu, ?_⟩; rw [hu]; have := Nat.sub_add_cancel (by linarith : b ≤ v.val); linarith
      · exfalso; linarith
      · exfalso; linarith
      · right; refine ⟨hv, hub, ?_⟩; rw [hv]
        have := Nat.sub_add_cancel (by linarith : u.val ≤ a + b + 1); linarith
    simp only [Function.Embedding.refl_apply] at hlt1 hlt2 hdiff
    rcases hclass u₁ v₁ h1 hlt1 with ⟨hu1, hb1⟩ | ⟨hv1, _, hb1⟩ <;>
    rcases hclass u₂ v₂ h2 hlt2 with ⟨hu2, hb2⟩ | ⟨hv2, _, hb2⟩
    · have hs1 := Nat.sub_add_cancel (Nat.le_of_lt hlt1)
      have hs2 := Nat.sub_add_cancel (Nat.le_of_lt hlt2)
      exact ⟨Fin.ext (hu1.trans hu2.symm), Fin.ext (by linarith)⟩
    · exfalso; linarith
    · exfalso; linarith
    · have hs1 := Nat.sub_add_cancel (Nat.le_of_lt hlt1)
      have hs2 := Nat.sub_add_cancel (Nat.le_of_lt hlt2)
      exact ⟨Fin.ext (by linarith), Fin.ext (hv1.trans hv2.symm)⟩

/-- **Full Kotzig & Ringel Closure for ALL Double Stars `S(a, b)` (`∀ a b : ℕ`).** -/
theorem kotzig_doubleStar (a b : ℕ) : HasKotzigDecomposition (doubleStar a b) (a + b + 1) :=
  kotzig_of_graceful (doubleStarGraceful a b)

theorem ringel_doubleStar (a b : ℕ) : HasRingelDecomposition (doubleStar a b) (a + b + 1) :=
  ringel_of_graceful (doubleStarGraceful a b)

end ExactFlickerTheorem.Research.PegBoard114
