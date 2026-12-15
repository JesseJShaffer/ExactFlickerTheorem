import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

set_option autoImplicit false

/-!
# Peg Board Point #85 — Erdős Problem 1111 (El-Zahar–Erdős $d(3,3) \le 8$)

Unconditional Lean 4.36 proof of `Erdos1111.erdos_1111.variants.three_three` from
`FormalConjectures/ErdosProblems/1111.lean`:

  `theorem erdos_1111.variants.three_three :`
  `    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),`
  `      8 ≤ G.chromaticNumber → G.CliqueFree 3 →`
  `        ∃ A B : Set V, Anticomplete G A B ∧`
  `          3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber`

Proof outline (El-Zahar–Erdős 1985, shortest odd cycle neighborhood 5-coloring):
1. Any graph with no odd closed walk is 2-colorable (via walk-length parity from a chosen
   representative in each connected component). Since `8 ≤ G.chromaticNumber`, `G` is not
   2-colorable and contains a shortest odd closed walk `c : Fin m → V` of odd length `m`.
2. Triangle-freeness (`G.CliqueFree 3`) forces `5 ≤ m`. Setting `A := Set.range c`,
   `N := {v ∉ A | ∃ i, G.Adj v (c i)}`, and `B := (A ∪ N)ᶜ`, we have `Anticomplete G A B` and
   `3 ≤ (G.induce A).chromaticNumber`.
3. If `G.induce B` were 2-colorable, a 5-coloring of `G.induce (A ∪ N)` would yield a 7-coloring
   of `G`, contradicting `8 ≤ χ(G)`. For `m = 5`, the 5 sets `{c (cstep i)} ∪ (N ∩ N_G(c i))`
   are independent by triangle-freeness and cover `A ∪ N`. For odd `m ≥ 7`, shortest-walk
   shortcuts classify `N` into Type 1 (1 neighbor on `A`) and Type 2 (2 neighbors at cycle
   distance 2) and constrain cycle distances across all 6 edge classes, matching an explicit
   uniform 5-coloring factored through the 5-class index map `cls m`.
-/

namespace Erdos1111

/-- Two sets `A` and `B` of vertices of `G` are *anticomplete* if they are disjoint and `G` has
no edge between `A` and `B`. -/
def Anticomplete {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

section ElZaharErdos

private def cstep {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, hm⟩

private lemma cstep_val {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (cstep hm i).val = if i.val + 1 < m then i.val + 1 else 0 := by unfold cstep; split_ifs <;> rfl

private lemma cstep_val_mod {m : ℕ} (hm : 0 < m) (i : Fin m) : (cstep hm i).val = (i.val + 1) % m := by
  rw [cstep_val]; split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have heq : i.val + 1 = m := Nat.le_antisymm (Nat.succ_le_of_lt i.isLt) (Nat.le_of_not_lt h)
    rw [heq, Nat.mod_self]

private def fdist {m : ℕ} (a b : Fin m) : ℕ :=
  if a.val ≤ b.val then b.val - a.val else m + b.val - a.val

private lemma fdist_lt {m : ℕ} (a b : Fin m) : fdist a b < m := by
  unfold fdist; split_ifs with h
  · exact Nat.lt_of_le_of_lt (Nat.sub_le b.val a.val) b.isLt
  · exact Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_of_lt a.isLt) (Nat.le_add_right m b.val))
      (by rw [Nat.add_comm m b.val]; exact Nat.add_lt_add_right (Nat.lt_of_not_ge h) m)

private lemma fdist_eq_zero_iff {m : ℕ} (a b : Fin m) : fdist a b = 0 ↔ a = b := by
  unfold fdist; split_ifs with h
  · exact ⟨fun h0 => Fin.ext (Nat.le_antisymm h (Nat.sub_eq_zero_iff_le.mp h0)), fun hab => hab ▸ Nat.sub_self _⟩
  · exact ⟨fun h0 => False.elim (Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp h0)
      (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right m b.val))), fun hab => False.elim (h (hab ▸ Nat.le_refl _))⟩

private lemma fdist_add_symm {m : ℕ} {a b : Fin m} (hne : a ≠ b) : fdist a b + fdist b a = m := by
  have haux : ∀ x y : Fin m, x.val < y.val → (y.val - x.val) + (m + x.val - y.val) = m := fun x y hxy => by
    rw [← Nat.add_sub_assoc (Nat.le_trans (Nat.le_of_lt y.isLt) (Nat.le_add_right m x.val)),
      Nat.add_comm m x.val, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hxy), Nat.add_sub_cancel_left]
  unfold fdist
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · simp only [Nat.le_of_lt hlt, Nat.not_le_of_gt hlt, ↓reduceIte]; exact haux a b hlt
  · simp only [Nat.le_of_lt hgt, Nat.not_le_of_gt hgt, ↓reduceIte]; rw [Nat.add_comm]; exact haux b a hgt

private lemma add_fdist_mod {m : ℕ} (a b : Fin m) : (a.val + fdist a b) % m = b.val := by
  unfold fdist; split_ifs with h
  · rw [Nat.add_sub_of_le h, Nat.mod_eq_of_lt b.isLt]
  · rw [Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt a.isLt) (Nat.le_add_right m b.val)),
      Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]

private lemma fdist_of_add_mod {m : ℕ} {a b : Fin m} {d : ℕ} (hd : d < m)
    (hmod : (a.val + d) % m = b.val) : fdist a b = d := by
  unfold fdist
  by_cases hlt : a.val + d < m
  · have hb : b.val = a.val + d := by rw [← hmod, Nat.mod_eq_of_lt hlt]
    split_ifs with hle
    · rw [hb, Nat.add_sub_cancel_left]
    · exact False.elim (hle (hb ▸ Nat.le_add_right a.val d))
  · have hge : m ≤ a.val + d := Nat.le_of_not_lt hlt
    have hb : b.val = a.val + d - m := by
      rw [← hmod]; conv_lhs => rw [(Nat.add_sub_of_le hge).symm]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add a.isLt hd))]
    have hblt : b.val < a.val := hb ▸ Nat.sub_lt_left_of_lt_add hge
      (by rw [Nat.add_comm m a.val]; exact Nat.add_lt_add_left hd a.val)
    split_ifs with hle
    · exact False.elim (Nat.not_le_of_gt hblt hle)
    · rw [hb, Nat.add_sub_of_le hge, Nat.add_sub_cancel_left]

private lemma fdist_add {m : ℕ} {a b c : Fin m} {d₁ d₂ : ℕ}
    (h1 : fdist a b = d₁) (h2 : fdist b c = d₂) (hsum : d₁ + d₂ < m) : fdist a c = d₁ + d₂ :=
  fdist_of_add_mod hsum (by
    rw [← Nat.add_assoc, ← Nat.mod_add_mod, ← h1, add_fdist_mod, ← h2, add_fdist_mod])

private lemma fdist_step_right {m : ℕ} (hm : 1 < m) (a : Fin m) :
    fdist a (cstep (Nat.lt_trans Nat.zero_lt_one hm) a) = 1 :=
  fdist_of_add_mod hm (cstep_val_mod (Nat.lt_trans Nat.zero_lt_one hm) a).symm

private lemma fdist_cstep_cstep {m : ℕ} (hm : 0 < m) (a b : Fin m) :
    fdist (cstep hm a) (cstep hm b) = fdist a b :=
  fdist_of_add_mod (fdist_lt a b)
    (by rw [cstep_val_mod, cstep_val_mod, Nat.mod_add_mod, Nat.add_right_comm, ← Nat.mod_add_mod, add_fdist_mod])

private lemma fdist_eq_right_inj {m : ℕ} {a b₁ b₂ : Fin m} (h : fdist a b₁ = fdist a b₂) : b₁ = b₂ :=
  Fin.ext (by rw [← add_fdist_mod a b₁, ← add_fdist_mod a b₂, h])

private lemma fdist_eq_left_inj {m : ℕ} {a₁ a₂ b : Fin m} (h : fdist a₁ b = fdist a₂ b) : a₁ = a₂ := by
  by_cases h1 : a₁ = b
  · subst h1; exact ((fdist_eq_zero_iff a₂ a₁).mp (by rw [← h, fdist_eq_zero_iff])).symm
  · have h2 : a₂ ≠ b := fun heq => h1 ((fdist_eq_zero_iff a₁ b).mp (by rw [h, heq, fdist_eq_zero_iff]))
    have h1s := fdist_add_symm h1; rw [h] at h1s
    exact fdist_eq_right_inj (Nat.add_left_cancel (h1s.trans (fdist_add_symm h2).symm))

private def Near {m : ℕ} (k : ℕ) (a b : Fin m) : Prop :=
  fdist a b = k ∨ fdist b a = k

private def IsOddWalk {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ hm : 0 < m, m % 2 = 1 ∧ ∃ c : Fin m → V, ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))

private lemma mod_two_cases (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by simp)
  match h : n % 2, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

private lemma even_add_cancel {a b : ℕ} (h : (a + b) % 2 = 0) : a % 2 = b % 2 := by
  rcases mod_two_cases a with ha | ha <;> rcases mod_two_cases b with hb | hb
  · exact ha.trans hb.symm
  · rw [Nat.add_mod, ha, hb] at h; cases h
  · rw [Nat.add_mod, ha, hb] at h; cases h
  · exact ha.trans hb.symm

private lemma odd_walk_of_walk {V : Type*} {G : SimpleGraph V} {v : V} (w : G.Walk v v)
    (hodd : w.length % 2 = 1) : IsOddWalk G w.length := by
  have hm : 0 < w.length := Nat.pos_of_ne_zero fun h => by rw [h] at hodd; cases hodd
  refine ⟨hm, hodd, fun i => w.getVert i.val, fun i => ?_⟩
  dsimp only; rw [cstep_val]
  split_ifs with hlt
  · exact w.adj_getVert_succ i.isLt
  · have heq : i.val + 1 = w.length := Nat.le_antisymm (Nat.succ_le_of_lt i.isLt) (Nat.le_of_not_lt hlt)
    have hadj : G.Adj (w.getVert i.val) (w.getVert (i.val + 1)) := w.adj_getVert_succ i.isLt
    rw [heq, w.getVert_length] at hadj; rw [w.getVert_zero]; exact hadj

private lemma exists_odd_walk_of_not_colorable_two {V : Type*} {G : SimpleGraph V}
    (hnc : ¬ G.Colorable 2) : ∃ m : ℕ, IsOddWalk G m := by
  by_contra hno
  have heven : ∀ (v : V) (w : G.Walk v v), w.length % 2 = 0 := fun v w => by
    rcases mod_two_cases w.length with h0 | h1
    · exact h0
    · exact False.elim (hno ⟨w.length, odd_walk_of_walk w h1⟩)
  have hpar_eq : ∀ {r₁ r₂ u v : V}, r₁ = r₂ → G.Adj u v →
      ∀ (wu : G.Walk r₁ u) (wv : G.Walk r₂ v), wu.length % 2 ≠ wv.length % 2 := by
    rintro r _ u v rfl huv wu wv hsame
    have hcl := heven r ((wu.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil)).append wv.reverse)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil,
      SimpleGraph.Walk.length_reverse] at hcl
    have h1 := even_add_cancel hcl
    rw [← hsame] at h1
    rcases mod_two_cases wu.length with h0 | h0 <;> rw [Nat.add_mod, h0] at h1 <;> cases h1
  let rep : G.ConnectedComponent → V := fun comp => comp.exists_rep.choose
  have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v :=
    fun v => SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).exists_rep.choose_spec
  let colFun : V → Fin 2 := fun v => ⟨(hreach v).some.length % 2, Nat.mod_lt _ (by simp)⟩
  refine hnc ⟨SimpleGraph.Coloring.mk colFun fun {u v} huv hsame => ?_⟩
  have hrep : rep (G.connectedComponentMk u) = rep (G.connectedComponentMk v) :=
    congrArg rep (SimpleGraph.ConnectedComponent.sound huv.reachable)
  exact hpar_eq hrep huv (hreach u).some (hreach v).some (congrArg Fin.val hsame)

private lemma three_le_chromaticNumber_of_not_colorable_two {V : Type*} {G : SimpleGraph V}
    (hnc : ¬ G.Colorable 2) : 3 ≤ G.chromaticNumber := by
  change ((3 : ℕ) : ℕ∞) ≤ G.chromaticNumber
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro k hk
  by_contra hlt
  exact hnc (hk.mono (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)))

private lemma not_colorable_two_of_odd_walk {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 0 < m) (hodd : m % 2 = 1) (c : Fin m → V)
    (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))) :
    ¬ (G.induce (Set.range c)).Colorable 2 := by
  rintro ⟨col⟩
  let idx : ℕ → Fin m := fun k => ⟨k % m, Nat.mod_lt k hm⟩
  let c0 : ℕ := (col ⟨c ⟨0, hm⟩, ⟨⟨0, hm⟩, rfl⟩⟩).val
  have hstep_par : ∀ k : ℕ, (col ⟨c (idx k), ⟨idx k, rfl⟩⟩).val = (c0 + k) % 2 := by
    intro k; induction k with
    | zero =>
      change c0 = (c0 + 0) % 2
      rw [Nat.add_zero, Nat.mod_eq_of_lt (col ⟨c ⟨0, hm⟩, ⟨⟨0, hm⟩, rfl⟩⟩).isLt]
    | succ k ih =>
      have hidx : idx (k + 1) = cstep hm (idx k) :=
        Fin.ext (by rw [cstep_val_mod]; exact (Nat.mod_add_mod k m 1).symm)
      have hadj : (G.induce (Set.range c)).Adj ⟨c (idx k), ⟨idx k, rfl⟩⟩ ⟨c (idx (k + 1)), ⟨idx (k + 1), rfl⟩⟩ :=
        show G.Adj (c (idx k)) (c (idx (k + 1))) by rw [hidx]; exact hc (idx k)
      have hne : (col ⟨c (idx k), ⟨idx k, rfl⟩⟩).val ≠ (col ⟨c (idx (k + 1)), ⟨idx (k + 1), rfl⟩⟩).val :=
        fun h => col.valid hadj (Fin.ext h)
      have hnext : (col ⟨c (idx (k + 1)), ⟨idx (k + 1), rfl⟩⟩).val = ((col ⟨c (idx k), ⟨idx k, rfl⟩⟩).val + 1) % 2 := by
        match ha : (col ⟨c (idx k), ⟨idx k, rfl⟩⟩).val, hb : (col ⟨c (idx (k + 1)), ⟨idx (k + 1), rfl⟩⟩).val,
              (col ⟨c (idx k), ⟨idx k, rfl⟩⟩).isLt, (col ⟨c (idx (k + 1)), ⟨idx (k + 1), rfl⟩⟩).isLt with
        | 0, 0, _, _ | 1, 1, _, _ => exact False.elim (hne (ha.trans hb.symm))
        | 0, 1, _, _ | 1, 0, _, _ => rfl
      rw [hnext, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hm0 := hstep_par m
  have hsub : (⟨c (idx m), ⟨idx m, rfl⟩⟩ : ↑(Set.range c)) = ⟨c ⟨0, hm⟩, ⟨⟨0, hm⟩, rfl⟩⟩ :=
    Subtype.ext (congrArg c (Fin.ext (Nat.mod_self m)))
  have hleft : (col ⟨c (idx m), ⟨idx m, rfl⟩⟩).val = c0 := congrArg (fun x => (col x).val) hsub
  rw [hleft] at hm0; have hc0lt : c0 < 2 := (col ⟨c ⟨0, hm⟩, ⟨⟨0, hm⟩, rfl⟩⟩).isLt
  match hc0 : c0, hc0lt with
  | 0, _ => rw [Nat.zero_add, hodd] at hm0; cases hm0
  | 1, _ => rw [Nat.add_mod, hodd] at hm0; cases hm0

section ShortestCycle
variable {V : Type*} {G : SimpleGraph V} {m : ℕ}

private lemma walk_along_cycle (hm : 0 < m) (c : Fin m → V)
    (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))) (a : Fin m) :
    ∀ d : ℕ, ∃ w : G.Walk (c a) (c ⟨(a.val + d) % m, Nat.mod_lt _ hm⟩), w.length = d
  | 0 => by
    have heq : (⟨(a.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = a :=
      Fin.ext (show (a.val + 0) % m = a.val by rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
    exact ⟨SimpleGraph.Walk.nil.copy rfl (congrArg c heq.symm), by simp⟩
  | d + 1 => by
    obtain ⟨w, hw⟩ := walk_along_cycle hm c hc a d
    let prev : Fin m := ⟨(a.val + d) % m, Nat.mod_lt _ hm⟩
    let nxt : Fin m := ⟨(a.val + (d + 1)) % m, Nat.mod_lt _ hm⟩
    have hstep : cstep hm prev = nxt :=
      Fin.ext (by rw [cstep_val_mod]; exact (Nat.mod_add_mod (a.val + d) m 1).trans (by rw [Nat.add_assoc]))
    have hadj : G.Adj (c prev) (c nxt) := by rw [← hstep]; exact hc prev
    refine ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), ?_⟩
    rw [SimpleGraph.Walk.length_append, hw, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]

private lemma shortcut_parity_le (hm : 0 < m) (hodd : m % 2 = 1) (c : Fin m → V)
    (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))) (hmin : ∀ k < m, ¬ IsOddWalk G k)
    {a b : Fin m} (hne : a ≠ b) (p : G.Walk (c a) (c b)) :
    (fdist a b ≤ p.length ∧ fdist a b % 2 = p.length % 2) ∨
    (fdist b a ≤ p.length ∧ fdist b a % 2 = p.length % 2) := by
  have hsum : fdist a b + fdist b a = m := fdist_add_symm hne
  have hclose : ∀ x y : Fin m, ∀ q : G.Walk (c x) (c y),
      (q.length + fdist x y) % 2 = 1 → m ≤ q.length + fdist x y := by
    intro x y q hqodd
    obtain ⟨w, hw⟩ := walk_along_cycle hm c hc x (fdist x y)
    let cl : G.Walk (c x) (c x) := q.append (w.copy rfl (congrArg c (Fin.ext (add_fdist_mod x y)))).reverse
    have hlen : cl.length = q.length + fdist x y := by simp [cl, hw]
    by_contra hlt
    exact hmin cl.length (hlen ▸ Nat.lt_of_not_ge hlt) (odd_walk_of_walk cl (hlen ▸ hqodd))
  have hopp : fdist a b % 2 ≠ fdist b a % 2 := fun hsame => by
    have h0 : (fdist a b + fdist b a) % 2 = 0 := by
      rcases mod_two_cases (fdist a b) with h | h <;> rw [Nat.add_mod, ← hsame, h]
    rw [hsum, hodd] at h0; cases h0
  rcases mod_two_cases (p.length + fdist a b) with hev | hod
  · left
    have hpar : fdist a b % 2 = p.length % 2 := (even_add_cancel hev).symm
    have hod' : (p.length + fdist b a) % 2 = 1 := by
      rcases mod_two_cases p.length with hp | hp <;> rcases mod_two_cases (fdist b a) with hb | hb
      · exact False.elim (hopp (hpar.trans (hp.trans hb.symm)))
      · rw [Nat.add_mod, hp, hb]
      · rw [Nat.add_mod, hp, hb]
      · exact False.elim (hopp (hpar.trans (hp.trans hb.symm)))
    have hge : m ≤ p.length + fdist b a := by
      simpa [SimpleGraph.Walk.length_reverse] using hclose b a p.reverse (by rwa [SimpleGraph.Walk.length_reverse])
    exact ⟨Nat.le_of_add_le_add_right (by rw [hsum]; exact hge), hpar⟩
  · right
    have hle : fdist b a ≤ p.length :=
      Nat.le_of_add_le_add_left (by rw [hsum, Nat.add_comm]; exact hclose a b p hod)
    have hpar : fdist b a % 2 = p.length % 2 := by
      rcases mod_two_cases p.length with hp | hp <;> rcases mod_two_cases (fdist a b) with ha | ha <;>
        rcases mod_two_cases (fdist b a) with hb | hb
      · rw [Nat.add_mod, hp, ha] at hod; cases hod
      · rw [Nat.add_mod, hp, ha] at hod; cases hod
      · exact hb.trans hp.symm
      · exact False.elim (hopp (ha.trans hb.symm))
      · exact False.elim (hopp (ha.trans hb.symm))
      · exact hb.trans hp.symm
      · rw [Nat.add_mod, hp, ha] at hod; cases hod
      · rw [Nat.add_mod, hp, ha] at hod; cases hod
    exact ⟨hle, hpar⟩

private lemma odd_walk_len_ge_five (hm : 0 < m) (hodd : m % 2 = 1) (c : Fin m → V)
    (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))) (hcf : G.CliqueFree 3) : 5 ≤ m := by
  have hne1 : m ≠ 1 := by
    intro h1; subst h1
    have hs : cstep hm ⟨0, hm⟩ = ⟨0, hm⟩ := Fin.ext (by rw [cstep_val]; simp)
    exact G.loopless.irrefl _ (hs ▸ hc ⟨0, hm⟩)
  have hne3 : m ≠ 3 := by
    intro h3; subst h3
    have hs : cstep hm ⟨2, by simp⟩ = ⟨0, by simp⟩ := Fin.ext (by rw [cstep_val]; simp)
    classical
    exact hcf {c ⟨0, by simp⟩, c ⟨1, by simp⟩, c ⟨2, by simp⟩}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hc ⟨0, by simp⟩, (hs ▸ hc ⟨2, by simp⟩).symm, hc ⟨1, by simp⟩⟩)
  match m, hodd, hne1, hne3 with
  | 0, h, _, _ | 2, h, _, _ | 4, h, _, _ => cases h
  | 1, _, h1, _ => exact False.elim (h1 rfl)
  | 3, _, _, h3 => exact False.elim (h3 rfl)
  | k + 5, _, _, _ => exact Nat.le_add_left 5 k

private lemma shortest_cycle_injective (hm : 0 < m) (hodd : m % 2 = 1) (c : Fin m → V)
    (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))) (hmin : ∀ k < m, ¬ IsOddWalk G k) :
    Function.Injective c := by
  intro a b hab; by_contra hne
  have h0 := shortcut_parity_le hm hodd c hc hmin hne (SimpleGraph.Walk.nil.copy rfl hab)
  simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil] at h0
  rcases h0 with ⟨hle, _⟩ | ⟨hle, _⟩
  · exact hne ((fdist_eq_zero_iff a b).mp (Nat.eq_zero_of_le_zero hle))
  · exact hne ((fdist_eq_zero_iff b a).mp (Nat.eq_zero_of_le_zero hle)).symm

private lemma shortest_cycle_adj_near1 (hm : 0 < m) (hodd : m % 2 = 1) (c : Fin m → V)
    (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))) (hmin : ∀ k < m, ¬ IsOddWalk G k)
    {a b : Fin m} (hab : G.Adj (c a) (c b)) : Near 1 a b := by
  have hne : a ≠ b := fun h => G.loopless.irrefl _ (h ▸ hab)
  have h1 := shortcut_parity_le hm hodd c hc hmin hne (SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil)
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h1
  rcases h1 with ⟨hle, _⟩ | ⟨hle, _⟩
  · exact Or.inl (Nat.le_antisymm hle (Nat.pos_of_ne_zero fun h0 => hne ((fdist_eq_zero_iff a b).mp h0)))
  · exact Or.inr (Nat.le_antisymm hle (Nat.pos_of_ne_zero fun h0 => hne ((fdist_eq_zero_iff b a).mp h0).symm))

private lemma shortest_cycle_len2_near2 (hm : 0 < m) (hodd : m % 2 = 1) (c : Fin m → V)
    (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))) (hmin : ∀ k < m, ¬ IsOddWalk G k)
    {a b : Fin m} {v : V} (ha : G.Adj (c a) v) (hb : G.Adj v (c b)) : a = b ∨ Near 2 a b := by
  by_cases hne : a = b
  · exact Or.inl hne
  · right
    have h2 := shortcut_parity_le hm hodd c hc hmin hne
      (SimpleGraph.Walk.cons ha (SimpleGraph.Walk.cons hb SimpleGraph.Walk.nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h2
    have haux : ∀ d : ℕ, 0 < d → d ≤ 2 → d % 2 = 0 → d = 2 := fun d hp hl he =>
      match d, hp, hl, he with
      | 0, hp', _, _ => False.elim (Nat.lt_irrefl 0 hp')
      | 1, _, _, he' => by cases he'
      | 2, _, _, _ => rfl
      | k + 3, _, hl', _ => False.elim (Nat.not_lt.mpr hl' (Nat.lt_add_of_pos_left (Nat.succ_pos k)))
    rcases h2 with ⟨hle, hpar⟩ | ⟨hle, hpar⟩
    · exact Or.inl (haux _ (Nat.pos_of_ne_zero fun h0 => hne ((fdist_eq_zero_iff a b).mp h0)) hle hpar)
    · exact Or.inr (haux _ (Nat.pos_of_ne_zero fun h0 => hne ((fdist_eq_zero_iff b a).mp h0).symm) hle hpar)

private lemma shortest_cycle_len3_near13 (hm : 0 < m) (hodd : m % 2 = 1) (hm5 : 5 ≤ m)
    (c : Fin m → V) (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i)))
    (hmin : ∀ k < m, ¬ IsOddWalk G k) {a b : Fin m} {u v : V}
    (ha : G.Adj (c a) u) (huv : G.Adj u v) (hb : G.Adj v (c b)) : Near 1 a b ∨ Near 3 a b := by
  let p : G.Walk (c a) (c b) :=
    SimpleGraph.Walk.cons ha (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hb SimpleGraph.Walk.nil))
  have hne : a ≠ b := fun heq => by
    subst heq; exact hmin p.length (by simpa [p] using Nat.lt_of_lt_of_le (by simp) hm5) (odd_walk_of_walk p (by simp [p]))
  have h3 := shortcut_parity_le hm hodd c hc hmin hne p
  simp only [p, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h3
  have haux : ∀ d : ℕ, d ≤ 3 → d % 2 = 1 → d = 1 ∨ d = 3 := fun d hl ho =>
    match d, hl, ho with
    | 0, _, ho' | 2, _, ho' => by cases ho'
    | 1, _, _ => Or.inl rfl
    | 3, _, _ => Or.inr rfl
    | k + 4, hl', _ => False.elim (Nat.not_lt.mpr hl' (Nat.lt_add_of_pos_left (Nat.succ_pos k)))
  rcases h3 with ⟨hle, hpar⟩ | ⟨hle, hpar⟩
  · exact (haux _ hle hpar).imp Or.inl Or.inl
  · exact (haux _ hle hpar).imp Or.inr Or.inr

end ShortestCycle

private lemma colorable_five_case5 {V : Type*} {G : SimpleGraph V}
    (c : Fin 5 → V) (hc : ∀ i : Fin 5, G.Adj (c i) (c (cstep (by simp) i)))
    (hcf : G.CliqueFree 3) :
    (G.induce (Set.range c ∪ {v : V | v ∉ Set.range c ∧ ∃ i : Fin 5, G.Adj v (c i)})).Colorable 5 := by
  let A : Set V := Set.range c
  let N : Set V := {v : V | v ∉ A ∧ ∃ i : Fin 5, G.Adj v (c i)}
  let S : Fin 5 → Set V := fun i => {v : V | v = c (cstep (by simp) i) ∨ (v ∈ N ∧ G.Adj v (c i))}
  have hcover : ∀ v ∈ A ∪ N, ∃ i : Fin 5, v ∈ S i := by
    intro v hv
    rcases hv with ⟨k, rfl⟩ | hvN
    · let i : Fin 5 := ⟨(k.val + 4) % 5, Nat.mod_lt _ (by simp)⟩
      refine ⟨i, Or.inl (congrArg c (Fin.ext ?_))⟩
      rw [cstep_val_mod]
      show k.val = ((k.val + 4) % 5 + 1) % 5
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · rcases hvN.2 with ⟨i, hi⟩
      exact ⟨i, Or.inr ⟨hvN, hi⟩⟩
  have hindep : ∀ (i : Fin 5) {u v : V}, u ∈ S i → v ∈ S i → ¬ G.Adj u v := by
    intro i u v hu hv huv
    classical
    rcases hu with rfl | ⟨_, hui⟩ <;> rcases hv with rfl | ⟨_, hvi⟩
    · exact G.loopless.irrefl _ huv
    · exact hcf {c i, c (cstep (by simp) i), v}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hc i, hvi.symm, huv⟩)
    · exact hcf {c i, u, c (cstep (by simp) i)}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hui.symm, hc i, huv⟩)
    · exact hcf {c i, u, v}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hui.symm, hvi.symm, huv⟩)
  refine ⟨SimpleGraph.Coloring.mk (fun x => (hcover x.1 x.2).choose) fun {x y} hxy hcol => ?_⟩
  exact hindep _ (hcover x.1 x.2).choose_spec (hcol ▸ (hcover y.1 y.2).choose_spec) hxy

private def cls (m : ℕ) (i : Fin m) : Fin 5 :=
  if i.val = m - 1 then ⟨4, by simp⟩
  else if i.val = m - 2 then ⟨3, by simp⟩
  else if i.val = m - 3 then ⟨2, by simp⟩
  else ⟨i.val % 2, Nat.lt_trans (Nat.mod_lt _ (by simp)) (by simp)⟩

private def colC_of : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨0, by simp⟩ | ⟨1, _⟩ => ⟨1, by simp⟩ | ⟨2, _⟩ => ⟨0, by simp⟩
  | ⟨3, _⟩ => ⟨1, by simp⟩ | ⟨4, _⟩ => ⟨2, by simp⟩

private def colT1_of : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨1, by simp⟩ | ⟨1, _⟩ => ⟨0, by simp⟩ | ⟨2, _⟩ => ⟨2, by simp⟩
  | ⟨3, _⟩ => ⟨3, by simp⟩ | ⟨4, _⟩ => ⟨4, by simp⟩

private def colT2_of : Fin 5 → Fin 5
  | ⟨0, _⟩ => ⟨0, by simp⟩ | ⟨1, _⟩ => ⟨1, by simp⟩ | ⟨2, _⟩ => ⟨0, by simp⟩
  | ⟨3, _⟩ => ⟨4, by simp⟩ | ⟨4, _⟩ => ⟨3, by simp⟩

private def Adj5 (x y : Fin 5) : Prop :=
  (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨
  (x.val = 1 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 1) ∨
  (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2) ∨
  (x.val = 3 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 3) ∨
  (x.val = 4 ∧ y.val = 0) ∨ (x.val = 0 ∧ y.val = 4)

private lemma adj5_symm {x y : Fin 5} (h : Adj5 x y) : Adj5 y x := by
  unfold Adj5 at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

private lemma sub_ne_of_lt {m a b : ℕ} (hab : a < b) (hbm : b ≤ m) : m - b ≠ m - a := by
  intro heq
  have h1 : (m - b) + b = m := Nat.sub_add_cancel hbm
  have h2 : (m - a) + a = m := Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hab) hbm)
  rw [heq] at h1
  exact Nat.ne_of_lt hab (Nat.add_left_cancel (h2.trans h1.symm))

private lemma sub_add_one_eq {m k : ℕ} (hk : k + 1 ≤ m) : m - (k + 1) + 1 = m - k :=
  Nat.add_right_cancel (m := k) (by
    rw [Nat.add_assoc, Nat.add_comm 1 k, Nat.sub_add_cancel hk,
      Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ k) hk)])

private lemma sub_parity_odd {m k : ℕ} (hodd : m % 2 = 1) (hk : k ≤ m) :
    (m - k) % 2 = (1 + k) % 2 := by
  have hsum : (m - k) + k = m := Nat.sub_add_cancel hk
  rcases mod_two_cases (m - k) with h0 | h1 <;> rcases mod_two_cases k with k0 | k1
  · exfalso; have : ((m - k) + k) % 2 = 0 := by rw [Nat.add_mod, h0, k0]
    rw [hsum, hodd] at this; cases this
  · rw [h0, Nat.add_mod, k1]
  · rw [h1, Nat.add_mod, k0]
  · exfalso; have : ((m - k) + k) % 2 = 0 := by rw [Nat.add_mod, h1, k1]
    rw [hsum, hodd] at this; cases this

private lemma cls_val_eq_four {m : ℕ} {i : Fin m} (h : i.val = m - 1) : (cls m i).val = 4 := by
  unfold cls; simp only [h, ↓reduceIte]

private lemma cls_val_eq_three {m : ℕ} (hm7 : 7 ≤ m) {i : Fin m} (h : i.val = m - 2) :
    (cls m i).val = 3 := by
  have h1 : m - 2 ≠ m - 1 := sub_ne_of_lt (by simp) (Nat.le_trans (by simp) hm7)
  unfold cls; simp only [h, h1, ↓reduceIte]

private lemma cls_val_eq_two {m : ℕ} (hm7 : 7 ≤ m) {i : Fin m} (h : i.val = m - 3) :
    (cls m i).val = 2 := by
  have h1 : m - 3 ≠ m - 1 := sub_ne_of_lt (by simp) (Nat.le_trans (by simp) hm7)
  have h2 : m - 3 ≠ m - 2 := sub_ne_of_lt (by simp) (Nat.le_trans (by simp) hm7)
  unfold cls; simp only [h, h1, h2, ↓reduceIte]

private lemma cls_val_of_lt {m : ℕ} {i : Fin m} (h : i.val < m - 3) :
    (cls m i).val = i.val % 2 := by
  have h1 : i.val ≠ m - 1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.sub_le_sub_left (by simp) m))
  have h2 : i.val ≠ m - 2 := Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.sub_le_sub_left (by simp) m))
  have h3 : i.val ≠ m - 3 := Nat.ne_of_lt h
  unfold cls; simp only [h1, h2, h3, ↓reduceIte]

private lemma fdist_eq_imp_lt_or_wrap {m k : ℕ} {a b : Fin m} (h : fdist a b = k) :
    (a.val + k = b.val) ∨ (b.val < k ∧ m ≤ a.val + k ∧ a.val + k = m + b.val) := by
  unfold fdist at h
  split_ifs at h with hle
  · exact Or.inl (by rw [← h, Nat.add_sub_of_le hle])
  · right
    have hale : a.val ≤ m + b.val := Nat.le_trans (Nat.le_of_lt a.isLt) (Nat.le_add_right m b.val)
    have hsum : a.val + k = m + b.val := by rw [← h, Nat.add_sub_of_le hale]
    have hbk : b.val < k := Nat.lt_of_add_lt_add_left (hsum ▸ Nat.add_lt_add_right a.isLt b.val)
    exact ⟨hbk, hsum ▸ Nat.le_add_right m b.val, hsum⟩

private lemma lt_sub_three_of_ne {m x : ℕ} (hx : x < m)
    (h1 : x ≠ m - 1) (h2 : x ≠ m - 2) (h3 : x ≠ m - 3) : x < m - 3 := by
  have hl1 : x < m - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hx) h1
  have hl2 : x < m - 2 := Nat.lt_of_le_of_ne
    (by rw [(Nat.sub_sub m 1 1).symm]; exact Nat.le_sub_one_of_lt hl1) h2
  exact Nat.lt_of_le_of_ne
    (by rw [(Nat.sub_sub m 2 1).symm]; exact Nat.le_sub_one_of_lt hl2) h3

private lemma cls_adj5_of_fdist1 {m : ℕ} (hodd : m % 2 = 1) (hm7 : 7 ≤ m) {a b : Fin m}
    (h : fdist a b = 1) : Adj5 (cls m a) (cls m b) := by
  unfold Adj5
  rcases fdist_eq_imp_lt_or_wrap h with hab | ⟨hb1, hge, _⟩
  · by_cases hb4 : b.val = m - 1
    · have ha3 : a.val = m - 2 :=
        Nat.add_right_cancel (hab.trans (hb4.trans (sub_add_one_eq (Nat.le_trans (by simp) hm7)).symm))
      simp [cls_val_eq_three hm7 ha3, cls_val_eq_four hb4]
    · by_cases hb3 : b.val = m - 2
      · have ha2 : a.val = m - 3 :=
          Nat.add_right_cancel (hab.trans (hb3.trans (sub_add_one_eq (Nat.le_trans (by simp) hm7)).symm))
        simp [cls_val_eq_two hm7 ha2, cls_val_eq_three hm7 hb3]
      · by_cases hb2 : b.val = m - 3
        · have ha4 : a.val = m - 4 :=
            Nat.add_right_cancel (hab.trans (hb2.trans (sub_add_one_eq (Nat.le_trans (by simp) hm7)).symm))
          have halt : a.val < m - 3 := by
            rw [ha4, ← sub_add_one_eq (Nat.le_trans (by simp : 4 ≤ 7) hm7)]
            exact Nat.lt_succ_self _
          have hapar : a.val % 2 = 1 := by rw [ha4, sub_parity_odd hodd (Nat.le_trans (by simp) hm7)]
          simp [cls_val_of_lt halt, hapar, cls_val_eq_two hm7 hb2]
        · have hblt : b.val < m - 3 := lt_sub_three_of_ne b.isLt hb4 hb3 hb2
          have halt : a.val < m - 3 := Nat.lt_trans (hab ▸ Nat.lt_succ_self a.val) hblt
          rw [cls_val_of_lt halt, cls_val_of_lt hblt, ← hab]
          rcases mod_two_cases a.val with hp | hp <;> simp [Nat.add_mod, hp]
  · have hb0 : b.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb1)
    have ha4 : a.val = m - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt a.isLt) (Nat.sub_le_of_le_add hge)
    have h0lt : b.val < m - 3 := by
      rw [hb0]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by simp) hm7)
    simp [cls_val_eq_four ha4, cls_val_of_lt h0lt, hb0]

private lemma cls_adj5_of_near1 {m : ℕ} (hodd : m % 2 = 1) (hm7 : 7 ≤ m) {a b : Fin m}
    (h : Near 1 a b) : Adj5 (cls m a) (cls m b) :=
  h.elim (cls_adj5_of_fdist1 hodd hm7) (fun h1 => adj5_symm (cls_adj5_of_fdist1 hodd hm7 h1))

private lemma col_ne_of_adj5 {x y : Fin 5} (h : Adj5 x y) :
    colC_of x ≠ colC_of y ∧ colT2_of x ≠ colT2_of y ∧ colC_of x ≠ colT2_of y := by
  rcases x with ⟨xv, hx⟩; rcases y with ⟨yv, hy⟩
  unfold Adj5 at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨fun e => (by cases congrArg Fin.val e),
           fun e => (by cases congrArg Fin.val e),
           fun e => (by cases congrArg Fin.val e)⟩

private lemma colC_ne_colT1 (x : Fin 5) : colC_of x ≠ colT1_of x := by
  rcases x with ⟨xv, hx⟩
  match xv, hx with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => intro h; cases congrArg Fin.val h

private lemma colT1_of_injective : Function.Injective colT1_of := by
  intro x y h
  rcases x with ⟨xv, hx⟩; rcases y with ⟨yv, hy⟩
  match xv, yv, hx, hy with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ | 4, 4, _, _ => rfl
  | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 0, 4, _, _
  | 1, 0, _, _ | 1, 2, _, _ | 1, 3, _, _ | 1, 4, _, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 3, _, _ | 2, 4, _, _
  | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ | 3, 4, _, _
  | 4, 0, _, _ | 4, 1, _, _ | 4, 2, _, _ | 4, 3, _, _ => cases congrArg Fin.val h

private lemma cls_spec {m : ℕ} (i : Fin m) :
    ((cls m i).val = 4 → i.val = m - 1) ∧ ((cls m i).val = 3 → i.val = m - 2) ∧
    ((cls m i).val = 2 → i.val = m - 3) ∧
    ((cls m i).val < 2 → i.val < m - 3 ∧ (cls m i).val = i.val % 2) := by
  unfold cls
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => h1, fun h => (by cases h), fun h => (by cases h), fun h => absurd h (by simp)⟩
  · exact ⟨fun h => (by cases h), fun _ => h2, fun h => (by cases h), fun h => absurd h (by simp)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h), fun _ => h3, fun h => absurd h (by simp)⟩
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => ⟨lt_sub_three_of_ne i.isLt h1 h2 h3, rfl⟩⟩
    · change i.val % 2 = 4 at h; have := Nat.mod_lt i.val (by simp : 0 < 2); rw [h] at this; exact absurd this (by simp)
    · change i.val % 2 = 3 at h; have := Nat.mod_lt i.val (by simp : 0 < 2); rw [h] at this; exact absurd this (by simp)
    · change i.val % 2 = 2 at h; have := Nat.mod_lt i.val (by simp : 0 < 2); rw [h] at this; exact absurd this (by simp)

private lemma colT1_ne_of_near13 {m : ℕ} {a b : Fin m}
    (h : Near 1 a b ∨ Near 3 a b) : colT1_of (cls m a) ≠ colT1_of (cls m b) := by
  intro heq
  have hcls : cls m a = cls m b := colT1_of_injective heq
  have hne : a ≠ b := by
    intro hab; subst hab
    rcases h with (h1 | h1) | (h1 | h1) <;> rw [(fdist_eq_zero_iff a a).mpr rfl] at h1 <;> cases h1
  have hspA := cls_spec a
  have hspB := cls_spec b
  have hv : (cls m a).val = (cls m b).val := congrArg Fin.val hcls
  match hc : (cls m a).val, (cls m a).isLt with
  | 4, _ => exact hne (Fin.ext ((hspA.1 hc).trans (hspB.1 (hv ▸ hc)).symm))
  | 3, _ => exact hne (Fin.ext ((hspA.2.1 hc).trans (hspB.2.1 (hv ▸ hc)).symm))
  | 2, _ => exact hne (Fin.ext ((hspA.2.2.1 hc).trans (hspB.2.2.1 (hv ▸ hc)).symm))
  | 0, _ | 1, _ =>
    have hlt2 : (cls m a).val < 2 := by rw [hc]; simp
    obtain ⟨halt, hapar⟩ := hspA.2.2.2 hlt2
    obtain ⟨hblt, hbpar⟩ := hspB.2.2.2 (hv ▸ hlt2)
    have hpeq : a.val % 2 = b.val % 2 := hapar.symm.trans (hv.trans hbpar)
    have hcheck : ∀ {x y : Fin m} {k : ℕ}, x.val < m - 3 → k ≤ 3 → k % 2 = 1 →
        fdist x y = k → x.val % 2 ≠ y.val % 2 := by
      intro x y k hx hk hko hf hsame
      rcases fdist_eq_imp_lt_or_wrap hf with hadd | ⟨_, hge, _⟩
      · rw [← hadd] at hsame
        rcases mod_two_cases x.val with hp | hp <;> rw [Nat.add_mod, hp, hko] at hsame <;> cases hsame
      · exact Nat.not_lt.mpr (Nat.sub_le_of_le_add (Nat.le_trans hge (Nat.add_le_add_left hk x.val))) hx
    rcases h with (h1 | h1) | (h3 | h3)
    · exact hcheck halt (by simp) rfl h1 hpeq
    · exact hcheck hblt (by simp) rfl h1 hpeq.symm
    · exact hcheck halt (by simp) rfl h3 hpeq
    · exact hcheck hblt (by simp) rfl h3 hpeq.symm

private lemma colT1_ne_colT2_of_eq_or_near2 {m : ℕ} (hodd : m % 2 = 1) (hm7 : 7 ≤ m) {a b : Fin m}
    (h : a = b ∨ Near 2 a b) : colT1_of (cls m a) ≠ colT2_of (cls m b) := by
  intro heq
  have hspA := cls_spec a; have hspB := cls_spec b
  have hpar_same : ∀ {x y : Fin m}, x.val < m - 2 → y.val < m - 2 → (x = y ∨ Near 2 x y) → x.val % 2 = y.val % 2 := by
    intro x y hx hy hxy
    rcases hxy with rfl | h2 | h2
    · rfl
    · exact (fdist_eq_imp_lt_or_wrap h2).elim (fun ha => by rw [← ha, Nat.add_mod_right])
        (fun ⟨_, hge, _⟩ => False.elim (Nat.not_lt.mpr (Nat.sub_le_of_le_add hge) hx))
    · exact (fdist_eq_imp_lt_or_wrap h2).elim (fun ha => by rw [← ha, Nat.add_mod_right])
        (fun ⟨_, hge, _⟩ => False.elim (Nat.not_lt.mpr (Nat.sub_le_of_le_add hge) hy))
  have hnot_adj34 : ∀ {x y : Fin m}, x.val = m - 2 → y.val = m - 1 → ¬ (x = y ∨ Near 2 x y) := by
    intro x y hx hy hbad
    have hfx : fdist x y = 1 := fdist_of_add_mod (Nat.lt_of_lt_of_le (by simp) hm7)
      (by rw [hx, sub_add_one_eq (Nat.le_trans (by simp) hm7), ← hy, Nat.mod_eq_of_lt y.isLt])
    have hne : x ≠ y := fun hxy => sub_ne_of_lt (by simp : 1 < 2) (Nat.le_trans (by simp) hm7)
      (hx.symm.trans ((congrArg Fin.val hxy).trans hy))
    have hsum := fdist_add_symm hne
    rcases hbad with rfl | h2 | h2
    · exact hne rfl
    · rw [hfx] at h2; cases h2
    · rw [hfx, h2] at hsum; exact Nat.not_lt.mpr (hsum ▸ hm7) (by simp)
  have hlt32 : m - 3 < m - 2 := by rw [← sub_add_one_eq (Nat.le_trans (by simp : 3 ≤ 7) hm7)]; exact Nat.lt_succ_self _
  rcases hca : cls m a with ⟨av, ha⟩; rcases hcb : cls m b with ⟨bv, hb⟩
  rw [hca, hcb] at heq
  match av, bv, ha, hb with
  | 0, 1, _, _ | 1, 0, _, _ =>
    obtain ⟨halt, hapar⟩ := hspA.2.2.2 (by rw [hca]; simp); obtain ⟨hblt, hbpar⟩ := hspB.2.2.2 (by rw [hcb]; simp)
    have hp := hpar_same (Nat.lt_trans halt hlt32) (Nat.lt_trans hblt hlt32) h
    rw [hca] at hapar; rw [hcb] at hbpar; rw [← hapar, ← hbpar] at hp; cases hp
  | 1, 2, _, _ =>
    obtain ⟨halt, hapar⟩ := hspA.2.2.2 (by rw [hca]; simp); have hb3 : b.val = m - 3 := hspB.2.2.1 (by rw [hcb])
    have hp := hpar_same (Nat.lt_trans halt hlt32) (hb3 ▸ hlt32) h
    rw [hca] at hapar; rw [← hapar, hb3, sub_parity_odd hodd (Nat.le_trans (by simp) hm7)] at hp; cases hp
  | 3, 4, _, _ => exact hnot_adj34 (hspA.2.1 (by rw [hca])) (hspB.1 (by rw [hcb])) h
  | 4, 3, _, _ => exact hnot_adj34 (hspB.2.1 (by rw [hcb])) (hspA.1 (by rw [hca])) (h.imp Eq.symm Or.symm)
  | 0, 0, _, _ | 0, 2, _, _ | 0, 3, _, _ | 0, 4, _, _ | 1, 1, _, _ | 1, 3, _, _ | 1, 4, _, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ | 2, 3, _, _ | 2, 4, _, _ | 3, 0, _, _ | 3, 1, _, _
  | 3, 2, _, _ | 3, 3, _, _ | 4, 0, _, _ | 4, 1, _, _ | 4, 2, _, _ | 4, 4, _, _ => cases congrArg Fin.val heq

private lemma colorable_five_case_ge7 {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 0 < m) (hodd : m % 2 = 1) (hm7 : 7 ≤ m) (c : Fin m → V)
    (hc : ∀ i : Fin m, G.Adj (c i) (c (cstep hm i))) (hmin : ∀ k < m, ¬ IsOddWalk G k) :
    (G.induce (Set.range c ∪ {v : V | v ∉ Set.range c ∧ ∃ i : Fin m, G.Adj v (c i)})).Colorable 5 := by
  have hm1 : 1 < m := Nat.lt_of_lt_of_le (by simp) hm7
  have hm5 : 5 ≤ m := Nat.le_trans (by simp) hm7
  have hcinj : Function.Injective c := shortest_cycle_injective hm hodd c hc hmin
  let A : Set V := Set.range c
  let N : Set V := {v : V | v ∉ A ∧ ∃ i : Fin m, G.Adj v (c i)}
  let IsT2At : V → Fin m → Prop := fun v j =>
    v ∈ N ∧ ∃ a b : Fin m, G.Adj v (c a) ∧ G.Adj v (c b) ∧ fdist a j = 1 ∧ fdist j b = 1
  have hT2_only : ∀ {v : V} {j x : Fin m}, IsT2At v j → G.Adj v (c x) → Near 1 x j := by
    intro v j x ⟨_, a, b, hva, hvb, haj, hjb⟩ hvx
    have hab : fdist a b = 2 := fdist_add haj hjb (Nat.lt_of_lt_of_le (by simp) hm7)
    by_cases hxa : x = a
    · exact Or.inl (hxa ▸ haj)
    · by_cases hxb : x = b
      · exact Or.inr (hxb ▸ hjb)
      · exfalso
        have hax := (shortest_cycle_len2_near2 hm hodd c hc hmin hva.symm hvx).resolve_left (Ne.symm hxa)
        have hbx := (shortest_cycle_len2_near2 hm hodd c hc hmin hvb.symm hvx).resolve_left (Ne.symm hxb)
        have hxa2 : fdist x a = 2 := hax.elim (fun h1 => False.elim (hxb (fdist_eq_right_inj (h1.trans hab.symm)))) id
        have hbx2 : fdist b x = 2 := hbx.elim id (fun h2 => False.elim (hxa (fdist_eq_left_inj (h2.trans hab.symm))))
        have hax4 : fdist a x = 4 := fdist_add hab hbx2 (Nat.lt_of_lt_of_le (by simp) hm7)
        have hsum := fdist_add_symm (Ne.symm hxa)
        rw [hax4, hxa2] at hsum; exact Nat.not_lt.mpr (hsum ▸ hm7) (by simp)
  have hT2_uniq : ∀ {v : V} {j₁ j₂ : Fin m}, IsT2At v j₁ → IsT2At v j₂ → j₁ = j₂ := by
    intro v j₁ j₂ ⟨_, a₁, b₁, ha₁, hb₁, haj₁, hjb₁⟩ h2
    rcases hT2_only h2 ha₁ with ha2 | ha2
    · exact fdist_eq_right_inj (haj₁.trans ha2.symm)
    · rcases hT2_only h2 hb₁ with hb2 | hb2
      · exfalso
        have hab : fdist a₁ b₁ = 2 := fdist_add haj₁ hjb₁ (Nat.lt_of_lt_of_le (by simp) hm7)
        have hba : fdist b₁ a₁ = 2 := fdist_add hb2 ha2 (Nat.lt_of_lt_of_le (by simp) hm7)
        have hne : a₁ ≠ b₁ := fun heq => by subst heq; rw [(fdist_eq_zero_iff a₁ a₁).mpr rfl] at hab; cases hab
        have hsum := fdist_add_symm hne; rw [hab, hba] at hsum
        exact Nat.not_lt.mpr (hsum ▸ hm7) (by simp)
      · exact fdist_eq_left_inj (hjb₁.trans hb2.symm)
  have hT1_uniq : ∀ {v : V} {a b : Fin m}, v ∈ N → (¬ ∃ j, IsT2At v j) →
      G.Adj v (c a) → G.Adj v (c b) → a = b := by
    intro v a b hvN hnot2 hva hvb
    by_contra hne
    have hmid : ∀ {x y : Fin m}, G.Adj v (c x) → G.Adj v (c y) → fdist x y = 2 → ∃ j, IsT2At v j := by
      intro x y hvx hvy hxy
      let j : Fin m := cstep hm x
      have hjy : fdist j y = 1 := fdist_of_add_mod hm1 (by
        rw [cstep_val_mod, Nat.mod_add_mod, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, ← hxy, add_fdist_mod])
      exact ⟨j, hvN, x, y, hvx, hvy, fdist_step_right hm1 x, hjy⟩
    rcases (shortest_cycle_len2_near2 hm hodd c hc hmin hva.symm hvb).resolve_left hne with h2 | h2
    · exact hnot2 (hmid hva hvb h2)
    · exact hnot2 (hmid hvb hva h2)
  have hnot5_near13 : ∀ {x y : Fin m}, fdist x y = 5 → ¬ (Near 1 x y ∨ Near 3 x y) := by
    intro x y h5 hbad
    have hne : x ≠ y := fun heq => by subst heq; rw [(fdist_eq_zero_iff x x).mpr rfl] at h5; cases h5
    have hsum := fdist_add_symm hne; rw [h5] at hsum
    rcases hbad with (h1 | h1) | (h3 | h3)
    · rw [h5] at h1; cases h1
    · rw [h1] at hsum; exact Nat.not_lt.mpr (hsum ▸ hm7) (by simp)
    · rw [h5] at h3; cases h3
    · rw [h3] at hsum; rw [← hsum] at hodd; cases hodd
  have hT2_T2_near1 : ∀ {u v : V} {i j : Fin m},
      IsT2At u i → IsT2At v j → G.Adj u v → Near 1 i j := by
    intro u v i j ⟨_, a₁, b₁, ha₁, hb₁, hai, hib⟩ ⟨_, a₂, b₂, ha₂, hb₂, haj, hjb⟩ huv
    have hb1eq : b₁ = cstep hm i := fdist_eq_right_inj (hib.trans (fdist_step_right hm1 i).symm)
    have hb2eq : b₂ = cstep hm j := fdist_eq_right_inj (hjb.trans (fdist_step_right hm1 j).symm)
    have h13 : Near 1 i j ∨ Near 3 i j := by
      have h13b := shortest_cycle_len3_near13 hm hodd hm5 c hc hmin hb₁.symm huv hb₂
      rw [hb1eq, hb2eq] at h13b
      unfold Near at h13b ⊢
      rwa [fdist_cstep_cstep, fdist_cstep_cstep] at h13b
    rcases h13 with h1 | h3
    · exact h1
    · exfalso
      rcases h3 with hij | hji
      · exact hnot5_near13
          (fdist_add (fdist_add hai hij (Nat.lt_of_lt_of_le (by simp) hm7)) hjb (Nat.lt_of_lt_of_le (by simp) hm7))
          (shortest_cycle_len3_near13 hm hodd hm5 c hc hmin ha₁.symm huv hb₂)
      · exact hnot5_near13
          (fdist_add (fdist_add haj hji (Nat.lt_of_lt_of_le (by simp) hm7)) hib (Nat.lt_of_lt_of_le (by simp) hm7))
          (shortest_cycle_len3_near13 hm hodd hm5 c hc hmin ha₂.symm huv.symm hb₁)
  have hT1_T2_near02 : ∀ {u v : V} {i j : Fin m},
      G.Adj u (c i) → IsT2At v j → G.Adj u v → i = j ∨ Near 2 i j := by
    intro u v i j hui ⟨_, a, b, hva, hvb, haj, hjb⟩ huv
    rcases shortest_cycle_len3_near13 hm hodd hm5 c hc hmin hui.symm huv hva with (h1 | h1) | (h3 | h3)
    · exact Or.inr (Or.inl (fdist_add h1 haj (Nat.lt_of_lt_of_le (by simp) hm7)))
    · exact Or.inl (fdist_eq_right_inj (h1.trans haj.symm))
    · exfalso
      exact hnot5_near13
        (fdist_add (fdist_add h3 haj (Nat.lt_of_lt_of_le (by simp) hm7)) hjb (Nat.lt_of_lt_of_le (by simp) hm7))
        (shortest_cycle_len3_near13 hm hodd hm5 c hc hmin hui.symm huv hvb)
    · right; right
      apply fdist_of_add_mod (Nat.lt_of_lt_of_le (by simp) hm7)
      have hjeq : j = cstep hm a := fdist_eq_right_inj (haj.trans (fdist_step_right hm1 a).symm)
      rw [hjeq, cstep_val_mod, Nat.mod_add_mod, Nat.add_assoc, show (1 : ℕ) + 2 = 3 from rfl, ← h3, add_fdist_mod]
  classical
  let colFun : ↑(A ∪ N) → Fin 5 := fun x =>
    if hxA : x.1 ∈ A then colC_of (cls m hxA.choose)
    else if hx2 : ∃ j : Fin m, IsT2At x.1 j then colT2_of (cls m hx2.choose)
    else colT1_of (cls m (x.2.resolve_left hxA).2.choose)
  have hcol_A : ∀ (x : ↑(A ∪ N)) (i : Fin m), x.1 = c i → colFun x = colC_of (cls m i) := fun x i hxi => by
    have hxA : x.1 ∈ A := ⟨i, hxi.symm⟩
    simp only [colFun, hxA, ↓reduceDIte]; rw [hcinj (hxA.choose_spec.trans hxi)]
  have hcol_T2 : ∀ (x : ↑(A ∪ N)) (j : Fin m), IsT2At x.1 j → colFun x = colT2_of (cls m j) := fun x j hj => by
    have hx2 : ∃ j', IsT2At x.1 j' := ⟨j, hj⟩
    simp only [colFun, hj.1.1, hx2, ↓reduceDIte]; rw [hT2_uniq hx2.choose_spec hj]
  have hcol_T1 : ∀ (x : ↑(A ∪ N)) (i : Fin m), x.1 ∈ N → (¬ ∃ j, IsT2At x.1 j) → G.Adj x.1 (c i) →
      colFun x = colT1_of (cls m i) := fun x i hxN hnot2 hxi => by
    simp only [colFun, hxN.1, hnot2, ↓reduceDIte]
    rw [hT1_uniq hxN hnot2 (x.2.resolve_left hxN.1).2.choose_spec hxi]
  have hAN : ∀ (x y : ↑(A ∪ N)), x.1 ∈ A → y.1 ∈ N → G.Adj x.1 y.1 → colFun x ≠ colFun y := by
    intro x y ⟨i, hi⟩ hyN hxyG
    rw [hcol_A x i hi.symm]
    by_cases hy2 : ∃ j, IsT2At y.1 j
    · rcases hy2 with ⟨j, hj⟩; rw [hcol_T2 y j hj]
      exact (col_ne_of_adj5 (cls_adj5_of_near1 hodd hm7 (hT2_only hj (hi ▸ hxyG.symm)))).2.2
    · rw [hcol_T1 y i hyN hy2 (hi ▸ hxyG.symm)]; exact colC_ne_colT1 (cls m i)
  refine ⟨SimpleGraph.Coloring.mk colFun fun {x y} hxy => ?_⟩
  have hxyG : G.Adj x.1 y.1 := hxy
  by_cases hxA : x.1 ∈ A <;> by_cases hyA : y.1 ∈ A
  · rcases hxA with ⟨i, hi⟩; rcases hyA with ⟨j, hj⟩
    rw [hcol_A x i hi.symm, hcol_A y j hj.symm]
    exact (col_ne_of_adj5 (cls_adj5_of_near1 hodd hm7 (shortest_cycle_adj_near1 hm hodd c hc hmin (hi ▸ hj ▸ hxyG)))).1
  · exact hAN x y hxA (y.2.resolve_left hyA) hxyG
  · exact (hAN y x hyA (x.2.resolve_left hxA) hxyG.symm).symm
  · have hxN := x.2.resolve_left hxA; have hyN := y.2.resolve_left hyA
    by_cases hx2 : ∃ i, IsT2At x.1 i <;> by_cases hy2 : ∃ j, IsT2At y.1 j
    · rcases hx2 with ⟨i, hi⟩; rcases hy2 with ⟨j, hj⟩
      rw [hcol_T2 x i hi, hcol_T2 y j hj]
      exact (col_ne_of_adj5 (cls_adj5_of_near1 hodd hm7 (hT2_T2_near1 hi hj hxyG))).2.1
    · rcases hx2 with ⟨i, hi⟩; rcases hyN.2 with ⟨j, hj⟩
      rw [hcol_T2 x i hi, hcol_T1 y j hyN hy2 hj]
      exact (colT1_ne_colT2_of_eq_or_near2 hodd hm7 (hT1_T2_near02 hj hi hxyG.symm)).symm
    · rcases hxN.2 with ⟨i, hi⟩; rcases hy2 with ⟨j, hj⟩
      rw [hcol_T1 x i hxN hx2 hi, hcol_T2 y j hj]
      exact colT1_ne_colT2_of_eq_or_near2 hodd hm7 (hT1_T2_near02 hi hj hxyG)
    · rcases hxN.2 with ⟨i, hi⟩; rcases hyN.2 with ⟨j, hj⟩
      rw [hcol_T1 x i hxN hx2 hi, hcol_T1 y j hyN hy2 hj]
      exact colT1_ne_of_near13 (shortest_cycle_len3_near13 hm hodd hm5 c hc hmin hi.symm hxyG hj)

private lemma colorable_add_compl {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : ℕ}
    (h1 : (G.induce S).Colorable a) (h2 : (G.induce Sᶜ).Colorable b) :
    G.Colorable (a + b) := by
  classical
  rcases h1 with ⟨c1⟩; rcases h2 with ⟨c2⟩
  let col : V → Fin (a + b) := fun v =>
    if hv : v ∈ S then
      ⟨(c1 ⟨v, hv⟩).val, Nat.lt_of_lt_of_le (c1 ⟨v, hv⟩).isLt (Nat.le_add_right a b)⟩
    else
      ⟨a + (c2 ⟨v, hv⟩).val, Nat.add_lt_add_left (c2 ⟨v, hv⟩).isLt a⟩
  refine ⟨SimpleGraph.Coloring.mk col fun {u v} huv heq => ?_⟩
  have hval : (col u).val = (col v).val := congrArg Fin.val heq
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [col, hu, hv, ↓reduceDIte] at hval
    exact c1.valid (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) (Fin.ext hval)
  · simp only [col, hu, hv, ↓reduceDIte] at hval
    exact Nat.not_lt.mpr (Nat.le_add_right a _) (hval ▸ (c1 ⟨u, hu⟩).isLt)
  · simp only [col, hu, hv, ↓reduceDIte] at hval
    exact Nat.not_lt.mpr (Nat.le_add_right a _) (hval.symm ▸ (c1 ⟨v, hv⟩).isLt)
  · simp only [col, hu, hv, ↓reduceDIte] at hval
    exact c2.valid (show (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) (Fin.ext (Nat.add_left_cancel hval))

end ElZaharErdos

/--
El-Zahar and Erdős [ElEr85] proved $d(3,3)\leq 8$.
-/
theorem erdos_1111.variants.three_three :
    ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      8 ≤ G.chromaticNumber → G.CliqueFree 3 →
        ∃ A B : Set V, Anticomplete G A B ∧
          3 ≤ (G.induce A).chromaticNumber ∧ 3 ≤ (G.induce B).chromaticNumber := by
  intro V _ G hχ hcf
  have hnot7 : ¬ G.Colorable 7 := fun h7 =>
    absurd (Nat.cast_le.mp (le_trans hχ h7.chromaticNumber_le)) (by simp)
  have hnot2 : ¬ G.Colorable 2 := fun h2 => hnot7 (h2.mono (by simp))
  have hex : ∃ m : ℕ, IsOddWalk G m := exists_odd_walk_of_not_colorable_two hnot2
  classical
  have hmin0 : ∀ k < Nat.find hex, ¬ IsOddWalk G k := fun k hk => Nat.find_min hex hk
  have hspec0 : IsOddWalk G (Nat.find hex) := Nat.find_spec hex
  generalize Nat.find hex = m at hmin0 hspec0
  rcases hspec0 with ⟨hm, hodd, c, hc⟩
  have hm5 : 5 ≤ m := odd_walk_len_ge_five hm hodd c hc hcf
  let A : Set V := Set.range c
  let N : Set V := {v : V | v ∉ A ∧ ∃ i : Fin m, G.Adj v (c i)}
  let B : Set V := (A ∪ N)ᶜ
  have hanti : Anticomplete G A B :=
    ⟨Set.disjoint_left.mpr fun _ ha haB => haB (Or.inl ha),
      fun _ ⟨i, hi⟩ b hb hadj => by
        by_cases hbA : b ∈ A
        · exact hb (Or.inl hbA)
        · exact hb (Or.inr ⟨hbA, i, hi ▸ hadj.symm⟩)⟩
  have hχA : 3 ≤ (G.induce A).chromaticNumber :=
    three_le_chromaticNumber_of_not_colorable_two (not_colorable_two_of_odd_walk hm hodd c hc)
  have hcol5 : (G.induce (A ∪ N)).Colorable 5 := by
    by_cases h5 : m = 5
    · subst h5; exact colorable_five_case5 c hc hcf
    · have hm7 : 7 ≤ m := by
        have hgt5 : 5 < m := Nat.lt_of_le_of_ne hm5 (Ne.symm h5)
        have hne6 : m ≠ 6 := fun h6 => by rw [h6] at hodd; cases hodd
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hgt5) (Ne.symm hne6))
      exact colorable_five_case_ge7 hm hodd hm7 c hc hmin0
  have hnotB2 : ¬ (G.induce B).Colorable 2 := fun hB2 => hnot7 (colorable_add_compl hcol5 hB2)
  exact ⟨A, B, hanti, hχA, three_le_chromaticNumber_of_not_colorable_two hnotB2⟩

end Erdos1111
