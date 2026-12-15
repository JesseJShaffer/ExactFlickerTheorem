import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board #110 — Burning Number Conjecture: Exact Paths, Cycles, Traceable & Diameter-2 Closures

Upstream open target: `FormalConjectures/Paper/BurningNumberConjecture.lean`
(Bonato–Janssen–Roshanbin Burning Number Conjecture, **OPEN**: every connected graph on `n`
vertices has `burningNumber G ≤ ⌈√n⌉`).

This module is 100% pure discrete (`ℕ` / `Finset` / `SimpleGraph`, zero `ℝ` / `ℂ` imports) using
the exact pure-`ℕ` ceiling square root `ceilSqrt n` (`ceilSqrt n ≤ k ↔ n ≤ k ^ 2`):

1. **Structural monotonicity & invariance**: spanning-subgraph monotonicity (`G ≤ H → b(H) ≤ b(G)`),
   homomorphism transfer from spanning subgraphs, graph-isomorphism invariance (`G ≃g H → b(G) = b(H)`),
   and universal radius bound (`∀ v, dist u v ≤ r → b(G) ≤ r + 1`).
2. **Exact Burning Number of EVERY Path `P_n` (`burningNumber_pathGraph`)**:
   proves `burningNumber (pathGraph n) = ceilSqrt n` for all `n ≥ 1`, formalizing the unclaimed
   `burning_number_conjecture.variants.path` sharpness theorem in pure `ℕ`.
3. **Exact Burning Number of EVERY Cycle `C_n` (`burningNumber_cycleGraph`)**:
   proves `burningNumber (cycleGraph n) = ceilSqrt n` for all `n ≥ 2`.
4. **Full Closure for ALL Traceable / Hamiltonian-Path Graphs (`burning_conjecture_of_traceable`)**:
   every finite graph admitting a Hamiltonian path satisfies `burningNumber G ≤ ceilSqrt |V|`.
5. **Full Closure for ALL Small (`|V| ≤ 4`) & Diameter-`≤ 2` Connected Graphs**
   (`burning_conjecture_of_card_le_four`, `burning_conjecture_of_diam_le_two`).

**Status:** Global Burning Number Conjecture for arbitrary connected graphs remains **OPEN**.
-/

namespace ExactFlickerTheorem.Research.PegBoard110

open SimpleGraph Finset

/-! ## Section 1: Exact Upstream Definitions & Pure-`ℕ` Ceiling Square Root -/

def IsBurningSequence {V : Type*} (G : SimpleGraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  ∀ v, ∃ i, G.Reachable (x i) v ∧ G.dist (x i) v + (i : ℕ) < k

noncomputable def burningNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ x : Fin k → V, IsBurningSequence G x}

def ceilSqrt (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.sqrt (n - 1) + 1

theorem ceilSqrt_zero : ceilSqrt 0 = 0 := rfl

theorem ceilSqrt_le_iff {n k : ℕ} : ceilSqrt n ≤ k ↔ n ≤ k ^ 2 := by
  unfold ceilSqrt
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    have hpos : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hpos
    constructor
    · intro hle
      have h2 : n - 1 < k ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_of_succ_le hle)
      linarith
    · intro hsq
      have hlt : n - 1 < k ^ 2 := by linarith
      exact Nat.succ_le_of_lt (Nat.sqrt_lt'.mpr hlt)

theorem le_ceilSqrt_sq (n : ℕ) : n ≤ (ceilSqrt n) ^ 2 :=
  ceilSqrt_le_iff.mp (le_refl _)

theorem ceilSqrt_sub_one_sq_lt {n : ℕ} (hn : 1 ≤ n) : (ceilSqrt n - 1) ^ 2 < n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  unfold ceilSqrt
  simp only [hn0, ↓reduceIte, Nat.add_sub_cancel, sq]
  have hle : Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n - 1 := Nat.sqrt_le (n - 1)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  linarith

theorem burningNumber_le_of_seq {V : Type*} {G : SimpleGraph V} {k : ℕ} {x : Fin k → V}
    (hx : IsBurningSequence G x) : burningNumber G ≤ k :=
  Nat.sInf_le ⟨x, hx⟩

theorem one_le_burningNumber {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (h : {k | ∃ x : Fin k → V, IsBurningSequence G x}.Nonempty) :
    1 ≤ burningNumber G := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rcases Nat.sInf_eq_zero.mp h0 with ⟨x, hx⟩ | he
  · obtain ⟨i, -⟩ := hx (Classical.arbitrary V)
    exact i.elim0
  · rw [he] at h; exact Set.not_nonempty_empty h

theorem burningNumber_exists_seq {V : Type*} {G : SimpleGraph V}
    (h : {k | ∃ x : Fin k → V, IsBurningSequence G x}.Nonempty) :
    ∃ x : Fin (burningNumber G) → V, IsBurningSequence G x :=
  Nat.sInf_mem h

/-! ## Section 2: Monotonicity, Homomorphism Transfer, Isomorphism & Radius Bounds -/

private def homOfLe {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) : G →g H where
  toFun := id
  map_rel' := @hle

theorem dist_le_of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u v : V} (hr : G.Reachable u v) :
    H.dist (f u) (f v) ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  let hmap := p.map f
  exact le_trans (H.dist_le hmap) (by rw [Walk.length_map, hp])

theorem burningNumber_le_of_surjective_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hsurj : Function.Surjective f)
    (hne : {k | ∃ x : Fin k → V, IsBurningSequence G x}.Nonempty) :
    burningNumber H ≤ burningNumber G := by
  obtain ⟨x, hx⟩ := burningNumber_exists_seq hne
  refine burningNumber_le_of_seq (x := fun i => f (x i)) fun w => ?_
  obtain ⟨v, rfl⟩ := hsurj w
  obtain ⟨i, hr, hd⟩ := hx v
  exact ⟨i, hr.map f, lt_of_le_of_lt (Nat.add_le_add_right (dist_le_of_hom f hr) _) hd⟩

theorem burningNumber_le_of_le {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H)
    (hne : {k | ∃ x : Fin k → V, IsBurningSequence G x}.Nonempty) :
    burningNumber H ≤ burningNumber G :=
  burningNumber_le_of_surjective_hom (homOfLe hle) Function.surjective_id hne

theorem burningNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H)
    (hneG : {k | ∃ x : Fin k → V, IsBurningSequence G x}.Nonempty) :
    burningNumber G = burningNumber H := by
  have hneH : {k | ∃ x : Fin k → W, IsBurningSequence H x}.Nonempty := by
    obtain ⟨k, x, hx⟩ := hneG
    refine ⟨k, fun i => e (x i), fun w => ?_⟩
    obtain ⟨i, hr, hd⟩ := hx (e.symm w)
    have hr' : H.Reachable (e (x i)) w := by simpa using hr.map e.toHom
    have hd' : H.dist (e (x i)) w ≤ G.dist (x i) (e.symm w) := by
      simpa using dist_le_of_hom e.toHom hr
    exact ⟨i, hr', lt_of_le_of_lt (Nat.add_le_add_right hd' _) hd⟩
  exact le_antisymm
    (burningNumber_le_of_surjective_hom e.symm.toHom e.symm.surjective hneH)
    (burningNumber_le_of_surjective_hom e.toHom e.surjective hneG)

theorem burningNumber_le_of_radius {V : Type*} {G : SimpleGraph V} (u : V) (r : ℕ)
    (hr : ∀ v, G.Reachable u v ∧ G.dist u v ≤ r) :
    burningNumber G ≤ r + 1 := by
  refine burningNumber_le_of_seq (k := r + 1) (x := fun _ => u) fun v => ?_
  refine ⟨⟨0, Nat.zero_lt_succ r⟩, (hr v).1, ?_⟩
  simp only [Nat.add_zero]
  exact Nat.lt_succ_of_le (hr v).2

theorem burningNumber_le_two_of_universal {V : Type*} {G : SimpleGraph V} (u : V)
    (hu : ∀ v, v ≠ u → G.Adj u v) : burningNumber G ≤ 2 := by
  refine burningNumber_le_of_radius u 1 fun v => ?_
  by_cases hvu : v = u
  · subst hvu; exact ⟨Reachable.refl _, by simp⟩
  · let hw : G.Walk u v := Walk.cons (hu v hvu) Walk.nil
    exact ⟨⟨hw⟩, G.dist_le hw⟩

theorem burningNumber_le_three_of_diam_le_two {V : Type*} {G : SimpleGraph V} [Nonempty V]
    (hconn : G.Connected) (hdiam : ∀ u v : V, G.dist u v ≤ 2) : burningNumber G ≤ 3 :=
  burningNumber_le_of_radius (Classical.arbitrary V) 2 fun _ =>
    ⟨hconn _ _, hdiam _ _⟩

/-! ## Section 3: Exact Path Graph Distance, Ball Cap, and `b(P_n) = ⌈√n⌉` -/

private lemma pathGraph_adj_iff {n : ℕ} {i j : Fin n} :
    (pathGraph n).Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp only [pathGraph, hasse_adj, CovBy, Fin.lt_def]
  constructor
  · rintro (⟨hlt, hcov⟩ | ⟨hlt, hcov⟩)
    · left
      by_contra hne
      have hlt2 : i.val + 1 < j.val := Nat.lt_of_le_of_ne hlt hne
      have hmid : i.val + 1 < n := lt_trans hlt2 j.isLt
      exact hcov (c := ⟨i.val + 1, hmid⟩) (Nat.lt_succ_self _) hlt2
    · right
      by_contra hne
      have hlt2 : j.val + 1 < i.val := Nat.lt_of_le_of_ne hlt hne
      have hmid : j.val + 1 < n := lt_trans hlt2 i.isLt
      exact hcov (c := ⟨j.val + 1, hmid⟩) (Nat.lt_succ_self _) hlt2
  · rintro (h | h)
    · left
      refine ⟨by linarith, fun c hc1 hc2 => ?_⟩
      change i.val < c.val at hc1; change c.val < j.val at hc2; linarith
    · right
      refine ⟨by linarith, fun c hc1 hc2 => ?_⟩
      change j.val < c.val at hc1; change c.val < i.val at hc2; linarith

private lemma pathGraph_walk_up {n : ℕ} :
    ∀ (d : ℕ) (a : ℕ) (ha : a + d < n),
      ∃ p : (pathGraph n).Walk ⟨a, lt_of_le_of_lt (Nat.le_add_right _ _) ha⟩ ⟨a + d, ha⟩,
        p.length = d
  | 0, a, ha => ⟨Walk.nil, rfl⟩
  | d + 1, a, ha => by
    have ha' : a + d < n := lt_of_le_of_lt (Nat.le_succ _) ha
    obtain ⟨p, hp⟩ := pathGraph_walk_up d a ha'
    have hadj : (pathGraph n).Adj ⟨a + d, ha'⟩ ⟨a + (d + 1), ha⟩ :=
      pathGraph_adj_iff.mpr (Or.inl rfl)
    refine ⟨p.concat hadj, ?_⟩
    rw [Walk.length_concat, hp]

private lemma pathGraph_dist_le_diff {n : ℕ} (i j : Fin n) :
    (pathGraph n).Reachable i j ∧
      (pathGraph n).dist i j ≤ (i.val - j.val) + (j.val - i.val) := by
  rcases le_total i.val j.val with hij | hji
  · have hadd : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
    have hlt : i.val + (j.val - i.val) < n := by rw [hadd]; exact j.isLt
    obtain ⟨p, hp⟩ := pathGraph_walk_up (j.val - i.val) i.val hlt
    let p' : (pathGraph n).Walk i j := p.copy (Fin.ext rfl) (Fin.ext hadd)
    refine ⟨⟨p'⟩, ?_⟩
    have hd := (pathGraph n).dist_le p'
    rw [Walk.length_copy, hp] at hd; linarith
  · have hadd : j.val + (i.val - j.val) = i.val := Nat.add_sub_of_le hji
    have hlt : j.val + (i.val - j.val) < n := by rw [hadd]; exact i.isLt
    obtain ⟨p, hp⟩ := pathGraph_walk_up (i.val - j.val) j.val hlt
    let p' : (pathGraph n).Walk j i := p.copy (Fin.ext rfl) (Fin.ext hadd)
    refine ⟨⟨p'.reverse⟩, ?_⟩
    have hd := (pathGraph n).dist_le p'.reverse
    rw [Walk.length_reverse, Walk.length_copy, hp] at hd; linarith

private lemma pathGraph_diff_le_walk_length {n : ℕ} {i j : Fin n} (p : (pathGraph n).Walk i j) :
    i.val ≤ j.val + p.length ∧ j.val ≤ i.val + p.length := by
  induction p with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @cons u v w hadj p ih =>
    simp only [Walk.length_cons]
    rcases pathGraph_adj_iff.mp hadj with h | h <;> exact ⟨by linarith, by linarith⟩

private lemma pathGraph_diff_le_dist {n : ℕ} (i j : Fin n) :
    i.val ≤ j.val + (pathGraph n).dist i j ∧ j.val ≤ i.val + (pathGraph n).dist i j := by
  obtain ⟨p, hp⟩ := (pathGraph_dist_le_diff i j).1.exists_walk_length_eq_dist
  rw [← hp]; exact pathGraph_diff_le_walk_length p

private lemma sum_odd_range (k : ℕ) : ∑ i ∈ Finset.range k, (2 * i + 1) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_odd_fin_rev (k : ℕ) :
    ∑ i : Fin k, (2 * (k - 1 - (i : ℕ)) + 1) = k ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * (k - 1 - i) + 1) k]
  have hrev :
      ∑ i ∈ Finset.range k, (2 * (k - 1 - i) + 1) = ∑ r ∈ Finset.range k, (2 * r + 1) := by
    refine Finset.sum_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      have hpos : 0 < k := lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.mp hi)
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.zero_lt_one))
    · intro i₁ hi₁ i₂ hi₂ heq
      have hadd : (k - 1 - i₁) + i₁ = (k - 1 - i₂) + i₂ := by
        rw [Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi₁)),
            Nat.sub_add_cancel (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi₂))]
      rw [heq] at hadd; exact Nat.add_left_cancel hadd
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      have hpos : 0 < k := lt_of_le_of_lt (Nat.zero_le r) hr'
      exact ⟨k - 1 - r,
        Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.zero_lt_one)),
        Nat.sub_sub_self (Nat.le_sub_one_of_lt hr')⟩
  rw [hrev, sum_odd_range]

private lemma pathGraph_ball_cover {n : ℕ} (c : Fin n) (r : ℕ) :
    ∃ S : Finset (Fin n), S.card ≤ 2 * r + 1 ∧
      ∀ v : Fin n, (pathGraph n).Reachable c v → (pathGraph n).dist c v ≤ r → v ∈ S := by
  let B : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun v =>
    c.val ≤ v.val + r ∧ v.val ≤ c.val + r
  refine ⟨B, ?_, fun v _ hdist => ?_⟩
  · let f : Fin n → ℕ := fun v => v.val + r - c.val
    have hinj : Set.InjOn f ↑B := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only [f] at heq
      have hle1 : c.val ≤ v₁.val + r := (Finset.mem_filter.mp hv₁).2.1
      have hle2 : c.val ≤ v₂.val + r := (Finset.mem_filter.mp hv₂).2.1
      have hadd : (v₁.val + r - c.val) + c.val = (v₂.val + r - c.val) + c.val := by rw [heq]
      rw [Nat.sub_add_cancel hle1, Nat.sub_add_cancel hle2] at hadd
      exact Fin.ext (Nat.add_right_cancel hadd)
    have hsub : B.image f ⊆ Finset.range (2 * r + 1) := by
      intro m hm
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hm
      rcases (Finset.mem_filter.mp hv).2 with ⟨hcv, hvc⟩
      refine Finset.mem_range.mpr ?_
      have : (v.val + r - c.val) + c.val < (2 * r + 1) + c.val := by
        rw [Nat.sub_add_cancel hcv]; linarith
      exact Nat.lt_of_add_lt_add_right this
    calc B.card = (B.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 * r + 1)).card := Finset.card_le_card hsub
      _ = 2 * r + 1 := Finset.card_range _
  · have hd := pathGraph_diff_le_dist c v
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by linarith, by linarith⟩

/-- Universal burning lower bound for any graph whose distance balls have covers of size `≤ 2r + 1`. -/
theorem card_le_sq_of_ball_cover {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hball : ∀ (c : V) (r : ℕ), ∃ S : Finset V, S.card ≤ 2 * r + 1 ∧
      ∀ v, G.Reachable c v → G.dist c v ≤ r → v ∈ S)
    {k : ℕ} {x : Fin k → V} (hx : IsBurningSequence G x) :
    Fintype.card V ≤ k ^ 2 := by
  have hcov : ∀ i : Fin k, ∃ S : Finset V, S.card ≤ 2 * (k - 1 - (i : ℕ)) + 1 ∧
      ∀ v, G.Reachable (x i) v → G.dist (x i) v ≤ k - 1 - (i : ℕ) → v ∈ S :=
    fun i => hball (x i) (k - 1 - (i : ℕ))
  choose S hScard hSmem using hcov
  have huniv : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion S := by
    intro v _
    obtain ⟨i, hr, hd⟩ := hx v
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hSmem i v hr ?_⟩
    exact Nat.le_sub_of_add_le (Nat.le_sub_one_of_lt hd)
  calc Fintype.card V
      = (Finset.univ : Finset V).card := rfl
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card huniv
    _ ≤ ∑ i : Fin k, (S i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin k, (2 * (k - 1 - (i : ℕ)) + 1) := Finset.sum_le_sum fun i _ => hScard i
    _ = k ^ 2 := sum_odd_fin_rev k

theorem pathGraph_isBurningSequence_of_le_sq {n k : ℕ} (hn : 1 ≤ n) (hle : n ≤ k ^ 2) :
    ∃ x : Fin k → Fin n, IsBurningSequence (pathGraph n) x := by
  let x : Fin k → Fin n := fun i =>
    ⟨min (n - 1) ((k - 1 - (i : ℕ)) ^ 2 + (k - 1 - (i : ℕ))),
     lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hn Nat.zero_lt_one)⟩
  refine ⟨x, fun v => ?_⟩
  set r := Nat.sqrt v.val
  have hr_sq : r ^ 2 ≤ v.val := by rw [sq]; exact Nat.sqrt_le v.val
  have hv_lt_succ : v.val < (r + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt v.val
  have hr_lt_k : r < k := by
    by_contra hge
    have hk2 : k ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    have hvlt : v.val < n := v.isLt
    linarith
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le r) hr_lt_k
  let i : Fin k := ⟨k - 1 - r, lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hkpos Nat.zero_lt_one)⟩
  have hri : k - 1 - (i : ℕ) = r := Nat.sub_sub_self (Nat.le_sub_one_of_lt hr_lt_k)
  refine ⟨i, (pathGraph_dist_le_diff (x i) v).1, ?_⟩
  have hd_le := (pathGraph_dist_le_diff (x i) v).2
  have hxv : (x i).val = min (n - 1) (r ^ 2 + r) := by simp only [x, hri]
  have hdiff_le : ((x i).val - v.val) + (v.val - (x i).val) ≤ r := by
    rw [hxv]
    by_cases hmin : n - 1 ≤ r ^ 2 + r
    · rw [Nat.min_eq_left hmin]
      have hvle : v.val ≤ n - 1 := Nat.le_sub_one_of_lt v.isLt
      rw [Nat.sub_eq_zero_of_le hvle, add_zero]
      have : (n - 1 - v.val) + v.val ≤ r + v.val := by rw [Nat.sub_add_cancel hvle]; linarith
      exact Nat.le_of_add_le_add_right this
    · rw [Nat.min_eq_right (Nat.le_of_not_le hmin)]
      rcases le_total (r ^ 2 + r) v.val with h1 | h2
      · rw [Nat.sub_eq_zero_of_le h1, zero_add]
        have : (v.val - (r ^ 2 + r)) + (r ^ 2 + r) ≤ r + (r ^ 2 + r) := by
          rw [Nat.sub_add_cancel h1]
          have hring : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
          linarith
        exact Nat.le_of_add_le_add_right this
      · rw [Nat.sub_eq_zero_of_le h2, add_zero]
        have : (r ^ 2 + r - v.val) + v.val ≤ r + v.val := by rw [Nat.sub_add_cancel h2]; linarith
        exact Nat.le_of_add_le_add_right this
  have hdist_r : (pathGraph n).dist (x i) v ≤ r := le_trans hd_le hdiff_le
  have hsum : r + (i : ℕ) = k - 1 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt hr_lt_k)
  exact lt_of_le_of_lt (by linarith : (pathGraph n).dist (x i) v + (i : ℕ) ≤ k - 1)
    (Nat.sub_lt hkpos Nat.zero_lt_one)

/-- **Exact Burning Number of EVERY Path `P_n`** (`burning_number_conjecture.variants.path` in pure `ℕ`):
for every `n ≥ 1`, `burningNumber (pathGraph n) = ceilSqrt n`. -/
theorem burningNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    burningNumber (pathGraph n) = ceilSqrt n := by
  obtain ⟨x0, hx0⟩ := pathGraph_isBurningSequence_of_le_sq hn (le_ceilSqrt_sq n)
  have hupper : burningNumber (pathGraph n) ≤ ceilSqrt n := burningNumber_le_of_seq hx0
  have hlower : ceilSqrt n ≤ burningNumber (pathGraph n) := by
    rw [ceilSqrt_le_iff]
    obtain ⟨x, hx⟩ := burningNumber_exists_seq ⟨ceilSqrt n, x0, hx0⟩
    simpa [Fintype.card_fin] using card_le_sq_of_ball_cover pathGraph_ball_cover hx
  exact le_antisymm hupper hlower

/-! ## Section 4: Exact Burning Number of EVERY Cycle `C_n` (`n ≥ 2`) -/

private def finAddStep {m : ℕ} (c : Fin (m + 2)) : ℕ → Fin (m + 2)
  | 0 => c
  | d + 1 => finAddStep c d + 1

private def finSubStep {m : ℕ} (c : Fin (m + 2)) : ℕ → Fin (m + 2)
  | 0 => c
  | d + 1 => finSubStep c d - 1

private lemma finAddStep_succ_left {m : ℕ} (c : Fin (m + 2)) (d : ℕ) :
    finAddStep (c + 1) d = finAddStep c (d + 1) := by
  induction d with
  | zero => rfl
  | succ d' ih => simp only [finAddStep, ih]

private lemma finSubStep_succ_left {m : ℕ} (c : Fin (m + 2)) (d : ℕ) :
    finSubStep (c - 1) d = finSubStep c (d + 1) := by
  induction d with
  | zero => rfl
  | succ d' ih => simp only [finSubStep, ih]

private lemma finAddStep_sub_one {m : ℕ} (c : Fin (m + 2)) (d : ℕ) :
    finAddStep (c - 1) (d + 1) = finAddStep c d := by
  rw [← finAddStep_succ_left, sub_add_cancel]

private lemma finSubStep_add_one {m : ℕ} (c : Fin (m + 2)) (d : ℕ) :
    finSubStep (c + 1) (d + 1) = finSubStep c d := by
  rw [← finSubStep_succ_left, add_sub_cancel_right]

private lemma fin_add_one_eq_of_val {m : ℕ} {i j : Fin (m + 2)} (h : i.val + 1 = j.val) :
    j - i = 1 := by
  have h1 : i + 1 = j := by
    apply Fin.ext
    change (i.val + 1 % (m + 2)) % (m + 2) = j.val
    rw [Nat.mod_eq_of_lt (by linarith : 1 < m + 2), h, Nat.mod_eq_of_lt j.isLt]
  rw [← h1, add_sub_cancel_left]

private lemma pathGraph_le_cycleGraph {n : ℕ} (hn : 2 ≤ n) : pathGraph n ≤ cycleGraph n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  intro i j hadj
  rw [cycleGraph_adj]
  rcases pathGraph_adj_iff.mp hadj with h | h
  · exact Or.inr (fin_add_one_eq_of_val h)
  · exact Or.inl (fin_add_one_eq_of_val h)

private lemma cycleGraph_walk_endpoints {m : ℕ} {c v : Fin (m + 2)}
    (p : (cycleGraph (m + 2)).Walk c v) :
    ∃ d : ℕ, d ≤ p.length ∧ (v = finAddStep c d ∨ v = finSubStep c d) := by
  induction p with
  | nil => exact ⟨0, le_refl 0, Or.inl rfl⟩
  | @cons u w z hadj p ih =>
    rcases ih with ⟨d, hd, hpos | hneg⟩
    · rcases cycleGraph_adj.mp hadj with h1 | h2
      · have hw : w = u - 1 := by rw [← h1, sub_sub_cancel]
        cases d with
        | zero => exact ⟨1, by simp [Walk.length_cons], Or.inr (by rw [hpos, finAddStep, hw]; rfl)⟩
        | succ d' =>
          exact ⟨d', by simp only [Walk.length_cons]; linarith,
            Or.inl (by rw [hpos, hw, finAddStep_sub_one])⟩
      · have hw : w = u + 1 := by rw [← h2, add_sub_cancel]
        exact ⟨d + 1, by simp only [Walk.length_cons]; linarith,
          Or.inl (by rw [hpos, hw, finAddStep_succ_left])⟩
    · rcases cycleGraph_adj.mp hadj with h1 | h2
      · have hw : w = u - 1 := by rw [← h1, sub_sub_cancel]
        exact ⟨d + 1, by simp only [Walk.length_cons]; linarith,
          Or.inr (by rw [hneg, hw, finSubStep_succ_left])⟩
      · have hw : w = u + 1 := by rw [← h2, add_sub_cancel]
        cases d with
        | zero => exact ⟨1, by simp [Walk.length_cons], Or.inl (by rw [hneg, finSubStep, hw]; rfl)⟩
        | succ d' =>
          exact ⟨d', by simp only [Walk.length_cons]; linarith,
            Or.inr (by rw [hneg, hw, finSubStep_add_one])⟩

private lemma cycleGraph_ball_cover {m : ℕ} (c : Fin (m + 2)) (r : ℕ) :
    ∃ S : Finset (Fin (m + 2)), S.card ≤ 2 * r + 1 ∧
      ∀ v : Fin (m + 2), (cycleGraph (m + 2)).Reachable c v →
        (cycleGraph (m + 2)).dist c v ≤ r → v ∈ S := by
  let S : Finset (Fin (m + 2)) :=
    (Finset.range (r + 1)).image (finAddStep c) ∪
    (Finset.range r).image (fun d => finSubStep c (d + 1))
  refine ⟨S, ?_, fun v hr hdist => ?_⟩
  · calc S.card
        ≤ ((Finset.range (r + 1)).image (finAddStep c)).card +
          ((Finset.range r).image (fun d => finSubStep c (d + 1))).card := Finset.card_union_le _ _
      _ ≤ (Finset.range (r + 1)).card + (Finset.range r).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * r + 1 := by simp only [Finset.card_range]; ring
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    obtain ⟨d, hd, hdir⟩ := cycleGraph_walk_endpoints p
    have hdr : d ≤ r := le_trans hd (hp ▸ hdist)
    rcases hdir with hpos | hneg
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le hdr), hpos.symm⟩)
    · cases d with
      | zero =>
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ r), hneg.symm⟩)
      | succ d' =>
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨d', Finset.mem_range.mpr hdr, hneg.symm⟩)

/-- **Exact Burning Number of EVERY Cycle `C_n` (`n ≥ 2`):**
`burningNumber (cycleGraph n) = ceilSqrt n`. -/
theorem burningNumber_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    burningNumber (cycleGraph n) = ceilSqrt n := by
  have hn1 : 1 ≤ n := by linarith
  obtain ⟨x0, hx0⟩ := pathGraph_isBurningSequence_of_le_sq hn1 (le_ceilSqrt_sq n)
  have hupper : burningNumber (cycleGraph n) ≤ ceilSqrt n := by
    calc burningNumber (cycleGraph n)
        ≤ burningNumber (pathGraph n) :=
          burningNumber_le_of_le (pathGraph_le_cycleGraph hn) ⟨ceilSqrt n, x0, hx0⟩
      _ = ceilSqrt n := burningNumber_pathGraph hn1
  have hlower : ceilSqrt n ≤ burningNumber (cycleGraph n) := by
    rw [ceilSqrt_le_iff]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
    have hne : {k | ∃ x : Fin k → Fin (m + 2), IsBurningSequence (cycleGraph (m + 2)) x}.Nonempty := by
      refine ⟨ceilSqrt (m + 2), x0, fun v => ?_⟩
      obtain ⟨i, hr, hd⟩ := hx0 v
      exact ⟨i, hr.map (homOfLe (pathGraph_le_cycleGraph hn)),
        lt_of_le_of_lt (Nat.add_le_add_right
          (dist_le_of_hom (homOfLe (pathGraph_le_cycleGraph hn)) hr) _) hd⟩
    obtain ⟨x, hx⟩ := burningNumber_exists_seq hne
    simpa [Fintype.card_fin] using card_le_sq_of_ball_cover cycleGraph_ball_cover hx
  exact le_antisymm hupper hlower

/-! ## Section 5: Full Closure for ALL Traceable (Hamiltonian-Path) Graphs -/

def IsTraceable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ w : V, w ∈ p.support

/-- **Full Burning Number Closure for ALL Traceable Graphs:**
Every finite graph with a Hamiltonian path satisfies `burningNumber G ≤ ceilSqrt (Fintype.card V)`. -/
theorem burning_conjecture_of_traceable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (ht : IsTraceable G) :
    burningNumber G ≤ ceilSqrt (Fintype.card V) := by
  obtain ⟨u, v, p, hp, hcov⟩ := ht
  have hlen_eq : p.length + 1 = Fintype.card V := by
    have hnodup : p.support.Nodup := hp.support_nodup
    have hset : p.support.toFinset = Finset.univ := by
      ext w; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]; exact hcov w
    have hcard : p.support.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnodup, hset, Finset.card_univ]
    rw [← Walk.length_support, hcard]
  have hpos : 1 ≤ Fintype.card V := by linarith
  let f : pathGraph (Fintype.card V) →g G :=
    { toFun := fun i => p.getVert i.val
      map_rel' := by
        intro i j hadj
        rcases pathGraph_adj_iff.mp hadj with h | h
        · have hi : i.val < p.length := by have := j.isLt; linarith
          rw [← h]; exact p.adj_getVert_succ hi
        · have hj : j.val < p.length := by have := i.isLt; linarith
          rw [← h]; exact (p.adj_getVert_succ hj).symm }
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨idx, hget, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hcov w)
    exact ⟨⟨idx, by linarith⟩, hget⟩
  obtain ⟨x0, hx0⟩ := pathGraph_isBurningSequence_of_le_sq hpos (le_ceilSqrt_sq (Fintype.card V))
  calc burningNumber G
      ≤ burningNumber (pathGraph (Fintype.card V)) :=
        burningNumber_le_of_surjective_hom f hsurj ⟨ceilSqrt (Fintype.card V), x0, hx0⟩
    _ = ceilSqrt (Fintype.card V) := burningNumber_pathGraph hpos

/-! ## Section 6: Full Closure for ALL Small (`|V| ≤ 4`) & Diameter-`≤ 2` Connected Graphs -/

private lemma exists_deg_ge_two_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (h3 : 3 ≤ Fintype.card V) :
    ∃ u : V, 2 ≤ G.degree u := by
  by_contra hall
  push Not at hall
  have hle1 : ∀ v : V, G.degree v ≤ 1 := fun v => Nat.lt_succ_iff.mp (hall v)
  have hne : Nonempty V := hconn.nonempty
  let u₀ : V := Classical.arbitrary V
  have hstep : ∀ {w₁ w₂ : V}, w₁ ∈ insert u₀ (G.neighborFinset u₀) → G.Adj w₁ w₂ →
      w₂ ∈ insert u₀ (G.neighborFinset u₀) := by
    intro w₁ w₂ hw₁ hadj
    rcases Finset.mem_insert.mp hw₁ with rfl | hmem
    · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset u₀ w₂).mpr hadj)
    · have hadj0 : G.Adj u₀ w₁ := (G.mem_neighborFinset u₀ w₁).mp hmem
      have hdeg1 : (G.neighborFinset w₁).card ≤ 1 := by
        rw [G.card_neighborFinset_eq_degree]; exact hle1 w₁
      have hu0 : u₀ ∈ G.neighborFinset w₁ := (G.mem_neighborFinset w₁ u₀).mpr hadj0.symm
      have hw2 : w₂ ∈ G.neighborFinset w₁ := (G.mem_neighborFinset w₁ w₂).mpr hadj
      have heq : w₂ = u₀ := Finset.card_le_one.mp hdeg1 w₂ hw2 u₀ hu0
      rw [heq]; exact Finset.mem_insert_self u₀ _
  have hwalk : ∀ {a b : V} (p : G.Walk a b), a ∈ insert u₀ (G.neighborFinset u₀) →
      b ∈ insert u₀ (G.neighborFinset u₀) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hadj q ih => exact fun hx => ih (hstep hx hadj)
  have huniv : (Finset.univ : Finset V) ⊆ insert u₀ (G.neighborFinset u₀) := fun w _ => by
    obtain ⟨p⟩ := hconn u₀ w
    exact hwalk p (Finset.mem_insert_self u₀ _)
  have hcard : Fintype.card V ≤ 2 := by
    calc Fintype.card V
        = (Finset.univ : Finset V).card := rfl
      _ ≤ (insert u₀ (G.neighborFinset u₀)).card := Finset.card_le_card huniv
      _ ≤ (G.neighborFinset u₀).card + 1 := Finset.card_insert_le _ _
      _ = G.degree u₀ + 1 := by rw [G.card_neighborFinset_eq_degree]
      _ ≤ 2 := by linarith [hle1 u₀]
  linarith

/-- **Full Burning Number Closure for ALL Connected Graphs on `≤ 4` Vertices:**
Every connected graph on `n ≤ 4` vertices satisfies `burningNumber G ≤ ceilSqrt n`. -/
theorem burning_conjecture_of_card_le_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : Fintype.card V ≤ 4) :
    burningNumber G ≤ ceilSqrt (Fintype.card V) := by
  have hne : Nonempty V := hconn.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  by_cases h1 : Fintype.card V = 1
  · have hcs : ceilSqrt (Fintype.card V) = 1 := by rw [h1]; rfl
    rw [hcs]
    let u₀ : V := Classical.arbitrary V
    refine burningNumber_le_of_seq (k := 1) (x := fun _ => u₀) fun v => ?_
    have huniv1 : (Finset.univ : Finset V).card ≤ 1 := by rw [Finset.card_univ]; exact le_of_eq h1
    have hv : v = u₀ := Finset.card_le_one.mp huniv1 v (Finset.mem_univ v) u₀ (Finset.mem_univ u₀)
    subst hv; exact ⟨⟨0, Nat.zero_lt_one⟩, Reachable.refl _, by simp⟩
  have hge2 : 2 ≤ Fintype.card V := Nat.lt_of_le_of_ne hpos (Ne.symm h1)
  have hcs2 : 2 ≤ ceilSqrt (Fintype.card V) := by
    by_contra hlt
    have hsq := ceilSqrt_le_iff.mp (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt))
    linarith
  by_cases h2 : Fintype.card V = 2
  · let u₀ : V := Classical.arbitrary V
    have hle : burningNumber G ≤ 2 := burningNumber_le_two_of_universal u₀ fun v hvu => by
      obtain ⟨p⟩ := hconn u₀ v
      cases p with
      | nil => exact absurd rfl hvu
      | @cons _ w _ hadj q =>
        have hwne : w ≠ u₀ := hadj.ne.symm
        have hvw : v = w := by
          have huniv : ({u₀, w} : Finset V) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [Finset.card_pair hwne.symm, h2])
          have hvmem : v ∈ ({u₀, w} : Finset V) := by rw [huniv]; exact Finset.mem_univ v
          rcases Finset.mem_insert.mp hvmem with rfl | hw'
          · exact absurd rfl hvu
          · exact Finset.mem_singleton.mp hw'
        rwa [hvw]
    exact le_trans hle hcs2
  have hge3 : 3 ≤ Fintype.card V := Nat.lt_of_le_of_ne hge2 (Ne.symm h2)
  obtain ⟨u, hdeg⟩ := exists_deg_ge_two_of_connected hconn hge3
  let covered : Finset V := insert u (G.neighborFinset u)
  have hcov_card : 3 ≤ covered.card := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), G.card_neighborFinset_eq_degree]
    linarith
  let rem : Finset V := Finset.univ \ covered
  have hrem_card : rem.card ≤ 1 := by
    have hsc := Finset.card_sdiff_of_subset (Finset.subset_univ covered)
    have hle : covered.card ≤ Fintype.card V := by
      simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ covered)
    rw [Finset.card_univ] at hsc
    have hsum : rem.card + covered.card = Fintype.card V := by
      change (Finset.univ \ covered).card + covered.card = Fintype.card V
      rw [hsc, Nat.sub_add_cancel hle]
    linarith
  have hburn2 : burningNumber G ≤ 2 := by
    by_cases hrem_empty : rem = ∅
    · refine burningNumber_le_two_of_universal u fun v hvu => ?_
      have hv_cov : v ∈ covered := by
        by_contra hv_not
        have : v ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩
        rw [hrem_empty] at this; exact Finset.notMem_empty v this
      rcases Finset.mem_insert.mp hv_cov with rfl | hmem
      · exact absurd rfl hvu
      · exact (G.mem_neighborFinset u v).mp hmem
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hrem_empty
      let x : Fin 2 → V := fun i => if i.val = 0 then u else w
      refine burningNumber_le_of_seq (k := 2) (x := x) fun v => ?_
      by_cases hv_cov : v ∈ covered
      · refine ⟨⟨0, by norm_num⟩, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hv_cov with rfl | hmem
          · exact Reachable.refl _
          · exact ⟨Walk.cons ((G.mem_neighborFinset u v).mp hmem) Walk.nil⟩
        · simp only [x, ↓reduceIte, Nat.add_zero]
          rcases Finset.mem_insert.mp hv_cov with rfl | hmem
          · rw [dist_self]; norm_num
          · let hstep : G.Walk u v := Walk.cons ((G.mem_neighborFinset u v).mp hmem) Walk.nil
            exact Nat.lt_succ_of_le (G.dist_le hstep)
      · have hv_rem : v ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_cov⟩
        have hvw : v = w := Finset.card_le_one.mp hrem_card v hv_rem w hw
        subst hvw
        refine ⟨⟨1, by norm_num⟩, ?_, ?_⟩
        · simp only [x]; exact Reachable.refl _
        · simp only [x, Nat.one_ne_zero, ↓reduceIte, dist_self, Nat.zero_add]; norm_num
  exact le_trans hburn2 hcs2

/-- **Full Burning Number Closure for ALL Connected Graphs of Diameter `≤ 2`:**
Every connected finite graph with pairwise distances `≤ 2` satisfies
`burningNumber G ≤ ceilSqrt (Fintype.card V)`. -/
theorem burning_conjecture_of_diam_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdiam : ∀ u v : V, G.dist u v ≤ 2) :
    burningNumber G ≤ ceilSqrt (Fintype.card V) := by
  by_cases h4 : Fintype.card V ≤ 4
  · exact burning_conjecture_of_card_le_four hconn h4
  · have h5 : 5 ≤ Fintype.card V := Nat.lt_of_not_ge h4
    have hcs3 : 3 ≤ ceilSqrt (Fintype.card V) := by
      by_contra hlt
      have hsq := ceilSqrt_le_iff.mp (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt))
      linarith
    have : Nonempty V := hconn.nonempty
    exact le_trans (burningNumber_le_three_of_diam_le_two hconn hdiam) hcs3

end ExactFlickerTheorem.Research.PegBoard110
