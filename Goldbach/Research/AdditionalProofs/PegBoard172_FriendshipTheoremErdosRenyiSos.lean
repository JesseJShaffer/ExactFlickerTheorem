import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #172 — The Friendship Theorem (Erdős–Rényi–Sós, 1966)

100% pure discrete (`ℕ` / `ℤ` / `ℚ`, zero `ℝ` / `ℂ`) formalization of the
**Friendship Theorem (Erdős–Rényi–Sós 1966)** and the sharp **Windmill Graph** family:

1. **Friendship Predicate (`IsFriendshipGraph`):**
   Every two distinct vertices `u ≠ v` have a unique common neighbor `∃! w, G.Adj u w ∧ G.Adj v w`.
2. **Equal Degree of Non-Adjacent Vertices (`friendship_nonadj_same_degree`):**
   Double-counting edges between `G.neighborFinset u` and `G.neighborFinset v` yields
   `G.degree u = G.degree v` whenever `u ≠ v` and `¬ G.Adj u v`.
3. **Regularity & Matrix Equation without a Politician (`friendship_regular_of_no_politician`):**
   Any nonempty finite friendship graph without a universal ("politician") vertex is
   `k`-regular with `2 ≤ k`, `Fintype.card V = k * k - k + 1`, and rational adjacency matrix
   `A = adjMatrixQ G` satisfying `A * A = ((k : ℚ) - 1) • 1 + J` and `Matrix.trace A = 0`.
4. **Pure-`ℚ` Spectral Contradiction (`friendship_no_regular_gt_two`):**
   On `W = {x : V → ℚ | ∑ v, x v = 0}`, the linear map `T` of `A` obeys `T ∘ T = (k - 1) • id`
   and `LinearMap.trace ℚ W T = -(k : ℚ)`.
   - If `k - 1` is not a square in `ℕ`, positive-definite dot-product orthogonal complements
     inductively split `W` into 2-dimensional `T`-invariant blocks of trace `0`, forcing `k = 0`.
   - If `k - 1 = h * h`, then `W = ker(T - h • id) ⊕ ker(T + h • id)` forces `h ∣ k = h^2 + 1`,
     hence `h = 1` and `k = 2`.
5. **Main Theorem (`friendship_theorem`) & Windmill Sharpness (`windmillGraph`,
   `windmillGraph_card`, `windmillGraph_isFriendship`, `windmillGraph_hasPolitician`).**
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint34

open Finset

section CombinatorialRegularity

/-- A finite graph `G` is a **friendship graph** iff every two distinct vertices have a unique
common neighbor. -/
def IsFriendshipGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃! w : V, G.Adj u w ∧ G.Adj v w

/-- Rational adjacency matrix `A : Matrix V V ℚ` of a finite simple graph `G`. -/
def adjMatrixQ {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ :=
  Matrix.of fun u v => if G.Adj u v then (1 : ℚ) else 0

lemma adjMatrixQ_symm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : adjMatrixQ G u v = adjMatrixQ G v u := by
  unfold adjMatrixQ
  simp only [Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · rfl

lemma adjMatrixQ_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.trace (adjMatrixQ G) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun v _ => ?_
  unfold adjMatrixQ
  simp [Matrix.diag_apply]

lemma adjMatrixQ_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ v : V, adjMatrixQ G u v = (G.degree u : ℚ) := by
  have h1 : ∑ v : V, adjMatrixQ G u v =
      ∑ v : V, (if v ∈ G.neighborFinset u then (1 : ℚ) else 0) :=
    Finset.sum_congr rfl fun v _ => by
      simp only [adjMatrixQ, Matrix.of_apply, SimpleGraph.mem_neighborFinset]
  rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  simp [G.card_neighborFinset_eq_degree]

private lemma card_filter_eq_one_of_existsUnique {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] (h : ∃! x : α, x ∈ s ∧ p x) :
    (s.filter p).card = 1 := by
  obtain ⟨x, ⟨hxs, hpx⟩, huniq⟩ := h
  have heq : s.filter p = {x} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hy => huniq y hy, fun hy => hy ▸ ⟨hxs, hpx⟩⟩
  rw [heq, Finset.card_singleton]

private lemma card_filter_prod_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (r : α → β → Prop) [DecidableRel r] :
    ((s ×ˢ t).filter (fun e => r e.1 e.2)).card = ∑ x ∈ s, (t.filter (fun y => r x y)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm

private lemma card_filter_prod_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (r : α → β → Prop) [DecidableRel r] :
    ((s ×ˢ t).filter (fun e => r e.1 e.2)).card = ∑ y ∈ t, (s.filter (fun x => r x y)).card := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (Finset.card_filter _ _).symm

/-- **Equal Degree of Non-Adjacent Vertices:**
In any finite friendship graph, two distinct non-adjacent vertices have equal degree. -/
theorem friendship_nonadj_same_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hF : IsFriendshipGraph G)
    {u v : V} (_huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.degree u = G.degree v := by
  set Nu := G.neighborFinset u
  set Nv := G.neighborFinset v
  have hL : ((Nu ×ˢ Nv).filter (fun e => G.Adj e.1 e.2)).card = Nu.card := by
    rw [card_filter_prod_left]
    have hones : ∀ x ∈ Nu, (Nv.filter (fun y => G.Adj x y)).card = 1 := by
      intro x hx
      have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp hx
      obtain ⟨w, ⟨hxw, hvw⟩, huniq⟩ := hF x v (fun h => hnadj (h ▸ hux))
      refine card_filter_eq_one_of_existsUnique Nv (fun y => G.Adj x y)
        ⟨w, ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hvw, hxw⟩, fun y ⟨hyNv, hxy⟩ =>
          huniq y ⟨hxy, (SimpleGraph.mem_neighborFinset G v y).mp hyNv⟩⟩
    rw [Finset.sum_congr rfl hones]
    simp
  have hR : ((Nu ×ˢ Nv).filter (fun e => G.Adj e.1 e.2)).card = Nv.card := by
    rw [card_filter_prod_right]
    have hones : ∀ y ∈ Nv, (Nu.filter (fun x => G.Adj x y)).card = 1 := by
      intro y hy
      have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp hy
      obtain ⟨w, ⟨huw, hyw⟩, huniq⟩ := hF u y (fun h => hnadj (h ▸ hvy).symm)
      refine card_filter_eq_one_of_existsUnique Nu (fun x => G.Adj x y)
        ⟨w, ⟨(SimpleGraph.mem_neighborFinset G u w).mpr huw, hyw.symm⟩, fun x ⟨hxNu, hxy⟩ =>
          huniq x ⟨(SimpleGraph.mem_neighborFinset G u x).mp hxNu, hxy.symm⟩⟩
    rw [Finset.sum_congr rfl hones]
    simp
  rw [← G.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree v]
  exact hL.symm.trans hR

private lemma friendship_all_same_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hF : IsFriendshipGraph G)
    (hno : ¬ ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v) (u v : V) :
    G.degree u = G.degree v := by
  by_cases huv : u = v
  · rw [huv]
  · by_cases hadj : G.Adj u v
    · obtain ⟨w, ⟨huw, hvw⟩, _⟩ := hF u v huv
      have hnot_u : ∃ x : V, x ≠ u ∧ ¬ G.Adj u x := by
        by_contra hall; push Not at hall; exact hno ⟨u, hall⟩
      obtain ⟨x, hxu, hnux⟩ := hnot_u
      have hdux : G.degree u = G.degree x :=
        friendship_nonadj_same_degree G hF hxu.symm hnux
      by_cases hvx : G.Adj v x
      · have hnot_v : ∃ y : V, y ≠ v ∧ ¬ G.Adj v y := by
          by_contra hall; push Not at hall; exact hno ⟨v, hall⟩
        obtain ⟨y, hyv, hnvy⟩ := hnot_v
        have hdvy : G.degree v = G.degree y :=
          friendship_nonadj_same_degree G hF hyv.symm hnvy
        by_cases huy : G.Adj u y
        · have hnwx : ¬ G.Adj w x := fun hwx => by
            obtain ⟨z, _, huniq⟩ := hF u x hxu.symm
            have hvw_eq : v = w := (huniq v ⟨hadj, hvx.symm⟩).trans (huniq w ⟨huw, hwx.symm⟩).symm
            exact G.loopless.irrefl w (hvw_eq ▸ hvw)
          have hnwy : ¬ G.Adj w y := fun hwy => by
            obtain ⟨z, _, huniq⟩ := hF v y hyv.symm
            have huw_eq : u = w :=
              (huniq u ⟨hadj.symm, huy.symm⟩).trans (huniq w ⟨hvw, hwy.symm⟩).symm
            exact G.loopless.irrefl w (huw_eq ▸ huw)
          have hwx_ne : w ≠ x := fun h => hnux (h ▸ huw)
          have hwy_ne : w ≠ y := fun h => hnvy (h ▸ hvw)
          have hdwx := friendship_nonadj_same_degree G hF hwx_ne hnwx
          have hdwy := friendship_nonadj_same_degree G hF hwy_ne hnwy
          exact (hdux.trans hdwx.symm).trans (hdwy.trans hdvy.symm)
        · exact (friendship_nonadj_same_degree G hF (fun h => hnvy (h ▸ hadj).symm) huy).trans
            hdvy.symm
      · exact hdux.trans
          (friendship_nonadj_same_degree G hF (fun h => hnux (h ▸ hadj)) (fun h => hvx h.symm))
    · exact friendship_nonadj_same_degree G hF huv hadj

/-- **Regularity & Matrix Identity for Politician-Free Friendship Graphs:**
If a finite nonempty friendship graph has no universal vertex, then it is `k`-regular with
`2 ≤ k`, `Fintype.card V = k * k - k + 1`, `A * A = ((k : ℚ) - 1) • 1 + J`, and `trace A = 0`. -/
theorem friendship_regular_of_no_politician {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hF : IsFriendshipGraph G) (hno : ¬ ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v) :
    ∃ k : ℕ, 2 ≤ k ∧ (∀ v : V, G.degree v = k) ∧
      Fintype.card V = k * k - k + 1 ∧
      adjMatrixQ G * adjMatrixQ G =
        ((k : ℚ) - 1) • (1 : Matrix V V ℚ) + Matrix.of (fun _ _ => (1 : ℚ)) ∧
      Matrix.trace (adjMatrixQ G) = 0 := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  set k : ℕ := G.degree u₀
  have hreg : ∀ v : V, G.degree v = k := fun v =>
    friendship_all_same_degree G hF hno v u₀
  have hk2 : 2 ≤ k := by
    have hnot : ∃ v : V, v ≠ u₀ ∧ ¬ G.Adj u₀ v := by
      by_contra hall; push Not at hall; exact hno ⟨u₀, hall⟩
    obtain ⟨v, hvu, _⟩ := hnot
    obtain ⟨w, ⟨huw, _⟩, _⟩ := hF u₀ v hvu.symm
    obtain ⟨z, ⟨huz, hwz⟩, _⟩ := hF u₀ w (G.ne_of_adj huw)
    have hsub : ({w, z} : Finset V) ⊆ G.neighborFinset u₀ := by
      intro a ha
      rcases Finset.mem_insert.mp ha with ha' | ha'
      · rw [ha']
        exact (SimpleGraph.mem_neighborFinset G u₀ w).mpr huw
      · rw [Finset.mem_singleton.mp ha']
        exact (SimpleGraph.mem_neighborFinset G u₀ z).mpr huz
    have hle : 2 ≤ (G.neighborFinset u₀).card :=
      (Finset.card_pair (G.ne_of_adj hwz)) ▸ Finset.card_le_card hsub
    rwa [G.card_neighborFinset_eq_degree] at hle
  have hcard : Fintype.card V = k * k - k + 1 := by
    set Nu := G.neighborFinset u₀
    set Rest := Finset.univ.erase u₀
    have hP_left : ((Nu ×ˢ Rest).filter (fun e => G.Adj e.1 e.2)).card = k * (k - 1) := by
      rw [card_filter_prod_left]
      have hterm : ∀ w ∈ Nu, (Rest.filter (fun v => G.Adj w v)).card = k - 1 := by
        intro w hw
        have huw : G.Adj u₀ w := (SimpleGraph.mem_neighborFinset G u₀ w).mp hw
        have heq : Rest.filter (fun v => G.Adj w v) = (G.neighborFinset w).erase u₀ := by
          ext v
          simp only [Rest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            SimpleGraph.mem_neighborFinset]
        rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w u₀).mpr huw.symm),
          G.card_neighborFinset_eq_degree, hreg w]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        G.card_neighborFinset_eq_degree]
    have hP_right : ((Nu ×ˢ Rest).filter (fun e => G.Adj e.1 e.2)).card = Fintype.card V - 1 := by
      rw [card_filter_prod_right]
      have hterm : ∀ v ∈ Rest, (Nu.filter (fun w => G.Adj w v)).card = 1 := by
        intro v hv
        obtain ⟨w, ⟨huw, hvw⟩, huniq⟩ := hF u₀ v (Finset.mem_erase.mp hv).1.symm
        refine card_filter_eq_one_of_existsUnique Nu (fun w => G.Adj w v)
          ⟨w, ⟨(SimpleGraph.mem_neighborFinset G u₀ w).mpr huw, hvw.symm⟩, fun z ⟨hzNu, hzv⟩ =>
            huniq z ⟨(SimpleGraph.mem_neighborFinset G u₀ z).mp hzNu, hzv.symm⟩⟩
      rw [Finset.sum_congr rfl hterm]
      simp [Rest, Finset.card_erase_of_mem (Finset.mem_univ u₀)]
    have hsub_eq : Fintype.card V - 1 = k * (k - 1) := hP_right.symm.trans hP_left
    have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hk1 : 1 ≤ k := by linarith
    have hk_le_sq : k ≤ k * k := by nlinarith
    zify [hV_pos, hk1, hk_le_sq] at hsub_eq ⊢
    linarith
  have hsq : adjMatrixQ G * adjMatrixQ G =
      ((k : ℚ) - 1) • (1 : Matrix V V ℚ) + Matrix.of (fun _ _ => (1 : ℚ)) := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    have hprod : ∑ w : V, adjMatrixQ G u w * adjMatrixQ G w v =
        ((Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj v w)).card : ℚ) := by
      have h1 : ∑ w : V, adjMatrixQ G u w * adjMatrixQ G w v =
          ∑ w : V, (if G.Adj u w ∧ G.Adj v w then (1 : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold adjMatrixQ
        simp only [Matrix.of_apply]
        by_cases huw : G.Adj u w <;> by_cases hwv : G.Adj w v
        · simp [huw, hwv, hwv.symm]
        · have hvw : ¬ G.Adj v w := fun h => hwv h.symm
          simp [huw, hwv, hvw]
        · simp [huw, hwv]
        · simp [huw, hwv]
      rw [h1, ← Finset.sum_filter]
      simp
    rw [hprod]
    split_ifs with huv
    · subst huv
      have hset : Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj u w) = G.neighborFinset u := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hset, G.card_neighborFinset_eq_degree, hreg u]
      ring
    · have hcard1 : (Finset.univ.filter (fun w : V => G.Adj u w ∧ G.Adj v w)).card = 1 := by
        refine card_filter_eq_one_of_existsUnique Finset.univ (fun w => G.Adj u w ∧ G.Adj v w) ?_
        obtain ⟨w, hw, huniq⟩ := hF u v huv
        exact ⟨w, ⟨Finset.mem_univ w, hw⟩, fun z ⟨_, hz⟩ => huniq z hz⟩
      rw [hcard1]
      ring
  exact ⟨k, hk2, hreg, hcard, hsq, adjMatrixQ_trace G⟩

end CombinatorialRegularity

section PureRationalSpectral

/-- Standard rational dot product on `V → ℚ`. -/
private def dotQ {V : Type*} [Fintype V] (x y : V → ℚ) : ℚ :=
  ∑ v : V, x v * y v

private lemma dotQ_comm {V : Type*} [Fintype V] (x y : V → ℚ) : dotQ x y = dotQ y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma dotQ_add_right {V : Type*} [Fintype V] (x y z : V → ℚ) :
    dotQ x (y + z) = dotQ x y + dotQ x z := by
  unfold dotQ; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => mul_add _ _ _

private lemma dotQ_smul_right {V : Type*} [Fintype V] (a : ℚ) (x y : V → ℚ) :
    dotQ x (a • y) = a * dotQ x y := by
  unfold dotQ; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma dotQ_self_eq_zero_iff {V : Type*} [Fintype V] (x : V → ℚ) :
    dotQ x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => mul_self_nonneg (x v))).mp h
    ext v
    exact mul_self_eq_zero.mp (hall v (Finset.mem_univ v))
  · rintro rfl; simp [dotQ]

private lemma dotQ_mulVec_comm {V : Type*} [Fintype V]
    (A : Matrix V V ℚ) (hSymm : ∀ u v, A u v = A v u) (x y : V → ℚ) :
    dotQ (A.mulVec x) y = dotQ x (A.mulVec y) := by
  unfold dotQ Matrix.mulVec dotProduct
  calc
    ∑ u : V, (∑ v : V, A u v * x v) * y u
        = ∑ u : V, ∑ v : V, A u v * x v * y u :=
            Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
    _ = ∑ v : V, ∑ u : V, A u v * x v * y u := Finset.sum_comm
    _ = ∑ v : V, x v * ∑ u : V, A v u * y u :=
            Finset.sum_congr rfl fun v _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ => by rw [hSymm u v]; ring

/-- Trace additivity on complementary invariant submodules via `Submodule.prodEquivOfIsCompl`. -/
private lemma trace_eq_add_of_isCompl {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] {p q : Submodule ℚ M} (hcompl : IsCompl p q)
    (f : M →ₗ[ℚ] M) (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f x ∈ q) :
    LinearMap.trace ℚ M f =
      LinearMap.trace ℚ p (f.restrict hp) + LinearMap.trace ℚ q (f.restrict hq) := by
  let e : (p × q) ≃ₗ[ℚ] M := Submodule.prodEquivOfIsCompl p q hcompl
  have hconj : e.conj ((f.restrict hp).prodMap (f.restrict hq)) = f := by
    apply LinearMap.ext; intro x
    change e (((f.restrict hp).prodMap (f.restrict hq)) (e.symm x)) = f x
    rcases he : e.symm x with ⟨a, b⟩
    have hx : (a : M) + (b : M) = x := by
      have h1 : e (a, b) = x := he ▸ e.apply_symm_apply x
      simpa [e] using h1
    change (f a : M) + (f b : M) = f x
    rw [← map_add, hx]
  calc
    LinearMap.trace ℚ M f = LinearMap.trace ℚ M (e.conj ((f.restrict hp).prodMap (f.restrict hq))) :=
      by rw [hconj]
    _ = LinearMap.trace ℚ (p × q) ((f.restrict hp).prodMap (f.restrict hq)) :=
      LinearMap.trace_conj' _ e
    _ = LinearMap.trace ℚ p (f.restrict hp) + LinearMap.trace ℚ q (f.restrict hq) :=
      LinearMap.trace_prodMap' _ _

/-- If a natural number `m` is not a square in `ℕ`, it is not a square in `ℚ`. -/
private lemma no_rat_sq_of_no_nat_sq {m : ℕ} (hno : ¬ ∃ h : ℕ, h * h = m) (q : ℚ) :
    q * q ≠ (m : ℚ) := by
  intro hq
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hrat : ((q.num : ℚ)) ^ 2 = (m : ℚ) * ((q.den : ℚ)) ^ 2 := by
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) = (m : ℚ) := by
      rw [Rat.num_div_den q, hq]
    field_simp [hden_ne] at h1
    linarith
  have hint : q.num ^ 2 = (m : ℤ) * (q.den : ℤ) ^ 2 :=
    Int.cast_injective (α := ℚ) (by push_cast; exact hrat)
  have hnat : q.num.natAbs ^ 2 = m * q.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hint
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := ⟨m * q.den, by linarith⟩
  have hden1 : q.den = 1 :=
    Nat.eq_one_of_dvd_one ((q.reduced.pow_left 2).symm.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1] at hnat
  exact hno ⟨q.num.natAbs, by linarith⟩

/-- Orthogonal complement of `S` inside `U` with respect to `dotQ`. -/
private def orthoIn {V : Type*} [Fintype V] (U S : Submodule ℚ (V → ℚ)) :
    Submodule ℚ (V → ℚ) where
  carrier := {y | y ∈ U ∧ ∀ s ∈ S, dotQ s y = 0}
  add_mem' := fun hy₁ hy₂ =>
    ⟨U.add_mem hy₁.1 hy₂.1, fun s hs => by rw [dotQ_add_right, hy₁.2 s hs, hy₂.2 s hs, add_zero]⟩
  zero_mem' := ⟨U.zero_mem, fun _ _ => by simp [dotQ]⟩
  smul_mem' := fun a {_} hy =>
    ⟨U.smul_mem a hy.1, fun s hs => by rw [dotQ_smul_right, hy.2 s hs, mul_zero]⟩

private lemma orthoIn_inv {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (hSymm : ∀ u v, A u v = A v u)
    (U S : Submodule ℚ (V → ℚ))
    (hU : ∀ x ∈ U, Matrix.toLin' A x ∈ U) (hS : ∀ x ∈ S, Matrix.toLin' A x ∈ S) :
    ∀ y ∈ orthoIn U S, Matrix.toLin' A y ∈ orthoIn U S := fun y hy =>
  ⟨hU y hy.1, fun s hs => by
    change dotQ s (A.mulVec y) = 0
    rw [← dotQ_mulVec_comm A hSymm s y]
    exact hy.2 (Matrix.toLin' A s) (hS s hs)⟩

/-- Orthogonal complement splits `U ≃ₗ[ℚ] S × orthoIn U S` with additive finrank and trace. -/
private lemma orthoIn_finrank_and_trace {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (hSymm : ∀ u v, A u v = A v u)
    (U S : Submodule ℚ (V → ℚ)) (hSU : S ≤ U)
    (hU : ∀ x ∈ U, Matrix.toLin' A x ∈ U) (hS : ∀ x ∈ S, Matrix.toLin' A x ∈ S) :
    Module.finrank ℚ U = Module.finrank ℚ S + Module.finrank ℚ (orthoIn U S) ∧
    LinearMap.trace ℚ U ((Matrix.toLin' A).restrict hU) =
      LinearMap.trace ℚ S ((Matrix.toLin' A).restrict hS) +
        LinearMap.trace ℚ (orthoIn U S)
          ((Matrix.toLin' A).restrict (orthoIn_inv A hSymm U S hU hS)) := by
  let Sp := orthoIn U S
  have hSpU : Sp ≤ U := fun _ hy => hy.1
  have hSp : ∀ y ∈ Sp, Matrix.toLin' A y ∈ Sp := orthoIn_inv A hSymm U S hU hS
  let addMap : (S × Sp) →ₗ[ℚ] U :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, U.add_mem (hSU p.1.2) (hSpU p.2.2)⟩
      map_add' := fun p q => Subtype.ext (by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1); abel)
      map_smul' := fun a p => Subtype.ext (by
        change a • p.1.1 + a • p.2.1 = a • (p.1.1 + p.2.1); rw [smul_add]) }
  have hadd_inj : Function.Injective addMap := by
    intro p q hpq
    have hdiff : (p.1.1 - q.1.1) + (p.2.1 - q.2.1) = 0 := by
      have hv : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
      ext v
      have hvv := congrFun hv v
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hvv ⊢
      linarith
    have hdot : dotQ (p.1.1 - q.1.1) (p.2.1 - q.2.1) = 0 :=
      (Sp.sub_mem p.2.2 q.2.2).2 _ (S.sub_mem p.1.2 q.1.2)
    have hneg : p.2.1 - q.2.1 = -(p.1.1 - q.1.1) := eq_neg_of_add_eq_zero_right hdiff
    have hself : dotQ (p.1.1 - q.1.1) (p.1.1 - q.1.1) = 0 := by
      rw [hneg] at hdot
      have hsmul : dotQ (p.1.1 - q.1.1) ((-1 : ℚ) • (p.1.1 - q.1.1)) = 0 := by simpa using hdot
      rw [dotQ_smul_right] at hsmul; linarith
    have hs0 : p.1.1 - q.1.1 = 0 := (dotQ_self_eq_zero_iff _).mp hself
    have ht0 : p.2.1 - q.2.1 = 0 := by rw [hneg, hs0, neg_zero]
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hs0)) (Subtype.ext (sub_eq_zero.mp ht0))
  have hfin_le : Module.finrank ℚ (S × Sp) ≤ Module.finrank ℚ U :=
    LinearMap.finrank_le_finrank_of_injective hadd_inj
  let phi : U →ₗ[ℚ] Module.Dual ℚ S :=
    { toFun := fun y =>
        { toFun := fun s => dotQ s.1 y.1
          map_add' := fun s₁ s₂ => by
            change dotQ (s₁.1 + s₂.1) y.1 = dotQ s₁.1 y.1 + dotQ s₂.1 y.1
            rw [dotQ_comm, dotQ_add_right, dotQ_comm y.1, dotQ_comm y.1]
          map_smul' := fun a s => by
            change dotQ (a • s.1) y.1 = a * dotQ s.1 y.1
            rw [dotQ_comm, dotQ_smul_right, dotQ_comm y.1] }
      map_add' := fun y₁ y₂ => by ext s; exact dotQ_add_right s.1 y₁.1 y₂.1
      map_smul' := fun a y => by ext s; exact dotQ_smul_right a s.1 y.1 }
  have hker_le : Module.finrank ℚ (LinearMap.ker phi) ≤ Module.finrank ℚ Sp := by
    let incl : LinearMap.ker phi →ₗ[ℚ] Sp :=
      { toFun := fun y => ⟨y.1.1, y.1.2, fun s hs =>
          congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp y.2)) ⟨s, hs⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.finrank_le_finrank_of_injective (f := incl) (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Sp => z.1) h)))
  have hrange_le : Module.finrank ℚ (LinearMap.range phi) ≤ Module.finrank ℚ S := by
    have h1 := Submodule.finrank_le (LinearMap.range phi)
    rwa [Subspace.dual_finrank_eq] at h1
  have hrn := LinearMap.finrank_range_add_finrank_ker phi
  have hprod_dim : Module.finrank ℚ (S × Sp) = Module.finrank ℚ S + Module.finrank ℚ Sp :=
    Module.finrank_prod
  have hdim_eq : Module.finrank ℚ (S × Sp) = Module.finrank ℚ U := by linarith
  let e : (S × Sp) ≃ₗ[ℚ] U := LinearEquiv.ofBijective addMap
    ⟨hadd_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hadd_inj⟩
  have hconj : e.conj (((Matrix.toLin' A).restrict hS).prodMap ((Matrix.toLin' A).restrict hSp)) =
      (Matrix.toLin' A).restrict hU := by
    apply LinearMap.ext; intro y
    change e ((((Matrix.toLin' A).restrict hS).prodMap ((Matrix.toLin' A).restrict hSp))
      (e.symm y)) = (Matrix.toLin' A).restrict hU y
    rcases he : e.symm y with ⟨a, b⟩
    have hy : a.1 + b.1 = y.1 := congrArg Subtype.val (he ▸ e.apply_symm_apply y)
    apply Subtype.ext
    change Matrix.toLin' A a.1 + Matrix.toLin' A b.1 = Matrix.toLin' A y.1
    rw [← map_add, hy]
  refine ⟨by linarith, ?_⟩
  calc
    LinearMap.trace ℚ U ((Matrix.toLin' A).restrict hU)
        = LinearMap.trace ℚ U
            (e.conj (((Matrix.toLin' A).restrict hS).prodMap ((Matrix.toLin' A).restrict hSp))) :=
          by rw [hconj]
    _ = LinearMap.trace ℚ (S × Sp)
          (((Matrix.toLin' A).restrict hS).prodMap ((Matrix.toLin' A).restrict hSp)) :=
          LinearMap.trace_conj' _ e
    _ = LinearMap.trace ℚ S ((Matrix.toLin' A).restrict hS) +
          LinearMap.trace ℚ Sp ((Matrix.toLin' A).restrict hSp) :=
          LinearMap.trace_prodMap' _ _

/-- Inductive zero-trace lemma when `T² = c • id` on `W` and `c` is not a square in `ℚ`. -/
private lemma trace_eq_zero_of_no_rat_sq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (hSymm : ∀ u v, A u v = A v u) (c : ℚ)
    (hNoSq : ∀ q : ℚ, q * q ≠ c) (W : Submodule ℚ (V → ℚ))
    (hSqW : ∀ x ∈ W, Matrix.toLin' A (Matrix.toLin' A x) = c • x) :
    ∀ d : ℕ, ∀ U : Submodule ℚ (V → ℚ),
      U ≤ W → Module.finrank ℚ U = d →
      (hU : ∀ x ∈ U, Matrix.toLin' A x ∈ U) →
      LinearMap.trace ℚ U ((Matrix.toLin' A).restrict hU) = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro U hUW hd hU
      by_cases hd0 : d = 0
      · subst hd0
        have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hd
        have : Subsingleton U := by subst hbot; infer_instance
        have hf0 : (Matrix.toLin' A).restrict hU = 0 := by
          apply LinearMap.ext; intro y; exact Subsingleton.elim _ _
        rw [hf0, map_zero]
      · have hne_bot : U ≠ ⊥ := fun hbot =>
          hd0 (hd.symm.trans (Submodule.finrank_eq_zero.mpr hbot))
        obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        let T := Matrix.toLin' A
        let S : Submodule ℚ (V → ℚ) := Submodule.span ℚ ({x, T x} : Set (V → ℚ))
        have hSU : S ≤ U := Submodule.span_le.mpr fun y hy => by
          rcases hy with rfl | rfl
          · exact hxU
          · exact hU x hxU
        have hTTx : T (T x) = c • x := hSqW x (hUW hxU)
        have hxS : x ∈ S := Submodule.subset_span (Set.mem_insert x {T x})
        have hTxS : T x ∈ S := Submodule.subset_span (Set.mem_insert_of_mem x rfl)
        have hS_inv : ∀ y ∈ S, T y ∈ S := by
          intro y hy
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
          rw [map_add, map_smul, map_smul, hTTx, smul_smul]
          exact S.add_mem (S.smul_mem a hTxS) (S.smul_mem (b * c) hxS)
        let f2 : (Fin 2 → ℚ) →ₗ[ℚ] S :=
          { toFun := fun v => ⟨v 0 • x + v 1 • T x,
              S.add_mem (S.smul_mem (v 0) hxS) (S.smul_mem (v 1) hTxS)⟩
            map_add' := fun v w => Subtype.ext (by
              change (v 0 + w 0) • x + (v 1 + w 1) • T x =
                (v 0 • x + v 1 • T x) + (w 0 • x + w 1 • T x)
              rw [add_smul, add_smul]; abel)
            map_smul' := fun r v => Subtype.ext (by
              change (r * v 0) • x + (r * v 1) • T x = r • (v 0 • x + v 1 • T x)
              rw [smul_add, mul_smul, mul_smul]) }
        have hf2_inj : Function.Injective f2 := by
          intro v w hvw
          have h0 : (v 0 - w 0) • x + (v 1 - w 1) • T x = 0 := by
            have hv : v 0 • x + v 1 • T x = w 0 • x + w 1 • T x := congrArg Subtype.val hvw
            rw [sub_smul, sub_smul]
            calc
              v 0 • x - w 0 • x + (v 1 • T x - w 1 • T x)
                  = (v 0 • x + v 1 • T x) - (w 0 • x + w 1 • T x) := by abel
              _ = 0 := sub_eq_zero.mpr hv
          have hv1 : v 1 - w 1 = 0 := by
            by_contra hne
            set q : ℚ := -((v 0 - w 0) / (v 1 - w 1))
            have hTx_eq : T x = q • x := by
              have h1 : (v 1 - w 1) • T x = (-(v 0 - w 0)) • x := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
              calc
                T x = (v 1 - w 1)⁻¹ • ((v 1 - w 1) • T x) := by
                      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                _ = (v 1 - w 1)⁻¹ • ((-(v 0 - w 0)) • x) := by rw [h1]
                _ = q • x := by rw [smul_smul]; congr 1; simp only [q]; ring
            have hsq_x : (q * q - c) • x = 0 := by
              have h2 : c • x = (q * q) • x := by
                rw [← hTTx, hTx_eq, map_smul, hTx_eq, smul_smul]
              rw [sub_smul, ← h2, sub_self]
            exact hNoSq q (sub_eq_zero.mp ((smul_eq_zero.mp hsq_x).resolve_right hx0))
          have hv0 : v 0 - w 0 = 0 := by
            rw [hv1, zero_smul, add_zero] at h0
            exact (smul_eq_zero.mp h0).resolve_right hx0
          ext i
          fin_cases i
          · exact sub_eq_zero.mp hv0
          · exact sub_eq_zero.mp hv1
        have hf2_surj : Function.Surjective f2 := fun y => by
          obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp y.2
          exact ⟨fun i : Fin 2 => if i = 0 then a else b, Subtype.ext (by simpa [f2] using hab)⟩
        let e2 : (Fin 2 → ℚ) ≃ₗ[ℚ] S := LinearEquiv.ofBijective f2 ⟨hf2_inj, hf2_surj⟩
        have hS_dim : Module.finrank ℚ S = 2 := by
          rw [← e2.finrank_eq, Module.finrank_fin_fun]
        let M2 : Matrix (Fin 2) (Fin 2) ℚ :=
          Matrix.of fun i j => if i = 0 ∧ j = 1 then c else if i = 1 ∧ j = 0 then 1 else 0
        have hS_conj : e2.conj (Matrix.toLin' M2) = T.restrict hS_inv := by
          apply LinearMap.ext; intro y
          change e2 (Matrix.toLin' M2 (e2.symm y)) = T.restrict hS_inv y
          set v : Fin 2 → ℚ := e2.symm y
          have hy : v 0 • x + v 1 • T x = y.1 := congrArg Subtype.val (e2.apply_symm_apply y)
          apply Subtype.ext
          change (M2.mulVec v 0) • x + (M2.mulVec v 1) • T x = T y.1
          have hM0 : M2.mulVec v 0 = c * v 1 := by
            simp [M2, Matrix.mulVec, dotProduct]
          have hM1 : M2.mulVec v 1 = v 0 := by
            simp [M2, Matrix.mulVec, dotProduct]
          rw [hM0, hM1, ← hy, map_add, map_smul, map_smul, hTTx, smul_smul, mul_comm (v 1) c,
            add_comm]
        have hS_trace : LinearMap.trace ℚ S (T.restrict hS_inv) = 0 := by
          calc
            LinearMap.trace ℚ S (T.restrict hS_inv)
                = LinearMap.trace ℚ S (e2.conj (Matrix.toLin' M2)) := by rw [hS_conj]
            _ = LinearMap.trace ℚ (Fin 2 → ℚ) (Matrix.toLin' M2) := LinearMap.trace_conj' _ e2
            _ = Matrix.trace M2 := Matrix.trace_toLin'_eq M2
            _ = 0 := by simp [M2, Matrix.trace, Fin.sum_univ_two]
        have ⟨hdim_split, htr_split⟩ := orthoIn_finrank_and_trace A hSymm U S hSU hU hS_inv
        have hSp_lt : Module.finrank ℚ (orthoIn U S) < d := by rw [hd, hS_dim] at hdim_split; linarith
        have hSp_trace : LinearMap.trace ℚ (orthoIn U S)
            (T.restrict (orthoIn_inv A hSymm U S hU hS_inv)) = 0 :=
          ih _ hSp_lt (orthoIn U S) (le_trans (fun _ hy => hy.1) hUW) rfl _
        rw [htr_split, hS_trace, hSp_trace, add_zero]

/-- **Pure-`ℚ` Spectral Contradiction (`friendship_no_regular_gt_two`):**
No nonempty finite symmetric rational matrix `A : Matrix V V ℚ` with `trace A = 0`,
constant row sum `k > 2`, and `A * A = ((k : ℚ) - 1) • 1 + J` can exist. -/
theorem friendship_no_regular_gt_two {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (A : Matrix V V ℚ) (k : ℕ) (hk : 2 < k)
    (hSymm : ∀ u v, A u v = A v u) (hTrace : Matrix.trace A = 0)
    (hRow : ∀ u : V, ∑ v : V, A u v = (k : ℚ))
    (hSq : A * A = ((k : ℚ) - 1) • (1 : Matrix V V ℚ) + Matrix.of (fun _ _ => (1 : ℚ))) :
    False := by
  let Tfull : (V → ℚ) →ₗ[ℚ] (V → ℚ) := Matrix.toLin' A
  let ones : V → ℚ := fun _ => (1 : ℚ)
  let sumLin : (V → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ v : V, x v
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
  let W : Submodule ℚ (V → ℚ) := LinearMap.ker sumLin
  let L : Submodule ℚ (V → ℚ) := Submodule.span ℚ ({ones} : Set (V → ℚ))
  have hn_ne : (Fintype.card V : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hones_ne : ones ≠ 0 := fun h0 => by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 := congrFun h0 v₀; simp [ones] at h1
  have hT_ones : Tfull ones = (k : ℚ) • ones := by
    ext u; change ∑ v : V, A u v * (1 : ℚ) = (k : ℚ) * 1; simp [hRow u]
  have hL_inv : ∀ x ∈ L, Tfull x ∈ L := by
    intro x hx; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hT_ones, smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨a * (k : ℚ), rfl⟩
  have hW_inv : ∀ x ∈ W, Tfull x ∈ W := by
    intro x hx
    have hxsum : ∑ v : V, x v = 0 := LinearMap.mem_ker.mp hx
    change ∑ u : V, ∑ v : V, A u v * x v = 0
    rw [Finset.sum_comm]
    have hinner : ∀ v : V, ∑ u : V, A u v * x v = (k : ℚ) * x v := fun v => by
      rw [← Finset.sum_mul, Finset.sum_congr rfl (fun u _ => hSymm u v), hRow v]
    rw [Finset.sum_congr rfl fun v _ => hinner v, ← Finset.mul_sum, hxsum, mul_zero]
  have hLW_compl : IsCompl L W := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hxL, hxW⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxL
      have h0 : ∑ v : V, (a • ones) v = 0 := LinearMap.mem_ker.mp hxW
      have h1 : a * (Fintype.card V : ℚ) = 0 := by
        simpa [ones, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using h0
      simp [(mul_eq_zero.mp h1).resolve_right hn_ne]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      set a : ℚ := (∑ v : V, x v) / (Fintype.card V : ℚ)
      have hxW : x - a • ones ∈ W := by
        change ∑ v : V, (x v - a * (1 : ℚ)) = 0
        rw [Finset.sum_sub_distrib]
        simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hmul : (Fintype.card V : ℚ) * a = ∑ v : V, x v := by simp only [a]; field_simp [hn_ne]
        linarith
      have hsum_eq : a • ones + (x - a • ones) = x := by abel
      rw [← hsum_eq]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩) hxW
  have hTr_full : LinearMap.trace ℚ (V → ℚ) Tfull = 0 := by rw [Matrix.trace_toLin'_eq, hTrace]
  have hTr_L : LinearMap.trace ℚ L (Tfull.restrict hL_inv) = (k : ℚ) := by
    have hL_act : Tfull.restrict hL_inv = (k : ℚ) • LinearMap.id := by
      apply LinearMap.ext; intro y; apply Subtype.ext
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.2
      change Tfull y.1 = (k : ℚ) • y.1
      rw [← ha, map_smul, hT_ones, smul_smul, smul_smul, mul_comm]
    rw [hL_act, map_smul, LinearMap.trace_id ℚ L, finrank_span_singleton hones_ne]
    simp
  have hTr_split := trace_eq_add_of_isCompl hLW_compl Tfull hL_inv hW_inv
  have hTr_W : LinearMap.trace ℚ W (Tfull.restrict hW_inv) = -(k : ℚ) := by linarith
  have hSqW : ∀ x ∈ W, Tfull (Tfull x) = ((k : ℚ) - 1) • x := by
    intro x hx
    have hxsum : ∑ v : V, x v = 0 := LinearMap.mem_ker.mp hx
    ext u
    have hcomp : Tfull (Tfull x) u = ((A * A).mulVec x) u := by
      change (A.mulVec (A.mulVec x)) u = ((A * A).mulVec x) u; rw [Matrix.mulVec_mulVec]
    rw [hcomp, hSq]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hJx : (Matrix.of (fun _ _ : V => (1 : ℚ))).mulVec x u = 0 := by
      simp [Matrix.mulVec, dotProduct, hxsum]
    rw [hJx, add_zero]
  have hk1 : 1 ≤ k := by linarith
  by_cases hsq_nat : ∃ h : ℕ, h * h = k - 1
  · obtain ⟨h, hh⟩ := hsq_nat
    have hh_pos : 1 ≤ h := by
      by_contra hh0; push Not at hh0
      have h0 : h = 0 := Nat.lt_one_iff.mp hh0
      rw [h0, mul_zero] at hh
      zify [hk1] at hh; linarith
    have hh_ne : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hh_sqQ : (h : ℚ) * (h : ℚ) = (k : ℚ) - 1 := by
      have h1 : ((h * h : ℕ) : ℚ) = ((k - 1 : ℕ) : ℚ) := congrArg Nat.cast hh
      rwa [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at h1
    let TW : W →ₗ[ℚ] W := Tfull.restrict hW_inv
    have hTW_sq : ∀ x : W, TW (TW x) = ((h : ℚ) * (h : ℚ)) • x := fun x => Subtype.ext (by
      change Tfull (Tfull x.1) = ((h : ℚ) * (h : ℚ)) • x.1; rw [hSqW x.1 x.2, hh_sqQ])
    let Epos : Submodule ℚ W := LinearMap.ker (TW - (h : ℚ) • LinearMap.id)
    let Eneg : Submodule ℚ W := LinearMap.ker (TW + (h : ℚ) • LinearMap.id)
    have hEpos_eq : ∀ x : W, x ∈ Epos ↔ TW x = (h : ℚ) • x := fun x => by
      simp [Epos, LinearMap.mem_ker, sub_eq_zero]
    have hEneg_eq : ∀ x : W, x ∈ Eneg ↔ TW x = -((h : ℚ) • x) := fun x => by
      simp [Eneg, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
    have hEpos_inv : ∀ x ∈ Epos, TW x ∈ Epos := fun x hx => by
      rw [hEpos_eq] at hx ⊢; rw [hx, map_smul, hx]
    have hEneg_inv : ∀ x ∈ Eneg, TW x ∈ Eneg := fun x hx => by
      rw [hEneg_eq] at hx ⊢; rw [hx, map_neg, map_smul, hx]
    have hE_compl : IsCompl Epos Eneg := by
      rw [isCompl_iff]
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        intro x ⟨h1, h2⟩
        have h1' : x ∈ Epos := h1
        have h2' : x ∈ Eneg := h2
        rw [hEpos_eq] at h1'; rw [hEneg_eq] at h2'
        have hsum : ((2 : ℚ) * (h : ℚ)) • x = 0 := by
          have hadd0 : (h : ℚ) • x + (h : ℚ) • x = 0 := by
            have heq : (h : ℚ) • x = -((h : ℚ) • x) := h1'.symm.trans h2'
            calc
              (h : ℚ) • x + (h : ℚ) • x = (h : ℚ) • x + -((h : ℚ) • x) :=
                congrArg ((h : ℚ) • x + ·) heq
              _ = 0 := add_neg_cancel _
          rw [← add_smul] at hadd0
          simpa [two_mul] using hadd0
        exact (smul_eq_zero.mp hsum).resolve_left (mul_ne_zero (by norm_num) hh_ne)
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        set c2 : ℚ := (2 * (h : ℚ))⁻¹
        have hc2 : (2 : ℚ) * (h : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hh_ne
        let x1 : W := c2 • ((h : ℚ) • x + TW x)
        let x2 : W := c2 • ((h : ℚ) • x - TW x)
        have hx1 : x1 ∈ Epos := by
          rw [hEpos_eq]; apply Subtype.ext; ext v
          have hsqv := congrFun (congrArg Subtype.val (hTW_sq x)) v
          simp only [x1, map_smul, map_add, Submodule.coe_smul_of_tower, Submodule.coe_add,
            Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hsqv ⊢
          rw [hsqv]; ring
        have hx2 : x2 ∈ Eneg := by
          rw [hEneg_eq]; apply Subtype.ext; ext v
          have hsqv := congrFun (congrArg Subtype.val (hTW_sq x)) v
          simp only [x2, map_smul, map_sub, Submodule.coe_smul_of_tower, Submodule.coe_sub,
            Submodule.coe_neg, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at hsqv ⊢
          rw [hsqv]; ring
        have hadd : x1 + x2 = x := by
          apply Subtype.ext; ext v
          simp only [x1, x2, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sub,
            Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, c2]
          field_simp [hh_ne]
          ring
        rw [← hadd]
        exact Submodule.add_mem_sup hx1 hx2
    have : Module.Free ℚ Epos := Module.Free.of_divisionRing ℚ Epos
    have : Module.Free ℚ Eneg := Module.Free.of_divisionRing ℚ Eneg
    have hTr_pos : LinearMap.trace ℚ Epos (TW.restrict hEpos_inv) =
        (h : ℚ) * (Module.finrank ℚ Epos : ℚ) := by
      have hact : TW.restrict hEpos_inv = (h : ℚ) • LinearMap.id := by
        apply LinearMap.ext; intro y; apply Subtype.ext
        exact (hEpos_eq y.1).mp y.2
      rw [hact, map_smul, LinearMap.trace_id ℚ Epos, smul_eq_mul]
    have hTr_neg : LinearMap.trace ℚ Eneg (TW.restrict hEneg_inv) =
        (-(h : ℚ)) * (Module.finrank ℚ Eneg : ℚ) := by
      have hact : TW.restrict hEneg_inv = (-(h : ℚ)) • LinearMap.id := by
        apply LinearMap.ext; intro y; apply Subtype.ext
        have h1 := (hEneg_eq y.1).mp y.2
        simpa [neg_smul] using h1
      rw [hact, map_smul, LinearMap.trace_id ℚ Eneg, smul_eq_mul]
    have hTr_E := trace_eq_add_of_isCompl hE_compl TW hEpos_inv hEneg_inv
    have hEqQ : -(k : ℚ) =
        ((Module.finrank ℚ Epos : ℚ) - (Module.finrank ℚ Eneg : ℚ)) * (h : ℚ) := by
      have h1 : -(k : ℚ) =
          (h : ℚ) * (Module.finrank ℚ Epos : ℚ) + (-(h : ℚ)) * (Module.finrank ℚ Eneg : ℚ) := by
        rw [← hTr_W, hTr_E, hTr_pos, hTr_neg]
      linarith
    have hEqZ : -(k : ℤ) =
        ((Module.finrank ℚ Epos : ℤ) - (Module.finrank ℚ Eneg : ℤ)) * (h : ℤ) :=
      Int.cast_injective (α := ℚ) (by push_cast; exact hEqQ)
    have hkdvd : (h : ℤ) ∣ (k : ℤ) :=
      ⟨-((Module.finrank ℚ Epos : ℤ) - (Module.finrank ℚ Eneg : ℤ)), by linarith⟩
    have hk_eqZ : (k : ℤ) = (h : ℤ) * (h : ℤ) + 1 := by zify [hk1] at hh; linarith
    have h1dvd : (h : ℤ) ∣ 1 := by
      rw [hk_eqZ] at hkdvd
      simpa using dvd_sub hkdvd (dvd_mul_right (h : ℤ) (h : ℤ))
    have hh1 : h = 1 := Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp h1dvd)
    rw [hh1, mul_one] at hh
    zify [hk1] at hh; linarith
  · have hc_eq : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    have hNoSq : ∀ q : ℚ, q * q ≠ (k : ℚ) - 1 := fun q =>
      hc_eq ▸ no_rat_sq_of_no_nat_sq hsq_nat q
    have hTr0 : LinearMap.trace ℚ W (Tfull.restrict hW_inv) = 0 :=
      trace_eq_zero_of_no_rat_sq A hSymm ((k : ℚ) - 1) hNoSq W hSqW
        (Module.finrank ℚ W) W le_rfl rfl hW_inv
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by linarith)
    linarith

end PureRationalSpectral

section MainTheoremAndWindmill

/-- **The Friendship Theorem (Erdős–Rényi–Sós, 1966):**
In every finite nonempty friendship graph, there exists a universal ("politician") vertex
adjacent to every other vertex. -/
theorem friendship_theorem {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hF : IsFriendshipGraph G) :
    ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v := by
  by_contra hno
  obtain ⟨k, hk2, hreg, hcard, hsq, htr⟩ := friendship_regular_of_no_politician G hF hno
  rcases Nat.eq_or_lt_of_le hk2 with rfl | hk_gt
  · obtain ⟨u₀⟩ := ‹Nonempty V›
    have hcard3 : Fintype.card V = 3 := by simpa using hcard
    have hsub : G.neighborFinset u₀ ⊆ Finset.univ.erase u₀ := fun v hv =>
      Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u₀ v).mp hv)).symm, Finset.mem_univ v⟩
    have hcard_le : (Finset.univ.erase u₀).card ≤ (G.neighborFinset u₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, hcard3,
        G.card_neighborFinset_eq_degree, hreg u₀]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
    refine hno ⟨u₀, fun v hvu => (SimpleGraph.mem_neighborFinset G u₀ v).mp ?_⟩
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
  · exact friendship_no_regular_gt_two (adjMatrixQ G) k hk_gt
      (adjMatrixQ_symm G) htr (fun u => by rw [adjMatrixQ_row_sum G u, hreg u]) hsq

/-- Adjacency relation for the `t`-blade windmill graph on `Option (Fin t × Bool)` (`2 * t + 1`
vertices). -/
def windmillAdj (t : ℕ) : Option (Fin t × Bool) → Option (Fin t × Bool) → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some (i, b), some (j, c) => i = j ∧ b ≠ c

instance instDecidableWindmillAdj (t : ℕ) : DecidableRel (windmillAdj t) := fun u v => by
  cases u with
  | none => cases v with | none => exact isFalse id | some _ => exact isTrue trivial
  | some _ => cases v with | none => exact isTrue trivial | some _ => dsimp [windmillAdj]; infer_instance

/-- The `t`-blade **windmill graph** `W_t` on `2 * t + 1` vertices (`Option (Fin t × Bool)`). -/
def windmillGraph (t : ℕ) : SimpleGraph (Option (Fin t × Bool)) where
  Adj := windmillAdj t
  symm := ⟨fun u v h => by
    cases u <;> cases v
    · exact h
    · trivial
    · trivial
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    cases u
    · exact h
    · exact h.2 rfl⟩

instance instDecidableRelWindmillGraph (t : ℕ) : DecidableRel (windmillGraph t).Adj :=
  instDecidableWindmillAdj t

/-- The `t`-blade windmill graph has exactly `2 * t + 1` vertices. -/
theorem windmillGraph_card (t : ℕ) : Fintype.card (Option (Fin t × Bool)) = 2 * t + 1 := by
  simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- Sharpness construction: for every `t : ℕ`, `windmillGraph t` is a friendship graph. -/
theorem windmillGraph_isFriendship (t : ℕ) : IsFriendshipGraph (windmillGraph t) := by
  intro u v huv
  cases u with
  | none =>
      cases v with
      | none => exact False.elim (huv rfl)
      | some q =>
          rcases q with ⟨j, c⟩
          refine ⟨some (j, !c), ⟨trivial, rfl, by cases c <;> simp⟩, fun w ⟨h1, h2⟩ => ?_⟩
          cases w with
          | none => exact False.elim h1
          | some r =>
              rcases r with ⟨k, d⟩; rcases h2 with ⟨hjk, hcd⟩; subst hjk
              cases c <;> cases d <;> simp_all
  | some p =>
      rcases p with ⟨i, b⟩
      cases v with
      | none =>
          refine ⟨some (i, !b), ⟨⟨rfl, by cases b <;> simp⟩, trivial⟩, fun w ⟨h1, h2⟩ => ?_⟩
          cases w with
          | none => exact False.elim h2
          | some r =>
              rcases r with ⟨k, d⟩; rcases h1 with ⟨hik, hbd⟩; subst hik
              cases b <;> cases d <;> simp_all
      | some q =>
          rcases q with ⟨j, c⟩
          refine ⟨none, ⟨trivial, trivial⟩, fun w ⟨h1, h2⟩ => ?_⟩
          cases w with
          | none => rfl
          | some r =>
              rcases r with ⟨k, d⟩; rcases h1 with ⟨hik, hbd⟩; rcases h2 with ⟨hjk, hcd⟩
              subst hik; subst hjk
              have hbc : b = c := by cases b <;> cases c <;> cases d <;> simp_all
              subst hbc; exact False.elim (huv rfl)

/-- The hub vertex `none` is a universal politician vertex of `windmillGraph t`. -/
theorem windmillGraph_hasPolitician (t : ℕ) :
    ∃ u : Option (Fin t × Bool), ∀ v : Option (Fin t × Bool), v ≠ u → (windmillGraph t).Adj u v :=
  ⟨none, fun v hv => by cases v with | none => exact False.elim (hv rfl) | some _ => trivial⟩

end MainTheoremAndWindmill

end ExactFlickerTheorem.Research.PegBoardSprint34
