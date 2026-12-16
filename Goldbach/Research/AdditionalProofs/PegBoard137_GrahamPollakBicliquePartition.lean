import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Peg Board #137 — Graham–Pollak Biclique Partition Theorem (`AlonSaksSeymourConjecture.lean`)

Full pure-discrete formalization of the Graham–Pollak Theorem (1971) via Tverberg's
elementary rational-quadratic proof (1982), closing the unclaimed `research solved`
target `alon_saks_seymour_conjecture.variants.graham_pollak` from
`FormalConjectures/Wikipedia/AlonSaksSeymourConjecture.lean`.

Companion targets in the same upstream file (`alon_saks_seymour_conjecture` and
`alon_saks_seymour_conjecture.variants.huang_sudakov`) are not claimed by this module.
-/

open SimpleGraph Finset

namespace PegBoard137_GrahamPollakBicliquePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership of the (unordered) pair `u, v` in the biclique with sides `A` and `B`. -/
def InBiclique (A B : Finset V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- A family of `k` bicliques with sides `A i`, `B i` is a biclique partition of `G` if the
sides are disjoint and every edge of `G` lies in exactly one of the bicliques (and every
biclique pair is an edge of `G`). -/
structure IsBicliquePartition (G : SimpleGraph V) (k : ℕ) (A B : Fin k → Finset V) : Prop where
  disjoint : ∀ i, Disjoint (A i) (B i)
  adj_iff : ∀ u v, G.Adj u v ↔ ∃ i, InBiclique (A i) (B i) u v
  unique : ∀ u v i j, InBiclique (A i) (B i) u v → InBiclique (A j) (B j) u v → i = j

/-- The biclique partition number `bp(G)`: the least number of edge-disjoint complete
bipartite subgraphs whose edge sets partition `E(G)`. -/
noncomputable def bicliquePartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ A B : Fin k → Finset V, IsBicliquePartition G k A B}

omit [Fintype V] [DecidableEq V] in
/-- The empty family is a biclique partition of the empty graph. -/
lemma isBicliquePartition_bot :
    IsBicliquePartition (⊥ : SimpleGraph V) 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) where
  disjoint i := Fin.elim0 i
  adj_iff u v := by simp
  unique u v i := Fin.elim0 i

omit [Fintype V] [DecidableEq V] in
/-- The empty graph has biclique partition number `0`. -/
lemma bicliquePartitionNumber_bot : bicliquePartitionNumber (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨_, _, isBicliquePartition_bot⟩)

omit [Fintype V] [DecidableEq V] in
/-- The conjectured inequality holds for the empty graph. -/
theorem alon_saks_seymour_conjecture_bot :
    (⊥ : SimpleGraph V).chromaticNumber ≤ bicliquePartitionNumber (⊥ : SimpleGraph V) + 1 := by
  rw [bicliquePartitionNumber_bot, Nat.cast_zero, zero_add]
  exact Colorable.chromaticNumber_le ⟨⟨fun _ => 0, fun h => by simp at h⟩⟩

/-! ### Part 1: Self-contained rational homogeneous linear system kernel lemma -/

/-- Any homogeneous system of `m` rational linear equations over a finite variable set `S`
with `m < S.card` admits a nontrivial rational solution supported on `S`. -/
theorem exists_nonzero_ker_finset {ι : Type*} [DecidableEq ι] :
    ∀ {m : ℕ} {S : Finset ι}, m < S.card →
    ∀ (M : Fin m → ι → ℚ),
    ∃ x : ι → ℚ, (∃ j ∈ S, x j ≠ 0) ∧ ∀ i : Fin m, ∑ j ∈ S, M i j * x j = 0
  | 0, S, hlt, _ => by
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hlt
      exact ⟨fun _ => 1, ⟨j₀, hj₀, one_ne_zero⟩, fun i => Fin.elim0 i⟩
  | m + 1, S, hlt, M => by
      by_cases hzero : ∀ j ∈ S, M 0 j = 0
      · have hlt' : m < S.card := Nat.lt_of_succ_lt hlt
        obtain ⟨x, hxne, hxeq⟩ := exists_nonzero_ker_finset hlt' (fun i j => M i.succ j)
        refine ⟨x, hxne, fun i => Fin.cases ?_ ?_ i⟩
        · exact Finset.sum_eq_zero fun j hj => by rw [hzero j hj, zero_mul]
        · intro i'
          exact hxeq i'
      · push Not at hzero
        obtain ⟨p, hpS, hpne⟩ := hzero
        let S' : Finset ι := S.erase p
        have hcard' : S'.card + 1 = S.card := Finset.card_erase_add_one hpS
        have hlt' : m < S'.card := by linarith
        let M' : Fin m → ι → ℚ :=
          fun i j => M i.succ j - (M i.succ p / M 0 p) * M 0 j
        obtain ⟨y, ⟨j₀, hj₀S', hj₀ne⟩, hyeq⟩ := exists_nonzero_ker_finset hlt' M'
        let x : ι → ℚ :=
          fun j => if j = p then -(∑ k ∈ S', M 0 k * y k) / M 0 p else y j
        have hx_erase : ∀ j ∈ S', x j = y j := by
          intro j hj
          have hjp : j ≠ p := Finset.ne_of_mem_erase hj
          simp [x, hjp]
        have hx_p : x p = -(∑ k ∈ S', M 0 k * y k) / M 0 p := by simp [x]
        refine ⟨x, ⟨j₀, Finset.mem_of_mem_erase hj₀S', ?_⟩, fun i => Fin.cases ?_ ?_ i⟩
        · rw [hx_erase j₀ hj₀S']
          exact hj₀ne
        · rw [← Finset.add_sum_erase S (fun j => M 0 j * x j) hpS]
          have hsum_eq : ∑ j ∈ S', M 0 j * x j = ∑ j ∈ S', M 0 j * y j :=
            Finset.sum_congr rfl fun j hj => by rw [hx_erase j hj]
          rw [hsum_eq, hx_p, mul_div_cancel₀ _ hpne, neg_add_cancel]
        · intro i'
          rw [← Finset.add_sum_erase S (fun j => M i'.succ j * x j) hpS]
          have hsum_eq : ∑ j ∈ S', M i'.succ j * x j = ∑ j ∈ S', M i'.succ j * y j :=
            Finset.sum_congr rfl fun j hj => by rw [hx_erase j hj]
          rw [hsum_eq, hx_p]
          have hstep :
              M i'.succ p * (-(∑ k ∈ S', M 0 k * y k) / M 0 p) +
                ∑ j ∈ S', M i'.succ j * y j =
              ∑ j ∈ S', M' i' j * y j := by
            have h1 :
                M i'.succ p * (-(∑ k ∈ S', M 0 k * y k) / M 0 p) =
                  -((M i'.succ p / M 0 p) * ∑ k ∈ S', M 0 k * y k) := by
              ring
            rw [h1, Finset.mul_sum, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [M']
            ring
          rw [hstep, hyeq i']

/-! ### Part 2: Upper bound — explicit `(n - 1)` star biclique partition of `K_n` -/

/-- Explicit star biclique partition of `completeGraph (Fin n)` into `n - 1` bicliques:
the `i`-th biclique has left side `{i}` and right side `{j | i < j}`. -/
theorem isBicliquePartition_completeGraph_star (n : ℕ) :
    IsBicliquePartition (completeGraph (Fin n)) (n - 1)
      (fun i => {⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩})
      (fun i => Finset.univ.filter fun j : Fin n => i.1 < j.1) where
  disjoint i := by
    rw [Finset.disjoint_singleton_left]
    simp
  adj_iff u v := by
    constructor
    · intro huv
      change u ≠ v at huv
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
      · have hu_lt : u.1 < n - 1 := by
          have hv : v.1 < n := v.2
          have h1 : u.1 + 1 ≤ v.1 := hlt
          exact Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_lt h1 hv)
        refine ⟨⟨u.1, hu_lt⟩, Or.inl ⟨?_, ?_⟩⟩
        · simp
        · simpa using hlt
      · have hv_lt : v.1 < n - 1 := by
          have hu : u.1 < n := u.2
          have h1 : v.1 + 1 ≤ u.1 := hgt
          exact Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_lt h1 hu)
        refine ⟨⟨v.1, hv_lt⟩, Or.inr ⟨?_, ?_⟩⟩
        · simpa using hgt
        · simp
    · rintro ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        change u ≠ v
        intro heq
        subst heq
        rw [hu] at hv
        exact Nat.lt_irrefl _ hv
      · simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        change u ≠ v
        intro heq
        subst heq
        rw [hv] at hu
        exact Nat.lt_irrefl _ hu
  unique u v i j hi hj := by
    have extract : ∀ k : Fin (n - 1),
        InBiclique {⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.sub_le n 1)⟩}
          (Finset.univ.filter fun w : Fin n => k.1 < w.1) u v →
        k.1 = min u.1 v.1 := by
      intro k hk
      rcases hk with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        have hu' : u.1 = k.1 := congrArg Fin.val hu
        rw [hu']
        exact (Nat.min_eq_left (Nat.le_of_lt (hu' ▸ hv))).symm
      · simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        have hv' : v.1 = k.1 := congrArg Fin.val hv
        rw [hv']
        exact (Nat.min_eq_right (Nat.le_of_lt (hv' ▸ hu))).symm
    exact Fin.ext ((extract i hi).trans (extract j hj).symm)

/-- Upper bound: `bp(K_n) ≤ n - 1`. -/
theorem bicliquePartitionNumber_completeGraph_le (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) ≤ n - 1 :=
  Nat.sInf_le ⟨_, _, isBicliquePartition_completeGraph_star n⟩

/-! ### Part 3: Lower bound — Tverberg's (1982) rational quadratic proof -/

/-- Exact decomposition of the off-diagonal bilinear sum over a biclique partition of `K_n`. -/
private lemma offDiag_sum_eq_biclique_sum {n k : ℕ} {A B : Fin k → Finset (Fin n)}
    (hpart : IsBicliquePartition (completeGraph (Fin n)) k A B) (x : Fin n → ℚ) :
    ∑ p ∈ Finset.offDiag (Finset.univ : Finset (Fin n)), x p.1 * x p.2 =
      ∑ i : Fin k,
        ((∑ u ∈ A i, x u) * (∑ v ∈ B i, x v) + (∑ u ∈ B i, x u) * (∑ v ∈ A i, x v)) := by
  let S : Fin k → Finset (Fin n × Fin n) := fun i => A i ×ˢ B i ∪ B i ×ˢ A i
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hmi : InBiclique (A i) (B i) p.1 p.2 := by
      simp only [S, Finset.mem_union, Finset.mem_product] at hpi
      exact hpi
    have hmj : InBiclique (A j) (B j) p.1 p.2 := by
      simp only [S, Finset.mem_union, Finset.mem_product] at hpj
      exact hpj
    exact hij (hpart.unique p.1 p.2 i j hmi hmj)
  have hEq :
      Finset.offDiag (Finset.univ : Finset (Fin n)) =
        (Finset.univ : Finset (Fin k)).biUnion S := by
    ext ⟨u, v⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion,
      S, Finset.mem_union, Finset.mem_product]
    exact hpart.adj_iff u v
  rw [hEq, Finset.sum_biUnion hS_disj]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hAB : Disjoint (A i ×ˢ B i) (B i ×ˢ A i) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.mp (hpart.disjoint i) hp1.1 hp2.1
  rw [Finset.sum_union hAB, Finset.sum_product, Finset.sum_product]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]

/-- Lower bound (Graham–Pollak 1971, Tverberg 1982): every biclique partition of `K_n`
requires at least `n - 1` bicliques. -/
theorem graham_pollak_lower {n k : ℕ} {A B : Fin k → Finset (Fin n)}
    (hpart : IsBicliquePartition (completeGraph (Fin n)) k A B) :
    n - 1 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hkn : k + 1 < n := by
    cases n with
    | zero => simp at hlt
    | succ m =>
      simp only [Nat.add_sub_cancel] at hlt
      exact Nat.succ_lt_succ hlt
  have hcard : k + 1 < (Finset.univ : Finset (Fin n)).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hkn
  let M : Fin (k + 1) → Fin n → ℚ := fun i v =>
    Fin.cases (1 : ℚ) (fun j => if v ∈ A j then 1 else 0) i
  obtain ⟨x, ⟨v₀, _, hv₀ne⟩, hxeq⟩ := exists_nonzero_ker_finset hcard M
  have hsum_all : ∑ v : Fin n, x v = 0 := by
    have h0 := hxeq 0
    simp only [M, Fin.cases_zero, one_mul] at h0
    exact h0
  have hsum_A : ∀ i : Fin k, ∑ v ∈ A i, x v = 0 := by
    intro i
    have hi := hxeq i.succ
    simp only [M, Fin.cases_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter] at hi
    exact hi
  have hoff : ∑ p ∈ Finset.offDiag (Finset.univ : Finset (Fin n)), x p.1 * x p.2 = 0 := by
    rw [offDiag_sum_eq_biclique_sum hpart x]
    exact Finset.sum_eq_zero fun i _ => by rw [hsum_A i, zero_mul, mul_zero, add_zero]
  have hsq : ∑ v : Fin n, x v * x v = 0 := by
    have htot :
        ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          x p.1 * x p.2 = 0 := by
      rw [Finset.sum_product]
      calc
        ∑ u : Fin n, ∑ v : Fin n, x u * x v
            = ∑ u : Fin n, x u * ∑ v : Fin n, x v :=
              Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by simp [hsum_all]
    have hsplit :
        ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          x p.1 * x p.2 =
        (∑ v : Fin n, x v * x v) +
          ∑ p ∈ Finset.offDiag (Finset.univ : Finset (Fin n)), x p.1 * x p.2 := by
      rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
      congr 1
      rw [Finset.sum_diag]
    linarith
  have hpos : (0 : ℚ) < x v₀ * x v₀ := mul_self_pos.mpr hv₀ne
  have hle : x v₀ * x v₀ ≤ ∑ v : Fin n, x v * x v :=
    Finset.single_le_sum (f := fun v : Fin n => x v * x v)
      (fun v _ => mul_self_nonneg (x v)) (Finset.mem_univ v₀)
  linarith

/-- **The Graham–Pollak theorem (1971).**
Exact upstream target `alon_saks_seymour_conjecture.variants.graham_pollak`:
`bicliquePartitionNumber (completeGraph (Fin n)) = n - 1`. -/
theorem alon_saks_seymour_conjecture_graham_pollak (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) = n - 1 := by
  apply le_antisymm (bicliquePartitionNumber_completeGraph_le n)
  exact le_csInf ⟨n - 1, _, _, isBicliquePartition_completeGraph_star n⟩
    fun k ⟨_, _, hpart⟩ => graham_pollak_lower hpart

end PegBoard137_GrahamPollakBicliquePartition
