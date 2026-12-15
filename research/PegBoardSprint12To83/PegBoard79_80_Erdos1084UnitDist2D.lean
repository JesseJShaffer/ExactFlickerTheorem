import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-!
# Peg Board Points #79–#80 — Erdős Problem 1084 (2D Unit-Distance Upper Bounds)

Unconditional Lean 4.36 proofs of two unclaimed targets from
`FormalConjectures/ErdosProblems/1084.lean`:

1. `Erdos1084.erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n`
2. `Erdos1084.erdos_1084.variants.upper_d2 : ∃ c > (0 : ℝ), ∀ n > 0, f 2 n < 3 * n - c * sqrt n`

The helper definitions (`ℝ^ d`, `Metric.IsSeparated'`, `unitDistNum`, and `Erdos1084.f`)
are inlined verbatim from `FormalConjecturesForMathlib/Geometry/Euclidean.lean`,
`FormalConjecturesForMathlib/Topology/MetricSpace/MetricSeparated.lean`,
`FormalConjecturesForMathlib/Geometry/Metric.lean`, and
`FormalConjectures/ErdosProblems/1084.lean`.

Proof outline (purely algebraic and discrete, no trigonometry or planarity):
1. Partition the unit circle `S¹ ⊆ ℝ²` into six algebraic half-open sectors of chord length `< 1`.
   Each sector holds at most one unit neighbor of `p`, giving `deg(p) ≤ 6`.
   Moreover, if `deg(p) = 6`, both right-pointing sectors (`dx > 0`, `dy ∈ [0, 1]` and
   `dy ∈ [-1, 0]`) are occupied; and the lexicographically largest point has `deg ≤ 3`.
2. Induct on `s.card` to reduce to connected unit-distance graphs (using `√a + √b ≥ √(a + b)`).
3. For a connected 1-separated set of size `n`, a `1/2 × 1/2` grid pigeonhole yields
   `max W H ≥ (√n - 1) / 2`. After swapping coordinates if needed, `⌊H / 3⌋ + 1` disjoint
   horizontal strips of height `2` are each hit by the connected walk; the rightmost point of
   each strip cannot have degree `6` (by the occupied right-pointing sectors), giving
   `∑ (6 - deg p) ≥ max 3 (⌊H / 3⌋ + 1)` and hence `unitDistNum s ≤ 3 n - (1 / 25) √n`.
-/

open scoped ENNReal Finset

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

namespace Metric

/-- A set `s` is `≥ ε`-separated if its elements are pairwise at distance greater or equal to
`ε` from each other. -/
def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)

end Metric

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

open Finset Filter Metric Real
open scoped EuclideanGeometry

namespace Erdos1084

variable {n : ℕ}

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` 1-separated
points in `ℝ^d` make. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ d))), unitDistNum s

section Helpers

private lemma isSeparated_one_iff {X : Type*} [MetricSpace X] {s : Finset X} :
    IsSeparated' 1 (s : Set X) ↔ ∀ p ∈ s, ∀ q ∈ s, p ≠ q → 1 ≤ dist p q := by
  constructor
  · intro h p hp q hq hpq
    have h1 := h hp hq hpq
    dsimp only at h1
    rw [edist_dist] at h1
    exact ENNReal.one_le_ofReal.mp h1
  · intro h p hp q hq hpq
    rw [edist_dist]
    exact ENNReal.one_le_ofReal.mpr (h p hp q hq hpq)

private lemma dist_sq_eq (p q : ℝ^ 2) :
    (dist p q) ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma dist_eq_one_iff (p q : ℝ^ 2) :
    dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
  constructor
  · intro h
    rw [← dist_sq_eq, h, one_pow]
  · intro h
    have hsq : (dist p q) ^ 2 = 1 ^ 2 := by rw [dist_sq_eq, h, one_pow]
    have hnn : 0 ≤ dist p q := dist_nonneg
    nlinarith

private lemma one_le_dist_iff (p q : ℝ^ 2) :
    1 ≤ dist p q ↔ 1 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  have hnn : 0 ≤ dist p q := dist_nonneg
  rw [← dist_sq_eq]
  constructor <;> intro h <;> nlinarith

private noncomputable def unitNbrs (s : Finset (ℝ^ 2)) (p : ℝ^ 2) : Finset (ℝ^ 2) :=
  s.filter (fun q => dist p q = 1)

private lemma mem_unitNbrs {s : Finset (ℝ^ 2)} {p q : ℝ^ 2} :
    q ∈ unitNbrs s p ↔ q ∈ s ∧ dist p q = 1 := by
  simp [unitNbrs]

private lemma two_mul_unitDistNum_eq_sum_deg (s : Finset (ℝ^ 2)) :
    2 * unitDistNum s = ∑ p ∈ s, (unitNbrs s p).card := by
  classical
  let U : Finset (Sym2 (ℝ^ 2)) := s.sym2.filter (fun e => dist e.out.1 e.out.2 = 1)
  let D : Finset ((ℝ^ 2) × (ℝ^ 2)) := s.offDiag.filter (fun pq => dist pq.1 pq.2 = 1)
  have hD_sum : D.card = ∑ p ∈ s, (unitNbrs s p).card := by
    have hbi : D = s.biUnion (fun p => (unitNbrs s p).image (fun q => (p, q))) := by
      ext ⟨p, q⟩
      simp only [D, mem_filter, mem_offDiag, mem_biUnion, mem_image, mem_unitNbrs]
      constructor
      · rintro ⟨⟨hp, hq, _⟩, hd⟩
        exact ⟨p, hp, q, ⟨hq, hd⟩, rfl⟩
      · rintro ⟨p', hp', q', ⟨hq', hd⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hne : p' ≠ q' := by
          intro h; subst h; simp at hd
        exact ⟨⟨hp', hq', hne⟩, hd⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨q₂, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hD_U : D.card = 2 * U.card := by
    have hmaps : ∀ pq ∈ D, s(pq.1, pq.2) ∈ U := by
      intro ⟨p, q⟩ hpq
      simp only [D, mem_filter, mem_offDiag] at hpq
      simp only [U, mem_filter, mem_sym2_iff]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hpq.1.1
        · exact hpq.1.2.1
      · have hout : s((s(p, q)).out.1, (s(p, q)).out.2) = s(p, q) := Quot.out_eq _
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hpq.2
        · rw [h1, h2, dist_comm]; exact hpq.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ e ∈ U, (D.filter (fun pq => s(pq.1, pq.2) = e)).card = 2 := by
      intro e he
      simp only [U, mem_filter, mem_sym2_iff] at he
      have hne : e.out.1 ≠ e.out.2 := by
        intro h; rw [h, dist_self] at he; norm_num at he
      have hmem1 : e.out.1 ∈ s := he.1 e.out.1 (Sym2.out_fst_mem e)
      have hmem2 : e.out.2 ∈ s := he.1 e.out.2 (Sym2.out_snd_mem e)
      have heq : D.filter (fun pq => s(pq.1, pq.2) = e) =
          {(e.out.1, e.out.2), (e.out.2, e.out.1)} := by
        ext ⟨p, q⟩
        simp only [D, mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hmk⟩
          have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
          rw [← hout, Sym2.eq_iff] at hmk
          exact hmk
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hmem1, hmem2, hne⟩, he.2⟩, Quot.out_eq e⟩
          · exact ⟨⟨⟨hmem2, hmem1, hne.symm⟩, by rw [dist_comm]; exact he.2⟩,
              by rw [Sym2.eq_swap]; exact Quot.out_eq e⟩
      rw [heq, Finset.card_pair]
      intro hpair
      exact hne (Prod.mk.inj hpair).1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hD_sum, hD_U]
  rfl

/-- Six algebraic half-open sectors partitioning the unit circle `dx² + dy² = 1`. -/
private noncomputable def sector (dx dy : ℝ) : Fin 6 :=
  if 0 ≤ dy then
    if 1 / 2 < dx then 0
    else if -(1 / 2) < dx then 1
    else if 0 < dy then 2
    else 3
  else
    if dx < -(1 / 2) then 3
    else if dx < 1 / 2 then 4
    else 5

private lemma sector_zero_conflict {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hx₁ : 1 / 2 < x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 1 / 2 < x₂) (hy₂ : 0 ≤ y₂)
    (hd : 1 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) : False := by
  have hx1_le : x₁ ≤ 1 := by nlinarith
  have hx2_le : x₂ ≤ 1 := by nlinarith
  have hdx : (x₁ - x₂) ^ 2 < 1 / 4 := by nlinarith
  have hy1_sq : y₁ ^ 2 < 3 / 4 := by nlinarith
  have hy2_sq : y₂ ^ 2 < 3 / 4 := by nlinarith
  have hdy : (y₁ - y₂) ^ 2 < 3 / 4 := by
    by_cases h : y₁ ≤ y₂ <;> nlinarith
  linarith

private lemma sector_two_conflict {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hx₁ : x₁ ≤ -(1 / 2)) (hy₁ : 0 < y₁) (hx₂ : x₂ ≤ -(1 / 2)) (hy₂ : 0 < y₂)
    (hd : 1 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) : False := by
  have hx1_gt : -1 < x₁ := by nlinarith
  have hx2_gt : -1 < x₂ := by nlinarith
  have hdx : (x₁ - x₂) ^ 2 < 1 / 4 := by nlinarith
  have hy1_sq : y₁ ^ 2 ≤ 3 / 4 := by nlinarith
  have hy2_sq : y₂ ^ 2 ≤ 3 / 4 := by nlinarith
  have hdy : (y₁ - y₂) ^ 2 < 3 / 4 := by
    by_cases h : y₁ ≤ y₂ <;> nlinarith
  linarith

private lemma sector_one_conflict {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hx₁_lo : -(1 / 2) < x₁) (hx₁_hi : x₁ ≤ 1 / 2) (hy₁ : 0 ≤ y₁)
    (hx₂_lo : -(1 / 2) < x₂) (hx₂_hi : x₂ ≤ 1 / 2) (hy₂ : 0 ≤ y₂)
    (hd : 1 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) : False := by
  have hy1_pos : 0 < y₁ := by nlinarith
  have hy2_pos : 0 < y₂ := by nlinarith
  have hdot : x₁ * x₂ + y₁ * y₂ ≤ 1 / 2 := by nlinarith
  have hprod : 0 < y₁ * y₂ := mul_pos hy1_pos hy2_pos
  have hsq : (y₁ * y₂) ^ 2 ≤ (1 / 2 - x₁ * x₂) ^ 2 := by nlinarith
  have hval : (y₁ * y₂) ^ 2 = (1 - x₁ ^ 2) * (1 - x₂ ^ 2) := by
    have hy1_sq : y₁ ^ 2 = 1 - x₁ ^ 2 := by linarith
    have hy2_sq : y₂ ^ 2 = 1 - x₂ ^ 2 := by linarith
    calc (y₁ * y₂) ^ 2 = y₁ ^ 2 * y₂ ^ 2 := by ring
      _ = (1 - x₁ ^ 2) * (1 - x₂ ^ 2) := by rw [hy1_sq, hy2_sq]
  have hdiff : (1 - x₁ ^ 2) * (1 - x₂ ^ 2) - (1 / 2 - x₁ * x₂) ^ 2 =
      3 / 4 - x₁ ^ 2 - x₂ ^ 2 + x₁ * x₂ := by ring
  have hquad : 3 / 4 - x₁ ^ 2 - x₂ ^ 2 + x₁ * x₂ ≤ 0 := by linarith
  have hq1 : 0 ≤ 1 / 4 - x₁ ^ 2 := by nlinarith only [hx₁_lo, hx₁_hi]
  have hq2 : 0 ≤ 1 / 4 - x₂ ^ 2 := by nlinarith only [hx₂_lo, hx₂_hi]
  have hq3 : 0 < 1 / 4 + x₁ * x₂ := by
    by_cases h1s : 0 ≤ x₁ <;> by_cases h2s : 0 ≤ x₂ <;>
      nlinarith only [hx₁_lo, hx₁_hi, hx₂_lo, hx₂_hi, h1s, h2s]
  linarith

private lemma sector_spec {x y : ℝ} (hu : x ^ 2 + y ^ 2 = 1) :
    match sector x y with
    | 0 => 1 / 2 < x ∧ 0 ≤ y
    | 1 => -(1 / 2) < x ∧ x ≤ 1 / 2 ∧ 0 ≤ y
    | 2 => x ≤ -(1 / 2) ∧ 0 < y
    | 3 => x < -(1 / 2) ∧ y ≤ 0
    | 4 => -(1 / 2) ≤ x ∧ x < 1 / 2 ∧ y < 0
    | 5 => 1 / 2 ≤ x ∧ y < 0 := by
  unfold sector
  split_ifs with hy h1 h2 h3 h4 h5
  · exact ⟨h1, hy⟩
  · exact ⟨h2, not_lt.mp h1, hy⟩
  · exact ⟨not_lt.mp h2, h3⟩
  · have hy0 : y = 0 := le_antisymm (not_lt.mp h3) hy
    have hxle : x ≤ -(1 / 2) := not_lt.mp h2
    exact ⟨by nlinarith only [hu, hy0, hxle], by linarith⟩
  · exact ⟨h4, le_of_lt (not_le.mp hy)⟩
  · exact ⟨not_lt.mp h4, h5, not_le.mp hy⟩
  · exact ⟨not_lt.mp h5, not_le.mp hy⟩

private lemma sector_ne_of_dist_ge_one {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hd : 1 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    sector x₁ y₁ ≠ sector x₂ y₂ := by
  intro heq
  have hs1 := sector_spec h1
  have hs2 := sector_spec h2
  generalize hk : sector x₁ y₁ = k at hs1
  have hk2 : sector x₂ y₂ = k := heq.symm.trans hk
  rw [hk2] at hs2
  fin_cases k
  · exact sector_zero_conflict h1 h2 hs1.1 hs1.2 hs2.1 hs2.2 hd
  · exact sector_one_conflict h1 h2 hs1.1 hs1.2.1 hs1.2.2 hs2.1 hs2.2.1 hs2.2.2 hd
  · exact sector_two_conflict h1 h2 hs1.1 hs1.2 hs2.1 hs2.2 hd
  · exact sector_zero_conflict (x₁ := -x₁) (y₁ := -y₁) (x₂ := -x₂) (y₂ := -y₂)
      (by linarith) (by linarith) (by linarith [hs1.1]) (by linarith [hs1.2])
      (by linarith [hs2.1]) (by linarith [hs2.2]) (by linarith)
  · exact sector_one_conflict (x₁ := -x₁) (y₁ := -y₁) (x₂ := -x₂) (y₂ := -y₂)
      (by linarith) (by linarith) (by linarith [hs1.2.1]) (by linarith [hs1.1])
      (by linarith [hs1.2.2]) (by linarith [hs2.2.1]) (by linarith [hs2.1])
      (by linarith [hs2.2.2]) (by linarith)
  · exact sector_two_conflict (x₁ := -x₁) (y₁ := -y₁) (x₂ := -x₂) (y₂ := -y₂)
      (by linarith) (by linarith) (by linarith [hs1.1]) (by linarith [hs1.2])
      (by linarith [hs2.1]) (by linarith [hs2.2]) (by linarith)

private lemma sector_inj_on_unitNbrs {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    (p : ℝ^ 2) :
    Set.InjOn (fun q : ℝ^ 2 => sector (q 0 - p 0) (q 1 - p 1)) (unitNbrs s p : Set (ℝ^ 2)) := by
  intro q₁ hq₁ q₂ hq₂ heq
  by_contra hne
  rw [Finset.mem_coe, mem_unitNbrs] at hq₁ hq₂
  have h1 : (q₁ 0 - p 0) ^ 2 + (q₁ 1 - p 1) ^ 2 = 1 := by
    rw [← dist_eq_one_iff, dist_comm]; exact hq₁.2
  have h2 : (q₂ 0 - p 0) ^ 2 + (q₂ 1 - p 1) ^ 2 = 1 := by
    rw [← dist_eq_one_iff, dist_comm]; exact hq₂.2
  have hd_raw : 1 ≤ dist q₁ q₂ := isSeparated_one_iff.mp hsep q₁ hq₁.1 q₂ hq₂.1 hne
  have hd : 1 ≤ ((q₁ 0 - p 0) - (q₂ 0 - p 0)) ^ 2 + ((q₁ 1 - p 1) - (q₂ 1 - p 1)) ^ 2 := by
    have := (one_le_dist_iff q₁ q₂).mp hd_raw
    linarith
  exact sector_ne_of_dist_ge_one h1 h2 hd heq

private lemma deg_le_six {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) (p : ℝ^ 2) :
    (unitNbrs s p).card ≤ 6 := by
  classical
  have hinj := sector_inj_on_unitNbrs hsep p
  calc (unitNbrs s p).card
      = ((unitNbrs s p).image (fun q => sector (q 0 - p 0) (q 1 - p 1))).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_le_univ _
    _ = 6 := by simp

private lemma deg_eq_six_right_up {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    {p : ℝ^ 2} (h6 : (unitNbrs s p).card = 6) :
    ∃ q ∈ unitNbrs s p, p 0 < q 0 ∧ 0 ≤ q 1 - p 1 ∧ q 1 - p 1 ≤ 1 := by
  classical
  let img := (unitNbrs s p).image (fun q => sector (q 0 - p 0) (q 1 - p 1))
  have hcard : img.card = Fintype.card (Fin 6) := by
    rw [Finset.card_image_of_injOn (sector_inj_on_unitNbrs hsep p), h6, Fintype.card_fin]
  have huniv : img = Finset.univ := Finset.eq_univ_of_card img hcard
  have h0 : (0 : Fin 6) ∈ img := by rw [huniv]; exact Finset.mem_univ 0
  rcases Finset.mem_image.mp h0 with ⟨q, hq, hsec⟩
  have hq1 : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
    rw [← dist_eq_one_iff, dist_comm]; exact (mem_unitNbrs.mp hq).2
  have hsp := sector_spec hq1
  rw [hsec] at hsp
  exact ⟨q, hq, by linarith [hsp.1], hsp.2, by nlinarith [hq1]⟩

private lemma deg_eq_six_right_down {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    {p : ℝ^ 2} (h6 : (unitNbrs s p).card = 6) :
    ∃ q ∈ unitNbrs s p, p 0 < q 0 ∧ -1 ≤ q 1 - p 1 ∧ q 1 - p 1 ≤ 0 := by
  classical
  let img := (unitNbrs s p).image (fun q => sector (q 0 - p 0) (q 1 - p 1))
  have hcard : img.card = Fintype.card (Fin 6) := by
    rw [Finset.card_image_of_injOn (sector_inj_on_unitNbrs hsep p), h6, Fintype.card_fin]
  have huniv : img = Finset.univ := Finset.eq_univ_of_card img hcard
  have h5 : (5 : Fin 6) ∈ img := by rw [huniv]; exact Finset.mem_univ 5
  rcases Finset.mem_image.mp h5 with ⟨q, hq, hsec⟩
  have hq1 : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
    rw [← dist_eq_one_iff, dist_comm]; exact (mem_unitNbrs.mp hq).2
  have hsp := sector_spec hq1
  rw [hsec] at hsp
  exact ⟨q, hq, by linarith [hsp.1], by nlinarith [hq1], le_of_lt hsp.2⟩

private lemma exists_deg_le_three {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    (hne : s.Nonempty) :
    ∃ p ∈ s, (unitNbrs s p).card ≤ 3 := by
  classical
  obtain ⟨p0, hp0, hmax0⟩ := Finset.exists_max_image s (fun p => p 0) hne
  let top := s.filter (fun p => p 0 = p0 0)
  have htop_ne : top.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0, rfl⟩⟩
  obtain ⟨pm, hpm, hmax1⟩ := Finset.exists_max_image top (fun p => p 1) htop_ne
  have hpm_s : pm ∈ s := (Finset.mem_filter.mp hpm).1
  have hpm_0 : pm 0 = p0 0 := (Finset.mem_filter.mp hpm).2
  refine ⟨pm, hpm_s, ?_⟩
  let g : (ℝ^ 2) → Fin 6 := fun q => sector (-(q 1 - pm 1)) (-(q 0 - pm 0))
  have hinj : Set.InjOn g (unitNbrs s pm : Set (ℝ^ 2)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne_q
    rw [Finset.mem_coe, mem_unitNbrs] at hq₁ hq₂
    have h1 : (-(q₁ 1 - pm 1)) ^ 2 + (-(q₁ 0 - pm 0)) ^ 2 = 1 := by
      have := (dist_eq_one_iff pm q₁).mp hq₁.2; linarith
    have h2 : (-(q₂ 1 - pm 1)) ^ 2 + (-(q₂ 0 - pm 0)) ^ 2 = 1 := by
      have := (dist_eq_one_iff pm q₂).mp hq₂.2; linarith
    have hd_raw : 1 ≤ dist q₁ q₂ := isSeparated_one_iff.mp hsep q₁ hq₁.1 q₂ hq₂.1 hne_q
    have hd : 1 ≤ (-(q₁ 1 - pm 1) - -(q₂ 1 - pm 1)) ^ 2 +
        (-(q₁ 0 - pm 0) - -(q₂ 0 - pm 0)) ^ 2 := by
      have := (one_le_dist_iff q₁ q₂).mp hd_raw; linarith
    exact sector_ne_of_dist_ge_one h1 h2 hd heq
  have hsub : (unitNbrs s pm).image g ⊆ ({0, 1, 2} : Finset (Fin 6)) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    rw [mem_unitNbrs] at hq
    have hq_le : q 0 ≤ pm 0 := by rw [hpm_0]; exact hmax0 q hq.1
    have hvy : 0 ≤ -(q 0 - pm 0) := by linarith
    have hunit : (-(q 1 - pm 1)) ^ 2 + (-(q 0 - pm 0)) ^ 2 = 1 := by
      have := (dist_eq_one_iff pm q).mp hq.2; linarith
    by_cases hlt : q 0 < pm 0
    · have hvy_pos : 0 < -(q 0 - pm 0) := by linarith
      simp only [g, sector, hvy, hvy_pos, ite_true]
      split_ifs <;> simp
    · have hq0_eq : q 0 = pm 0 := le_antisymm hq_le (not_lt.mp hlt)
      have hq_top : q ∈ top := Finset.mem_filter.mpr ⟨hq.1, by rw [hq0_eq, hpm_0]⟩
      have hq1_le : q 1 ≤ pm 1 := hmax1 q hq_top
      have hq1_ne : q 1 ≠ pm 1 := by
        intro h1
        have : (pm 0 - q 0) ^ 2 + (pm 1 - q 1) ^ 2 = 0 := by rw [hq0_eq, h1]; ring
        have := (dist_eq_one_iff pm q).mp hq.2
        linarith
      have hvx_gt : 1 / 2 < -(q 1 - pm 1) := by nlinarith
      simp only [g, sector, hvy, hvx_gt, ite_true]
      simp
  calc (unitNbrs s pm).card
      = ((unitNbrs s pm).image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({0, 1, 2} : Finset (Fin 6)).card := Finset.card_le_card hsub
    _ ≤ 3 := by
        calc ({0, 1, 2} : Finset (Fin 6)).card
            ≤ ({1, 2} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({2} : Finset (Fin 6)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp

/-- Coordinate swap `(x, y) ↦ (y, x)` in `ℝ²`. -/
private noncomputable def swap2 (p : ℝ^ 2) : ℝ^ 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 1, p 0]

private lemma swap2_zero (p : ℝ^ 2) : swap2 p 0 = p 1 := by
  simp [swap2]

private lemma swap2_one (p : ℝ^ 2) : swap2 p 1 = p 0 := by
  simp [swap2]

private lemma dist_swap2 (p q : ℝ^ 2) : dist (swap2 p) (swap2 q) = dist p q := by
  have hsq : (dist (swap2 p) (swap2 q)) ^ 2 = (dist p q) ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq, swap2_zero, swap2_zero, swap2_one, swap2_one]
    ring
  have h1 : 0 ≤ dist (swap2 p) (swap2 q) := dist_nonneg
  have h2 : 0 ≤ dist p q := dist_nonneg
  nlinarith

private lemma swap2_inj : Function.Injective swap2 := by
  intro p q h
  have hd : dist p q = 0 := by rw [← dist_swap2, h, dist_self]
  exact dist_eq_zero.mp hd

private lemma unitDistNum_image_swap2 (s : Finset (ℝ^ 2)) :
    unitDistNum (s.image swap2) = unitDistNum s := by
  classical
  have hmul : 2 * unitDistNum (s.image swap2) = 2 * unitDistNum s := by
    rw [two_mul_unitDistNum_eq_sum_deg, two_mul_unitDistNum_eq_sum_deg,
      Finset.sum_image (fun _ _ _ _ h => swap2_inj h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hnb : unitNbrs (s.image swap2) (swap2 p) = (unitNbrs s p).image swap2 := by
      ext x
      simp only [mem_unitNbrs, Finset.mem_image]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hd⟩
        exact ⟨q, ⟨hq, by rwa [dist_swap2] at hd⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hd⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by rwa [dist_swap2]⟩
    rw [hnb, Finset.card_image_of_injective _ swap2_inj]
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

private lemma isSeparated_image_swap2 {s : Finset (ℝ^ 2)}
    (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) :
    IsSeparated' 1 ((s.image swap2 : Finset (ℝ^ 2)) : Set (ℝ^ 2)) := by
  rw [isSeparated_one_iff] at hsep ⊢
  intro p hp q hq hpq
  rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
  rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
  rw [dist_swap2]
  exact hsep p' hp' q' hq' (fun h => hpq (congrArg swap2 h))

/-- `1/2 × 1/2` grid pigeonhole: a 1-separated set of `n` points has width or height
at least `(√n - 1) / 2`. -/
private lemma bbox_pigeonhole {s : Finset (ℝ^ 2)} (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    {xmin xmax ymin ymax : ℝ}
    (hx : ∀ p ∈ s, xmin ≤ p 0 ∧ p 0 ≤ xmax)
    (hy : ∀ p ∈ s, ymin ≤ p 1 ∧ p 1 ≤ ymax)
    (hW : 0 ≤ xmax - xmin) (hH : 0 ≤ ymax - ymin) :
    (Real.sqrt (s.card : ℝ) - 1) / 2 ≤ max (xmax - xmin) (ymax - ymin) := by
  classical
  let W := xmax - xmin
  let H := ymax - ymin
  let Nx := ⌊2 * W⌋₊ + 1
  let Ny := ⌊2 * H⌋₊ + 1
  let box : (ℝ^ 2) → ℕ × ℕ := fun p => (⌊2 * (p 0 - xmin)⌋₊, ⌊2 * (p 1 - ymin)⌋₊)
  have hmaps : ∀ p ∈ s, box p ∈ Finset.range Nx ×ˢ Finset.range Ny := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hpx := hx p hp
    have hpy := hy p hp
    constructor
    · exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith))
    · exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith))
  have hinj : Set.InjOn box (s : Set (ℝ^ 2)) := by
    intro p hp q hq heq
    by_contra hne
    rw [Finset.mem_coe] at hp hq
    rcases Prod.mk.inj heq with ⟨hex, hey⟩
    have hpx0 : 0 ≤ 2 * (p 0 - xmin) := by linarith [(hx p hp).1]
    have hqx0 : 0 ≤ 2 * (q 0 - xmin) := by linarith [(hx q hq).1]
    have hpy0 : 0 ≤ 2 * (p 1 - ymin) := by linarith [(hy p hp).1]
    have hqy0 : 0 ≤ 2 * (q 1 - ymin) := by linarith [(hy q hq).1]
    have hp_x1 : (⌊2 * (p 0 - xmin)⌋₊ : ℝ) ≤ 2 * (p 0 - xmin) := Nat.floor_le hpx0
    have hp_x2 : 2 * (p 0 - xmin) < (⌊2 * (p 0 - xmin)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hq_x1 : (⌊2 * (p 0 - xmin)⌋₊ : ℝ) ≤ 2 * (q 0 - xmin) := by rw [hex]; exact Nat.floor_le hqx0
    have hq_x2 : 2 * (q 0 - xmin) < (⌊2 * (p 0 - xmin)⌋₊ : ℝ) + 1 := by rw [hex]; exact Nat.lt_floor_add_one _
    have hp_y1 : (⌊2 * (p 1 - ymin)⌋₊ : ℝ) ≤ 2 * (p 1 - ymin) := Nat.floor_le hpy0
    have hp_y2 : 2 * (p 1 - ymin) < (⌊2 * (p 1 - ymin)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hq_y1 : (⌊2 * (p 1 - ymin)⌋₊ : ℝ) ≤ 2 * (q 1 - ymin) := by rw [hey]; exact Nat.floor_le hqy0
    have hq_y2 : 2 * (q 1 - ymin) < (⌊2 * (p 1 - ymin)⌋₊ : ℝ) + 1 := by rw [hey]; exact Nat.lt_floor_add_one _
    have hdx : (p 0 - q 0) ^ 2 < 1 / 4 := by nlinarith
    have hdy : (p 1 - q 1) ^ 2 < 1 / 4 := by nlinarith
    have hdist : 1 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 :=
      (one_le_dist_iff p q).mp (isSeparated_one_iff.mp hsep p hp q hq hne)
    linarith
  have hcard : s.card ≤ Nx * Ny := by
    calc s.card
        = (s.image box).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range Nx ×ˢ Finset.range Ny).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = Nx * Ny := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hNx : (Nx : ℝ) ≤ 2 * W + 1 := by
    simp only [Nx, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ 2 * W)]
  have hNy : (Ny : ℝ) ≤ 2 * H + 1 := by
    simp only [Ny, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ 2 * H)]
  have hM : (s.card : ℝ) ≤ (2 * max W H + 1) ^ 2 := by
    have hcardR : (s.card : ℝ) ≤ (Nx : ℝ) * (Ny : ℝ) := by exact_mod_cast hcard
    have h1 : (Nx : ℝ) ≤ 2 * max W H + 1 := by linarith [le_max_left W H]
    have h2 : (Ny : ℝ) ≤ 2 * max W H + 1 := by linarith [le_max_right W H]
    have hNx0 : (0 : ℝ) ≤ Nx := Nat.cast_nonneg _
    have hNy0 : (0 : ℝ) ≤ Ny := Nat.cast_nonneg _
    nlinarith
  have hsqrt : Real.sqrt (s.card : ℝ) ≤ 2 * max W H + 1 := by
    rw [← Real.sqrt_sq (by linarith [le_max_left W H] : 0 ≤ 2 * max W H + 1)]
    exact Real.sqrt_le_sqrt hM
  linarith

/-- Reachability along unit-distance steps inside `s`. -/
private def UnitReach (s : Finset (ℝ^ 2)) (p q : ℝ^ 2) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ s ∧ v ∈ s ∧ dist u v = 1) p q

/-- Discrete intermediate value lemma along a unit-distance path. -/
private lemma exists_strip_hit_of_reach {s : Finset (ℝ^ 2)} {a b : ℝ^ 2}
    (ha : a ∈ s) (hreach : UnitReach s a b) :
    ∀ y₀ : ℝ, a 1 ≤ y₀ → y₀ ≤ b 1 → ∃ p ∈ s, |p 1 - y₀| ≤ 1 := by
  induction hreach with
  | refl =>
    intro y₀ h1 h2
    have hy : a 1 = y₀ := le_antisymm h1 h2
    exact ⟨a, ha, by rw [hy, sub_self, abs_zero]; norm_num⟩
  | @tail u v _ hstep ih =>
    intro y₀ h1 h2
    by_cases hu : y₀ ≤ u 1
    · exact ih y₀ h1 hu
    · have huv_sq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 1 := (dist_eq_one_iff u v).mp hstep.2.2
      have huv_y : v 1 - u 1 ≤ 1 := by nlinarith
      refine ⟨v, hstep.2.1, ?_⟩
      rw [abs_le]
      constructor <;> linarith

/-- Main bound for a connected 1-separated set whose vertical span dominates. -/
private lemma connected_vertical_bound {s : Finset (ℝ^ 2)}
    (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    (hne : s.Nonempty)
    (hconn : ∀ p ∈ s, ∀ q ∈ s, UnitReach s p q)
    {ymin ymax : ℝ} {pmin pmax : ℝ^ 2}
    (hpmin : pmin ∈ s) (hpmax : pmax ∈ s)
    (hymin : pmin 1 = ymin) (hymax : pmax 1 = ymax)
    (hH : (Real.sqrt (s.card : ℝ) - 1) / 2 ≤ ymax - ymin) :
    (unitDistNum s : ℝ) ≤ 3 * (s.card : ℝ) - (1 / 25) * Real.sqrt (s.card : ℝ) := by
  classical
  let H := ymax - ymin
  let K := ⌊H / 3⌋₊ + 1
  have hH_nn : 0 ≤ H := by
    have h1 : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.Nonempty.card_pos hne
    have hsq : 1 ≤ Real.sqrt (s.card : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    linarith
  have hstrip_ex : ∀ j ∈ Finset.range K,
      ∃ p ∈ s, |p 1 - (ymin + 3 * (j : ℝ))| ≤ 1 ∧ (unitNbrs s p).card ≤ 5 := by
    intro j hj
    have hj_le : (j : ℝ) ≤ H / 3 := by
      have hj1 : j ≤ ⌊H / 3⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (j : ℝ) ≤ (⌊H / 3⌋₊ : ℝ) := by exact_mod_cast hj1
        _ ≤ H / 3 := Nat.floor_le (by linarith)
    let yj := ymin + 3 * (j : ℝ)
    have hhit : (s.filter (fun p => |p 1 - yj| ≤ 1)).Nonempty := by
      have hreach := hconn pmin hpmin pmax hpmax
      obtain ⟨q, hq, hqy⟩ := exists_strip_hit_of_reach hpmin hreach yj
        (by rw [hymin]; simp only [yj]; linarith [Nat.cast_nonneg (α := ℝ) j])
        (by rw [hymax]; simp only [yj]; linarith)
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqy⟩⟩
    obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image _ (fun p => p 0) hhit
    have hps : p ∈ s := (Finset.mem_filter.mp hp_mem).1
    have hpy : |p 1 - yj| ≤ 1 := (Finset.mem_filter.mp hp_mem).2
    refine ⟨p, hps, hpy, ?_⟩
    have hle6 : (unitNbrs s p).card ≤ 6 := deg_le_six hsep p
    by_contra hgt5
    have h6 : (unitNbrs s p).card = 6 := by
      have h6le : 6 ≤ (unitNbrs s p).card := Nat.succ_le_of_lt (not_le.mp hgt5)
      exact le_antisymm hle6 h6le
    have hpy_bounds := abs_le.mp hpy
    by_cases hside : p 1 ≤ yj
    · obtain ⟨q, hq, hq0, hq1_lo, hq1_hi⟩ := deg_eq_six_right_up hsep h6
      have hq_strip : q ∈ s.filter (fun r => |r 1 - yj| ≤ 1) := by
        refine Finset.mem_filter.mpr ⟨(mem_unitNbrs.mp hq).1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
      linarith [hp_max q hq_strip]
    · obtain ⟨q, hq, hq0, hq1_lo, hq1_hi⟩ := deg_eq_six_right_down hsep h6
      have hq_strip : q ∈ s.filter (fun r => |r 1 - yj| ≤ 1) := by
        refine Finset.mem_filter.mpr ⟨(mem_unitNbrs.mp hq).1, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
      linarith [hp_max q hq_strip]
  let pick : ℕ → ℝ^ 2 := fun j =>
    if hj : j ∈ Finset.range K then (hstrip_ex j hj).choose else pmin
  have hpick_mem : ∀ j ∈ Finset.range K, pick j ∈ s := by
    intro j hj; simp only [pick, hj, ↓reduceDIte]; exact (hstrip_ex j hj).choose_spec.1
  have hpick_y : ∀ j ∈ Finset.range K, |pick j 1 - (ymin + 3 * (j : ℝ))| ≤ 1 := by
    intro j hj; simp only [pick, hj, ↓reduceDIte]; exact (hstrip_ex j hj).choose_spec.2.1
  have hpick_deg : ∀ j ∈ Finset.range K, (unitNbrs s (pick j)).card ≤ 5 := by
    intro j hj; simp only [pick, hj, ↓reduceDIte]; exact (hstrip_ex j hj).choose_spec.2.2
  have hpick_inj : Set.InjOn pick (Finset.range K : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe] at hj₁ hj₂
    have hy1 := abs_le.mp (hpick_y j₁ hj₁)
    have hy2 := abs_le.mp (hpick_y j₂ hj₂)
    rw [heq] at hy1
    by_contra hne_j
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  let T := (Finset.range K).image pick
  have hT_sub : T ⊆ s := Finset.image_subset_iff.mpr hpick_mem
  have hT_card : T.card = K := by
    rw [Finset.card_image_of_injOn hpick_inj, Finset.card_range]
  -- Total deficit ∑ (6 - deg p) is bounded below by both K and 3.
  let defSum : ℕ := ∑ p ∈ s, (6 - (unitNbrs s p).card)
  have hdef_hand : 2 * unitDistNum s + defSum = 6 * s.card := by
    rw [two_mul_unitDistNum_eq_sum_deg]
    dsimp only [defSum]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ p ∈ s, (unitNbrs s p).card + (6 - (unitNbrs s p).card) = 6 :=
      fun p _ => Nat.add_sub_of_le (deg_le_six hsep p)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdef_ge_K : K ≤ defSum := by
    calc K = T.card := hT_card.symm
      _ = ∑ _p ∈ T, 1 := by simp
      _ ≤ ∑ p ∈ T, (6 - (unitNbrs s p).card) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
          have hd5 := hpick_deg j hj
          exact Nat.le_sub_of_add_le (Nat.add_le_add_left hd5 1)
      _ ≤ defSum := Finset.sum_le_sum_of_subset hT_sub
  have hdef_ge_3 : 3 ≤ defSum := by
    obtain ⟨pm, hpm, hdeg3⟩ := exists_deg_le_three hsep hne
    have h3le : 3 ≤ 6 - (unitNbrs s pm).card :=
      Nat.le_sub_of_add_le (Nat.add_le_add_left hdeg3 3)
    exact le_trans h3le
      (Finset.single_le_sum (f := fun p => 6 - (unitNbrs s p).card) (fun _ _ => Nat.zero_le _) hpm)
  have hdef_R : (2 / 25 : ℝ) * Real.sqrt (s.card : ℝ) ≤ (defSum : ℝ) := by
    by_cases hsmall : Real.sqrt (s.card : ℝ) ≤ 20
    · have h3R : (3 : ℝ) ≤ (defSum : ℝ) := by exact_mod_cast hdef_ge_3
      linarith
    · have hbig : 20 < Real.sqrt (s.card : ℝ) := not_le.mp hsmall
      have hKR : (K : ℝ) ≤ (defSum : ℝ) := by exact_mod_cast hdef_ge_K
      have hK_gt : H / 3 < (K : ℝ) := by
        simp only [K, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (H / 3)
      linarith
  have hhand_R : 2 * (unitDistNum s : ℝ) + (defSum : ℝ) = 6 * (s.card : ℝ) := by
    exact_mod_cast hdef_hand
  linarith

/-- Main bound for any connected nonempty 1-separated set in `ℝ²`. -/
private lemma connected_bound {s : Finset (ℝ^ 2)}
    (hsep : IsSeparated' 1 (s : Set (ℝ^ 2)))
    (hne : s.Nonempty)
    (hconn : ∀ p ∈ s, ∀ q ∈ s, UnitReach s p q) :
    (unitDistNum s : ℝ) ≤ 3 * (s.card : ℝ) - (1 / 25) * Real.sqrt (s.card : ℝ) := by
  obtain ⟨pxmin, hpxmin, hxmin_le⟩ := Finset.exists_min_image s (fun p => p 0) hne
  obtain ⟨pxmax, hpxmax, hxmax_ge⟩ := Finset.exists_max_image s (fun p => p 0) hne
  obtain ⟨pymin, hpymin, hymin_le⟩ := Finset.exists_min_image s (fun p => p 1) hne
  obtain ⟨pymax, hpymax, hymax_ge⟩ := Finset.exists_max_image s (fun p => p 1) hne
  have hW_nn : 0 ≤ pxmax 0 - pxmin 0 := by linarith [hxmin_le pxmax hpxmax]
  have hH_nn : 0 ≤ pymax 1 - pymin 1 := by linarith [hymin_le pymax hpymax]
  have hbox := bbox_pigeonhole hsep
    (fun p hp => ⟨hxmin_le p hp, hxmax_ge p hp⟩)
    (fun p hp => ⟨hymin_le p hp, hymax_ge p hp⟩) hW_nn hH_nn
  by_cases hVH : pxmax 0 - pxmin 0 ≤ pymax 1 - pymin 1
  · rw [max_eq_right hVH] at hbox
    exact connected_vertical_bound hsep hne hconn hpymin hpymax rfl rfl hbox
  · have hWV : pymax 1 - pymin 1 ≤ pxmax 0 - pxmin 0 := le_of_not_ge hVH
    rw [max_eq_left hWV] at hbox
    classical
    let s' := s.image swap2
    have hs'_card : s'.card = s.card := Finset.card_image_of_injective s swap2_inj
    have hsep' : IsSeparated' 1 (s' : Set (ℝ^ 2)) := isSeparated_image_swap2 hsep
    have hreach_swap : ∀ a b, UnitReach s a b → UnitReach s' (swap2 a) (swap2 b) := by
      intro a b hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v _ hstep ih =>
        exact Relation.ReflTransGen.tail ih ⟨Finset.mem_image_of_mem _ hstep.1,
          Finset.mem_image_of_mem _ hstep.2.1, by rw [dist_swap2]; exact hstep.2.2⟩
    have hconn' : ∀ p ∈ s', ∀ q ∈ s', UnitReach s' p q := by
      intro p hp q hq
      rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
      exact hreach_swap p₀ q₀ (hconn p₀ hp₀ q₀ hq₀)
    have hres := connected_vertical_bound hsep' (hne.image swap2) hconn'
      (Finset.mem_image_of_mem swap2 hpxmin) (Finset.mem_image_of_mem swap2 hpxmax)
      (swap2_one pxmin) (swap2_one pxmax) (by rw [hs'_card]; exact hbox)
    rwa [unitDistNum_image_swap2, hs'_card] at hres

/-- Strong-induction bound for every nonempty 1-separated finite set in `ℝ²`. -/
private lemma all_unitDistNum_bound :
    ∀ k : ℕ, ∀ s : Finset (ℝ^ 2), s.card = k → s.Nonempty →
      IsSeparated' 1 (s : Set (ℝ^ 2)) →
      (unitDistNum s : ℝ) ≤ 3 * (s.card : ℝ) - (1 / 25) * Real.sqrt (s.card : ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hcard hne hsep
    classical
    obtain ⟨p₀, hp₀⟩ := hne
    let s₁ := s.filter (fun q => UnitReach s p₀ q)
    let s₂ := s.filter (fun q => ¬ UnitReach s p₀ q)
    have hp₀_s₁ : p₀ ∈ s₁ := Finset.mem_filter.mpr ⟨hp₀, Relation.ReflTransGen.refl⟩
    by_cases hs₂ : s₂.Nonempty
    · have hdisj : Disjoint s₁ s₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hunion : s₁ ∪ s₂ = s := by
        ext x
        simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hx =>
          (em (UnitReach s p₀ x)).elim (fun hr => Or.inl ⟨hx, hr⟩) (fun hr => Or.inr ⟨hx, hr⟩)⟩
      have hcard_sum : s₁.card + s₂.card = s.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hs₁_lt : s₁.card < k := by
        have hpos2 : 0 < s₂.card := Finset.Nonempty.card_pos hs₂
        rw [← hcard, ← hcard_sum]
        exact Nat.lt_add_of_pos_right hpos2
      have hs₂_lt : s₂.card < k := by
        have hpos1 : 0 < s₁.card := Finset.Nonempty.card_pos ⟨p₀, hp₀_s₁⟩
        rw [← hcard, ← hcard_sum]
        exact Nat.lt_add_of_pos_left hpos1
      have hsep₁ : IsSeparated' 1 (s₁ : Set (ℝ^ 2)) :=
        hsep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ s))
      have hsep₂ : IsSeparated' 1 (s₂ : Set (ℝ^ 2)) :=
        hsep.mono (Finset.coe_subset.mpr (Finset.filter_subset _ s))
      have hno_cross : ∀ u ∈ s₁, ∀ v ∈ s₂, dist u v ≠ 1 := by
        intro u hu v hv hd
        have hr_u : UnitReach s p₀ u := (Finset.mem_filter.mp hu).2
        have hr_v : UnitReach s p₀ v :=
          Relation.ReflTransGen.tail hr_u ⟨(Finset.mem_filter.mp hu).1,
            (Finset.mem_filter.mp hv).1, hd⟩
        exact (Finset.mem_filter.mp hv).2 hr_v
      have hsplit : unitDistNum s = unitDistNum s₁ + unitDistNum s₂ := by
        have h2 : 2 * unitDistNum s = 2 * (unitDistNum s₁ + unitDistNum s₂) := by
          rw [mul_add, two_mul_unitDistNum_eq_sum_deg, two_mul_unitDistNum_eq_sum_deg,
            two_mul_unitDistNum_eq_sum_deg, ← hunion, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun u hu => ?_
            have hnb : unitNbrs (s₁ ∪ s₂) u = unitNbrs s₁ u := by
              ext v
              simp only [mem_unitNbrs, Finset.mem_union]
              constructor
              · rintro ⟨hv | hv, hd⟩
                · exact ⟨hv, hd⟩
                · exact absurd hd (hno_cross u hu v hv)
              · rintro ⟨hv, hd⟩; exact ⟨Or.inl hv, hd⟩
            rw [hnb]
          · refine Finset.sum_congr rfl fun v hv => ?_
            have hnb : unitNbrs (s₁ ∪ s₂) v = unitNbrs s₂ v := by
              ext u
              simp only [mem_unitNbrs, Finset.mem_union]
              constructor
              · rintro ⟨hu | hu, hd⟩
                · exact absurd (by rwa [dist_comm]) (hno_cross u hu v hv)
                · exact ⟨hu, hd⟩
              · rintro ⟨hu, hd⟩; exact ⟨Or.inr hu, hd⟩
            rw [hnb]
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
      have hb₁ := ih s₁.card hs₁_lt s₁ rfl ⟨p₀, hp₀_s₁⟩ hsep₁
      have hb₂ := ih s₂.card hs₂_lt s₂ rfl hs₂ hsep₂
      have hsqrt_sub : Real.sqrt (s.card : ℝ) ≤
          Real.sqrt (s₁.card : ℝ) + Real.sqrt (s₂.card : ℝ) := by
        have hsq : (Real.sqrt (s.card : ℝ)) ^ 2 ≤
            (Real.sqrt (s₁.card : ℝ) + Real.sqrt (s₂.card : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          have h1 : (Real.sqrt (s₁.card : ℝ)) ^ 2 = (s₁.card : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          have h2 : (Real.sqrt (s₂.card : ℝ)) ^ 2 = (s₂.card : ℝ) :=
            Real.sq_sqrt (Nat.cast_nonneg _)
          have hprod : 0 ≤ Real.sqrt (s₁.card : ℝ) * Real.sqrt (s₂.card : ℝ) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hcs : (s.card : ℝ) = (s₁.card : ℝ) + (s₂.card : ℝ) := by
            exact_mod_cast hcard_sum.symm
          nlinarith
        have hnn1 : 0 ≤ Real.sqrt (s.card : ℝ) := Real.sqrt_nonneg _
        have hnn2 : 0 ≤ Real.sqrt (s₁.card : ℝ) + Real.sqrt (s₂.card : ℝ) :=
          add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith
      have hcs : (s.card : ℝ) = (s₁.card : ℝ) + (s₂.card : ℝ) := by
        exact_mod_cast hcard_sum.symm
      have hsp : (unitDistNum s : ℝ) = (unitDistNum s₁ : ℝ) + (unitDistNum s₂ : ℝ) := by
        exact_mod_cast hsplit
      linarith
    · have hall : ∀ q ∈ s, UnitReach s p₀ q := by
        intro q hq
        by_contra hnr
        exact hs₂ ⟨q, Finset.mem_filter.mpr ⟨hq, hnr⟩⟩
      have hsym : ∀ u v, UnitReach s u v → UnitReach s v u := by
        intro u v hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hstep ih =>
          exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, by rw [dist_comm]; exact hstep.2.2⟩ ih
      have hconn : ∀ p ∈ s, ∀ q ∈ s, UnitReach s p q :=
        fun p hp q hq => Relation.ReflTransGen.trans (hsym p₀ p (hall p hp)) (hall q hq)
      exact connected_bound hsep ⟨p₀, hp₀⟩ hconn

private lemma f_two_le_bound {m : ℕ} (hm : 0 < m) :
    (f 2 m : ℝ) ≤ 3 * (m : ℝ) - (1 / 25) * Real.sqrt (m : ℝ) := by
  let M : ℕ := ⌊3 * (m : ℝ) - (1 / 25) * Real.sqrt (m : ℝ)⌋₊
  have hf_le_M : f 2 m ≤ M := by
    unfold f
    refine ciSup_le' fun s => ciSup_le' fun hcard => ciSup_le' fun hsep => ?_
    have hne : s.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hm)
    have hb := all_unitDistNum_bound m s hcard hne hsep
    rw [hcard] at hb
    exact Nat.le_floor hb
  have hnonneg : 0 ≤ 3 * (m : ℝ) - (1 / 25) * Real.sqrt (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsq : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have : (Real.sqrt (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    linarith
  calc (f 2 m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hf_le_M
    _ ≤ 3 * (m : ℝ) - (1 / 25) * Real.sqrt (m : ℝ) := Nat.floor_le hnonneg

end Helpers

/-- Erdős showed that there is some constant $c > 0$ such that $f_2(n) < 3n - c n^{1/2}$. -/
theorem erdos_1084.variants.upper_d2 : ∃ c > (0 : ℝ), ∀ n > 0, f 2 n < 3 * n - c * sqrt n := by
  refine ⟨1 / 30, by norm_num, fun m hm => ?_⟩
  have h1 := f_two_le_bound hm
  have hsqrt_pos : 0 < sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  linarith

/-- It is easy to check that $f_2(n) < 3n$. -/
theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have h1 := f_two_le_bound hpos
  have hsqrt_pos : 0 < sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)
  have hlt : (f 2 n : ℝ) < (3 * n : ℕ) := by
    push_cast
    linarith
  exact_mod_cast hlt

end Erdos1084
