import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Peg Board Points #57–#58 — Erdős Problem 652 (Distinct Distances from One and Two Points)

Unconditional Lean 4.36 proofs of the two solved targets from
`FormalConjectures/ErdosProblems/652.lean` (with `ℝ²` and `distinctDistancesFrom` verbatim from
`FormalConjecturesForMathlib/Geometry/2d.lean` and `FormalConjecturesForMathlib/Geometry/Metric.lean`):
- Point `#57`: `Erdos652.erdos_652.variants.first`
- Point `#58`: `Erdos652.erdos_652.variants.product`

Proof summary:
1. **Point `#57` (`erdos_652.variants.first`):** For `n ≥ 2`, place `0` together with `n - 1`
   distinct points on the unit circle `(k / n, √(1 - (k / n)²))` for `k ∈ Finset.range (n - 1)`.
   Strict injectivity of the first coordinate gives `n - 1` points on the unit circle disjoint from
   `0`, so the total cardinality is `n` and every other point lies at distance `1` from `0`.
2. **Point `#58` (`erdos_652.variants.product`):** For distinct `p, q ∈ ℝ²` and any `r₁, r₂ : ℝ`,
   any `x` with `dist x p = r₁` and `dist x q = r₂` satisfies a fixed linear equation
   `a * (x 0 - p 0) + b * (x 1 - p 1) = S` (where `(a, b) = q - p ≠ 0`), and Lagrange's identity
   fixes `(a * (x 1 - p 1) - b * (x 0 - p 0)) ^ 2`. Since the signed orthogonal projection
   `t(x) = a * (x 1 - p 1) - b * (x 0 - p 0)` is injective on the common intersection and takes
   at most `2` values (`±t(x₀)`), two distinct circles intersect in at most `2` points.
   Fiberwise counting of `x ↦ (dist x p, dist x q)` on `(points.erase p).erase q` gives
   `points.card - 2 ≤ 2 * R(p) * R(q)`. Since `R(p) ≥ 1` and `R(q) ≥ 1` (witnessed by `q` and `p`),
   `points.card ≤ 4 * R(p) * R(q)`, establishing the theorem with `c = 1 / 4`.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Classical in
/-- Given a finite set of points in a metric space, we define the number of distinct distances
between a given point and all other points. -/
noncomputable def distinctDistancesFrom {X : Type*} [MetricSpace X]
    (points : Finset X) (pt : X) : ℕ :=
  ((points.erase pt).image fun x => dist x pt).card

open scoped EuclideanGeometry

namespace Erdos652

section Helpers

private noncomputable def mkPt (x y : ℝ) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma eq_of_coords {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  cases i with
  | mk val hlt =>
    cases val with
    | zero => exact h0
    | succ val' =>
      cases val' with
      | zero => exact h1
      | succ val'' => linarith

private lemma dist_sq_eq (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private noncomputable def arcPt (n k : ℕ) : ℝ² :=
  mkPt ((k : ℝ) / (n : ℝ)) (Real.sqrt (1 - ((k : ℝ) / (n : ℝ)) ^ 2))

private lemma dist_arcPt_zero {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    dist (arcPt n k) (0 : ℝ²) = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hk_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk
  set t : ℝ := (k : ℝ) / (n : ℝ)
  have ht_nonneg : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) (le_of_lt hn_pos)
  have ht_lt_one : t < 1 := (div_lt_one hn_pos).mpr hk_lt
  have h1sub_nn : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hsq : dist (arcPt n k) (0 : ℝ²) ^ 2 = 1 ^ 2 := by
    rw [dist_sq_eq]
    change (t - 0) ^ 2 + (Real.sqrt (1 - t ^ 2) - 0) ^ 2 = 1 ^ 2
    rw [sub_zero, sub_zero, Real.sq_sqrt h1sub_nn]
    ring
  exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq

private lemma two_circle_inter_card_le_two {p q : ℝ²} (hpq : p ≠ q) (r1 r2 : ℝ)
    (A : Finset ℝ²) (hA : ∀ x ∈ A, dist x p = r1 ∧ dist x q = r2) :
    A.card ≤ 2 := by
  classical
  set a : ℝ := q 0 - p 0
  set b : ℝ := q 1 - p 1
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by
    have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      exact hpq (eq_of_coords (by linarith) (by linarith))
    · exact hpos
  set S : ℝ := (r1 ^ 2 + (a ^ 2 + b ^ 2) - r2 ^ 2) / 2
  set D : ℝ := (a ^ 2 + b ^ 2) * r1 ^ 2 - S ^ 2
  let t : ℝ² → ℝ := fun x => a * (x 1 - p 1) - b * (x 0 - p 0)
  have hlin : ∀ x ∈ A, a * (x 0 - p 0) + b * (x 1 - p 1) = S := by
    intro x hx
    obtain ⟨h1, h2⟩ := hA x hx
    have hd1 : (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 = r1 ^ 2 := by
      rw [← dist_sq_eq, h1]
    have hd2 : (x 0 - p 0 - a) ^ 2 + (x 1 - p 1 - b) ^ 2 = r2 ^ 2 := by
      have h0 : x 0 - p 0 - a = x 0 - q 0 := by dsimp only [a]; ring
      have h1' : x 1 - p 1 - b = x 1 - q 1 := by dsimp only [b]; ring
      rw [h0, h1', ← dist_sq_eq, h2]
    dsimp only [S]
    linarith [hd1, hd2,
      show (x 0 - p 0 - a) ^ 2 + (x 1 - p 1 - b) ^ 2 =
        ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) - 2 * (a * (x 0 - p 0) + b * (x 1 - p 1)) +
        (a ^ 2 + b ^ 2) by ring]
  have htsq : ∀ x ∈ A, t x ^ 2 = D := by
    intro x hx
    obtain ⟨h1, _⟩ := hA x hx
    have hd1 : (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 = r1 ^ 2 := by
      rw [← dist_sq_eq, h1]
    have hl := hlin x hx
    have hlag : (a * (x 0 - p 0) + b * (x 1 - p 1)) ^ 2 + t x ^ 2 =
        (a ^ 2 + b ^ 2) * ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) := by
      dsimp only [t]
      ring
    rw [hl, hd1] at hlag
    dsimp only [D]
    linarith
  have hinj : Set.InjOn t (A : Set ℝ²) := by
    intro x1 hx1 x2 hx2 ht_eq
    have hl1 := hlin x1 hx1
    have hl2 := hlin x2 hx2
    set du : ℝ := x1 0 - x2 0
    set dv : ℝ := x1 1 - x2 1
    have heq1 : a * du + b * dv = 0 := by
      have : a * du + b * dv = (a * (x1 0 - p 0) + b * (x1 1 - p 1)) -
          (a * (x2 0 - p 0) + b * (x2 1 - p 1)) := by dsimp only [du, dv]; ring
      linarith
    have heq2 : a * dv - b * du = 0 := by
      have : a * dv - b * du = t x1 - t x2 := by dsimp only [t, du, dv]; ring
      linarith
    have hdu_mul : (a ^ 2 + b ^ 2) * du = 0 := by
      calc
        (a ^ 2 + b ^ 2) * du = a * (a * du + b * dv) - b * (a * dv - b * du) := by ring
        _ = 0 := by rw [heq1, heq2]; ring
    have hdv_mul : (a ^ 2 + b ^ 2) * dv = 0 := by
      calc
        (a ^ 2 + b ^ 2) * dv = b * (a * du + b * dv) + a * (a * dv - b * du) := by ring
        _ = 0 := by rw [heq1, heq2]; ring
    have hdu0 : du = 0 := (mul_eq_zero.mp hdu_mul).resolve_left (ne_of_gt hab_pos)
    have hdv0 : dv = 0 := (mul_eq_zero.mp hdv_mul).resolve_left (ne_of_gt hab_pos)
    exact eq_of_coords (by linarith) (by linarith)
  rcases A.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  · have hsub : A.image t ⊆ {t x0, -t x0} := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hsq : t x ^ 2 = t x0 ^ 2 := by rw [htsq x hx, htsq x0 hx0]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact Finset.mem_insert.mpr (Or.inl hpos)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hneg))
    calc
      A.card = (A.image t).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ({t x0, -t x0} : Finset ℝ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

end Helpers

/-- It is trivial that $R(x_1)=1$ is possible.
We require $n\geq 2$ because a singleton determines no distances to other points. -/
theorem erdos_652.variants.first (n : ℕ) (hn : 2 ≤ n) :
    ∃ points : Finset ℝ², points.card = n ∧
      ∃ point ∈ points, distinctDistancesFrom points point = 1 := by
  classical
  set arc : Finset ℝ² := (Finset.range (n - 1)).image (arcPt n)
  set points : Finset ℝ² := insert (0 : ℝ²) arc
  have hinj : Set.InjOn (arcPt n) (Finset.range (n - 1) : Set ℕ) := by
    intro k1 _ k2 _ hEq
    have h0 : arcPt n k1 0 = arcPt n k2 0 := congrArg (fun u : ℝ² => u 0) hEq
    change (k1 : ℝ) / (n : ℝ) = (k2 : ℝ) / (n : ℝ) at h0
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hcast : (k1 : ℝ) = (k2 : ℝ) := (div_left_inj₀ hn_ne).mp h0
    exact Nat.cast_injective hcast
  have harc_card : arc.card = n - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hzero_not_mem : (0 : ℝ²) ∉ arc := by
    intro hmem
    obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp hmem
    have hk_lt : k < n := by
      have h1 : k < n - 1 := Finset.mem_range.mp hk
      have h2 : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
      linarith
    have hd := dist_arcPt_zero (by linarith) hk_lt
    rw [hEq, dist_self] at hd
    norm_num at hd
  have hpts_card : points.card = n := by
    rw [Finset.card_insert_of_notMem hzero_not_mem, harc_card]
    exact Nat.sub_add_cancel (by linarith)
  refine ⟨points, hpts_card, 0, Finset.mem_insert_self 0 arc, ?_⟩
  have herase : points.erase 0 = arc := Finset.erase_insert hzero_not_mem
  have himage : (points.erase 0).image (fun x => dist x (0 : ℝ²)) = {1} := by
    rw [herase]
    ext r
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk_lt : k < n := by
        have h1 : k < n - 1 := Finset.mem_range.mp hk
        have h2 : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
        linarith
      exact dist_arcPt_zero (by linarith) hk_lt
    · rintro rfl
      have h0_mem : 0 ∈ Finset.range (n - 1) :=
        Finset.mem_range.mpr (Nat.sub_pos_of_lt (by linarith))
      exact ⟨arcPt n 0, Finset.mem_image.mpr ⟨0, h0_mem, rfl⟩,
        dist_arcPt_zero (by linarith) (by linarith)⟩
  have hcard :
      distinctDistancesFrom points 0 = ((points.erase 0).image (fun x => dist x (0 : ℝ²))).card := by
    unfold distinctDistancesFrom
    congr 1
    ext r
    simp only [Finset.mem_image, Finset.mem_erase]
  rw [hcard, himage, Finset.card_singleton]

/-- We always have $R(x_1)R(x_2)\gg n$.
Equivalently, the same bound holds for any two distinct points of the set. -/
theorem erdos_652.variants.product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  classical
  refine ⟨1 / 4, by norm_num, fun points p hp q hq hpq => ?_⟩
  set S : Finset ℝ² := (points.erase p).erase q
  set Dp : Finset ℝ := (points.erase p).image (fun x => dist x p)
  set Dq : Finset ℝ := (points.erase q).image (fun x => dist x q)
  have hRp : distinctDistancesFrom points p = Dp.card := by
    unfold distinctDistancesFrom
    congr 1
    ext r
    simp only [Dp, Finset.mem_image, Finset.mem_erase]
  have hRq : distinctDistancesFrom points q = Dq.card := by
    unfold distinctDistancesFrom
    congr 1
    ext r
    simp only [Dq, Finset.mem_image, Finset.mem_erase]
  let φ : ℝ² → ℝ × ℝ := fun x => (dist x p, dist x q)
  have hmaps : ∀ x ∈ S, φ x ∈ Dp ×ˢ Dq := by
    intro x hx
    have hx_neq : x ≠ q := (Finset.mem_erase.mp hx).1
    have hx_erp : x ∈ points.erase p := (Finset.mem_erase.mp hx).2
    have hx_pts : x ∈ points := (Finset.mem_erase.mp hx_erp).2
    have hx_erq : x ∈ points.erase q := Finset.mem_erase.mpr ⟨hx_neq, hx_pts⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨x, hx_erp, rfl⟩, Finset.mem_image.mpr ⟨x, hx_erq, rfl⟩⟩
  have hS_le : S.card ≤ 2 * (Dp.card * Dq.card) := by
    calc
      S.card = ∑ pair ∈ Dp ×ˢ Dq, (S.filter (fun x => φ x = pair)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _pair ∈ Dp ×ˢ Dq, 2 := by
        refine Finset.sum_le_sum fun pair _ => ?_
        refine two_circle_inter_card_le_two hpq pair.1 pair.2 _ fun x hx => ?_
        have hpair : φ x = pair := (Finset.mem_filter.mp hx).2
        exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
      _ = (Dp ×ˢ Dq).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (Dp.card * Dq.card) := by rw [Finset.card_product]; ring
  have hq_erp : q ∈ points.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hp_erq : p ∈ points.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  have hDp_pos : 1 ≤ Dp.card :=
    Finset.card_pos.mpr ⟨dist q p, Finset.mem_image.mpr ⟨q, hq_erp, rfl⟩⟩
  have hDq_pos : 1 ≤ Dq.card :=
    Finset.card_pos.mpr ⟨dist p q, Finset.mem_image.mpr ⟨p, hp_erq, rfl⟩⟩
  have hprod_pos : 1 ≤ Dp.card * Dq.card := Nat.mul_pos hDp_pos hDq_pos
  have hcard_S : S.card + 2 = points.card := by
    have h1 : (points.erase p).card + 1 = points.card := Finset.card_erase_add_one hp
    have h2 : S.card + 1 = (points.erase p).card := Finset.card_erase_add_one hq_erp
    linarith
  have hnat : points.card ≤ 4 * (Dp.card * Dq.card) := by
    linarith
  have hR : (points.card : ℝ) ≤ 4 * ((Dp.card : ℝ) * (Dq.card : ℝ)) := by
    have h := Nat.cast_le (α := ℝ).mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  rw [hRp, hRq]
  linarith

end Erdos652
