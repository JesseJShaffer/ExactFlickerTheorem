import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Peg Board Point #33 — Erdős Problem 1084 (2D Unit-Distance Upper Bound `f 2 n < 3 * n`)

Unconditional Lean 4.36 proof of `Erdos1084.erdos_1084.variants.easy_upper_d2`
from `FormalConjectures/ErdosProblems/1084.lean` (with `ℝ^ d`, `Metric.IsSeparated'`,
and `unitDistNum` verbatim from `FormalConjecturesForMathlib`):

  `theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n`

Proof (6-sector kissing bound + extreme-point 4-sector sharpening):
1. For any 1-separated finite set `s ⊂ ℝ²` of cardinality `n ≥ 1`, let
   `unitNeighbors s x = s.filter (fun y ↦ dist x y = 1)`.
   Double-counting ordered vs. unordered unit-distance pairs gives
   `2 * unitDistNum s = ∑ x ∈ s, (unitNeighbors s x).card`.
2. Identify `ℝ²` with `ℂ` via `toComplex u = ⟨u 0, u 1⟩` (an isometry). For any `x ∈ s` and
   distinct `y₁, y₂ ∈ unitNeighbors s x`, the unit vectors `z_i = toComplex (y_i - x)` satisfy
   `dist y₁ y₂ ^ 2 = 2 - 2 * Real.cos (z₁.arg - z₂.arg) ≥ 1`, forcing `|z₁.arg - z₂.arg| ≥ π / 3`.
   Partitioning `(-π, π]` into 6 half-open sectors of width `π / 3` gives an injective map
   `unitNeighbors s x → Fin 6`, so `(unitNeighbors s x).card ≤ 6` for every `x ∈ s`.
3. Choosing `x₀ ∈ s` minimizing the first coordinate `x 0`, every `y ∈ unitNeighbors s x₀`
   satisfies `(toComplex (y - x₀)).re ≥ 0`, hence `|(toComplex (y - x₀)).arg| ≤ π / 2`.
   Thus sectors `0` (`(-π, -2π/3]`) and `5` (`(2π/3, π]`) are empty, giving
   `(unitNeighbors s x₀).card ≤ 4`.
4. Summing over `x ∈ s` yields `2 * unitDistNum s ≤ 4 + 6 * (n - 1) = 6 * n - 2`, so
   `unitDistNum s ≤ 3 * n - 1` for every valid `s`, and hence `f 2 n ≤ 3 * n - 1 < 3 * n`.
-/

open scoped ENNReal Finset

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

namespace Metric

/-- A set `s` is `≥ ε`-separated if its elements are pairwise at distance greater or equal to
 `ε` from each other. -/
def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)

end Metric

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

open Finset Metric Real
open scoped EuclideanGeometry

namespace Erdos1084
variable {n : ℕ}

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` 1-separated
points in `ℝ^d` make. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ d))), unitDistNum s

section UnitDistHelpers

private def toComplex (u : ℝ^ 2) : ℂ :=
  ⟨u 0, u 1⟩

private lemma norm_toComplex (u : ℝ^ 2) : ‖toComplex u‖ = ‖u‖ := by
  have hsq : ‖toComplex u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [toComplex, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma toComplex_sub (u v : ℝ^ 2) : toComplex (u - v) = toComplex u - toComplex v := by
  apply Complex.ext
  · rfl
  · rfl

private lemma dist_sq_of_unit_args {x y1 y2 : ℝ^ 2}
    (h1 : dist x y1 = 1) (h2 : dist x y2 = 1) :
    dist y1 y2 ^ 2 =
      2 - 2 * Real.cos ((toComplex (y1 - x)).arg - (toComplex (y2 - x)).arg) := by
  set z1 : ℂ := toComplex (y1 - x)
  set z2 : ℂ := toComplex (y2 - x)
  have hz1_norm : ‖z1‖ = 1 := by
    rw [norm_toComplex, ← dist_eq_norm, dist_comm, h1]
  have hz2_norm : ‖z2‖ = 1 := by
    rw [norm_toComplex, ← dist_eq_norm, dist_comm, h2]
  have hz1_ne : z1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz1_norm
    exact zero_ne_one hz1_norm
  have hz2_ne : z2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz2_norm
    exact zero_ne_one hz2_norm
  have hcos1 : Real.cos z1.arg = z1.re := by
    rw [Complex.cos_arg hz1_ne, hz1_norm, div_one]
  have hsin1 : Real.sin z1.arg = z1.im := by
    rw [Complex.sin_arg, hz1_norm, div_one]
  have hcos2 : Real.cos z2.arg = z2.re := by
    rw [Complex.cos_arg hz2_ne, hz2_norm, div_one]
  have hsin2 : Real.sin z2.arg = z2.im := by
    rw [Complex.sin_arg, hz2_norm, div_one]
  have hdist : dist y1 y2 = ‖z1 - z2‖ := by
    rw [dist_eq_norm, ← norm_toComplex]
    have hsub : y1 - y2 = (y1 - x) - (y2 - x) := by abel
    rw [hsub, toComplex_sub]
  have hnormSq : ‖z1 - z2‖ ^ 2 = (z1.re - z2.re) ^ 2 + (z1.im - z2.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, sq]
  rw [hdist, hnormSq, ← hcos1, ← hsin1, ← hcos2, ← hsin2, Real.cos_sub]
  have hcs1 : Real.cos z1.arg ^ 2 + Real.sin z1.arg ^ 2 = 1 := Real.cos_sq_add_sin_sq z1.arg
  have hcs2 : Real.cos z2.arg ^ 2 + Real.sin z2.arg ^ 2 = 1 := Real.cos_sq_add_sin_sq z2.arg
  nlinarith

private lemma abs_arg_sub_ge_pi_div_three {x y1 y2 : ℝ^ 2}
    (h1 : dist x y1 = 1) (h2 : dist x y2 = 1) (hsep : 1 ≤ dist y1 y2) :
    π / 3 ≤ |(toComplex (y1 - x)).arg - (toComplex (y2 - x)).arg| := by
  by_contra hlt
  have hlt' : |(toComplex (y1 - x)).arg - (toComplex (y2 - x)).arg| < π / 3 := not_le.mp hlt
  have hpi : 0 < π := Real.pi_pos
  have hmem1 : |(toComplex (y1 - x)).arg - (toComplex (y2 - x)).arg| ∈ Set.Icc 0 π :=
    ⟨abs_nonneg _, le_trans (le_of_lt hlt') (by linarith)⟩
  have hmem2 : π / 3 ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
  have hcos_gt : Real.cos (π / 3) <
      Real.cos ((toComplex (y1 - x)).arg - (toComplex (y2 - x)).arg) := by
    have hstrict := Real.strictAntiOn_cos hmem1 hmem2 hlt'
    rwa [Real.cos_abs] at hstrict
  rw [Real.cos_pi_div_three] at hcos_gt
  have hdsq := dist_sq_of_unit_args h1 h2
  have h1le : (1 : ℝ) ≤ dist y1 y2 ^ 2 := by nlinarith
  linarith

/-- Partition `(-π, π]` into six half-open sectors of width `π / 3`. -/
private noncomputable def sector (θ : ℝ) : Fin 6 :=
  if θ ≤ -2 * π / 3 then 0
  else if θ ≤ -π / 3 then 1
  else if θ ≤ 0 then 2
  else if θ ≤ π / 3 then 3
  else if θ ≤ 2 * π / 3 then 4
  else 5

private lemma abs_sub_lt_pi_div_three_of_sector_eq {θ1 θ2 : ℝ}
    (h1lo : -π < θ1) (h1hi : θ1 ≤ π) (h2lo : -π < θ2) (h2hi : θ2 ≤ π)
    (heq : sector θ1 = sector θ2) : |θ1 - θ2| < π / 3 := by
  have hbounds : ∀ θ : ℝ, -π < θ → θ ≤ π →
      (sector θ = 0 ∧ -π < θ ∧ θ ≤ -2 * π / 3) ∨
      (sector θ = 1 ∧ -2 * π / 3 < θ ∧ θ ≤ -π / 3) ∨
      (sector θ = 2 ∧ -π / 3 < θ ∧ θ ≤ 0) ∨
      (sector θ = 3 ∧ 0 < θ ∧ θ ≤ π / 3) ∨
      (sector θ = 4 ∧ π / 3 < θ ∧ θ ≤ 2 * π / 3) ∨
      (sector θ = 5 ∧ 2 * π / 3 < θ ∧ θ ≤ π) := by
    intro θ hlo hhi
    unfold sector
    split_ifs with c0 c1 c2 c3 c4
    · exact Or.inl ⟨rfl, hlo, c0⟩
    · exact Or.inr (Or.inl ⟨rfl, not_le.mp c0, c1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, not_le.mp c1, c2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, not_le.mp c2, c3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, not_le.mp c3, c4⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, not_le.mp c4, hhi⟩))))
  have hne : ∀ {a b : Fin 6}, a = b → a.val = b.val := congrArg Fin.val
  rcases hbounds θ1 h1lo h1hi with ⟨s1, a1, b1⟩ | ⟨s1, a1, b1⟩ | ⟨s1, a1, b1⟩ |
      ⟨s1, a1, b1⟩ | ⟨s1, a1, b1⟩ | ⟨s1, a1, b1⟩ <;>
    rcases hbounds θ2 h2lo h2hi with ⟨s2, a2, b2⟩ | ⟨s2, a2, b2⟩ | ⟨s2, a2, b2⟩ |
      ⟨s2, a2, b2⟩ | ⟨s2, a2, b2⟩ | ⟨s2, a2, b2⟩
  all_goals
    first
    | exact abs_lt.mpr ⟨by linarith, by linarith⟩
    | (exfalso; have hv := hne (s1.symm.trans (heq.trans s2)); norm_num at hv)

private lemma sector_mem_middle_of_abs_le_pi_div_two {θ : ℝ} (hθ : |θ| ≤ π / 2) :
    sector θ ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by
  have hpi : 0 < π := Real.pi_pos
  have hlo : -(π / 2) ≤ θ := (abs_le.mp hθ).1
  have hhi : θ ≤ π / 2 := (abs_le.mp hθ).2
  have hc0 : ¬ (θ ≤ -2 * π / 3) := not_le.mpr (by linarith)
  have hc4 : θ ≤ 2 * π / 3 := by linarith
  unfold sector
  simp only [hc0, hc4, ↓reduceIte]
  split_ifs <;> simp

private lemma dist_ge_one_of_isSeparated' {s : Finset (ℝ^ 2)}
    (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) {x y : ℝ^ 2}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : 1 ≤ dist x y := by
  have hed : (1 : ℝ≥0∞) ≤ edist x y := hsep hx hy hxy
  rw [edist_dist, ← ENNReal.ofReal_one] at hed
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed

private noncomputable def unitNeighbors (s : Finset (ℝ^ 2)) (x : ℝ^ 2) : Finset (ℝ^ 2) :=
  s.filter (fun y ↦ dist x y = 1)

private lemma sector_injOn_unitNeighbors {s : Finset (ℝ^ 2)}
    (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) (x : ℝ^ 2) :
    Set.InjOn (fun y ↦ sector (toComplex (y - x)).arg) (unitNeighbors s x : Set (ℝ^ 2)) := by
  intro y1 hy1 y2 hy2 heq
  by_contra hne
  have hy1' := Finset.mem_filter.mp hy1
  have hy2' := Finset.mem_filter.mp hy2
  have hdist := dist_ge_one_of_isSeparated' hsep hy1'.1 hy2'.1 hne
  have hge := abs_arg_sub_ge_pi_div_three hy1'.2 hy2'.2 hdist
  have hlt := abs_sub_lt_pi_div_three_of_sector_eq
    (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
    (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) heq
  exact not_lt_of_ge hge hlt

private lemma card_unitNeighbors_le_six {s : Finset (ℝ^ 2)}
    (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) (x : ℝ^ 2) :
    (unitNeighbors s x).card ≤ 6 := by
  have h := Finset.card_le_card_of_injOn (fun y ↦ sector (toComplex (y - x)).arg)
    (fun _ _ ↦ Finset.mem_univ _) (sector_injOn_unitNeighbors hsep x)
  simpa only [Finset.card_univ, Fintype.card_fin] using h

private lemma card_unitNeighbors_extreme_le_four {s : Finset (ℝ^ 2)}
    (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) {x0 : ℝ^ 2}
    (hmin : ∀ y ∈ s, x0 0 ≤ y 0) :
    (unitNeighbors s x0).card ≤ 4 := by
  have hmaps : Set.MapsTo (fun y ↦ sector (toComplex (y - x0)).arg)
      (unitNeighbors s x0 : Set (ℝ^ 2)) (({1, 2, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
    intro y hy
    have hys : y ∈ s := (Finset.mem_filter.mp hy).1
    have hre : 0 ≤ (toComplex (y - x0)).re := by
      change 0 ≤ y 0 - x0 0
      linarith [hmin y hys]
    have habs : |(toComplex (y - x0)).arg| ≤ π / 2 :=
      Complex.abs_arg_le_pi_div_two_iff.mpr hre
    exact sector_mem_middle_of_abs_le_pi_div_two habs
  have hle := Finset.card_le_card_of_injOn (fun y ↦ sector (toComplex (y - x0)).arg)
    hmaps (sector_injOn_unitNeighbors hsep x0)
  have hcard4 : ({1, 2, 3, 4} : Finset (Fin 6)).card ≤ 4 := by
    calc
      ({1, 2, 3, 4} : Finset (Fin 6)).card ≤ ({2, 3, 4} : Finset (Fin 6)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ({3, 4} : Finset (Fin 6)).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({4} : Finset (Fin 6)).card + 1 + 1 + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by rw [Finset.card_singleton]
  exact le_trans hle hcard4

private lemma dist_out_eq {X : Type*} [MetricSpace X] (a b : X) :
    dist (s(a, b)).out.1 (s(a, b)).out.2 = dist a b := by
  have hout : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq s(a, b)
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private lemma two_mul_unitDistNum_eq_sum_deg (s : Finset (ℝ^ 2)) :
    2 * unitDistNum s = ∑ x ∈ s, (unitNeighbors s x).card := by
  let P : Finset (ℝ^ 2 × ℝ^ 2) := (s ×ˢ s).filter (fun q ↦ dist q.1 q.2 = 1)
  let U : Finset (Sym2 (ℝ^ 2)) := s.sym2.filter (fun p ↦ dist p.out.1 p.out.2 = 1)
  have hP_sum : P.card = ∑ x ∈ s, (unitNeighbors s x).card := by
    have hbij : P = s.biUnion (fun x ↦ (unitNeighbors s x).image (fun y ↦ (x, y))) := by
      ext ⟨x, y⟩
      simp only [P, unitNeighbors, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hd⟩
        exact ⟨x, hx, y, ⟨hy, hd⟩, rfl, rfl⟩
      · rintro ⟨x', hx', y', ⟨hy', hd⟩, rfl, rfl⟩
        exact ⟨⟨hx', hy'⟩, hd⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      refine Finset.card_image_of_injective _ fun y1 y2 h ↦ (Prod.mk.inj h).2
    · intro x1 _ x2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  have hmaps : ∀ q ∈ P, s(q.1, q.2) ∈ U := by
    rintro ⟨x, y⟩ hq
    obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
    refine Finset.mem_filter.mpr ⟨Finset.mem_sym2_iff.mpr ?_, ?_⟩
    · intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hx
      · exact hy
    · rw [dist_out_eq]
      exact hd
  have hfiber : ∀ p ∈ U, (P.filter (fun q ↦ s(q.1, q.2) = p)).card = 2 := by
    intro p hp
    obtain ⟨hsym, hd⟩ := Finset.mem_filter.mp hp
    set a := p.out.1
    set b := p.out.2
    have hp_eq : s(a, b) = p := Quot.out_eq p
    have ha : a ∈ s := Finset.mem_sym2_iff.mp hsym a (hp_eq ▸ Sym2.mem_mk_left a b)
    have hb : b ∈ s := Finset.mem_sym2_iff.mp hsym b (hp_eq ▸ Sym2.mem_mk_right a b)
    have hab : a ≠ b := by
      intro heq
      rw [heq, dist_self] at hd
      exact zero_ne_one hd
    have hfilt : P.filter (fun q ↦ s(q.1, q.2) = p) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨_, heq⟩
        rw [← hp_eq] at heq
        exact Sym2.eq_iff.mp heq
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, hd⟩, hp_eq⟩
        · exact ⟨⟨⟨hb, ha⟩, dist_comm b a ▸ hd⟩, Sym2.eq_swap.trans hp_eq⟩
    rw [hfilt, Finset.card_pair]
    intro hpair
    exact hab (Prod.mk.inj hpair).1
  have hcount : P.card = ∑ p ∈ U, (P.filter (fun q ↦ s(q.1, q.2) = p)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [← hP_sum, hcount]
  have hsum2 : ∑ p ∈ U, (P.filter (fun q ↦ s(q.1, q.2) = p)).card = ∑ _p ∈ U, 2 :=
    Finset.sum_congr rfl hfiber
  rw [hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

private lemma unitDistNum_le_three_mul_sub_one {s : Finset (ℝ^ 2)}
    (hcard : s.card = n) (hn : n ≠ 0) (hsep : IsSeparated' 1 (s : Set (ℝ^ 2))) :
    unitDistNum s ≤ 3 * n - 1 := by
  have hne : s.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hn)
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image s (fun x : ℝ^ 2 ↦ x 0) hne
  have hsum : 2 * unitDistNum s =
      (unitNeighbors s x0).card + ∑ x ∈ s.erase x0, (unitNeighbors s x).card := by
    rw [two_mul_unitDistNum_eq_sum_deg, ← Finset.add_sum_erase s _ hx0]
  have hx0_le : (unitNeighbors s x0).card ≤ 4 := card_unitNeighbors_extreme_le_four hsep hmin
  have hrest_le : ∑ x ∈ s.erase x0, (unitNeighbors s x).card ≤ (s.erase x0).card * 6 := by
    calc
      ∑ x ∈ s.erase x0, (unitNeighbors s x).card ≤ ∑ _x ∈ s.erase x0, 6 :=
        Finset.sum_le_sum fun x _ ↦ card_unitNeighbors_le_six hsep x
      _ = (s.erase x0).card * 6 := by rw [Finset.sum_const, smul_eq_mul]
  have herase_card : (s.erase x0).card = n - 1 := by
    rw [Finset.card_erase_of_mem hx0, hcard]
  rw [herase_card] at hrest_le
  have h2le : 2 * unitDistNum s ≤ 2 * (3 * n - 1) := by
    cases n with
    | zero => exact absurd rfl hn
    | succ k =>
      have h1 : 2 * unitDistNum s ≤ 4 + k * 6 := by
        rw [hsum]
        exact Nat.add_le_add hx0_le hrest_le
      have h2 : 4 + k * 6 = 2 * (3 * (k + 1) - 1) := by
        have h3 : 3 * (k + 1) - 1 = 3 * k + 2 := by
          rw [Nat.mul_add, Nat.mul_one]
          rfl
        rw [h3, Nat.mul_add, Nat.mul_comm k 6, ← Nat.mul_assoc]
        change 4 + 6 * k = 6 * k + 4
        exact Nat.add_comm 4 (6 * k)
      exact h2 ▸ h1
  exact Nat.le_of_mul_le_mul_left h2le (Nat.succ_pos 1)

private lemma ciSup_prop_le_nat {P : Prop} {a b : ℕ} (h : P → a ≤ b) :
    (⨆ (_ : P), a) ≤ b := by
  by_cases hP : P
  · have : Nonempty P := ⟨hP⟩
    exact ciSup_le fun _ ↦ h hP
  · have : IsEmpty P := ⟨hP⟩
    rw [iSup, Set.range_eq_empty, csSup_empty]
    exact bot_le

end UnitDistHelpers

/-- It is easy to check that $f_2(n) < 3n$. -/
theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n := by
  have hle : f 2 n ≤ 3 * n - 1 := by
    unfold f
    refine ciSup_le fun s ↦ ?_
    refine ciSup_prop_le_nat fun hcard ↦ ?_
    refine ciSup_prop_le_nat fun hsep ↦ ?_
    exact unitDistNum_le_three_mul_sub_one hcard hn hsep
  have hlt : 3 * n - 1 < 3 * n :=
    Nat.sub_lt (Nat.mul_pos (Nat.succ_pos 2) (Nat.pos_of_ne_zero hn)) (Nat.succ_pos 0)
  exact lt_of_le_of_lt hle hlt

end Erdos1084
