import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

/-!
# Peg Board Point #71 — Erdős Problem 723 (Projective Planes of Prime Power Order)

Unconditional Lean 4.36 proof of `Erdos723.erdos_723.variants.prime_power_is_projplane_order` from
`FormalConjectures/ErdosProblems/723.lean`:

  `theorem erdos_723.variants.prime_power_is_projplane_order :`
  `    ∀ n, IsPrimePow n → ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)`
  `      (pp : ProjectivePlane P L), pp.order = n`

The `Configuration` definitions (`Nondegenerate`, `HasPoints`, `HasLines`, `lineCount`,
`ProjectivePlane`, `ProjectivePlane.order`) are inlined verbatim from
`Mathlib.Combinatorics.Configuration`. For any prime power `n = p ^ k`, we construct the explicit
normal-form projective plane `PG(2, GaloisField p k)` over the finite field of order `n`, prove all
projective-plane incidences directly via 3D vector dot and cross product identities, and exhibit an
explicit bijection `{l // p ∈ l} ≃ Option K` for every point `p`, establishing `pp.order = n`.
-/

namespace Configuration

variable (P L : Type*) [Membership P L]

/-- A configuration is nondegenerate if:
  1) there does not exist a line that passes through all of the points,
  2) there does not exist a point that is on all of the lines,
  3) there is at most one line through any two points,
  4) any two lines have at most one intersection point. -/
class Nondegenerate : Prop where
  exists_point : ∀ l : L, ∃ p, p ∉ l
  exists_line : ∀ p, ∃ l : L, p ∉ l
  eq_or_eq : ∀ {p₁ p₂ : P} {l₁ l₂ : L}, p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ → p₁ = p₂ ∨ l₁ = l₂

/-- A nondegenerate configuration in which every pair of lines has an intersection point. -/
class HasPoints extends Nondegenerate P L where
  /-- Intersection of two lines -/
  mkPoint : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ → P
  mkPoint_ax : ∀ {l₁ l₂ : L} (h : l₁ ≠ l₂), mkPoint h ∈ l₁ ∧ mkPoint h ∈ l₂

/-- A nondegenerate configuration in which every pair of points has a line through them. -/
class HasLines extends Nondegenerate P L where
  /-- Line through two points -/
  mkLine : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → L
  mkLine_ax : ∀ {p₁ p₂ : P} (h : p₁ ≠ p₂), p₁ ∈ mkLine h ∧ p₂ ∈ mkLine h

variable {P L}
variable (L)

/-- Number of lines through a given point. -/
noncomputable def lineCount (p : P) : ℕ :=
  Nat.card { l : L // p ∈ l }

/-- A projective plane is a nondegenerate configuration in which every pair of lines has
  an intersection point, every pair of points has a line through them,
  and which has three points in general position. -/
class ProjectivePlane (P L : Type*) [Membership P L] extends HasPoints P L, HasLines P L where
  exists_config :
    ∃ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L),
      p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃

namespace ProjectivePlane

/-- The order of a projective plane is one less than the number of lines through an arbitrary point.
Equivalently, it is one less than the number of points on an arbitrary line. -/
noncomputable def order (P L : Type*) [Membership P L] [ProjectivePlane P L] : ℕ :=
  lineCount L (Classical.choose (@exists_config P L _ _)) - 1

end ProjectivePlane

end Configuration

open Configuration

namespace Erdos723

section Helpers

/-- Canonical normal-form points (and lines) of `PG(2, K)`:
`aff x y` represents `[x : y : 1]`, `inf x` represents `[x : 1 : 0]`, `top` represents `[1 : 0 : 0]`. -/
private inductive PG2 (K : Type) : Type
  | aff (x y : K) : PG2 K
  | inf (x : K) : PG2 K
  | top : PG2 K

private def pg2EquivSum (K : Type) : PG2 K ≃ (K × K) ⊕ K ⊕ Unit where
  toFun
    | .aff x y => Sum.inl (x, y)
    | .inf x => Sum.inr (Sum.inl x)
    | .top => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (x, y) => .aff x y
    | Sum.inr (Sum.inl x) => .inf x
    | Sum.inr (Sum.inr ()) => .top
  left_inv p := by cases p <;> rfl
  right_inv q := by rcases q with ⟨x, y⟩ | x | ⟨⟩ <;> rfl

@[instance_reducible]
private noncomputable def pg2Fintype (K : Type) [Fintype K] : Fintype (PG2 K) :=
  Fintype.ofEquiv ((K × K) ⊕ K ⊕ Unit) (pg2EquivSum K).symm

private def pg2Vec {K : Type} [Zero K] [One K] : PG2 K → K × K × K
  | .aff x y => (x, y, 1)
  | .inf x => (x, 1, 0)
  | .top => (1, 0, 0)

private def vecDot {K : Type} [Add K] [Mul K] (u v : K × K × K) : K :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def vecCross {K : Type} [Sub K] [Mul K] (u v : K × K × K) : K × K × K :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

private def normVec {K : Type} [Field K] [DecidableEq K] (v : K × K × K) : PG2 K :=
  if v.2.2 ≠ 0 then .aff (v.1 / v.2.2) (v.2.1 / v.2.2)
  else if v.2.1 ≠ 0 then .inf (v.1 / v.2.1)
  else .top

@[instance_reducible]
private def pg2Mem (K : Type) [Field K] : Membership (PG2 K) (PG2 K) :=
  ⟨fun l p => vecDot (pg2Vec p) (pg2Vec l) = 0⟩

private lemma pg2Vec_ne_zero {K : Type} [Field K] (p : PG2 K) : pg2Vec p ≠ (0, 0, 0) := by
  cases p with
  | aff x y =>
    intro h
    have h3 : (1 : K) = 0 := congrArg (fun t : K × K × K => t.2.2) h
    exact one_ne_zero h3
  | inf x =>
    intro h
    have h2 : (1 : K) = 0 := congrArg (fun t : K × K × K => t.2.1) h
    exact one_ne_zero h2
  | top =>
    intro h
    have h1 : (1 : K) = 0 := congrArg Prod.fst h
    exact one_ne_zero h1

private lemma pg2Vec_normVec {K : Type} [Field K] [DecidableEq K] {v : K × K × K}
    (hv : v ≠ (0, 0, 0)) :
    ∃ c : K, c ≠ 0 ∧ pg2Vec (normVec v) = (c * v.1, c * v.2.1, c * v.2.2) := by
  rcases v with ⟨a, b, c⟩
  dsimp only [normVec]
  split_ifs with hc hb
  · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    simp only [pg2Vec, div_eq_inv_mul, inv_mul_cancel₀ hc]
  · push Not at hc
    refine ⟨b⁻¹, inv_ne_zero hb, ?_⟩
    simp only [hc, pg2Vec, div_eq_inv_mul, inv_mul_cancel₀ hb, mul_zero]
  · push Not at hc hb
    have ha : a ≠ 0 := by
      intro ha0
      exact hv (by simp [ha0, hb, hc])
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    simp only [hc, hb, pg2Vec, inv_mul_cancel₀ ha, mul_zero]

private lemma normVec_smul {K : Type} [Field K] [DecidableEq K] (p : PG2 K) {c : K} (hc : c ≠ 0) :
    normVec (c * (pg2Vec p).1, c * (pg2Vec p).2.1, c * (pg2Vec p).2.2) = p := by
  cases p with
  | aff x y =>
    simp only [pg2Vec, normVec, mul_one, hc, ne_eq, not_false_eq_true, ↓reduceIte,
      mul_div_cancel_left₀ _ hc]
  | inf x =>
    simp only [pg2Vec, normVec, mul_zero, mul_one, hc, ne_eq, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, mul_div_cancel_left₀ _ hc]
  | top =>
    simp only [pg2Vec, normVec, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]

private lemma vecDot_comm {K : Type} [CommRing K] (u v : K × K × K) :
    vecDot u v = vecDot v u := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  dsimp only [vecDot]
  ring

private lemma vecDot_smul_left {K : Type} [CommRing K] (c : K) (u v : K × K × K) :
    vecDot (c * u.1, c * u.2.1, c * u.2.2) v = c * vecDot u v := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  dsimp only [vecDot]
  ring

private lemma vecDot_cross_left {K : Type} [CommRing K] (u v : K × K × K) :
    vecDot (vecCross u v) u = 0 := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  dsimp only [vecDot, vecCross]
  ring

private lemma vecDot_cross_right {K : Type} [CommRing K] (u v : K × K × K) :
    vecDot (vecCross u v) v = 0 := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  dsimp only [vecDot, vecCross]
  ring

private lemma pg2_eq_of_cross_eq_zero {K : Type} [Field K] {p q : PG2 K}
    (h : vecCross (pg2Vec p) (pg2Vec q) = (0, 0, 0)) : p = q := by
  cases p with
  | aff x₁ y₁ =>
    cases q with
    | aff x₂ y₂ =>
      simp only [pg2Vec, vecCross, Prod.mk.injEq] at h
      have hy : y₁ = y₂ := by
        have h1 : y₁ * 1 - 1 * y₂ = 0 := h.1
        rw [mul_one, one_mul, sub_eq_zero] at h1
        exact h1
      have hx : x₁ = x₂ := by
        have h2 : 1 * x₂ - x₁ * 1 = 0 := h.2.1
        rw [one_mul, mul_one, sub_eq_zero] at h2
        exact h2.symm
      rw [hx, hy]
    | inf x₂ =>
      simp only [pg2Vec, vecCross, Prod.mk.injEq] at h
      have h1 : y₁ * 0 - 1 * 1 = 0 := h.1
      rw [mul_zero, one_mul, zero_sub, neg_eq_zero] at h1
      exact (one_ne_zero h1).elim
    | top =>
      simp only [pg2Vec, vecCross, Prod.mk.injEq] at h
      have h2 : 1 * 1 - x₁ * 0 = 0 := h.2.1
      rw [mul_zero, one_mul, sub_zero] at h2
      exact (one_ne_zero h2).elim
  | inf x₁ =>
    cases q with
    | aff x₂ y₂ =>
      simp only [pg2Vec, vecCross, Prod.mk.injEq] at h
      have h1 : 1 * 1 - 0 * y₂ = 0 := h.1
      rw [zero_mul, one_mul, sub_zero] at h1
      exact (one_ne_zero h1).elim
    | inf x₂ =>
      simp only [pg2Vec, vecCross, Prod.mk.injEq] at h
      have h3 : x₁ * 1 - 1 * x₂ = 0 := h.2.2
      rw [mul_one, one_mul, sub_eq_zero] at h3
      rw [h3]
    | top =>
      simp only [pg2Vec, vecCross, Prod.mk.injEq] at h
      have h3 : x₁ * 0 - 1 * 1 = 0 := h.2.2
      rw [mul_zero, one_mul, zero_sub, neg_eq_zero] at h3
      exact (one_ne_zero h3).elim
  | top =>
    cases q with
    | aff x₂ y₂ =>
      simp only [pg2Vec, vecCross, Prod.mk.injEq] at h
      have h2 : 0 * x₂ - 1 * 1 = 0 := h.2.1
      rw [zero_mul, one_mul, zero_sub, neg_eq_zero] at h2
      exact (one_ne_zero h2).elim
    | inf x₂ =>
      simp only [pg2Vec, vecCross, Prod.mk.injEq] at h
      have h3 : 1 * 1 - 0 * x₂ = 0 := h.2.2
      rw [zero_mul, one_mul, sub_zero] at h3
      exact (one_ne_zero h3).elim
    | top => rfl

private lemma cross_triple_eq_zero {K : Type} [CommRing K] {u v c : K × K × K}
    (huc : vecDot u c = 0) (hvc : vecDot v c = 0) :
    vecCross (vecCross u v) c = (0, 0, 0) := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  rcases c with ⟨c1, c2, c3⟩
  dsimp only [vecDot] at huc hvc
  simp only [vecCross, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · calc
      (u3 * v1 - u1 * v3) * c3 - (u1 * v2 - u2 * v1) * c2
          = (u1 * c1 + u2 * c2 + u3 * c3) * v1 - (v1 * c1 + v2 * c2 + v3 * c3) * u1 := by ring
      _ = 0 := by rw [huc, hvc]; ring
  · calc
      (u1 * v2 - u2 * v1) * c1 - (u2 * v3 - u3 * v2) * c3
          = (u1 * c1 + u2 * c2 + u3 * c3) * v2 - (v1 * c1 + v2 * c2 + v3 * c3) * u2 := by ring
      _ = 0 := by rw [huc, hvc]; ring
  · calc
      (u2 * v3 - u3 * v2) * c2 - (u3 * v1 - u1 * v3) * c1
          = (u1 * c1 + u2 * c2 + u3 * c3) * v3 - (v1 * c1 + v2 * c2 + v3 * c3) * u3 := by ring
      _ = 0 := by rw [huc, hvc]; ring

private lemma cross_eq_zero_of_parallel {K : Type} [Field K] {w c d : K × K × K}
    (hw : w ≠ (0, 0, 0)) (hwc : vecCross w c = (0, 0, 0)) (hwd : vecCross w d = (0, 0, 0)) :
    vecCross c d = (0, 0, 0) := by
  rcases w with ⟨w1, w2, w3⟩
  rcases c with ⟨c1, c2, c3⟩
  rcases d with ⟨d1, d2, d3⟩
  simp only [vecCross, Prod.mk.injEq] at hwc hwd ⊢
  rcases hwc with ⟨hc1, hc2, hc3⟩
  rcases hwd with ⟨hd1, hd2, hd3⟩
  have hkill : ∀ x : K, w1 * x = 0 → w2 * x = 0 → w3 * x = 0 → x = 0 := by
    intro x hx1 hx2 hx3
    by_cases h1 : w1 ≠ 0
    · exact (mul_eq_zero.mp hx1).resolve_left h1
    · push Not at h1
      by_cases h2 : w2 ≠ 0
      · exact (mul_eq_zero.mp hx2).resolve_left h2
      · push Not at h2
        have h3 : w3 ≠ 0 := fun h3 => hw (by simp [h1, h2, h3])
        exact (mul_eq_zero.mp hx3).resolve_left h3
  refine ⟨hkill _ ?_ ?_ ?_, hkill _ ?_ ?_ ?_, hkill _ ?_ ?_ ?_⟩
  · calc
      w1 * (c2 * d3 - c3 * d2)
          = d3 * (w1 * c2 - w2 * c1) + d2 * (w3 * c1 - w1 * c3) + c1 * (w2 * d3 - w3 * d2) := by
        ring
      _ = 0 := by rw [hc3, hc2, hd1]; ring
  · calc
      w2 * (c2 * d3 - c3 * d2)
          = c2 * (w2 * d3 - w3 * d2) - d2 * (w2 * c3 - w3 * c2) := by ring
      _ = 0 := by rw [hd1, hc1]; ring
  · calc
      w3 * (c2 * d3 - c3 * d2)
          = c3 * (w2 * d3 - w3 * d2) - d3 * (w2 * c3 - w3 * c2) := by ring
      _ = 0 := by rw [hd1, hc1]; ring
  · calc
      w1 * (c3 * d1 - c1 * d3)
          = c1 * (w3 * d1 - w1 * d3) - d1 * (w3 * c1 - w1 * c3) := by ring
      _ = 0 := by rw [hd2, hc2]; ring
  · calc
      w2 * (c3 * d1 - c1 * d3)
          = d1 * (w2 * c3 - w3 * c2) + d3 * (w1 * c2 - w2 * c1) + c2 * (w3 * d1 - w1 * d3) := by
        ring
      _ = 0 := by rw [hc1, hc3, hd2]; ring
  · calc
      w3 * (c3 * d1 - c1 * d3)
          = c3 * (w3 * d1 - w1 * d3) - d3 * (w3 * c1 - w1 * c3) := by ring
      _ = 0 := by rw [hd2, hc2]; ring
  · calc
      w1 * (c1 * d2 - c2 * d1)
          = c1 * (w1 * d2 - w2 * d1) - d1 * (w1 * c2 - w2 * c1) := by ring
      _ = 0 := by rw [hd3, hc3]; ring
  · calc
      w2 * (c1 * d2 - c2 * d1)
          = c2 * (w1 * d2 - w2 * d1) - d2 * (w1 * c2 - w2 * c1) := by ring
      _ = 0 := by rw [hd3, hc3]; ring
  · calc
      w3 * (c1 * d2 - c2 * d1)
          = d2 * (w3 * c1 - w1 * c3) + d1 * (w2 * c3 - w3 * c2) + c3 * (w1 * d2 - w2 * d1) := by
        ring
      _ = 0 := by rw [hc2, hc1, hd3]; ring

@[instance_reducible]
private def pg2ProjectivePlane (K : Type) [Field K] [DecidableEq K] :
    @ProjectivePlane (PG2 K) (PG2 K) (pg2Mem K) :=
  letI : Membership (PG2 K) (PG2 K) := pg2Mem K
  have hmem : ∀ p l : PG2 K, (p ∈ l) ↔ vecDot (pg2Vec p) (pg2Vec l) = 0 := fun _ _ => Iff.rfl
  have hex_not : ∀ l : PG2 K, ∃ p : PG2 K, p ∉ l := by
    intro l
    cases l with
    | aff a b =>
      refine ⟨.aff 0 0, ?_⟩
      rw [hmem]
      simp [pg2Vec, vecDot]
    | inf a =>
      refine ⟨.inf 0, ?_⟩
      rw [hmem]
      simp [pg2Vec, vecDot]
    | top =>
      refine ⟨.top, ?_⟩
      rw [hmem]
      simp [pg2Vec, vecDot]
  have heq_or_eq : ∀ {p₁ p₂ l₁ l₂ : PG2 K},
      p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ → p₁ = p₂ ∨ l₁ = l₂ := by
    intro p₁ p₂ l₁ l₂ h11 h21 h12 h22
    by_cases hp : vecCross (pg2Vec p₁) (pg2Vec p₂) = (0, 0, 0)
    · exact Or.inl (pg2_eq_of_cross_eq_zero hp)
    · right
      have hwc1 : vecCross (vecCross (pg2Vec p₁) (pg2Vec p₂)) (pg2Vec l₁) = (0, 0, 0) :=
        cross_triple_eq_zero h11 h21
      have hwc2 : vecCross (vecCross (pg2Vec p₁) (pg2Vec p₂)) (pg2Vec l₂) = (0, 0, 0) :=
        cross_triple_eq_zero h12 h22
      exact pg2_eq_of_cross_eq_zero (cross_eq_zero_of_parallel hp hwc1 hwc2)
  have hcross_mem : ∀ {a b : PG2 K} (h : a ≠ b),
      normVec (vecCross (pg2Vec a) (pg2Vec b)) ∈ a ∧
      normVec (vecCross (pg2Vec a) (pg2Vec b)) ∈ b := by
    intro a b hab
    have hne : vecCross (pg2Vec a) (pg2Vec b) ≠ (0, 0, 0) :=
      fun h0 => hab (pg2_eq_of_cross_eq_zero h0)
    obtain ⟨c, -, hc⟩ := pg2Vec_normVec hne
    constructor
    · rw [hmem, hc, vecDot_smul_left, vecDot_cross_left, mul_zero]
    · rw [hmem, hc, vecDot_smul_left, vecDot_cross_right, mul_zero]
  { exists_point := hex_not
    exists_line := fun p => by
      obtain ⟨l, hl⟩ := hex_not p
      refine ⟨l, fun hpl => hl ?_⟩
      rw [hmem, vecDot_comm]
      exact hpl
    eq_or_eq := heq_or_eq
    mkPoint := fun {l₁ l₂} _ => normVec (vecCross (pg2Vec l₁) (pg2Vec l₂))
    mkPoint_ax := fun h => hcross_mem h
    mkLine := fun {p₁ p₂} _ => normVec (vecCross (pg2Vec p₁) (pg2Vec p₂))
    mkLine_ax := fun {p₁ p₂} h => by
      obtain ⟨h1, h2⟩ := hcross_mem h
      exact ⟨by rw [hmem, vecDot_comm]; exact h1, by rw [hmem, vecDot_comm]; exact h2⟩
    exists_config := by
      refine ⟨.aff 0 1, .top, .aff 1 0, .top, .inf 0, .aff 0 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [hmem, pg2Vec, vecDot] }

private def lineEquivOption (K : Type) [Field K] [DecidableEq K] (p : PG2 K) :
    { l : PG2 K // vecDot (pg2Vec p) (pg2Vec l) = 0 } ≃ Option K :=
  match p with
  | .top =>
    { toFun := fun l =>
        match l.1 with
        | .aff _ b => some b
        | .inf _ => none
        | .top => none
      invFun := fun o =>
        match o with
        | some b => ⟨.aff 0 b, by simp [pg2Vec, vecDot]⟩
        | none => ⟨.inf 0, by simp [pg2Vec, vecDot]⟩
      left_inv := fun ⟨l, hl⟩ => by
        cases l with
        | aff a b =>
          simp only [pg2Vec, vecDot, one_mul, zero_mul, add_zero] at hl
          subst hl
          rfl
        | inf a =>
          simp only [pg2Vec, vecDot, one_mul, zero_mul, add_zero] at hl
          subst hl
          rfl
        | top =>
          simp only [pg2Vec, vecDot, one_mul, zero_mul, add_zero] at hl
          exact (one_ne_zero hl).elim
      right_inv := fun o => by cases o <;> rfl }
  | .inf x =>
    { toFun := fun l =>
        match l.1 with
        | .aff a _ => some a
        | .inf _ => none
        | .top => none
      invFun := fun o =>
        match o with
        | some a => ⟨.aff a (-(x * a)), by simp [pg2Vec, vecDot]⟩
        | none =>
          ⟨normVec (1, -x, 0), by
            have hne : ((1 : K), -x, (0 : K)) ≠ (0, 0, 0) := by
              intro h
              exact one_ne_zero (congrArg Prod.fst h)
            obtain ⟨c, -, hc⟩ := pg2Vec_normVec hne
            rw [hc]
            dsimp only [pg2Vec, vecDot]
            ring⟩
      left_inv := fun ⟨l, hl⟩ => by
        cases l with
        | aff a b =>
          apply Subtype.ext
          dsimp only
          have hb : b = -(x * a) := by
            simp only [pg2Vec, vecDot, one_mul, zero_mul, add_zero] at hl
            exact eq_neg_of_add_eq_zero_right hl
          rw [hb]
        | inf a =>
          apply Subtype.ext
          dsimp only
          simp only [pg2Vec, vecDot, one_mul, zero_mul, add_zero] at hl
          have ha : a ≠ 0 := by
            intro ha0
            rw [ha0, mul_zero, zero_add] at hl
            exact one_ne_zero hl
          have hx : -x = a⁻¹ := by
            have h1 : x * a = -1 := eq_neg_of_add_eq_zero_left hl
            have h2 : (-x) * a = 1 := by
              calc
                (-x) * a = -(x * a) := by ring
                _ = -(-1) := by rw [h1]
                _ = 1 := neg_neg 1
            calc
              -x = (-x) * a * a⁻¹ := by rw [mul_inv_cancel_right₀ ha]
              _ = 1 * a⁻¹ := by rw [h2]
              _ = a⁻¹ := one_mul _
          have hvec : ((1 : K), -x, (0 : K)) =
              (a⁻¹ * (pg2Vec (.inf a)).1, a⁻¹ * (pg2Vec (.inf a)).2.1,
               a⁻¹ * (pg2Vec (.inf a)).2.2) := by
            simp only [pg2Vec, inv_mul_cancel₀ ha, mul_one, mul_zero, hx]
          rw [hvec, normVec_smul (.inf a) (inv_ne_zero ha)]
        | top =>
          apply Subtype.ext
          dsimp only
          simp only [pg2Vec, vecDot, mul_one, mul_zero, add_zero] at hl
          rw [hl, neg_zero]
          simp [normVec]
      right_inv := fun o => by
        cases o with
        | some a => rfl
        | none =>
          dsimp only
          have hne : ((1 : K), -x, (0 : K)) ≠ (0, 0, 0) := by
            intro h
            exact one_ne_zero (congrArg Prod.fst h)
          have h3 : (pg2Vec (normVec ((1 : K), -x, (0 : K)))).2.2 = 0 := by
            obtain ⟨c, -, hc⟩ := pg2Vec_normVec hne
            rw [hc]
            simp
          cases hnorm : normVec ((1 : K), -x, (0 : K)) with
          | aff a b =>
            rw [hnorm] at h3
            simp [pg2Vec] at h3
          | inf a => rfl
          | top => rfl }
  | .aff x y =>
    { toFun := fun l =>
        if (pg2Vec l.1).2.1 ≠ 0 then some ((pg2Vec l.1).1 / (pg2Vec l.1).2.1)
        else none
      invFun := fun o =>
        match o with
        | some t =>
          ⟨normVec (t, 1, -(x * t + y)), by
            have hne : (t, (1 : K), -(x * t + y)) ≠ (0, 0, 0) := by
              intro h
              exact one_ne_zero (congrArg (fun u : K × K × K => u.2.1) h)
            obtain ⟨c, -, hc⟩ := pg2Vec_normVec hne
            rw [hc]
            dsimp only [pg2Vec, vecDot]
            ring⟩
        | none =>
          ⟨normVec (1, 0, -x), by
            have hne : ((1 : K), (0 : K), -x) ≠ (0, 0, 0) := by
              intro h
              exact one_ne_zero (congrArg Prod.fst h)
            obtain ⟨c, -, hc⟩ := pg2Vec_normVec hne
            rw [hc]
            dsimp only [pg2Vec, vecDot]
            ring⟩
      left_inv := fun ⟨l, hl⟩ => by
        apply Subtype.ext
        dsimp only
        have hdot : x * (pg2Vec l).1 + y * (pg2Vec l).2.1 + (pg2Vec l).2.2 = 0 := by
          simpa [pg2Vec, vecDot] using hl
        split_ifs with hv2
        · dsimp only
          have htriple :
              ((pg2Vec l).1 / (pg2Vec l).2.1, (1 : K),
                -(x * ((pg2Vec l).1 / (pg2Vec l).2.1) + y)) =
              ((pg2Vec l).2.1⁻¹ * (pg2Vec l).1, (pg2Vec l).2.1⁻¹ * (pg2Vec l).2.1,
                (pg2Vec l).2.1⁻¹ * (pg2Vec l).2.2) := by
            refine Prod.ext (div_eq_inv_mul _ _) (Prod.ext (inv_mul_cancel₀ hv2).symm ?_)
            have hv3 : (pg2Vec l).2.2 = -(x * (pg2Vec l).1 + y * (pg2Vec l).2.1) :=
              eq_neg_of_add_eq_zero_right hdot
            rw [hv3]
            field_simp [hv2]
          rw [htriple, normVec_smul l (inv_ne_zero hv2)]
        · dsimp only
          push Not at hv2
          have hv1 : (pg2Vec l).1 ≠ 0 := by
            intro h1
            have hv3 : (pg2Vec l).2.2 = 0 := by
              rw [h1, hv2, mul_zero, mul_zero, add_zero, zero_add] at hdot
              exact hdot
            exact pg2Vec_ne_zero l (Prod.ext h1 (Prod.ext hv2 hv3))
          have hv3 : (pg2Vec l).2.2 = -(x * (pg2Vec l).1) := by
            rw [hv2, mul_zero, add_zero] at hdot
            exact eq_neg_of_add_eq_zero_right hdot
          have htriple :
              ((1 : K), (0 : K), -x) =
              ((pg2Vec l).1⁻¹ * (pg2Vec l).1, (pg2Vec l).1⁻¹ * (pg2Vec l).2.1,
                (pg2Vec l).1⁻¹ * (pg2Vec l).2.2) := by
            refine Prod.ext (inv_mul_cancel₀ hv1).symm (Prod.ext (by rw [hv2, mul_zero]) ?_)
            rw [hv3]
            field_simp [hv1]
          rw [htriple, normVec_smul l (inv_ne_zero hv1)]
      right_inv := fun o => by
        cases o with
        | some t =>
          dsimp only
          have hne : (t, (1 : K), -(x * t + y)) ≠ (0, 0, 0) := by
            intro h
            exact one_ne_zero (congrArg (fun u : K × K × K => u.2.1) h)
          obtain ⟨c, hc0, hc⟩ := pg2Vec_normVec hne
          rw [hc]
          simp only [mul_one, hc0, ne_eq, not_false_eq_true, ↓reduceIte,
            mul_div_cancel_left₀ _ hc0]
        | none =>
          dsimp only
          have hne : ((1 : K), (0 : K), -x) ≠ (0, 0, 0) := by
            intro h
            exact one_ne_zero (congrArg Prod.fst h)
          obtain ⟨c, -, hc⟩ := pg2Vec_normVec hne
          rw [hc]
          simp }

private lemma pg2_order (K : Type) [Field K] [DecidableEq K] [Fintype K] :
    @ProjectivePlane.order (PG2 K) (PG2 K) (pg2Mem K) (pg2ProjectivePlane K) = Fintype.card K := by
  let _ : Membership (PG2 K) (PG2 K) := pg2Mem K
  let _ : ProjectivePlane (PG2 K) (PG2 K) := pg2ProjectivePlane K
  unfold ProjectivePlane.order lineCount
  set p₀ : PG2 K := Classical.choose (@ProjectivePlane.exists_config (PG2 K) (PG2 K) _ _)
  have hcard : Nat.card { l : PG2 K // p₀ ∈ l } = Fintype.card K + 1 := by
    have heq : Nat.card { l : PG2 K // p₀ ∈ l } = Nat.card (Option K) :=
      Nat.card_congr (lineEquivOption K p₀)
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [hcard, Nat.add_sub_cancel]

end Helpers

/--
These always exist if $n$ is a prime power.
-/
theorem erdos_723.variants.prime_power_is_projplane_order :
    ∀ n, IsPrimePow n → ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (pp : ProjectivePlane P L), pp.order = n := by
  classical
  intro n hn
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hn
  have : Fact p.Prime := ⟨hp⟩
  let K : Type := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (ne_of_gt hk), hpk]
  refine ⟨PG2 K, PG2 K, pg2Mem K, pg2Fintype K, pg2Fintype K, pg2ProjectivePlane K, ?_⟩
  exact (pg2_order K).trans hcardK

end Erdos723
