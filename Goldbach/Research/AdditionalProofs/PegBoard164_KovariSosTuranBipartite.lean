import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #164 — Zarankiewicz / Kővári–Sós–Turán (1954) `K_{2, t}`-Free Bipartite Theorem

Pure discrete (`ℕ` / `Finset` / `ZMod p`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of the Kővári–Sós–Turán (1954) bipartite extremal theorem (`VAR` on the open
Zarankiewicz problem / Erdős `#714`–`#1008` family):

1. **Exact Cherry Double-Counting Identity (`bipartite_cherry_double_count`):**
   For any bipartite edge set `E ⊆ U ×ˢ V`,
     `∑ u ∈ U, deg(u) * (deg(u) - 1) = ∑ p ∈ offDiag V, commonDeg(p.1, p.2)`.
2. **Pure-`ℕ` Kővári–Sós–Turán Theorem (`kovari_sos_turan_K2t`):**
   If every pair of distinct right vertices `v₁ ≠ v₂ ∈ V` has at most `t - 1` common neighbors
   in `U` (i.e., `E` is `K_{t, 2}`-free), then unconditionally in pure `ℕ` (zero square roots!):
     `E.card ^ 2 ≤ U.card * ((t - 1) * V.card * (V.card - 1) + E.card)`,
   equivalently `E.card * (E.card - U.card) ≤ (t - 1) * U.card * V.card * (V.card - 1)` and
     `E.card ≤ U.card + Nat.sqrt ((t - 1) * U.card * V.card * (V.card - 1))`!
3. **Sharp Affine-Plane `K_{2, 2}`-Free Construction (`kst_affine_plane_sharp_t2`):**
   For every prime `p`, the point-line incidence graph on `ZMod p × ZMod p` (`m = p²` points,
   `n = p²` non-vertical lines `y = a * x + b`) has `K_{2, 2}`-free common degree `≤ 1` (`t = 2`)
   and exact edge count `p ^ 3 = m^{3/4} · n^{3/4}`, matching the KST `3/2` exponent!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint32

open Finset

-- ============================================================================
-- Section 1: Pure-`ℕ` Cauchy–Schwarz & Cherry Double-Counting
-- ============================================================================

/-- Pure-`ℕ` Finset Cauchy–Schwarz: `(∑ u ∈ U, f u) ^ 2 ≤ U.card * ∑ u ∈ U, (f u) ^ 2`. -/
theorem nat_finset_sq_sum_le_card_mul_sum_sq {α : Type*} (U : Finset α) (f : α → ℕ) :
    (∑ u ∈ U, f u) ^ 2 ≤ U.card * ∑ u ∈ U, (f u) ^ 2 := by
  have hdiff : ∀ x y : ℕ, 2 * x * y ≤ x ^ 2 + y ^ 2 := fun x y => by
    rcases le_total x y with h | h
    · have := Nat.sub_add_cancel h; nlinarith
    · have := Nat.sub_add_cancel h; nlinarith
  have h2 : 2 * (∑ u ∈ U, f u) ^ 2 ≤ 2 * (U.card * ∑ u ∈ U, (f u) ^ 2) := by
    have hsq : (∑ u ∈ U, f u) ^ 2 = ∑ u ∈ U, ∑ w ∈ U, f u * f w := by
      rw [sq, sum_mul_sum]
    have hlhs : 2 * (∑ u ∈ U, f u) ^ 2 = ∑ u ∈ U, ∑ w ∈ U, 2 * f u * f w := by
      rw [hsq, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun w _ => by ring
    have hrhs : 2 * (U.card * ∑ u ∈ U, (f u) ^ 2) = ∑ u ∈ U, ∑ w ∈ U, ((f u) ^ 2 + (f w) ^ 2) := by
      have h1 : ∑ u ∈ U, ∑ w ∈ U, ((f u) ^ 2 + (f w) ^ 2) =
          (∑ u ∈ U, ∑ _w ∈ U, (f u) ^ 2) + (∑ _u ∈ U, ∑ w ∈ U, (f w) ^ 2) := by
        simp_rw [sum_add_distrib]
      rw [h1]
      simp only [sum_const, smul_eq_mul, ← mul_sum]
      ring
    rw [hlhs, hrhs]
    exact sum_le_sum fun u _ => sum_le_sum fun w _ => hdiff (f u) (f w)
  linarith

/-- Left degree of `u ∈ U` in bipartite edge set `E`. -/
def leftDeg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset β) (E : Finset (α × β)) (u : α) : ℕ :=
  (V.filter fun v => (u, v) ∈ E).card

/-- Common left neighborhood size of `v₁, v₂ ∈ V` in bipartite edge set `E`. -/
def commonLeftDeg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (E : Finset (α × β)) (v₁ v₂ : β) : ℕ :=
  (U.filter fun u => (u, v₁) ∈ E ∧ (u, v₂) ∈ E).card

/-- Sum of left degrees equals `E.card` for `E ⊆ U ×ˢ V`. -/
theorem sum_leftDeg_eq_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {E : Finset (α × β)} (hE : E ⊆ U ×ˢ V) :
    ∑ u ∈ U, leftDeg V E u = E.card := by
  unfold leftDeg
  rw [← card_sigma]
  refine Finset.card_nbij (fun p => (p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨_, h2⟩ := mem_sigma.mp (mem_coe.mp hp)
    exact mem_coe.mpr (mem_filter.mp h2).2
  · intro p _ q _ h
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
  · intro e he
    have he' := mem_coe.mp he
    obtain ⟨hu, hv⟩ := mem_product.mp (hE he')
    exact ⟨⟨e.1, e.2⟩, mem_coe.mpr (mem_sigma.mpr ⟨hu, mem_filter.mpr ⟨hv, he'⟩⟩), rfl⟩

/-- **Exact Bipartite Cherry Double-Counting Identity:**
`∑ u ∈ U, deg(u) * (deg(u) - 1) = ∑ p ∈ V.offDiag, commonLeftDeg U E p.1 p.2`. -/
theorem bipartite_cherry_double_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (E : Finset (α × β)) :
    ∑ u ∈ U, leftDeg V E u * (leftDeg V E u - 1) =
      ∑ p ∈ V.offDiag, commonLeftDeg U E p.1 p.2 := by
  have hlhs : ∀ u ∈ U, leftDeg V E u * (leftDeg V E u - 1) =
      ((V.filter fun v => (u, v) ∈ E).offDiag).card := by
    intro u _
    rw [offDiag_card, leftDeg]
    cases h : (V.filter fun v => (u, v) ∈ E).card with
    | zero => simp
    | succ d =>
      simp only [Nat.add_sub_cancel]
      have hge : d + 1 ≤ (d + 1) * (d + 1) := by nlinarith
      have hs := Nat.sub_add_cancel hge
      nlinarith
  rw [sum_congr rfl hlhs]
  -- Both sides count ordered cherries `(u, (v₁, v₂))` with `u ∈ U`, `v₁ ≠ v₂ ∈ V`, `(u, v₁), (u, v₂) ∈ E`
  let L := U.sigma fun u => (V.filter fun v => (u, v) ∈ E).offDiag
  let R := V.offDiag.sigma fun p => U.filter fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E
  change ∑ u ∈ U, ((V.filter fun v => (u, v) ∈ E).offDiag).card =
      ∑ p ∈ V.offDiag, (U.filter fun u => (u, p.1) ∈ E ∧ (u, p.2) ∈ E).card
  rw [← card_sigma, ← card_sigma]
  refine Finset.card_nbij (fun x => ⟨x.2, x.1⟩) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hu, h2⟩ := mem_sigma.mp (mem_coe.mp hx)
    obtain ⟨hv1, hv2, hne⟩ := mem_offDiag.mp h2
    obtain ⟨hv1V, he1⟩ := mem_filter.mp hv1
    obtain ⟨hv2V, he2⟩ := mem_filter.mp hv2
    exact mem_coe.mpr (mem_sigma.mpr ⟨mem_offDiag.mpr ⟨hv1V, hv2V, hne⟩,
      mem_filter.mpr ⟨hu, he1, he2⟩⟩)
  · intro x _ y _ h
    have h1 : x.2 = y.2 := congrArg Sigma.fst h
    have h2 : x.1 = y.1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro y hy
    obtain ⟨hvp, hu⟩ := mem_sigma.mp (mem_coe.mp hy)
    obtain ⟨hv1V, hv2V, hne⟩ := mem_offDiag.mp hvp
    obtain ⟨huU, he1, he2⟩ := mem_filter.mp hu
    exact ⟨⟨y.2, y.1⟩, mem_coe.mpr (mem_sigma.mpr ⟨huU, mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨hv1V, he1⟩, mem_filter.mpr ⟨hv2V, he2⟩, hne⟩⟩), rfl⟩

-- ============================================================================
-- Section 2: Pure-`ℕ` Kővári–Sós–Turán Theorem (`K_{t, 2}`-Free)
-- ============================================================================

/-- **Peg Board #164 Theorem 1 — Kővári–Sós–Turán (1954) Theorem (Pure `ℕ`, Zero Square Roots):**
if `E ⊆ U ×ˢ V` has `commonLeftDeg U E v₁ v₂ ≤ t - 1` for all `v₁ ≠ v₂ ∈ V`, then:
  1. `E.card ^ 2 ≤ U.card * ((t - 1) * V.card * (V.card - 1) + E.card)`,
  2. `E.card * (E.card - U.card) ≤ (t - 1) * U.card * V.card * (V.card - 1)`, and
  3. `E.card ≤ U.card + Nat.sqrt ((t - 1) * U.card * V.card * (V.card - 1))`! -/
theorem kovari_sos_turan_K2t {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {E : Finset (α × β)} {t : ℕ}
    (hE : E ⊆ U ×ˢ V)
    (hfree : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → commonLeftDeg U E v₁ v₂ ≤ t - 1) :
    E.card ^ 2 ≤ U.card * ((t - 1) * V.card * (V.card - 1) + E.card) ∧
    E.card * (E.card - U.card) ≤ (t - 1) * U.card * V.card * (V.card - 1) ∧
    E.card ≤ U.card + Nat.sqrt ((t - 1) * U.card * V.card * (V.card - 1)) := by
  have hsum_deg := sum_leftDeg_eq_card hE
  have hcs := nat_finset_sq_sum_le_card_mul_sum_sq U (leftDeg V E)
  rw [hsum_deg] at hcs
  have hsq_split : ∑ u ∈ U, (leftDeg V E u) ^ 2 =
      (∑ u ∈ U, leftDeg V E u * (leftDeg V E u - 1)) + E.card := by
    rw [← hsum_deg, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    cases h : leftDeg V E u with
    | zero => simp
    | succ d => simp only [Nat.add_sub_cancel]; ring
  have hcherry_le : ∑ u ∈ U, leftDeg V E u * (leftDeg V E u - 1) ≤ (t - 1) * V.card * (V.card - 1) := by
    rw [bipartite_cherry_double_count]
    calc ∑ p ∈ V.offDiag, commonLeftDeg U E p.1 p.2
        ≤ ∑ _p ∈ V.offDiag, (t - 1) :=
          sum_le_sum fun p hp =>
            let ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
            hfree p.1 h1 p.2 h2 hne
      _ = V.offDiag.card * (t - 1) := by rw [sum_const, smul_eq_mul]
      _ = (t - 1) * V.card * (V.card - 1) := by
          rw [offDiag_card]
          cases h : V.card with
          | zero => simp
          | succ d =>
            simp only [Nat.add_sub_cancel]
            have hge : d + 1 ≤ (d + 1) * (d + 1) := by nlinarith
            have hs := Nat.sub_add_cancel hge
            have hmul : ((d + 1) * (d + 1) - (d + 1)) = (d + 1) * d := by nlinarith
            rw [hmul]; ring
  have h1 : E.card ^ 2 ≤ U.card * ((t - 1) * V.card * (V.card - 1) + E.card) := by
    rw [hsq_split] at hcs
    exact hcs.trans (Nat.mul_le_mul_left U.card (Nat.add_le_add_right hcherry_le E.card))
  have h2 : E.card * (E.card - U.card) ≤ (t - 1) * U.card * V.card * (V.card - 1) := by
    rcases le_or_gt E.card U.card with hle | hgt
    · rw [Nat.sub_eq_zero_of_le hle, mul_zero]; exact Nat.zero_le _
    · have hs := Nat.sub_add_cancel hgt.le
      have hexp : E.card * (E.card - U.card) + E.card * U.card = E.card ^ 2 := by
        rw [← mul_add, hs, sq]
      nlinarith
  have h3 : E.card ≤ U.card + Nat.sqrt ((t - 1) * U.card * V.card * (V.card - 1)) := by
    rcases le_or_gt E.card U.card with hle | hgt
    · exact hle.trans (Nat.le_add_right _ _)
    · have hsq_le : (E.card - U.card) ^ 2 ≤ (t - 1) * U.card * V.card * (V.card - 1) := by
        have hle' : E.card - U.card ≤ E.card := Nat.sub_le _ _
        calc (E.card - U.card) ^ 2 = (E.card - U.card) * (E.card - U.card) := sq _
          _ ≤ E.card * (E.card - U.card) := Nat.mul_le_mul_right _ hle'
          _ ≤ (t - 1) * U.card * V.card * (V.card - 1) := h2
      have hsqrt : E.card - U.card ≤ Nat.sqrt ((t - 1) * U.card * V.card * (V.card - 1)) :=
        Nat.le_sqrt.mpr (by rw [← sq]; exact hsq_le)
      have hs := Nat.sub_add_cancel hgt.le
      linarith
  exact ⟨h1, h2, h3⟩

-- ============================================================================
-- Section 3: Sharp Affine-Plane `K_{2, 2}`-Free Incidence Graph (`p ^ 3` Edges!)
-- ============================================================================

/-- Point-line incidence edge set on the affine plane `ZMod p × ZMod p`:
point `(x, y)` is incident to line `(a, b)` iff `y = a * x + b`. -/
def affineIncidenceEdges (p : ℕ) [Fact p.Prime] :
    Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
  (univ ×ˢ univ).filter fun e => e.1.2 = e.2.1 * e.1.1 + e.2.2

/-- **Peg Board #164 Theorem 2 — Sharp `K_{2, 2}`-Free Affine Plane Construction (`|E| = p ^ 3`):**
for every prime `p`, the affine point-line incidence graph on `m = p²` points and `n = p²` lines
has `commonLeftDeg ≤ 1` (`K_{2, 2}`-free, `t = 2`) and EXACT edge count `p ^ 3`! -/
theorem kst_affine_plane_sharp_t2 (p : ℕ) [Fact p.Prime] :
    (∀ l₁ ∈ (univ : Finset (ZMod p × ZMod p)),
      ∀ l₂ ∈ (univ : Finset (ZMod p × ZMod p)),
        l₁ ≠ l₂ → commonLeftDeg univ (affineIncidenceEdges p) l₁ l₂ ≤ 1) ∧
    (affineIncidenceEdges p).card = p ^ 3 := by
  constructor
  · intro l₁ _ l₂ _ hne
    unfold commonLeftDeg
    refine card_le_one.mpr fun pt₁ hpt₁ pt₂ hpt₂ => ?_
    obtain ⟨_, h11, h12⟩ := mem_filter.mp hpt₁
    obtain ⟨_, h21, h22⟩ := mem_filter.mp hpt₂
    have e11 : pt₁.2 = l₁.1 * pt₁.1 + l₁.2 := (mem_filter.mp h11).2
    have e12 : pt₁.2 = l₂.1 * pt₁.1 + l₂.2 := (mem_filter.mp h12).2
    have e21 : pt₂.2 = l₁.1 * pt₂.1 + l₁.2 := (mem_filter.mp h21).2
    have e22 : pt₂.2 = l₂.1 * pt₂.1 + l₂.2 := (mem_filter.mp h22).2
    have hslope_ne : l₁.1 ≠ l₂.1 := by
      intro hsl
      have hb : l₁.2 = l₂.2 := by
        have : l₁.1 * pt₁.1 + l₁.2 = l₂.1 * pt₁.1 + l₂.2 := e11.symm.trans e12
        rw [hsl] at this
        exact add_left_cancel this
      exact hne (Prod.ext hsl hb)
    have hdiff_ne : l₁.1 - l₂.1 ≠ 0 := sub_ne_zero.mpr hslope_ne
    have hmul_eq : (l₁.1 - l₂.1) * pt₁.1 = (l₁.1 - l₂.1) * pt₂.1 := by
      have h1 : (l₁.1 - l₂.1) * pt₁.1 = l₂.2 - l₁.2 := by
        have h : l₁.1 * pt₁.1 + l₁.2 = l₂.1 * pt₁.1 + l₂.2 := e11.symm.trans e12
        rw [sub_mul, eq_sub_iff_add_eq]
        calc l₁.1 * pt₁.1 - l₂.1 * pt₁.1 + l₁.2
            = (l₁.1 * pt₁.1 + l₁.2) - l₂.1 * pt₁.1 := by ring
          _ = (l₂.1 * pt₁.1 + l₂.2) - l₂.1 * pt₁.1 := by rw [h]
          _ = l₂.2 := by ring
      have h2 : (l₁.1 - l₂.1) * pt₂.1 = l₂.2 - l₁.2 := by
        have h : l₁.1 * pt₂.1 + l₁.2 = l₂.1 * pt₂.1 + l₂.2 := e21.symm.trans e22
        rw [sub_mul, eq_sub_iff_add_eq]
        calc l₁.1 * pt₂.1 - l₂.1 * pt₂.1 + l₁.2
            = (l₁.1 * pt₂.1 + l₁.2) - l₂.1 * pt₂.1 := by ring
          _ = (l₂.1 * pt₂.1 + l₂.2) - l₂.1 * pt₂.1 := by rw [h]
          _ = l₂.2 := by ring
      exact h1.trans h2.symm
    have hx : pt₁.1 = pt₂.1 := mul_left_cancel₀ hdiff_ne hmul_eq
    have hy : pt₁.2 = pt₂.2 := by rw [e11, e21, hx]
    exact Prod.ext hx hy
  · -- Bijection `(x, a, b) : ZMod p × ZMod p × ZMod p ↦ ((x, a*x+b), (a, b))`
    have hbij : (affineIncidenceEdges p).card =
        (univ : Finset (ZMod p × ZMod p × ZMod p)).card := by
      refine Finset.card_nbij (fun e => (e.1.1, e.2.1, e.2.2)) ?_ ?_ ?_
      · intro _ _; exact mem_coe.mpr (mem_univ _)
      · intro e₁ he₁ e₂ he₂ heq
        dsimp only at heq
        have hinc1 : e₁.1.2 = e₁.2.1 * e₁.1.1 + e₁.2.2 := (mem_filter.mp (mem_coe.mp he₁)).2
        have hinc2 : e₂.1.2 = e₂.2.1 * e₂.1.1 + e₂.2.2 := (mem_filter.mp (mem_coe.mp he₂)).2
        obtain ⟨hx, hrest⟩ := Prod.mk.inj heq
        obtain ⟨ha, hb⟩ := Prod.mk.inj hrest
        have hy : e₁.1.2 = e₂.1.2 := by rw [hinc1, hinc2, hx, ha, hb]
        exact Prod.ext (Prod.ext hx hy) (Prod.ext ha hb)
      · intro t _
        exact ⟨((t.1, t.2.1 * t.1 + t.2.2), (t.2.1, t.2.2)),
          mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, rfl⟩), rfl⟩
    rw [hbij, card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card p]
    ring

end ExactFlickerTheorem.Research.PegBoardSprint32
