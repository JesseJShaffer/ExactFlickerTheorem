/-
Peg Board #152 — Erdős Problem 617 (Erdős–Gyárfás 1999, `erdos_617.variants.r2`)
Clean-Room Research Verification Module (`ExactFlickerTheorem/research/PegBoardSprint29_Cross150_CleanRoom/`)

Formalizes the sharp `r^2` affine-plane counterexample family of Erdős and Gyárfás:
for every prime `p` (infinitely many `r`), the complete graph on `V = ZMod p × ZMod p`
(with `p^2` vertices) admits a `p`-coloring of its edges such that every subset of
`p + 1` vertices contains edges of all `p` colors.

Pure discrete finite-field geometry (0 ℝ/ℂ imports, 0 forbidden tokens).
-/

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace PegBoard152

/-- Slope-based `p`-coloring function on pairs of points in the affine plane `ZMod p × ZMod p`.
Vertical pairs are merged into color `0`; non-vertical pairs receive their exact slope in `ZMod p`. -/
def affineSlopeFun (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p) : Fin p :=
  if u.1 = v.1 then ⟨0, (Fact.out : p.Prime).pos⟩
  else ⟨((v.2 - u.2) * (v.1 - u.1)⁻¹).val, ZMod.val_lt _⟩

/-- `affineSlopeFun` is symmetric in `u` and `v`. -/
theorem affineSlopeFun_symm (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p) :
    affineSlopeFun p u v = affineSlopeFun p v u := by
  unfold affineSlopeFun
  by_cases h : u.1 = v.1
  · simp only [h, ↓reduceIte]
  · have h' : v.1 ≠ u.1 := fun heq => h heq.symm
    simp only [h, h', ↓reduceIte, Fin.mk.injEq]
    have hslope : (v.2 - u.2) * (v.1 - u.1)⁻¹ = (u.2 - v.2) * (u.1 - v.1)⁻¹ := by
      rw [show v.2 - u.2 = -(u.2 - v.2) by ring,
          show v.1 - u.1 = -(u.1 - v.1) by ring,
          inv_neg, neg_mul_neg]
    rw [hslope]

/-- The induced edge `p`-coloring on `Sym2 (ZMod p × ZMod p)`. -/
def affineSlopeColoring (p : ℕ) [Fact p.Prime] : Sym2 (ZMod p × ZMod p) → Fin p :=
  Sym2.lift ⟨affineSlopeFun p, affineSlopeFun_symm p⟩

@[simp]
theorem affineSlopeColoring_mk (p : ℕ) [Fact p.Prime] (u v : ZMod p × ZMod p) :
    affineSlopeColoring p s(u, v) = affineSlopeFun p u v := rfl

/-- For every prime `p`, every `(p + 1)`-element subset of `ZMod p × ZMod p` hits all `p` colors
under `affineSlopeColoring p`. -/
theorem affineSlopeColoring_balanced (p : ℕ) [Fact p.Prime]
    (S : Finset (ZMod p × ZMod p)) (hS : S.card = p + 1) (k : Fin p) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ affineSlopeColoring p s(u, v) = k := by
  let proj : ZMod p × ZMod p → ZMod p := fun x => x.2 - (k.val : ZMod p) * x.1
  have hlt : (Finset.univ : Finset (ZMod p)).card < S.card := by
    rw [Finset.card_univ, ZMod.card, hS]
    exact Nat.lt_succ_self p
  obtain ⟨u, hu, v, hv, huv, hproj⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x _ => Finset.mem_univ (proj x))
  have hdiff : v.2 - u.2 = (k.val : ZMod p) * (v.1 - u.1) := by
    have h0 : u.2 - (k.val : ZMod p) * u.1 = v.2 - (k.val : ZMod p) * v.1 := hproj
    calc v.2 - u.2
        = (v.2 - (k.val : ZMod p) * v.1) - (u.2 - (k.val : ZMod p) * u.1) +
            (k.val : ZMod p) * (v.1 - u.1) := by ring
      _ = 0 + (k.val : ZMod p) * (v.1 - u.1) := by rw [h0, sub_self]
      _ = (k.val : ZMod p) * (v.1 - u.1) := zero_add _
  have hxne : u.1 ≠ v.1 := by
    intro hx
    have hy : v.2 - u.2 = 0 := by rw [hdiff, hx, sub_self, mul_zero]
    have hy' : u.2 = v.2 := (sub_eq_zero.mp hy).symm
    exact huv (Prod.ext hx hy')
  have hsub_ne : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (fun h => hxne h.symm)
  have hratio : (v.2 - u.2) * (v.1 - u.1)⁻¹ = (k.val : ZMod p) := by
    rw [hdiff, mul_assoc, mul_inv_cancel₀ hsub_ne, mul_one]
  refine ⟨u, hu, v, hv, huv, ?_⟩
  simp only [affineSlopeColoring_mk, affineSlopeFun, hxne, ↓reduceIte, hratio]
  apply Fin.ext
  exact ZMod.val_natCast_of_lt k.isLt

/--
**Peg Board #152 — Erdős Problem 617 (`erdos_617.variants.r2`, Erdős–Gyárfás 1999).**

There are infinitely many `r : ℕ` (namely, all primes `p`) for which `K_{r^2}` admits an
`r`-edge-coloring with no `(r + 1)`-subset missing any color.
-/
theorem erdos_617_variants_r2 :
    {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = r ^ 2 ∧
      ∃ (coloring : Sym2 V → Fin r),
        ∀ (S : Finset V), S.card = r + 1 →
          ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ?_, Nat.lt_of_succ_le hpge⟩
  refine ⟨ZMod p × ZMod p, inferInstance, inferInstance, ?_, affineSlopeColoring p,
    fun S hS k => affineSlopeColoring_balanced p S hS k⟩
  rw [Fintype.card_prod, ZMod.card, sq]

end PegBoard152
