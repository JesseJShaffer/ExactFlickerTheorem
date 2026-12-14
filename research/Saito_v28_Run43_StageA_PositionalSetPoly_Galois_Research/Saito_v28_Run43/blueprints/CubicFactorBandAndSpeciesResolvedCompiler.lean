module

public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
public import Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
public import Goldbach.Research.PairedContinuation.PureGeodeQuotientAndCatalanChiralWickChainBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Run43.FAPACubic
@[expose] public section

open LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
open Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
open Goldbach.Research.PairedContinuation.PureGeodeQuotientAndCatalanChiralWickChainBridge

/-- Rank-three mark; on the fourth-root rough domain this is the squarefree triprime class. -/
def rankThreeFlag (r : ℕ) : ℤ := if r = 3 then 1 else 0

def linearVoid (r : ℕ) : ℤ := 1 - (r : ℤ) + Q r + 2 * rankThreeFlag r

theorem linearVoid_eq_void : ∀ r : ℕ, r ≤ 3 → linearVoid r = void r
  | 0, _ => by norm_num [linearVoid, Q, rankThreeFlag, void]
  | 1, _ => by norm_num [linearVoid, Q, rankThreeFlag, void]
  | 2, _ => by norm_num [linearVoid, Q, rankThreeFlag, void]
  | 3, _ => by norm_num [linearVoid, Q, rankThreeFlag, void]
  | _ + 4, h => by exfalso; linarith

theorem bilateral_linear (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    linearVoid a * linearVoid b = void a * void b := by
  rw [linearVoid_eq_void a ha, linearVoid_eq_void b hb]

theorem properFlicker_eq_actualSource {x p : ℕ} (hx : 1 ≤ x) :
    ProperFlicker p x ↔ p ∈ actualProperSources x := by
  rw [mem_actualProperSources_iff hx]
  exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

/-- Actual source rank, not an independent degree parameter. -/
theorem cubic_source_band_rank (u a b c : ℕ) (hu : 0 < u)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : u ≤ a) (hb : u ≤ b) (hc : u ≤ c)
    (short : a * b * c < u ^ 4) :
    threeFactorBand (a : ℤ) ((b : ℤ) - a) ((c : ℤ) - a) = ((a * b * c : ℕ) : ℤ) ∧
    (actualProperSources (a * b * c)).card = 3 := by
  refine ⟨?_, actualProperSources_squarefree_triprime_rank hu pa pb pc hab hac hbc ha hb hc short⟩
  rw [threeFactorBand_exact]
  push_cast
  ring

/-- A source cannot retain an active square face past its own square-times-head wall. -/
theorem square_face_exits (q q0 u U : ℕ) (hu : q0 ≤ u) (exit : U < q * q * q0) :
    U < q * q * u := exit.trans_le (Nat.mul_le_mul_left (q*q) hu)

/-- Quotient coupling remains an actual field of each physical source tile. -/
theorem source_tile_lift (n p d : ℕ) :
    n % (p*d) = n % d + d * ((n / d) % p) :=
  (native_wheel_product_lift_shear n p d).2.1

/-- Once the native support and capacity proofs are supplied, reuse the canonical cut. -/
theorem typed_cut {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (I J : Finset ι) (T V : ι → Finset α) (k : ι → ℕ)
    (cover : ∀ i ∈ I, T i ⊆ V i) (cap : ∀ i ∈ I, (T i).card ≤ k i) :
    (I.biUnion T).card ≤ (J.biUnion V).card + ∑ i ∈ I \ J, min (k i) (V i).card :=
  coupled_cut I J T V k cover cap

end
end ExactFlickerTheorem.Run43.FAPACubic
