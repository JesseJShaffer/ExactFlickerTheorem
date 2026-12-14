import Goldbach.Research.GoldbachO1GreedyDualOffDiag.ZeroSieveAsymptoticO1Closure
import Goldbach.Research.AlphaZeroBounds.GoldbachAlphaZeroOneSidedBridge
import Goldbach.Research.PairedContinuation.GoldbachAlphaZeroCS
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PronicPairBudget.PronicRungBracket
import ExactSpecies.RSC_canonicalDefinitions
import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover
import Goldbach.limits.PrimeToPrimeComplementRelationships

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag

section

open Finset V331 GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactSpecies.RSC_canonicalDefinitions (IsPurePk)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

def dualPrice (Q : Finset ℕ) (w u : ℕ → ℚ) (N c : ℚ) :=
  c*N + ∑ q ∈ Q, max (w q - c) 0 * u q

variable {Q : Finset ℕ} {w n u : ℕ → ℚ} {N c : ℚ}

/-- Valid also for signed prices, which permits zero caps on empty fibres. -/
theorem lagrangian_linear_conservation_bound (w : ℕ → ℚ)
    (hu : ∀ q ∈ Q, 0 ≤ n q ∧ n q ≤ u q) (hs : ∑ q ∈ Q, n q ≤ N) (hc : 0 ≤ c) :
    ∑ q ∈ Q, w q * n q ≤ dualPrice Q w u N c := by
  calc
    _ ≤ ∑ q ∈ Q, (c*n q + max (w q - c) 0 * u q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨lo,hi⟩ := hu q hq
      rw [show w q*n q = c*n q + (w q-c)*n q by ring]
      exact add_le_add le_rfl (mul_le_mul (le_max_left _ _) hi lo (le_max_right _ _))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,dualPrice]
      exact add_le_add (mul_le_mul_of_nonneg_left hs hc) le_rfl

theorem convex_sq_conservation_bound (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hu : ∀ q ∈ Q, 0 ≤ n q ∧ n q ≤ u q) (hs : ∑ q ∈ Q, n q ≤ N) (hc : 0 ≤ c) :
    (∑ q ∈ Q, w q * (n q)^2) ≤ ∑ q ∈ Q, (w q*u q)*n q ∧
    (∑ q ∈ Q, w q * (n q)^2) ≤ dualPrice Q (fun q => w q*u q) u N c := by
  have h : (∑ q ∈ Q, w q * (n q)^2) ≤ ∑ q ∈ Q, (w q*u q)*n q := by
    refine sum_le_sum fun q hq => ?_
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hu q hq).2 (hu q hq).1) (hw q hq)
  exact ⟨h,h.trans (lagrangian_linear_conservation_bound _ hu hs hc)⟩

theorem convex_offdiag_conservation_bound (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hu : ∀ q ∈ Q, 0 ≤ n q ∧ n q ≤ u q) (hs : ∑ q ∈ Q, n q ≤ N) (hc : 0 ≤ c) :
    (∑ q ∈ Q, w q * (n q * (n q-1))) ≤
      dualPrice Q (fun q => w q*(u q-1)) u N c := by
  refine le_trans ?_ (lagrangian_linear_conservation_bound _ hu hs hc)
  refine sum_le_sum fun q hq => ?_
  rw [mul_comm (n q),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_sub (hu q hq).2 le_rfl) (hu q hq).1) (hw q hq)

theorem pair_zero_count_read (S : Finset ℕ) (E : ℕ) (Q : Finset ℕ) :
    pairZero S E Q = (∑ q ∈ Q, (q : ℚ) *
      ((armRightCount S E q : ℚ) * ((armRightCount S E q : ℚ)-1))) / (S.card : ℚ)^2 := by
  unfold pairZero armRightCount
  congr 1
  apply sum_congr rfl
  intro q _
  rw [offDiag_card,Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

def totalCap (E : ℕ) : ℚ :=
  (extremisCarrierV E).card + ((extremisTopBand E).card.choose 2 : ℚ)

def greedyCap (E : ℕ) (w u : ℕ → ℚ) (c : ℚ) :=
  dualPrice (extremisLateUnshieldedBank E) w u (totalCap E) c /
    ((extremisCarrierV E).card : ℚ)^2

def coversArms (E : ℕ) (u : ℕ → ℚ) : Prop :=
  ∀ q ∈ extremisLateUnshieldedBank E, (armRightCount (extremisCarrierV E) E q : ℚ) ≤ u q

theorem greedy_conservation_dual_linear_and_sq_bounds (E : ℕ) (u : ℕ → ℚ)
    (hu : coversArms E u) (c₁ c₂ c₃ : ℚ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) :
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    linearZero S E Q ≤ greedyCap E (fun q => q) u c₁ ∧
    pairZero S E Q ≤ greedyCap E (fun q => q*(u q-1)) u c₂ ∧
    linearZero S E Q + pairZero S E Q ≤ greedyCap E (fun q => q*u q) u c₃ := by
  intro S Q
  let n := fun q => (armRightCount S E q : ℚ)
  have box : ∀ q ∈ Q, 0 ≤ n q ∧ n q ≤ u q := fun q hq => ⟨Nat.cast_nonneg _, hu q hq⟩
  have tot : ∑ q ∈ Q, n q ≤ totalCap E := by
    unfold totalCap n Q S
    exact_mod_cast extremis_sum_cap E
  have hw : ∀ q ∈ Q, 0 ≤ (q:ℚ) := fun q _ => Nat.cast_nonneg _
  rw [pair_zero_count_read,linearZero]
  refine ⟨div_le_div_of_nonneg_right (lagrangian_linear_conservation_bound _ box tot h₁)
    (sq_nonneg _),div_le_div_of_nonneg_right
    (convex_offdiag_conservation_bound hw box tot h₂) (sq_nonneg _),?_⟩
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (le_trans ?_
    (convex_sq_conservation_bound hw box tot h₃).2) (sq_nonneg _)
  exact sum_le_sum fun q _ => le_of_eq (by unfold n; ring)

/-- The two independent cuts price exactly the two columns of the receiver. -/
def greedyPass (E : ℕ) (u : ℕ → ℚ) (a b : ℚ) : Prop :=
  pronicHarmonicUpper (extremisLateUnshieldedBank E) *
    (greedyCap E (fun q => q) u a + greedyCap E (fun q => q*(u q-1)) u b) <
    (1-(2:ℚ)/(extremisCarrierV E).card)^2

theorem greedy_pure_pair {E : ℕ} (he : 50 ≤ E) (hev : E%2 = 0)
    (hs : 2 < (extremisCarrierV E).card) (hu : coversArms E u)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcost : greedyPass E u a b) :
    ∃ p q : ℕ, IsPurePk 1 p ∧ IsPurePk 1 q ∧ p < q ∧ p+q = E := by
  obtain ⟨o1,o2,_⟩ := greedy_conservation_dual_linear_and_sq_bounds E u hu a b a ha hb ha
  exact goldbach_alpha0_of_one_sided_caps he hev hs o1 o2 hcost

theorem greedy_binary_after_prefix
    (h : ∀ M : ℕ, 223093290 < 2*M → ResidualMidpoint M →
      2 < (extremisCarrierV (2*M)).card ∧
      ∃ (u : ℕ → ℚ) (a b : ℚ), coversArms (2*M) u ∧ 0 ≤ a ∧ 0 ≤ b ∧ greedyPass (2*M) u a b) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_alpha0_after_prefix
  intro M hm hr
  obtain ⟨hs,u,a,b,hu,ha,hb,cost⟩ := h M hm hr
  obtain ⟨o1,o2,_⟩ := greedy_conservation_dual_linear_and_sq_bounds (2*M) u hu a b a ha hb ha
  exact ⟨hs,_,_,o1,o2,cost⟩


/-- A single price on both columns preserves their common allocation of hits. -/
theorem greedy_joint_after_prefix
    (h : ∀ M : ℕ, 223093290 < 2*M → ResidualMidpoint M →
      let E := 2*M
      2 < (extremisCarrierV E).card ∧
      ∃ (u : ℕ → ℚ) (c : ℚ), coversArms E u ∧ 0 ≤ c ∧
        pronicHarmonicUpper (extremisLateUnshieldedBank E) *
          greedyCap E (fun q => q*u q) u c < (1-(2:ℚ)/(extremisCarrierV E).card)^2) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply binary_alpha0_after_prefix
  intro M hm hr
  obtain ⟨hs,u,c,hu,hc,cost⟩ := h M hm hr
  have hj := (greedy_conservation_dual_linear_and_sq_bounds (2*M) u hu c c c hc hc hc).2.2
  refine ⟨hs,_,_,le_rfl,le_sub_iff_add_le'.mpr hj,?_⟩
  rwa [add_sub_cancel]

end
end ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag
