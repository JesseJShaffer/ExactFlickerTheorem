import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairCarrierAndLambda2Grouping
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GlobalPairRowSpaceDualAndQOuterDispersion
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GoldbachCondX1RowSpaceDualAndSignedCrossRoom
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.ZeroSieveAsymptoticO1Closure
import ExactSpecies.RSC_canonicalDefinitions
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.PairedContinuation.GoldbachAlphaZeroCS
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PronicPairBudget.PronicRungBracket
import Goldbach.Research.AlphaZeroBounds.GoldbachAlphaZeroOneSidedBridge
import Goldbach.limits.PrimeToPrimeComplementRelationships
import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)
noncomputable section
variable {E x d e : ℕ} {A D : Finset ℕ}

open Finset GoldbachO1GreedyDualOffDiag V331 GoldbachPronicPairBudget
open ExactSpecies.RSC_canonicalDefinitions

def bdhMain (E : ℕ) (A : Finset ℕ) : ℚ :=
  ((primeBlockA E A).card:ℚ)^2 * ∑ q ∈ extremisLateUnshieldedBank E, (1:ℚ) / q

def bdhDelta (E : ℕ) (A : Finset ℕ) (q : ℕ) : ℚ :=
  ((primeArmCandidates E q A).card:ℚ) - (primeBlockA E A).card / (q:ℚ)

def bdhVariance (E : ℕ) (A : Finset ℕ) :=
  ∑ q ∈ extremisLateUnshieldedBank E, (q:ℚ) * bdhDelta E A q ^ 2

def bdhMeanShift (E : ℕ) (A : Finset ℕ) :=
  ∑ q ∈ extremisLateUnshieldedBank E, 2 * ((primeBlockA E A).card:ℚ) * bdhDelta E A q

def bdhDiagSub (E : ℕ) (A : Finset ℕ) :=
  ∑ q ∈ extremisLateUnshieldedBank E, (q:ℚ) * (primeArmCandidates E q A).card

/-- The ordered global mass equals twice the unordered second moment. -/
theorem bdh_second_moment_eq_main_add_variance_sub_diag (E : ℕ) (A : Finset ℕ) :
    globalN2 E A = bdhMain E A + bdhVariance E A + bdhMeanShift E A - bdhDiagSub E A := by
  rw [global_mass,bdhMain,mul_sum,bdhVariance,bdhMeanShift,bdhDiagSub,
    ← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hn : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (late_prime_bounds hq).1.ne_zero
  rw [qMass,pairSlice,offDiag_card,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul,bdhDelta]
  field_simp
  ring

theorem bdh_second_moment_le_of_fano_le_one
    (h : bdhVariance E A + bdhMeanShift E A ≤ bdhDiagSub E A) :
    globalN2 E A ≤ bdhMain E A := by
  rw [bdh_second_moment_eq_main_add_variance_sub_diag]
  linarith only [h]

def fanoCap (E : ℕ) (A : Finset ℕ) :=
  bdhMain E A + bdhMeanShift E A - bdhDiagSub E A / 4

theorem bdh_second_moment_le_of_montgomery_three_quarters
    (h : 4 * bdhVariance E A ≤ 3 * bdhDiagSub E A) :
    globalN2 E A ≤ bdhMain E A + bdhMeanShift E A - bdhDiagSub E A / 4 := by
  rw [bdh_second_moment_eq_main_add_variance_sub_diag]
  linarith only [h]

/-- The Fano replacement can pay both occurrences of the mass in the signed room test. -/
theorem crossRoom_of_fano {P : ℚ} (h : OddSupport D)
    (hv : 4 * bdhVariance E A ≤ 3 * bdhDiagSub E A)
    (hc : let C := fanoCap E A / totalG D pairDensity2P + |bias E A D|
          C < P ∧ fanoCap E A * (xCondRowDiagWt E A D + xCondRowOffDiagWt E A D) < (P-C)^2) :
    crossRoom E A D P := by
  have hm : globalN2 E A ≤ fanoCap E A := bdh_second_moment_le_of_montgomery_three_quarters hv
  have hf : fixedCost E A D ≤ fanoCap E A / totalG D pairDensity2P + |bias E A D| :=
    add_le_add_left (div_le_div_of_nonneg_right hm (totalG_pos (pairDensity2P_quadSupport h)).le) _
  have hs : 0 ≤ xCondRowDiagWt E A D + xCondRowOffDiagWt E A D := by
    rw [← xCond_weighted_sq_eq_rowDiag_add_rowOffDiag]
    exact sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  exact ⟨hf.trans_lt hc.1,(mul_le_mul_of_nonneg_right hm hs).trans_lt
    (hc.2.trans_le (pow_le_pow_left₀ (sub_nonneg.mpr hc.1.le) (sub_le_sub_left hf P) 2))⟩

/-- Below T use the exact first moment. At and above T use the square conservation cap. -/
def crossoverLinear (T E : ℕ) : ℚ :=
  let S := extremisCarrierV E
  if E < T then linearZero S E (extremisLateUnshieldedBank E)
  else (E.sqrt:ℚ) * ((S.card:ℚ) + ((extremisTopBand E).card.choose 2:ℚ)) / denom E

theorem linear_le_crossover (T E : ℕ) :
    linearZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤ crossoverLinear T E := by
  unfold crossoverLinear
  dsimp only
  split
  · exact le_rfl
  · exact extremis_linearZero_le_sqrt_div_s E

def RemainingRoom (T E : ℕ) : Prop :=
  2 < (extremisCarrierV E).card ∧ ∃ (A D : Finset ℕ) (P : ℚ), PairPlan E A D ∧
    crossRoom E A D P ∧ pronicHarmonicUpper (extremisLateUnshieldedBank E) *
      (crossoverLinear T E + P/denom E) < (1-(2:ℚ)/(extremisCarrierV E).card)^2

theorem crossover_pure_pair {T : ℕ} (he : 50 ≤ E) (hev : E % 2 = 0) (h : RemainingRoom T E) :
    ∃ p q : ℕ, IsPurePk 1 p ∧ IsPurePk 1 q ∧ p < q ∧ p+q = E := by
  obtain ⟨hs,A,D,P,hP,hc,hcost⟩ := h
  exact goldbach_alpha0_of_one_sided_caps he hev hs (linear_le_crossover T E)
    (pairZero_of_cross_room hP hc) hcost

theorem goldbach_zerosieve_o1_plus_condX1_rowspace_receiver
    (T : ℕ) (h : ∀ M : ℕ, 223093290 < 2*M → ResidualMidpoint M → RemainingRoom T (2*M)) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply goldbach_binary_after_prefix_of_condX1_rowspace_cross_room
  intro M hm hr
  obtain ⟨hs,A,D,P,hP,hc,hcost⟩ := h M hm hr
  exact ⟨hs,A,D,_,P,hP,linear_le_crossover T _,hc,hcost⟩

end
end ExactFlickerTheorem.Research.GoldbachCondX1RowSpaceAndBDHFano
