import Goldbach.Research.AlphaZeroBounds.GoldbachAlphaZeroOneSidedBridge
import Goldbach.Research.PairedContinuation.GoldbachAlphaZeroCS
import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.PronicPairBudget.PronicRungBracket
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag

section

open Finset V331 GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open LimitsAndBounds.GPFownershipRules

variable {E x a b : ℕ}

def extremisDoubleHits (E : ℕ) :=
  upperDoubleHits (extremisCarrierV E) E (extremisLateUnshieldedBank E)

def extremisTopBand (E : ℕ) :=
  (extremisLateUnshieldedBank E).filter fun q => E - extremisP0 E ^ 2 < q * E.sqrt

def upperSources (E x : ℕ) :=
  (extremisLateUnshieldedBank E).filter fun q => q ∣ E - x

theorem late_le_sqrt (hq : a ∈ extremisLateUnshieldedBank E) : a ≤ E.sqrt :=
  (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2

theorem upper_rank_le_two (hx : x ∈ extremisCarrierV E) :
    (upperSources E x).card ≤ 2 :=
  (extremis_late_bank_mult_le_two_and_exact_conservation E
    (extremisLateUnshieldedBank E) (filter_subset _ _)).1 x hx

theorem top_pair (hx : x ∈ extremisCarrierV E) (ha : a ∈ upperSources E x)
    (hb : b ∈ upperSources E x) (hab : a < b) :
    E-x = a*b ∧ a ∈ extremisTopBand E ∧ b ∈ extremisTopBand E := by
  obtain ⟨hi,hy,_,hr⟩ := mem_filter.mp hx
  obtain ⟨pa,da⟩ := mem_filter.mp ha
  obtain ⟨pb,db⟩ := mem_filter.mp hb
  have hpos : 0 < E-x := lt_of_lt_of_le (by norm_num) hy
  have he := cube_pair_address pa pb hab hpos hr (Nat.sub_le E x) da db
  have lo := Nat.sub_lt_sub_left (Nat.lt_of_sub_pos hpos) (mem_Ico.mp hi).2
  rw [he] at lo
  refine ⟨he,mem_filter.mpr ⟨pa,lo.trans_le ?_⟩,mem_filter.mpr ⟨pb,lo.trans_le ?_⟩⟩
  · exact Nat.mul_le_mul_left a (late_le_sqrt pb)
  · rw [mul_comm a b]
    exact Nat.mul_le_mul_left b (late_le_sqrt pa)

/-- The two-element set retains both physical sources. -/
theorem upper_pair_read (hx : x ∈ extremisDoubleHits E) :
    ∃ a b : ℕ, a < b ∧ upperSources E x = {a,b} ∧ E-x = a*b ∧
      a ∈ extremisTopBand E ∧ b ∈ extremisTopBand E := by
  obtain ⟨hs,ht⟩ := mem_filter.mp hx
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (le_antisymm (upper_rank_le_two hs) ht)
  have ha : a ∈ upperSources E x := by rw [eq]; simp
  have hb : b ∈ upperSources E x := by rw [eq]; simp
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨a,b,l,eq,top_pair hs ha hb l⟩
  · exact ⟨b,a,l,eq.trans (pair_comm _ _),top_pair hs hb ha l⟩

theorem top_coordinates (ha : a ∈ extremisTopBand E) (hb : b ∈ extremisTopBand E)
    (hab : a < b) (h : E-x = a*b) :
    ((E-x).minFac,gpfOf (E-x)) = (a,b) := by
  rw [h]
  have r := minFac_and_gpfOf_semiprime (late_prime_bounds (mem_filter.mp ha).1).1
    (late_prime_bounds (mem_filter.mp hb).1).1 hab.le
  exact Prod.ext r.1 r.2

/-- Strict increasing order represents the unique unordered pair. -/
theorem extremis_double_hit_unique_pair (hx : x ∈ extremisDoubleHits E) :
    ∃! v : ℕ × ℕ, v.1 < v.2 ∧ v.1 ∈ extremisTopBand E ∧
      v.2 ∈ extremisTopBand E ∧ E-x = v.1*v.2 := by
  obtain ⟨a,b,lt,_,e,ha,hb⟩ := upper_pair_read hx
  refine ⟨(a,b),⟨lt,ha,hb,e⟩,?_⟩
  rintro ⟨c,d⟩ ⟨l,hc,hd,u⟩
  exact (top_coordinates hc hd l u).symm.trans (top_coordinates ha hb lt e)

theorem source_product (hx : x ∈ extremisDoubleHits E) :
    E - ∏ p ∈ upperSources E x, p = x := by
  obtain ⟨a,b,lt,eq,e,_,_⟩ := upper_pair_read hx
  have h : 2 ≤ E-x := (mem_filter.mp (mem_filter.mp hx).1).2.1
  rw [eq,prod_pair lt.ne,← e,Nat.sub_sub_self (Nat.lt_of_sub_pos (by linarith : 0 < E-x)).le]

theorem extremis_gpf_dbl_card_le_choose_top_band (E : ℕ) :
    (extremisDoubleHits E).card ≤ (extremisTopBand E).card.choose 2 := by
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (upperSources E)
  · intro y hy
    obtain ⟨a,b,l,e,_,ha,hb⟩ := upper_pair_read hy
    apply mem_powersetCard.mpr
    rw [e]
    exact ⟨insert_subset ha (singleton_subset_iff.mpr hb),card_pair l.ne⟩
  · intro x hx y hy e
    exact (source_product hx).symm.trans
      ((congrArg (fun T : Finset ℕ => E - ∏ p ∈ T, p) e).trans (source_product hy))

theorem extremis_conservation (E : ℕ) :
    ∑ q ∈ extremisLateUnshieldedBank E, armRightCount (extremisCarrierV E) E q ≤
      (extremisCarrierV E).card + (extremisDoubleHits E).card := by
  rw [← (extremis_late_bank_mult_le_two_and_exact_conservation E
    (extremisLateUnshieldedBank E) (filter_subset _ _)).2.1]
  exact Nat.add_le_add_right (card_le_card (filter_subset _ _)) _

theorem extremis_sum_cap (E : ℕ) :
    ∑ q ∈ extremisLateUnshieldedBank E, armRightCount (extremisCarrierV E) E q ≤
      (extremisCarrierV E).card + (extremisTopBand E).card.choose 2 :=
  (extremis_conservation E).trans (Nat.add_le_add_left
    (extremis_gpf_dbl_card_le_choose_top_band E) _)

theorem linear_from_conservation {N : ℕ}
    (h : ∑ q ∈ extremisLateUnshieldedBank E, armRightCount (extremisCarrierV E) E q ≤ N) :
    linearZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤
      (E.sqrt : ℚ) * N / ((extremisCarrierV E).card : ℚ)^2 := by
  unfold linearZero
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∑ q ∈ extremisLateUnshieldedBank E, (E.sqrt : ℚ) *
        armRightCount (extremisCarrierV E) E q :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
        (by exact_mod_cast late_le_sqrt hq) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem extremis_linearZero_le_sqrt_div_s (E : ℕ) :
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    linearZero S E Q ≤
      ((E.sqrt : ℚ) * ((S.card : ℚ) + ((extremisTopBand E).card.choose 2 : ℚ))) / (S.card : ℚ)^2 := by
  simpa only [Nat.cast_add] using linear_from_conservation (extremis_sum_cap E)

/-- The second bound gives decay as soon as the square-root to supply ratio vanishes. -/
theorem linearZero_two_sqrt (E : ℕ) :
    linearZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ≤
      2 * (E.sqrt : ℚ) / (extremisCarrierV E).card := by
  have h : (extremisDoubleHits E).card ≤ (extremisCarrierV E).card :=
    card_le_card (filter_subset _ _)
  refine (linear_from_conservation ((extremis_conservation E).trans
    (Nat.add_le_add_left h _))).trans ?_
  rw [Nat.cast_add]
  by_cases hz : ((extremisCarrierV E).card : ℚ) = 0
  · simp [hz]
  · apply le_of_eq
    field_simp
    ring

theorem linearZero_decay_of_sqrt_supply
    (h : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ E : ℕ, N ≤ E →
      (E.sqrt : ℚ) / (extremisCarrierV E).card < ε) :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ E : ℕ, N ≤ E →
      0 ≤ linearZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) ∧
      linearZero (extremisCarrierV E) E (extremisLateUnshieldedBank E) < ε := by
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/2) (by positivity)
  refine ⟨N,fun E hE => ⟨by unfold linearZero; positivity,(linearZero_two_sqrt E).trans_lt ?_⟩⟩
  rw [mul_div_assoc]
  linarith only [hN E hE]

theorem pronic_energy_of_top_band (E : ℕ) :
    let S := extremisCarrierV E
    let Q := extremisLateUnshieldedBank E
    harmonicSumRat Q * (linearZero S E Q + pairZero S E Q) ≤
      pronicHarmonicUpper Q *
        (E.sqrt * ((S.card : ℚ) + ((extremisTopBand E).card.choose 2 : ℚ)) / S.card^2 +
          pairZero S E Q) :=
  one_sided_pronic_energy (extremis_linearZero_le_sqrt_div_s E) le_rfl

end
end ExactFlickerTheorem.Research.GoldbachO1GreedyDualOffDiag
