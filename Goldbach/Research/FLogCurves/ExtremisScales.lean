module

public import Goldbach.Research.FLogCurves.HeadScales
public import Goldbach.Research.FLogCurves.ReciprocalRungs
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge

/-- Half-open readings on an integer address, with the reciprocal
    bracket intersected across both rulers. -/
def rulerRead (x : ℕ) : Prop :=
  (flog x : ℚ) ≤ fLogQ x ∧ fLogQ x < (flog x : ℚ) + 1 ∧
  (plog x : ℚ) ≤ pLogQ x ∧ pLogQ x < (plog x : ℚ) + 1 ∧
  max (1 + gLogQ (⌊fLogQ x⌋₊+1)) (1 / (pexp (⌊pLogQ x⌋₊+1) : ℚ)) < 1/(x:ℚ) ∧
  1/(x:ℚ) ≤ min (1 + gLogQ ⌊fLogQ x⌋₊) (1 / (pexp ⌊pLogQ x⌋₊ : ℚ))

theorem ruler_read {x : ℕ} (hx : 0 < x) : rulerRead x := by
  have h : (1:ℚ) ≤ x := by exact_mod_cast (show 1 ≤ x from hx)
  have hf := curve_index_exact factorialRuler h
  have hp := curve_index_exact primorialRuler h
  simp only [rungAt, Nat.floor_natCast] at hf hp
  refine ⟨hf.1,hf.2,hp.1,hp.2,?_⟩
  obtain ⟨_,hb,_,_,_,_,hl,hu⟩ := five_ruler_read hx
  rw [hb]
  obtain ⟨ha,hc⟩ := plog_bracket hx
  exact ⟨max_lt hl (one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hx) (Nat.cast_lt.mpr hc)),
    le_min hu (one_div_le_one_div_of_le (Nat.cast_pos.mpr (primorialRuler.pos _))
      (Nat.cast_le.mpr ha))⟩

theorem extremis_ruler_scales {E : ℕ} (he : 50 ≤ E) :
    let c := icbrtNat E
    let p := extremisP0 E
    c < p ∧ p ≤ 2*c ∧ p^2 ≤ E/2 ∧ E < p^3 ∧
    rulerRead c ∧ rulerRead p ∧ rulerRead (p^2) ∧
    fLogQ c < fLogQ p ∧ pLogQ c < pLogQ p ∧
    ⌊sqFlogQ (p^2 : ℕ)⌋₊ = flog p ∧ ⌊sqPlogQ (p^2 : ℕ)⌋₊ = plog p := by
  have hc : 1 ≤ icbrtNat E := (cube_head_iff 1 E).mpr (by norm_num; linarith)
  have h := nextPrimeAbove_spec (icbrtNat E)
  have hp : icbrtNat E < extremisP0 E := h.1.2.1
  have hpos : 0 < extremisP0 E := lt_trans hc hp
  have hl : (1:ℚ) ≤ icbrtNat E := by exact_mod_cast hc
  have hu : (icbrtNat E:ℚ) < extremisP0 E := by exact_mod_cast hp
  have hs := five_ruler_read (pow_pos hpos 2)
  exact ⟨hp,h.2.2 hc,extremisP0_sq_le_half_of_ge_50 he,extremisP0_cube_gt E,
    ruler_read hc,ruler_read hpos,ruler_read (pow_pos hpos 2),
    curve_strict_mono factorialRuler hl (hl.trans hu.le) hu,
    curve_strict_mono primorialRuler hl (hl.trans hu.le) hu,
    hs.2.2.1.trans (sqFlog_square _), hs.2.2.2.1.trans (sqPlog_square _)⟩

theorem extremis_sliver_read {E x : ℕ} (hx : x ∈ Finset.Ico 7 (extremisP0 E ^ 2)) :
    rulerRead x ∧ fLogQ 7 ≤ fLogQ x ∧ fLogQ x < fLogQ (extremisP0 E ^ 2 : ℕ) ∧
      pLogQ 7 ≤ pLogQ x ∧ pLogQ x < pLogQ (extremisP0 E ^ 2 : ℕ) := by
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hx
  have h7 : (1:ℚ) ≤ 7 := by norm_num
  have hl : (7:ℚ) ≤ x := by exact_mod_cast ha
  have hu : (x:ℚ) < (extremisP0 E ^ 2 : ℕ) := Nat.cast_lt.mpr hb
  have h := h7.trans hl
  have hm := h.trans hu.le
  have hf := curve_strict_mono factorialRuler
  have hp := curve_strict_mono primorialRuler
  exact ⟨ruler_read (by linarith),hf.monotoneOn h7 h hl,hf h hm hu,
    hp.monotoneOn h7 h hl,hp h hm hu⟩

/-- q ranges over Q. The address set and the unshielded prime bank have
    different membership tests, even when both are read on the same scale. -/
def harmonicLower (Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q, max (1 + gLogQ (⌊fLogQ q⌋₊+1)) (1 / (pexp (⌊pLogQ q⌋₊+1) : ℚ))

def harmonicUpper (Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q, min (1 + gLogQ ⌊fLogQ q⌋₊) (1 / (pexp ⌊pLogQ q⌋₊ : ℚ))

theorem harmonic_ruler_bracket (Q : Finset ℕ) (hq : ∀ q ∈ Q, 0 < q) :
    harmonicLower Q ≤ harmonicSumRat Q ∧ harmonicSumRat Q ≤ harmonicUpper Q ∧
    (Q.Nonempty → harmonicLower Q < harmonicSumRat Q) := by
  have h := fun q h => (ruler_read (hq q h)).2.2.2.2
  exact ⟨Finset.sum_le_sum (fun q hq' => (h q hq').1.le),
    Finset.sum_le_sum (fun q hq' => (h q hq').2),
    fun hn => Finset.sum_lt_sum_of_nonempty hn (fun q hq' => (h q hq').1)⟩

theorem extremis_harmonic_brackets (E : ℕ) :
    ∀ Q ∈ ({Finset.Ico 7 (extremisP0 E ^ 2), extremisCarrierV E,
      extremisLateUnshieldedBank E} : Finset (Finset ℕ)),
    harmonicLower Q ≤ harmonicSumRat Q ∧ harmonicSumRat Q ≤ harmonicUpper Q := by
  intro Q hq
  suffices hp : ∀ q ∈ Q, 0 < q by
    have h := harmonic_ruler_bracket Q hp
    exact ⟨h.1,h.2.1⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact fun _ h => lt_of_lt_of_le (by norm_num : 0 < 7) (Finset.mem_Ico.mp h).1
  · exact fun _ h => lt_of_lt_of_le (by norm_num : 0 < 7)
      (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1
  · exact fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.pos

/-- Sufficient test at the native weighted Gram interface. Both strict
    inequalities and the nonempty carrier remain explicit obligations. -/
theorem extremis_curve_cs {E : ℕ} (he : 50 ≤ E) (hev : E % 2 = 0)
    (hs : 0 < (extremisCarrierV E).card)
    (hhead : harmonicUpper (extremisLateUnshieldedBank E) +
      ((extremisDivisorHits E).card : ℚ) / (extremisCarrierV E).card < 1)
    (hcs : harmonicUpper (extremisLateUnshieldedBank E) *
      weightedGramEnergyRat (extremisCarrierV E) E (extremisLateUnshieldedBank E) <
      (1 - harmonicUpper (extremisLateUnshieldedBank E) -
        ((extremisDivisorHits E).card : ℚ) / (extremisCarrierV E).card)^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = E := by
  let Q := extremisLateUnshieldedBank E
  have hu : harmonicSumRat Q ≤ harmonicUpper Q :=
    (extremis_harmonic_brackets E Q (by simp [Q])).2
  have hG : 0 ≤ weightedGramEnergyRat (extremisCarrierV E) E Q :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  change harmonicUpper Q + _ < 1 at hhead
  change harmonicUpper Q * _ < (1 - harmonicUpper Q - _)^2 at hcs
  refine (extremis_gram_cs_goldbach_receiver he hev hs ?_ ?_).2.1
  · exact lt_of_le_of_lt (add_le_add_left hu _) hhead
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu hG) (lt_of_lt_of_le hcs ?_)
    change _ ≤ (1 - harmonicSumRat Q - _)^2
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves
