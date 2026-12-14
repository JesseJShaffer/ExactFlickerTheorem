module

public import Goldbach.Research.FLogCurves.ExtremisScales
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Goldbach.Research.PairedContinuation.MURCubicConservationAndKuramaPronicLedgerBridge
public import LegendreClosure.KorialFTDMFilterBank
public import FlickerWaveform.EuclideanAnchorBridge
public import Goldbach.Research.FLogCurves.RulerCuts
public import Goldbach.Research.FLogCurves.HeadScales
public import Goldbach.Research.FLogCurves.ReciprocalRungs
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachPronicPairBudget

@[expose] public section


open Finset FLogPLogGLogCurves
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open GCircuitDiodeAndRationalWeierstrassBridge
open FlickerWaveform.EuclideanAnchorBridge LegendreClosure.KorialFTDMFilterBank
open MURCubicConservationAndKuramaPronicLedgerBridge

def pronic (a : ℕ) : ℕ := pronicMid a
def pronicFloor (q : ℕ) : ℕ :=
  let a := q.sqrt
  if pronic a ≤ q then a else a - 1

/-- The intersection is taken at each q, before summation. -/
def pronicWeight (q : ℕ) : ℚ :=
  min (harmonicUpper {q}) (1 / (pronic (pronicFloor q) : ℚ))

def pronicHarmonicUpper (Q : Finset ℕ) : ℚ := ∑ q ∈ Q, pronicWeight q

theorem pronic_korial (a : ℕ) : pronic a = a * (a+1) ∧ pronic a = korial a 2 := by
  refine ⟨rfl,?_⟩
  simp [korial,prod_range_succ,pronic,pronicMid]

theorem pronic_mono : Monotone pronic :=
  fun _ _ h => Nat.mul_le_mul h (Nat.succ_le_succ h)

theorem pronic_floor_bounds (q : ℕ) :
    pronic (pronicFloor q) ≤ q ∧ q < pronic (pronicFloor q + 1) := by
  rw [pronicFloor]
  split
  · rename_i h
    exact ⟨h,(Nat.lt_succ_sqrt q).trans_le (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  · rename_i h
    have hs : 1 ≤ q.sqrt := Nat.pos_of_ne_zero fun he => h (by rw [he]; exact Nat.zero_le _)
    rw [Nat.sub_add_cancel hs]
    refine ⟨?_,lt_of_not_ge h⟩
    rw [(pronic_korial _).1,Nat.sub_add_cancel hs]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.sqrt_le _)

theorem pronic_floor_gate {a q : ℕ} : a ≤ pronicFloor q ↔ pronic a ≤ q := by
  obtain ⟨hl,hu⟩ := pronic_floor_bounds q
  exact ⟨fun h => (pronic_mono h).trans hl,fun h =>
    le_of_not_gt fun hlt => hu.not_ge ((pronic_mono hlt).trans h)⟩

theorem pronic_floor_unique {q : ℕ} (hq : 2 ≤ q) :
    ∃! a : ℕ, 1 ≤ a ∧ pronic a ≤ q ∧ q < pronic (a+1) := by
  refine ⟨pronicFloor q, ⟨pronic_floor_gate.mpr hq,pronic_floor_bounds q⟩,?_⟩
  rintro a ⟨_,hl,hu⟩
  exact le_antisymm (pronic_floor_gate.mpr hl)
    (le_of_not_gt fun h => hu.not_ge (pronic_floor_gate.mp h))

theorem pronic_reciprocal_bracket {q : ℕ} (hq : 2 ≤ q) :
    let a := pronicFloor q
    1 / (pronic (a+1) : ℚ) < 1 / (q : ℚ) ∧ 1 / (q : ℚ) ≤ 1 / (pronic a : ℚ) := by
  have ha : 1 ≤ pronicFloor q := pronic_floor_gate.mpr hq
  have hp : 0 < pronic (pronicFloor q) := Nat.mul_pos ha (Nat.succ_pos _)
  obtain ⟨hl,hu⟩ := pronic_floor_bounds q
  exact ⟨one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hp.trans_le hl)) (Nat.cast_lt.mpr hu),
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hl)⟩

theorem pronic_relative_overshoot {q : ℕ} (hq : 2 ≤ q) :
    let a := pronicFloor q
    (q : ℚ) / (pronic a : ℚ) < 1 + 2 / (a : ℚ) := by
  let a := pronicFloor q
  have ha : 1 ≤ a := pronic_floor_gate.mpr hq
  have h : (0:ℚ) < a := Nat.cast_pos.mpr ha
  have hq' : (q:ℚ) < pronic (a+1) := Nat.cast_lt.mpr (pronic_floor_bounds q).2
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos ha (Nat.succ_pos a) : 0 < pronic a))).mpr
  refine hq'.trans_eq ?_
  rw [(pronic_korial _).1,(pronic_korial a).1]
  push_cast
  change _ = (1 + 2/(a:ℚ)) * ((a:ℚ)*(a+1))
  rw [add_mul (1:ℚ) (2/(a:ℚ)), ← mul_assoc (2/(a:ℚ)),div_mul_cancel₀ _ h.ne']
  ring

theorem pronic_anchor_read {q : ℕ} (hq : 0 < q) :
    pronicWeight q = min (min (1 / (flexp (flog q) : ℚ))
      (1 / (primorialAnchor.prod (plog q) : ℚ))) (1 / (pronic (pronicFloor q) : ℚ)) := by
  obtain ⟨hf,hp,_⟩ := five_ruler_read hq
  rw [pronicWeight,harmonicUpper,sum_singleton,hf,hp,reciprocal_mark,pexp_mark]

theorem pronic_harmonic_bracket {Q : Finset ℕ} (hq : ∀ q ∈ Q, 2 ≤ q) :
    harmonicSumRat Q ≤ pronicHarmonicUpper Q ∧ pronicHarmonicUpper Q ≤ harmonicUpper Q := by
  constructor
  · refine sum_le_sum fun q hm => le_min ?_ (pronic_reciprocal_bracket (hq q hm)).2
    have h := (harmonic_ruler_bracket {q} (by
      intro a ha; rw [mem_singleton.mp ha]; exact lt_of_lt_of_le (by norm_num) (hq q hm))).2.1
    rwa [harmonicSumRat,sum_singleton] at h
  · unfold pronicHarmonicUpper harmonicUpper
    refine sum_le_sum fun q _ => ?_
    rw [pronicWeight,harmonicUpper,sum_singleton]
    exact min_le_left _ _

theorem late_prime_bounds {E q : ℕ} (h : q ∈ extremisLateUnshieldedBank E) :
    q.Prime ∧ icbrtNat E < q ∧ extremisP0 E ≤ q ∧ ¬q ∣ E := by
  obtain ⟨ht,hd⟩ := mem_filter.mp h
  obtain ⟨hi,hp⟩ := mem_filter.mp ht
  have hv := (mem_Ioc.mp hi).1
  exact ⟨hp,hv,(nextPrimeAbove_spec _).2.1 q hp hv,hd⟩

theorem late_pronic_bounds (E : ℕ) :
    harmonicSumRat (extremisLateUnshieldedBank E) ≤
      pronicHarmonicUpper (extremisLateUnshieldedBank E) ∧
    pronicHarmonicUpper (extremisLateUnshieldedBank E) ≤
      harmonicUpper (extremisLateUnshieldedBank E) :=
  pronic_harmonic_bracket fun _ h => (late_prime_bounds h).1.two_le

/-- A discrete sixth-power threshold for every member of the moving bank. -/
theorem pronic_sixth_scale {b E : ℕ} (hb : 1 ≤ b) (he : (b+1)^6 ≤ E) :
    pronicHarmonicUpper (extremisLateUnshieldedBank E) ≤
      (1 + 2 / (b:ℚ)) * harmonicSumRat (extremisLateUnshieldedBank E) := by
  have hbc : b*(b+1) ≤ icbrtNat E := by
    apply (cube_head_iff _ _).mpr
    refine le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right (b+1) (Nat.le_succ b)) 3) ?_
    rwa [← pow_two,← pow_mul]
  rw [harmonicSumRat, mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp,hc,_⟩ := late_prime_bounds hq
  have ha : b ≤ pronicFloor q := pronic_floor_gate.mpr (hbc.trans hc.le)
  have hf : (q:ℚ) / (pronic (pronicFloor q):ℚ) < 1+2/(b:ℚ) :=
    (pronic_relative_overshoot hp.two_le).trans_le (by
      exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num)
        (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr ha)) _)
  refine le_trans (min_le_right _ _) ?_
  rw [← mul_div_assoc,mul_one, le_div_iff₀ (Nat.cast_pos.mpr hp.pos), mul_comm,
    ← mul_div_assoc,mul_one]
  exact hf.le

theorem extremis_pronic_curve_cs {E : ℕ} (he : 50 ≤ E) (hev : E % 2 = 0)
    (hs : 0 < (extremisCarrierV E).card)
    (hhead : pronicHarmonicUpper (extremisLateUnshieldedBank E) +
      ((extremisDivisorHits E).card : ℚ) / (extremisCarrierV E).card < 1)
    (hcs : pronicHarmonicUpper (extremisLateUnshieldedBank E) *
      weightedGramEnergyRat (extremisCarrierV E) E (extremisLateUnshieldedBank E) <
      (1 - pronicHarmonicUpper (extremisLateUnshieldedBank E) -
        ((extremisDivisorHits E).card : ℚ) / (extremisCarrierV E).card)^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = E := by
  have hu := (late_pronic_bounds E).1
  have hG : 0 ≤ weightedGramEnergyRat (extremisCarrierV E) E (extremisLateUnshieldedBank E) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  refine (extremis_gram_cs_goldbach_receiver he hev hs ?_ ?_).2.1
  · exact lt_of_le_of_lt (add_le_add_left hu _) hhead
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu hG) (lt_of_lt_of_le hcs ?_)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- Stop at the first higher mark instead of constructing every later anchor up to q. -/
def rungWalk (A : Ruler) (q : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | i+1, j => if A.mark (j+1) ≤ q then rungWalk A q i (j+1) else j

theorem rungWalk_exact (A : Ruler) {q : ℕ} (hq : 0 < q) (i j : ℕ)
    (hl : j ≤ A.cut q) (hu : A.cut q ≤ j+i) : rungWalk A q i j = A.cut q := by
  induction i generalizing j with
  | zero => exact le_antisymm hl hu
  | succ i ih =>
    rw [rungWalk]
    split
    · rename_i h
      exact ih _ ((A.lower hq _).mp h) (by linarith)
    · rename_i h
      exact le_antisymm hl (Nat.le_of_not_gt fun hv => h ((A.lower hq _).mpr hv))

theorem rungWalk_start (A : Ruler) (ha : A.first ≤ 1) {q : ℕ} (hq : 0 < q) :
    rungWalk A q q 0 = A.cut q := by
  have hb : ∀ i, i ≤ A.mark i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst i; exact A.pos _
      · have hg := A.grow (ha.trans hi)
        linarith
  exact rungWalk_exact A hq q 0 (Nat.zero_le _) (by
    rw [zero_add]
    exact (hb _).trans (cut_bracket A hq).1)

def pronicRead (q : ℕ) : ℚ :=
  min (min (1 / (flexp (rungWalk factorialRuler q q 0) : ℚ))
    (1 / (pexp (rungWalk primorialRuler q q 0) : ℚ))) (1 / (pronic (pronicFloor q) : ℚ))

theorem pronicRead_eq {q : ℕ} (hq : 0 < q) : pronicRead q = pronicWeight q := by
  rw [pronicRead, rungWalk_start factorialRuler le_rfl hq,
    rungWalk_start primorialRuler (Nat.zero_le _) hq, pronic_anchor_read hq,pexp_mark]
  rfl

theorem late_pronic_read (E : ℕ) :
    ∑ q ∈ extremisLateUnshieldedBank E, pronicRead q =
      pronicHarmonicUpper (extremisLateUnshieldedBank E) :=
  sum_congr rfl fun _ h => pronicRead_eq (late_prime_bounds h).1.pos

end

end ExactFlickerTheorem.Research.GoldbachPronicPairBudget
