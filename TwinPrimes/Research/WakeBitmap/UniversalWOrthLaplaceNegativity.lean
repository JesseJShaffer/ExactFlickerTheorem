module

public import TwinPrimes.Research.WakeBitmap.AntiShadowWakeLockout
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import TwinPrimes.Research.TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge
public import FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinWakeAndBitmapRuns

@[expose] public section

open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
open TwinPrimes.Research.TwinBBGKYLinearLimitMod35AndWOrthRepulsionBridge
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
open FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
open Finset

variable {q h m : ℕ} {r : ℚ}

def center (q k : ℕ) : ℚ := openSlotInd q (twinShiftM q) (q-twinShiftM q) k - openSlotMean q

def wakeCov (q h : ℕ) : ℚ := (1/(q:ℚ)) * ∑ k ∈ range q,
  center q k * center q (stepTDMBurauState q h (readTDMBurauState q k)).phase

theorem cov_read (q h : ℕ) :
    wakeCov q h = (1/(q:ℚ)) * ∑ k ∈ range q, center q k * center q (k+h) := by
  simp only [wakeCov, center, openSlotInd, stepTDMBurauState, readTDMBurauState,
    Nat.mod_mod, Nat.mod_add_mod]

theorem comb_read (q k i : ℕ) : (orthCombWeightInt q k i : ℚ) = wOrthQ q k i := by
  rw [orthCombWeightInt_nat_compat]
  unfold wOrth wOrthQ
  split <;> simp

theorem center_laws (hp : Nat.Prime q) (h5 : 5 ≤ q) :
    (∀ k, center q k = -((orthCombWeightInt q k (twinShiftM q) : ℚ) +
      (orthCombWeightInt q k (q-twinShiftM q : ℕ) : ℚ)) / q) ∧
    (∑ k ∈ range q, center q k) = 0 ∧ wakeCov q 1 = -(4:ℚ) / (q:ℚ)^2 := by
  obtain ⟨hl,hu,hn,_,_,_,_,hs,ht⟩ := twin_strike_residues_distinct_and_nonadj hp h5
  obtain ⟨he,hz,hc,_⟩ := w_orth_lag1_covariance_eq_neg_four_div_q_sq h5 hl hu hn.ne hs ht
  refine ⟨fun k => ?_, ?_, (cov_read q 1).trans hc⟩
  · rw [comb_read,comb_read]; exact he k
  · unfold center
    simp_rw [he, div_eq_mul_inv]
    rw [← sum_mul, sum_neg_distrib, hz, neg_zero, zero_mul]

theorem shifted_center_zero (hp : Nat.Prime q) (h5 : 5 ≤ q) (h : ℕ) :
    ∑ k ∈ range q, center q (k+h) = 0 := by
  have hx := sum_range_add (center q) h q
  rw [Nat.add_comm h, sum_range_add, (center_laws hp h5).2.1, zero_add] at hx
  have he (k : ℕ) : center q (q+k) = center q k := by
    simp only [center, openSlotInd, Nat.add_mod_left]
  simp_rw [he, Nat.add_comm h] at hx
  linarith

theorem center_read (hp : Nat.Prime q) (h5 : 5 ≤ q) (k : ℕ) :
    center q k = 2/(q:ℚ) - (if k%q = twinShiftM q then 1 else 0)
      - (if k%q = q-twinShiftM q then 1 else 0) := by
  have hn := (twin_strike_residues_distinct_and_nonadj hp h5).2.2.1.ne
  have hq : (0:ℚ) < q := by exact_mod_cast hp.pos
  unfold center openSlotInd openSlotMean
  by_cases h : k%q = twinShiftM q
  · simp only [h, hn, true_or, ↓reduceIte]; field_simp; ring
  by_cases h' : k%q = q-twinShiftM q <;>
    simp only [h,h',hn.symm,false_or,or_true,↓reduceIte] <;> field_simp <;> ring

theorem cross_read (hp : Nat.Prime q) (h5 : 5 ≤ q) (h : ℕ) :
    -(q:ℚ)^2 * wakeCov q h =
    (q:ℚ) * (center q (twinShiftM q+h) + center q (q-twinShiftM q+h)) := by
  obtain ⟨hl,hu,_⟩ := twin_strike_residues_distinct_and_nonadj hp h5
  have hq : (0:ℚ) < q := by exact_mod_cast hp.pos
  rw [cov_read]
  have hi (i : ℕ) (hi : i ∈ range q) : center q i * center q (i+h) =
      2/(q:ℚ) * center q (i+h) - (if i = twinShiftM q then center q (i+h) else 0)
        - (if i = q-twinShiftM q then center q (i+h) else 0) := by
    rw [center_read hp h5 i, Nat.mod_eq_of_lt (mem_range.mp hi)]
    simp only [sub_mul, ite_mul, one_mul, zero_mul]
  rw [sum_congr rfl hi, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    shifted_center_zero hp h5, sum_ite_eq', sum_ite_eq']
  simp only [mem_range,hl,hu,↓reduceIte]
  field_simp
  ring

theorem phase_eq (hp : Nat.Prime q) {i j d : ℕ} (_hd : 0 < d) (hdq : d < q)
    (hi : i < q) (hj : i ≠ j) (he : (i+d)%q = j) (hh : 0 < h) (hhq : h ≤ q) :
    ((i+h)%q = j ↔ h = d) ∧ ((i+h)%q = i ↔ h = q) := by
  rcases hhq.eq_or_lt with rfl | ht
  · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hi, hj, hdq.ne']
  have hn : (i+h)%q ≠ i := by
    intro e
    have heq : i+h ≡ i+0 [MOD q] := e.trans (Nat.mod_eq_of_lt hi).symm
    exact hh.ne' ((Nat.ModEq.add_left_cancel' i heq).eq_of_lt_of_lt ht hp.pos)
  refine ⟨⟨fun e => ?_, fun e => by rw [e, he]⟩, iff_of_false hn ht.ne⟩
  exact (Nat.ModEq.add_left_cancel' (n := q) (a := h) (b := d) i
    (e.trans he.symm)).eq_of_lt_of_lt ht hdq

theorem lag_read (hp : Nat.Prime q) (h5 : 5 ≤ q) (hh : 0 < h) (hhq : h ≤ q) :
    -(q:ℚ)^2 * wakeCov q h = 4 - (if h = twinArcA q then (q:ℚ) else 0)
    - (if h = twinArcB q then (q:ℚ) else 0) - 2*(if h = q then (q:ℚ) else 0) := by
  obtain ⟨hl,hu,hn,_⟩ := twin_strike_residues_distinct_and_nonadj hp h5
  obtain ⟨_,_,ha,hab,hb,_,he,hf,_⟩ := twin_arc_spans_exact_laws hp h5
  obtain ⟨ea,eq⟩ := phase_eq hp ha (hab.trans hb) hu hn.ne' he hh hhq
  obtain ⟨eb,er⟩ := phase_eq hp (ha.trans hab) hb hl hn.ne hf hh hhq
  have hq : (0:ℚ) < q := by exact_mod_cast hp.pos
  rw [cross_read hp h5, center_read hp h5, center_read hp h5]
  simp only [ea,eb,eq,er]
  split_ifs <;> field_simp <;> ring

def prefixS (q m : ℕ) : ℚ := ∑ i ∈ range m, -(q:ℚ)^2 * wakeCov q (i+1)

theorem prefix_read (hp : Nat.Prime q) (h5 : 5 ≤ q) (hm : m ≤ q) :
    prefixS q m = 4*m - (if twinArcA q ≤ m then (q:ℚ) else 0)
      - (if twinArcB q ≤ m then (q:ℚ) else 0) - 2*(if q ≤ m then (q:ℚ) else 0) := by
  obtain ⟨_,_,ha,hab,_⟩ := twin_arc_spans_exact_laws hp h5
  have hi (d : ℕ) (hd : 1 ≤ d) :
      ∑ i ∈ range m, (if i+1 = d then (q:ℚ) else 0) = if d ≤ m then (q:ℚ) else 0 := by
    have he (i : ℕ) : i+1 = d ↔ i = d-1 := by
      constructor <;> intro h <;> linarith [Nat.sub_add_cancel hd]
    simp_rw [he]
    rw [sum_ite_eq']
    simp only [mem_range, Nat.sub_lt_iff_lt_add hd, Nat.lt_succ_iff]
  unfold prefixS
  rw [sum_congr rfl (fun i hi => lag_read hp h5 (Nat.succ_pos i)
    ((mem_range.mp hi).trans_le hm)), sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, hi _ hp.pos, hi _ ha, hi _ (ha.trans hab)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

theorem prefix_floor (hp : Nat.Prime q) (h5 : 5 ≤ q) (hm : 1 ≤ m) (hlt : m < q) :
    1 ≤ prefixS q m ∧ (17 ≤ q → 4 ≤ prefixS q m) := by
  rw [prefix_read hp h5 hlt.le]
  obtain ⟨_,ha,hb,ht⟩ := twin_span_bounds hp h5
  have hab := (twin_arc_spans_exact_laws hp h5).2.2.2.1
  simp only [not_le.mpr hlt, ↓reduceIte]
  split_ifs <;> constructor
  all_goals try (intro h17; obtain ⟨h1,h2⟩ := ht h17)
  all_goals
    simp only [mul_zero, sub_zero, le_sub_iff_add_le]
    norm_cast
    linarith

theorem prefix_min_four (hp : Nat.Prime q) (h17 : 17 ≤ q) :
    prefixS q 1 = 4 ∧ ∀ i, 1 ≤ i → i < q → 4 ≤ prefixS q i := by
  have h5 : 5 ≤ q := by linarith
  have hq : (0:ℚ) < q := by exact_mod_cast hp.pos
  refine ⟨?_,fun _ hi ht => (prefix_floor hp h5 hi ht).2 h17⟩
  rw [prefixS, sum_range_one, zero_add, (center_laws hp h5).2.2]
  field_simp

theorem full_reset (hp : Nat.Prime q) (h5 : 5 ≤ q) : prefixS q q = 0 := by
  obtain ⟨_,_,_,hab,hb,_⟩ := twin_arc_spans_exact_laws hp h5
  rw [prefix_read hp h5 le_rfl]
  simp only [(hab.trans hb).le, hb.le, le_refl, ↓reduceIte]
  ring

def finiteF (q m : ℕ) (r : ℚ) : ℚ := ∑ i ∈ range m, r^(i+1)*wakeCov q (i+1)

theorem finite_abel (q m : ℕ) (r : ℚ) :
    -(q:ℚ)^2 * finiteF q m r = (1-r)*(∑ i ∈ range m, r^(i+1)*prefixS q (i+1))
      + r^(m+1)*prefixS q m := by
  induction m with
  | zero => simp [finiteF, prefixS]
  | succ m ih =>
    have hs : prefixS q (m+1) = prefixS q m + -(q:ℚ)^2*wakeCov q (m+1) := sum_range_succ _ _
    unfold finiteF at ih ⊢
    rw [sum_range_succ, sum_range_succ, mul_add, ih, hs, pow_succ r (m+1)]
    ring

theorem finite_laplace_neg (hp : Nat.Prime q) (h5 : 5 ≤ q) (hr : 0 < r) (hr1 : r < 1)
    (hm : 1 ≤ m) (hmq : m ≤ q) : finiteF q m r < 0 := by
  have hpos (i : ℕ) (hi : 0 < i) (hit : i < q) : 0 < prefixS q i :=
    lt_of_lt_of_le zero_lt_one (prefix_floor hp h5 hi hit).1
  have hnn (i : ℕ) (hi : 0 < i) (hit : i ≤ q) : 0 ≤ prefixS q i := by
    rcases hit.eq_or_lt with rfl | h
    · exact (full_reset hp h5).ge
    exact (hpos i hi h).le
  have hsum : 0 < ∑ i ∈ range m, r^(i+1)*prefixS q (i+1) :=
    sum_pos' (fun i hi => mul_nonneg (by positivity)
      (hnn _ (Nat.succ_pos i) ((mem_range.mp hi).trans_le hmq)))
      ⟨0,mem_range.mpr hm, mul_pos (by positivity) (hpos 1 zero_lt_one hp.one_lt)⟩
  have hn := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr1) hsum)
    (mul_nonneg (pow_nonneg hr.le (m+1)) (hnn m hm hmq))
  rw [← finite_abel] at hn
  exact lt_of_not_ge fun hf => hn.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) hf)

theorem universal_w_orth_laplace_negativity (hp : Nat.Prime q) (h5 : 5 ≤ q)
    (hr : 0 < r) (hr1 : r < 1) :
    finiteF q (q-1) r / (1-r^q) < 0 ∧ finiteF q q r / (1-r^q) < 0 := by
  have hd := sub_pos.mpr (pow_lt_one₀ hr.le hr1 hp.ne_zero)
  exact ⟨div_neg_of_neg_of_pos (finite_laplace_neg hp h5 hr hr1
      (by linarith [Nat.sub_add_cancel hp.one_lt.le] : 1 ≤ q-1) (Nat.sub_le _ _)) hd,
    div_neg_of_neg_of_pos (finite_laplace_neg hp h5 hr hr1 hp.pos le_rfl) hd⟩

theorem cov_period (q h : ℕ) : wakeCov q (q+h) = wakeCov q h := by
  rw [cov_read,cov_read]
  have e (k : ℕ) : center q (k+(q+h)) = center q (k+h) := by
    rw [← Nat.add_assoc]
    simp only [center,openSlotInd, Nat.add_mod (k+q),Nat.add_mod_right, ← Nat.add_mod]
  simp_rw [e]

theorem all_finite_laplace_neg (hp : Nat.Prime q) (h5 : 5 ≤ q) (hr : 0 < r)
    (hr1 : r < 1) (hm : 1 ≤ m) : finiteF q m r < 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases le_or_gt m q with h | h
    · exact finite_laplace_neg hp h5 hr hr1 hm h
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h.le
    subst m
    have hrest := ih b (by linarith) (by linarith)
    have he : finiteF q (q+b) r = finiteF q q r + r^q*finiteF q b r := by
      unfold finiteF
      rw [sum_range_add, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [Nat.add_assoc, cov_period, pow_add, mul_assoc]
    rw [he]
    exact add_neg (finite_laplace_neg hp h5 hr hr1 hp.pos le_rfl)
      (mul_neg_of_pos_of_neg (pow_pos hr _) hrest)

end

end ExactFlickerTheorem.Research.TwinWakeAndBitmapRuns
