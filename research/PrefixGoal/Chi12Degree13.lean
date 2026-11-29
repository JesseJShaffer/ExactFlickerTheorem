module

public import research.PrefixGoal.FiniteRows
public import research.PrefixGoal.Chi12Moment13Panels
import all RiemannHypothesis.Research.Chi12Row0Deg9To12JensenTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal
open MeasureTheory
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open HigherDegJensenHyperbolicityBridge Chi12LogDerivAndBLEnvelope
open FixedPoint36SimpsonEngine FixedPoint12SimpsonEngine Chi4P36NodeAndM4Engine
open Chi4P36BandCertEngine Chi12P36WindowNodeAndM4Engine Chi12P36BandCertEngine
open Chi12Row0Deg9To12JensenTheorem

@[expose] public section

/-- The raw thirteenth character moment, with its quadrature and infinite tail checked. -/
theorem chi12_moment13_interval :
    (1413262 : ℝ)/1000 ≤ Family.chi12.moment 13 ∧
      Family.chi12.moment 13 ≤ (1413265 : ℝ)/1000 := by
  have eh := expPos36_small_sound (wLo := 750000000000000000000000000000000) (wHi := 750000000000000000000000000000000)
    (w := (750000000000000000000000000000000 : ℝ) / P36) (by norm_num [P36]) le_rfl le_rfl
  rw [show expPos36_small 750000000000000000000000000000000 750000000000000000000000000000000 = (1000750281320325685571536281370193823, 1000750281320325685571536281370193836) from rfl] at eh
  have simpBounds := chi12_band_packed_simpson_bracket36 (kStart := 13) (m := 1)
    (aN := 0) (half_hN := 750000000000000000000000000000000) (N := 900) (fuel := 11) (r := 0)
    (A := 0) (B := 27/10) (cNum := 1) (cDen := 1)
    (eA12L := 1000000000000000000000000000000000000) (eA12H := 1000000000000000000000000000000004095) (eA2L := 1000000000000000000000000000000000000) (eA2H := 1000000000000000000000000000000004095)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [P36])
    (by norm_num [P36]) (by norm_num [P36]) (by norm_num [P36]) (by norm_num [P36]) eh.2.1 eh.2.2
  dsimp only at simpBounds
  rw [chi12Simpson13Sum] at simpBounds
  let S := compositeSimpsonAB (fun u : ℝ => u^26 * chi12Phi u) 0 (27/10) 900
  have hs : (1413262874269184665049872103594926368101 : ℝ)/P36 ≤ S ∧ S ≤ (1413262874269184665085970146834384329555 : ℝ)/P36 := by
    simp only [Nat.cast_one, div_one] at simpBounds
    exact simpBounds
  have he := chi12_scaled_M4_simpson_err_sound (k := 13) (N := 900) (aN := 0) (bN := 2700000000000000000000000000000000000)
    (hN := 1500000000000000000000000000000000) (cNum := 1) (cDen := 1) (u0N := 1800000000000000000000000000000000000) (utN := 780000000000000000000000000000000000)
    (e2Lo := 36598234443677987752594765899183391255) (e2Hi := 36598234443677987752594765899184655391) (e2tLo := 4758821245137854061883935504414951046) (e2tHi := 4758821245137854061883935504415115617)
    (A := 0) (B := 27/10) (by norm_num) rfl rfl rfl (by norm_num) (by norm_num [P36])
    (by norm_num) (by norm_num [P36])
  have herr : |(∫ u in (0 : ℝ)..(27/10), u^26 * chi12Phi u) - S| ≤ (596403172550761358459746500799506 : ℝ)/P36 := by
    dsimp only at he
    simp only [Nat.cast_one, div_one] at he
    exact he
  have ht := chi12_scaled_window_tails_nat36 (k := 13) (aN := 0) (bN := 2700000000000000000000000000000000000)
    (cNum := 1) (cDen := 1) (A := 0) (B := 27/10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [P36]) (by norm_num) (by norm_num) (by norm_num [P36])
    (Nat.le_of_ble_eq_true (by rfl))
  dsimp only at ht
  simp only [Nat.cast_one, div_one, intervalIntegral.integral_same, zero_add] at ht
  have tailBound : (∫ u in Set.Ioi (27/10 : ℝ), u^26 * chi12Phi u) ≤ (3212866365581505088021 : ℝ)/P36 := ht.2.2.2.2
  change (1413262 : ℝ)/1000 ≤ (∫ u in Set.Ioi (0 : ℝ), u^26 * chi12Phi u) ∧ _
  change _ ∧ (∫ u in Set.Ioi (0 : ℝ), u^26 * chi12Phi u) ≤ (1413265 : ℝ)/1000
  rw [ht.1]
  have lower := (abs_le.mp herr).1
  have upper := (abs_le.mp herr).2
  norm_num only [P36] at lower upper tailBound hs
  constructor
  · linarith only [hs.1, lower, ht.2.2.2.1]
  · linarith only [hs.2, upper, tailBound]

private def originalWith13 := c12d12_moms13 ++ [(1413262 * (P36/1000), 1413265 * (P36/1000))]

theorem chi12_degree13 : IsHyperbolicRealPoly (jensenPoly Family.chi12.gamma 13 0) := by
  apply jensenPoly_row0_hyperbolic_of_signAlt36 (M := Family.chi12.moment)
    (moms := originalWith13) (rNodes := Family.chi12.testNodes 13)
  · exact fun k _ => Family.chi12.normalize k
  · intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact (show ((originalWith13.getD 13 (0,0)).1 : ℝ)/P36 ≤ Family.chi12.moment 13 ∧
          Family.chi12.moment 13 ≤ ((originalWith13.getD 13 (0,0)).2 : ℝ)/P36 from by
        change ((1413262 * (P36/1000) : ℕ) : ℝ)/P36 ≤ _ ∧ _ ≤ ((1413265 * (P36/1000) : ℕ) : ℝ)/P36
        convert chi12_moment13_interval using 2 <;> norm_num [P36])
    · have hh : k < c12d12_moms13.length := hlt
      have ha : originalWith13.getD k (0,0) = c12d12_moms13.getD k (0,0) := by
        simp [originalWith13, List.getD_eq_getElem?_getD, List.getElem?_append, hh]
      rw [ha]
      exact chi12_moms13_sound k (by lia)
  · rfl

theorem chi12_triangle13 (d n : ℕ) (hd : 1 ≤ d) (h : d+n ≤ 13) :
    IsHyperbolicRealPoly (jensenPoly Family.chi12.gamma d n) := by
  by_cases h12 : d+n ≤ 12
  · exact Family.chi12.base_triangle d n hd h12
  · apply shifted_of_diagonal d n (Family.chi12.positive _).ne'
    simpa only [show d+n = 13 by lia] using chi12_degree13

end

#print axioms chi12_moment13_interval
#print axioms chi12_degree13
#print axioms chi12_triangle13

end ExactFlickerTheorem.Research.PrefixGoal
