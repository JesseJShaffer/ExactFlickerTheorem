module

public import research.PrefixGoal.Chi4ScalarPanels
public import research.PrefixGoal.DegreeDescent
public import research.PrefixGoal.FiniteRows
import all RiemannHypothesis.Research.Chi4Row0Deg9To12JensenTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal
open MeasureTheory
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open HigherDegJensenHyperbolicityBridge DirichletChi4TuranJensenTheorem
open FixedPoint36SimpsonEngine FixedPoint12SimpsonEngine Chi4P36NodeAndM4Engine
open Chi4P36BandCertEngine Chi4Row0Deg9To12JensenTheorem

@[expose] public section

-- The integration split and the Simpson error apply at every moment order.
private theorem raw_moment_bounds {k N : ℕ} {sLo sHi err tail low high : ℝ}
    (hs : sLo ≤ compositeSimpsonAB (fun u => u^(2*k) * chi4Phi u) 0 (21/10) N ∧
      compositeSimpsonAB (fun u => u^(2*k) * chi4Phi u) 0 (21/10) N ≤ sHi)
    (he : |(∫ u in (0 : ℝ)..(21/10), u^(2*k) * chi4Phi u) -
      compositeSimpsonAB (fun u => u^(2*k) * chi4Phi u) 0 (21/10) N| ≤ err)
    (split : Family.chi4.moment k = (∫ u in (0 : ℝ)..(21/10), u^(2*k) * chi4Phi u) +
      ∫ u in Set.Ioi (21/10 : ℝ), u^(2*k) * chi4Phi u)
    (ht : 0 ≤ (∫ u in Set.Ioi (21/10 : ℝ), u^(2*k) * chi4Phi u) ∧
      (∫ u in Set.Ioi (21/10 : ℝ), u^(2*k) * chi4Phi u) ≤ tail)
    (hl : low ≤ sLo - err) (hh : sHi + err + tail ≤ high) :
    low ≤ Family.chi4.moment k ∧ Family.chi4.moment k ≤ high := by
  rw [split]
  obtain ⟨em, ep⟩ := abs_le.mp he
  constructor <;> linarith only [hs.1, hs.2, em, ep, ht.1, ht.2, hl, hh]

private theorem scalar_simpson {k N fuel step l h : ℕ}
    (hN : 1 ≤ N) (hfuel : 2*N+1 ≤ 2^fuel) (hk : 2*k < 256)
    (hh : ((21/10 : ℝ)-0)/(2*(N : ℝ)) = (step : ℝ)/P36)
    (hgrid : 0 + 2*N*step ≤ 3*P36)
    (total : simpRangeVecSum N (chi4BandPacked36 k 1 0 step 1 1) fuel 0 (2*N+1) = [l,h]) :
    (((l*step/(3*P36) : ℕ) : ℝ)/P36 ≤
      compositeSimpsonAB (fun u => u^(2*k) * chi4Phi u) 0 (21/10) N) ∧
    compositeSimpsonAB (fun u => u^(2*k) * chi4Phi u) 0 (21/10) N ≤
      (((h*step+(3*P36-1))/(3*P36) : ℕ) : ℝ)/P36 := by
  have bounds := chi4_band_packed_simpson_bracket36 (kStart := k) (m := 1) (r := 0)
    (N := N) (fuel := fuel) (aN := 0) (hN := step) (cNum := 1) (cDen := 1)
    (A := 0) (B := 21/10) hN hfuel (by norm_num) (by norm_num) hk (by norm_num)
    (by norm_num [P36]) hh hgrid
  dsimp only at bounds
  rw [total] at bounds
  simp only [Nat.cast_one, div_one, Nat.add_zero] at bounds
  rw [show [l,h].getD 0 0 = l from rfl, show [l,h].getD 1 0 = h from rfl] at bounds
  exact bounds

private theorem sum8_interval :
    (31508371970135894512342640531683004 : ℝ)/P36 ≤ compositeSimpsonAB (fun u => u^16 * chi4Phi u) 0 (21/10) 3500 ∧
      compositeSimpsonAB (fun u => u^16 * chi4Phi u) 0 (21/10) 3500 ≤ (31508371970135894513297686222774831 : ℝ)/P36 :=
  scalar_simpson (k := 8) (step := 300000000000000000000000000000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) chi4Simpson8Sum

private theorem error8_bound :
    |(∫ u in (0 : ℝ)..(21/10), u^16 * chi4Phi u) - compositeSimpsonAB (fun u => u^16 * chi4Phi u) 0 (21/10) 3500| ≤ (14241068743072369043616011 : ℝ)/P36 := by
  have he := chi4_scaled_M4_simpson_err_sound (k := 8) (N := 3500)
    (aN := 0) (bN := 2100000000000000000000000000000000000) (hN := 300000000000000000000000000000000) (cNum := 1) (cDen := 1)
    (u0N := 1220000000000000000000000000000000000) (utN := 550000000000000000000000000000000000)
    (e2Lo := 11473040742794833389367225302063572221) (e2Hi := 11473040742794833389367225302063991867)
    (e2tLo := 3004166023946433112058407953588655622) (e2tHi := 3004166023946433112058407953588766544)
    (A := 0) (B := 21/10) (by norm_num) rfl rfl rfl (by norm_num)
    (by norm_num [P36]) (by norm_num) (by norm_num [P36])
  dsimp only at he
  simp only [Nat.cast_one, div_one] at he
  exact he

private theorem tail8_bound :
    Family.chi4.moment 8 = (∫ u in (0 : ℝ)..(21/10), u^16 * chi4Phi u) + (∫ u in Set.Ioi (21/10 : ℝ), u^16 * chi4Phi u) ∧
      0 ≤ (∫ u in Set.Ioi (21/10 : ℝ), u^16 * chi4Phi u) ∧ (∫ u in Set.Ioi (21/10 : ℝ), u^16 * chi4Phi u) ≤ (5008545422252526343 : ℝ)/P36 := by
  have ht := chi4_scaled_window_tails_nat36 (k := 8) (aN := 0) (bN := 2100000000000000000000000000000000000)
    (cNum := 1) (cDen := 1) (A := 0) (B := 21/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [P36])
    (by norm_num) (by norm_num [P36]) (by norm_num [P36]) (Nat.le_of_ble_eq_true (by rfl))
  dsimp only at ht
  simp only [Nat.cast_one, div_one, intervalIntegral.integral_same, zero_add] at ht
  exact ⟨ht.1, ht.2.2.2.1, ht.2.2.2.2⟩

/-- Enclosure of the raw moment of order 8, including its infinite tail. -/
theorem chi4_moment8_interval :
    (31508371955894825769270271488066993 : ℝ)/P36 ≤ Family.chi4.moment 8 ∧
      Family.chi4.moment 8 ≤ (31508371984376968264915477518917185 : ℝ)/P36 := by
  exact raw_moment_bounds sum8_interval error8_bound tail8_bound.1 tail8_bound.2
    (by norm_num [P36]) (by norm_num [P36])

private theorem sum13_interval :
    (216163589115976576265594912383117532 : ℝ)/P36 ≤ compositeSimpsonAB (fun u => u^26 * chi4Phi u) 0 (21/10) 1500 ∧
      compositeSimpsonAB (fun u => u^26 * chi4Phi u) 0 (21/10) 1500 ≤ (216163589115976576274575453217377331 : ℝ)/P36 :=
  scalar_simpson (k := 13) (step := 700000000000000000000000000000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) chi4Simpson13Sum

private theorem error13_bound :
    |(∫ u in (0 : ℝ)..(21/10), u^26 * chi4Phi u) - compositeSimpsonAB (fun u => u^26 * chi4Phi u) 0 (21/10) 1500| ≤ (10013904223731419578881314158 : ℝ)/P36 := by
  have he := chi4_scaled_M4_simpson_err_sound (k := 13) (N := 1500)
    (aN := 0) (bN := 2100000000000000000000000000000000000) (hN := 700000000000000000000000000000000) (cNum := 1) (cDen := 1)
    (u0N := 1360000000000000000000000000000000000) (utN := 700000000000000000000000000000000000)
    (e2Lo := 15180322244953895967791024980729526143) (e2Hi := 15180322244953895967791024980730090827)
    (e2tLo := 4055199966844674587224108895228577524) (e2tHi := 4055199966844674587224108895228727565)
    (A := 0) (B := 21/10) (by norm_num) rfl rfl rfl (by norm_num)
    (by norm_num [P36]) (by norm_num) (by norm_num [P36])
  dsimp only at he
  simp only [Nat.cast_one, div_one] at he
  exact he

private theorem tail13_bound :
    Family.chi4.moment 13 = (∫ u in (0 : ℝ)..(21/10), u^26 * chi4Phi u) + (∫ u in Set.Ioi (21/10 : ℝ), u^26 * chi4Phi u) ∧
      0 ≤ (∫ u in Set.Ioi (21/10 : ℝ), u^26 * chi4Phi u) ∧ (∫ u in Set.Ioi (21/10 : ℝ), u^26 * chi4Phi u) ≤ (8791984533422081250503 : ℝ)/P36 := by
  have ht := chi4_scaled_window_tails_nat36 (k := 13) (aN := 0) (bN := 2100000000000000000000000000000000000)
    (cNum := 1) (cDen := 1) (A := 0) (B := 21/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [P36])
    (by norm_num) (by norm_num [P36]) (by norm_num [P36]) (Nat.le_of_ble_eq_true (by rfl))
  dsimp only at ht
  simp only [Nat.cast_one, div_one, intervalIntegral.integral_same, zero_add] at ht
  exact ⟨ht.1, ht.2.2.2.1, ht.2.2.2.2⟩

/-- Enclosure of the raw moment of order 13, including its infinite tail. -/
theorem chi4_moment13_interval :
    (216163579102072352534175333501803374 : ℝ)/P36 ≤ Family.chi4.moment 13 ∧
      Family.chi4.moment 13 ≤ (216163599129889591990528454179941992 : ℝ)/P36 := by
  exact raw_moment_bounds sum13_interval error13_bound tail13_bound.1 tail13_bound.2
    (by norm_num [P36]) (by norm_num [P36])

-- Replace just the older eighth interval and append the new thirteenth.
private def chi4Bands13 :=
  (c4d12_moms13.set 8 (31508371955894825769270271488066993, 31508371984376968264915477518917185)) ++
    [(216163579102072352534175333501803374, 216163599129889591990528454179941992)]

theorem chi4_degree13 : IsHyperbolicRealPoly (jensenPoly Family.chi4.gamma 13 0) := by
  apply jensenPoly_row0_hyperbolic_of_signAlt36 (M := Family.chi4.moment)
    (moms := chi4Bands13) (rNodes := Family.chi4.testNodes 13)
  · exact fun k _ => Family.chi4.normalize k
  · intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact chi4_moment13_interval
    · by_cases h8 : k = 8
      · subst k
        exact chi4_moment8_interval
      · have hlen : k < c4d12_moms13.length := hlt
        have hread : chi4Bands13.getD k (0,0) = c4d12_moms13.getD k (0,0) := by
          simp [chi4Bands13, List.getD_eq_getElem?_getD, List.getElem?_append, hlen,
            List.getElem_set_ne, Ne.symm h8]
        rw [hread]
        exact chi4_moms13_sound k (by lia)
  · rfl

theorem chi4_triangle13 (d n : ℕ) (h : d+n ≤ 13) :
    IsHyperbolicRealPoly (jensenPoly Family.chi4.gamma d n) :=
  Family.chi4.triangle_from_degree h chi4_degree13

end

#print axioms chi4_moment8_interval
#print axioms chi4_moment13_interval
#print axioms chi4_degree13
#print axioms chi4_triangle13

end ExactFlickerTheorem.Research.PrefixGoal
