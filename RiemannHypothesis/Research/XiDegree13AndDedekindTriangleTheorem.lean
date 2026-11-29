module

public import RiemannHypothesis.Research.XiDegree13SimpsonAdapterEngine
public import RiemannHypothesis.Research.XiDegree13OldGridPanels
public import RiemannHypothesis.Research.XiDegree13NewGridPanelsE
public import RiemannHypothesis.Research.Chi4AndChi12Degree13TriangleTheorem
public import RiemannHypothesis.Research.WalshAdditiveConvolutionAndLanglandsRow0LiftEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiDegree13AndDedekindTriangleTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open PolyaKernelAndXiMomentsBridge FixedPoint36SimpsonEngine
open XiDegree13SimpsonAdapterEngine
open XiDegree13OldGridPanels XiDegree13NewGridPanelsE
open Chi4AndChi12Degree13TriangleTheorem
open WalshAdditiveConvolutionAndLanglandsRow0LiftEngine
open LanglandsSelbergProductAndAdditivityBridge
open JensenDegreeDescentAndExhaustingDisksEngine
open DirichletChi4TuranJensenTheorem DirichletMultiCharTuranTheorems

@[expose] public section

-- ============================================================================
-- SECTION 1: UNCONDITIONAL P36 RAW MOMENT BOUNDS (`k = 0..13`) FOR `ξ(s)`
-- ============================================================================

private theorem raw0 : (497120778078531582124762041107817487:ℝ)/P36 ≤ xiPolyaMoments 0 ∧ xiPolyaMoments 0 ≤ (497120778298096637444327988626100679:ℝ)/P36 :=
  moment_seal (k := 0) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 500000000000000000000000000000000000)
    (l := 497120778188314109149238046526593544) (hi := 497120778188314109204652733249128212) (lower := 497120778078531582124762041107817487) (upper := 497120778298096637444327988626100679) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins0.1 margins0.2 OldBounds.grid0

private theorem raw1 : (22971944310291839866802099273549018:ℝ)/P36 ≤ xiPolyaMoments 1 ∧ xiPolyaMoments 1 ≤ (22971944319999034754896050937444227:ℝ)/P36 :=
  moment_seal (k := 1) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 500000000000000000000000000000000000)
    (l := 22971944315145436168224637336458707) (hi := 22971944315145436168872688504915539) (lower := 22971944310291839866802099273549018) (upper := 22971944319999034754896050937444227) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins1.1 margins1.2 OldBounds.grid1

private theorem raw2 : (2962848433406174755951664539021576:ℝ)/P36 ≤ xiPolyaMoments 2 ∧ xiPolyaMoments 2 ≤ (2962848433969088735442519465427716:ℝ)/P36 :=
  moment_seal (k := 2) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 500000000000000000000000000000000000)
    (l := 2962848433687629597519551078228097) (hi := 2962848433687629597613513766322229) (lower := 2962848433406174755951664539021576) (upper := 2962848433969088735442519465427716) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins2.1 margins2.2 OldBounds.grid2

private theorem raw3 : (599295946529906274996199943145724:ℝ)/P36 ≤ xiPolyaMoments 3 ∧ xiPolyaMoments 3 ≤ (599295946665251138579835428040328:ℝ)/P36 :=
  moment_seal (k := 3) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 550000000000000000000000000000000000)
    (l := 599295946597574666022800325123065) (hi := 599295946597574666043952563570614) (lower := 599295946529906274996199943145724) (upper := 599295946665251138579835428040328) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins3.1 margins3.2 OldBounds.grid3

private theorem raw4 : (160966574523010987611444220830897:ℝ)/P36 ≤ xiPolyaMoments 4 ∧ xiPolyaMoments 4 ≤ (160966574577377297033127071499597:ℝ)/P36 :=
  moment_seal (k := 4) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 600000000000000000000000000000000000)
    (l := 160966574550186539232848744557252) (hi := 160966574550186539239063909222995) (lower := 160966574523010987611444220830897) (upper := 160966574577377297033127071499597) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins4.1 margins4.2 OldBounds.grid4

private theorem raw5 : (53038634265227872448636926889937:ℝ)/P36 ≤ xiPolyaMoments 5 ∧ xiPolyaMoments 5 ≤ (53038634291347942941045910349895:ℝ)/P36 :=
  moment_seal (k := 5) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 650000000000000000000000000000000000)
    (l := 53038634278273597438399306291551) (hi := 53038634278273597440612884071385) (lower := 53038634265227872448636926889937) (upper := 53038634291347942941045910349895) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins5.1 margins5.2 OldBounds.grid5

private theorem raw6 : (20475115210749520321955927556882:ℝ)/P36 ≤ xiPolyaMoments 6 ∧ xiPolyaMoments 6 ≤ (20475115210774911541218072989031:ℝ)/P36 :=
  moment_seal (k := 6) (N := 25*750) (b := 1500000000000000000000000000000000000) (step := 40000000000000000000000000000000) (u := 700000000000000000000000000000000000)
    (l := 20475115210762215907115125695602) (hi := 20475115210762215908030666712709) (lower := 20475115210749520321955927556882) (upper := 20475115210774911541218072989031) (B := 2*(25:ℝ)*750*(40000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins6.1 margins6.2 NewBounds.grid6

private theorem raw7 : (8987755888939521965740436362570:ℝ)/P36 ≤ xiPolyaMoments 7 ∧ xiPolyaMoments 7 ≤ (8987755897578435846895406547008:ℝ)/P36 :=
  moment_seal (k := 7) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 700000000000000000000000000000000000)
    (l := 8987755893208236495824429311642) (hi := 8987755893208236496252000739945) (lower := 8987755888939521965740436362570) (upper := 8987755897578435846895406547008) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins7.1 margins7.2 OldBounds.grid7

private theorem raw8 : (4393304250903237314856886918935:ℝ)/P36 ≤ xiPolyaMoments 8 ∧ xiPolyaMoments 8 ≤ (4393304250912494661349168343646:ℝ)/P36 :=
  moment_seal (k := 8) (N := 25*750) (b := 1500000000000000000000000000000000000) (step := 40000000000000000000000000000000) (u := 750000000000000000000000000000000000)
    (l := 4393304250907865863501195689588) (hi := 4393304250907865863722601433272) (lower := 4393304250903237314856886918935) (upper := 4393304250912494661349168343646) (B := 2*(25:ℝ)*750*(40000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins8.1 margins8.2 NewBounds.grid8

private theorem raw9 : (2354883383575856516120933840517:ℝ)/P36 ≤ xiPolyaMoments 9 ∧ xiPolyaMoments 9 ≤ (2354883383582485667797113897576:ℝ)/P36 :=
  moment_seal (k := 9) (N := 25*750) (b := 1500000000000000000000000000000000000) (step := 40000000000000000000000000000000) (u := 800000000000000000000000000000000000)
    (l := 2354883383579170808386814214593) (hi := 2354883383579170808512228909031) (lower := 2354883383575856516120933840517) (upper := 2354883383582485667797113897576) (B := 2*(25:ℝ)*750*(40000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins9.1 margins9.2 NewBounds.grid9

private theorem raw10 : (1367986151586535657709907345666:ℝ)/P36 ≤ xiPolyaMoments 10 ∧ xiPolyaMoments 10 ≤ (1367986151591216372613817164391:ℝ)/P36 :=
  moment_seal (k := 10) (N := 25*750) (b := 1500000000000000000000000000000000000) (step := 40000000000000000000000000000000) (u := 800000000000000000000000000000000000)
    (l := 1367986151588875369378304123181) (hi := 1367986151588875369455591828623) (lower := 1367986151586535657709907345666) (upper := 1367986151591216372613817164391) (B := 2*(25:ℝ)*750*(40000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins10.1 margins10.2 NewBounds.grid10

private theorem raw11 : (853314389365086871120461659819:ℝ)/P36 ≤ xiPolyaMoments 11 ∧ xiPolyaMoments 11 ≤ (853314392738079321329753734896:ℝ)/P36 :=
  moment_seal (k := 11) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 850000000000000000000000000000000000)
    (l := 853314390410964009278705620336) (hi := 853314390410964009328489417588) (lower := 853314389365086871120461659819) (upper := 853314392738079321329753734896) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins11.1 margins11.2 OldBounds.grid11

private theorem raw12 : (567297245323995479555485073028:ℝ)/P36 ≤ xiPolyaMoments 12 ∧ xiPolyaMoments 12 ≤ (567297249394202749153533142163:ℝ)/P36 :=
  moment_seal (k := 12) (N := 4*850) (b := 1360000000000000000000000000000000000) (step := 200000000000000000000000000000000) (u := 850000000000000000000000000000000000)
    (l := 567297246150416586306282338671) (hi := 567297246150416586340946962567) (lower := 567297245323995479555485073028) (upper := 567297249394202749153533142163) (B := 2*(4:ℝ)*850*(200000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins12.1 margins12.2 OldBounds.grid12

private theorem raw13 : (399504821818332279161996502230:ℝ)/P36 ≤ xiPolyaMoments 13 ∧ xiPolyaMoments 13 ≤ (399504821820949983357120491927:ℝ)/P36 :=
  moment_seal (k := 13) (N := 25*750) (b := 1500000000000000000000000000000000000) (step := 40000000000000000000000000000000) (u := 900000000000000000000000000000000000)
    (l := 399504821819633493898756988079) (hi := 399504821819633493935120744578) (lower := 399504821818332279161996502230) (upper := 399504821820949983357120491927) (B := 2*(25:ℝ)*750*(40000000000000000000000000000000/(P36:ℝ)))
    (by norm_num) (by norm_num) (by norm_num [P36]) (by norm_num)
    (by norm_num [P36]) (by norm_num [P36]) rfl rfl
    margins13.1 margins13.2 NewBounds.grid13

theorem physicalBounds : PhysicalBounds := by
  intro k hk
  interval_cases k
  · exact raw0
  · exact raw1
  · exact raw2
  · exact raw3
  · exact raw4
  · exact raw5
  · exact raw6
  · exact raw7
  · exact raw8
  · exact raw9
  · exact raw10
  · exact raw11
  · exact raw12
  · exact raw13

-- ============================================================================
-- SECTION 2: CLASSICAL `ξ`, DEDEKIND `ℚ(√-1)` / `ℚ(√3)` & LANGLANDS `d + n ≤ 13`
-- ============================================================================

theorem xi_degree13 : IsHyperbolicRealPoly (jensenPoly Family.xi.gamma 13 0) :=
  row13_of_bounds physicalBounds

theorem xi_triangle13 (d n : ℕ) (hDn : d + n ≤ 13) :
    IsHyperbolicRealPoly (jensenPoly Family.xi.gamma d n) :=
  triangle13_of_bounds physicalBounds d n hDn

private theorem jensenBinomConv_pos {γ₁ γ₂ : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < γ₁ k ∧ 0 < γ₂ k) (k : ℕ) :
    0 < jensenBinomConv γ₁ γ₂ k := by
  unfold jensenBinomConv
  refine Finset.sum_pos (fun j hj => ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjk)) (hpos j).1) (hpos (k - j)).2

private theorem binomConv_triangle13 {γ₁ γ₂ : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < γ₁ k ∧ 0 < γ₂ k)
    (h1 : IsHyperbolicRealPoly (jensenPoly γ₁ 13 0))
    (h2 : IsHyperbolicRealPoly (jensenPoly γ₂ 13 0))
    (d n : ℕ) (hdn : d + n ≤ 13) :
    IsHyperbolicRealPoly (jensenPoly (jensenBinomConv γ₁ γ₂) d n) := by
  have hrow0 : IsHyperbolicRealPoly (jensenPoly (jensenBinomConv γ₁ γ₂) 13 0) :=
    jensenPoly_binomConv_hyperbolic_lift_allDeg.2 γ₁ γ₂ 13 (by norm_num) (fun k _ => hpos k) h1 h2
  have hconv_pos := jensenBinomConv_pos hpos
  refine shifted_of_diagonal d n (hconv_pos (d + n)).ne' ?_
  exact jensen_hyperbolic_of_larger_degree hdn (hconv_pos (0 + (d + n))).ne'
    (hconv_pos (0 + 13)).ne' hrow0

/-- Unconditional full-triangle hyperbolicity (`d + n ≤ 13`) for Dedekind `ζ_{ℚ(√-1)}` (`ξ · χ_{-4}`). -/
theorem dedekind_qi_triangle13 (d n : ℕ) (hDn : d + n ≤ 13) :
    IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 4 chi4Z .odd1) d n) :=
  dedekind_xi_chi4_chi12_unconditional_triangle_lifts.2.2.2 13 (by norm_num)
    xi_degree13 chi4_degree13 d n hDn

/-- Unconditional full-triangle hyperbolicity (`1 ≤ d ∧ d + n ≤ 13`) for Dedekind `ζ_{ℚ(√3)}` (`ξ · χ_{+12}`). -/
theorem dedekind_qsqrt3_triangle13 (d n : ℕ) (hd : 1 ≤ d) (h : d + n ≤ 13) :
    IsHyperbolicRealPoly (jensenPoly (dedekindQuadJensenGamma 12 chi12Z .even0) d n) := by
  have _ := hd
  exact binomConv_triangle13 (fun k => ⟨Family.xi.positive k, Family.chi12.positive k⟩)
    xi_degree13 chi12_degree13 d n h

/-- Unconditional full-triangle hyperbolicity (`1 ≤ d ∧ d + n ≤ 13`) for the degree-3 Langlands product `(ξ · χ_{-4}) · χ_{+12}`. -/
theorem langlands_xi_chi4_chi12_triangle13 (d n : ℕ) (hd : 1 ≤ d) (h : d + n ≤ 13) :
    IsHyperbolicRealPoly
      (jensenPoly (jensenBinomConv (dedekindQuadJensenGamma 4 chi4Z .odd1) Family.chi12.gamma) d n) := by
  have _ := hd
  exact binomConv_triangle13
    (fun k => ⟨jensenBinomConv_pos (fun j => ⟨Family.xi.positive j, Family.chi4.positive j⟩) k,
      Family.chi12.positive k⟩)
    (dedekind_qi_triangle13 13 0 (by norm_num)) chi12_degree13 d n h

end

#print axioms physicalBounds
#print axioms xi_degree13
#print axioms xi_triangle13
#print axioms dedekind_qi_triangle13
#print axioms dedekind_qsqrt3_triangle13
#print axioms langlands_xi_chi4_chi12_triangle13

end ExactFlickerTheorem.RiemannHypothesis.Research.XiDegree13AndDedekindTriangleTheorem
