module

public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge
public import RiemannHypothesis.Research.JensenDegreeDescentAndExhaustingDisksEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal.XiSimpson

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research
open AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
open PolyaKernelAndXiMomentsBridge HigherDegJensenHyperbolicityBridge FixedPoint36SimpsonEngine

@[expose] public section

/-- P36 integration bounds in ascending raw moment order. -/
def rawBands : List (ℕ × ℕ) :=
  [(497120778078531582124762041107817487, 497120778298096637444327988626100679),
   (22971944310291839866802099273549018, 22971944319999034754896050937444227),
   (2962848433406174755951664539021576, 2962848433969088735442519465427716),
   (599295946529906274996199943145724, 599295946665251138579835428040328),
   (160966574523010987611444220830897, 160966574577377297033127071499597),
   (53038634265227872448636926889937, 53038634291347942941045910349895),
   (20475115210749520321955927556882, 20475115210774911541218072989031),
   (8987755888939521965740436362570, 8987755897578435846895406547008),
   (4393304250903237314856886918935, 4393304250912494661349168343646),
   (2354883383575856516120933840517, 2354883383582485667797113897576),
   (1367986151586535657709907345666, 1367986151591216372613817164391),
   (853314389365086871120461659819, 853314392738079321329753734896),
   (567297245323995479555485073028, 567297249394202749153533142163),
   (399504821818332279161996502230, 399504821820949983357120491927)]

/-- Magnitudes of the rational nodes, from left to right on the real axis. -/
def nodeMagnitudes : List (ℕ × ℕ) :=
  [(859, 6), (524645, 3922), (176311, 1488), (18989, 180), (13411, 143), (70489, 850), (24425, 336), (32089, 510), (15993, 299), (8421, 190), (74277, 2108), (12503, 476), (85117, 5088), (29, 5)]

theorem alternating_signs : checkJensenSignAlt36 13 rawBands nodeMagnitudes = true := rfl

/-- The physical input is the two-sided bound for each raw integral. -/
def PhysicalBounds : Prop := ∀ k : ℕ, k ≤ 13 →
  (((rawBands.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ xiPolyaMoments k ∧
  xiPolyaMoments k ≤ (((rawBands.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ)

theorem row13_of_bounds (h : PhysicalBounds) :
    IsHyperbolicRealPoly (jensenPoly Family.xi.gamma 13 0) :=
  jensenPoly_row0_hyperbolic_of_signAlt36 (M := xiPolyaMoments)
    (moms := rawBands) (rNodes := nodeMagnitudes) (fun _ _ => rfl) h alternating_signs

theorem triangle13_of_bounds (h : PhysicalBounds) (d n : ℕ) (hDn : d + n ≤ 13) :
    IsHyperbolicRealPoly (jensenPoly Family.xi.gamma d n) :=
  Family.xi.triangle_from_degree hDn (row13_of_bounds h)

end

#print axioms alternating_signs
#print axioms row13_of_bounds
#print axioms triangle13_of_bounds

end ExactFlickerTheorem.Research.PrefixGoal.XiSimpson
