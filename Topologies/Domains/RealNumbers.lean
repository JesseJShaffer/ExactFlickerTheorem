module

public import Topologies.Domains.NaturalNumbers
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.Domains.RealNumbers

@[expose] public section

def natToRealEmbed (n : ℕ) : ℝ := (n : ℝ)

def InRationalBracket (lo hi : ℚ) (y : ℝ) : Prop :=
  ((lo : ℚ) : ℝ) ≤ y ∧ y ≤ ((hi : ℚ) : ℝ)

theorem natToRealEmbed_strictMono : StrictMono natToRealEmbed :=
  fun _ _ h => Nat.cast_lt.mpr h

theorem certified_sqrt_bracket {a b lo hi : ℚ}
    (_hlo : (0 : ℚ) ≤ lo) (hhi : (0 : ℚ) ≤ hi)
    (hl : lo ^ 2 ≤ a) (hh : b ≤ hi ^ 2) {y : ℝ}
    (hay : ((a : ℚ) : ℝ) ≤ y) (hyb : y ≤ ((b : ℚ) : ℝ)) :
    InRationalBracket lo hi (Real.sqrt y) := by
  have hlR : ((lo : ℝ) ^ 2) ≤ (a : ℝ) := by exact_mod_cast hl
  have hhR : (b : ℝ) ≤ ((hi : ℝ) ^ 2) := by exact_mod_cast hh
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi
  refine ⟨?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (hlR.trans hay)
  · exact Real.sqrt_le_iff.mpr ⟨hhiR, hyb.trans hhR⟩

end

end ExactFlickerTheorem.Topologies.Domains.RealNumbers
