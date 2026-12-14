module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

noncomputable def triprimeInnerPrimitive (s t : ℝ) : ℝ :=
  (Real.log t - Real.log (2-s-t))/(2-s)

/-- The smooth ordered-pair envelope collapses at the midpoint of the final two factors. -/
theorem triprime_inner_antiderivative {s : ℝ} (hs : 0 < s) (hroof : s < 2/3) :
    (∀ t : ℝ, 0 < t → t < 2-s →
      HasDerivAt (triprimeInnerPrimitive s) (1/(t*(2-s-t))) t) ∧
    triprimeInnerPrimitive s ((2-s)/2) - triprimeInnerPrimitive s s =
      Real.log ((2-2*s)/s)/(2-s) := by
  have hs' : 0 < 2-s := by linarith
  refine ⟨fun t ht clip => ?_,?_⟩
  · have pos : 0 < 2-s-t := by linarith
    have inner : HasDerivAt (fun x : ℝ => 2-s-x) (-1) t := by
      convert (hasDerivAt_id' t).const_sub (2-s) using 1
    convert ((Real.hasDerivAt_log ht.ne').sub (inner.log pos.ne')).div_const (2-s) using 1
    · funext x
      rfl
    · field_simp [ht.ne',pos.ne',hs'.ne']
      ring
  · unfold triprimeInnerPrimitive
    rw [show 2-s-(2-s)/2 = (2-s)/2 by ring, sub_self, zero_div, zero_sub,
      show 2-s-s = 2-2*s by ring, Real.log_div (by linarith : 2-2*s ≠ 0) hs.ne']
    ring

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
