module
public import Goldbach.Research.PairedContinuation.CancellationCenteredGeodeMarkedManeAndLemniscateSpineBridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SkillG8FinalCarrierFixedPointOrObstructionBridge
@[expose] public section

-- The grade-only readout forgets the physical mark.
abbrev Mark := ℕ × ℕ × ℤ
def gradeReadout (m : Mark) : ℕ × ℤ := (m.2.1,m.2.2)
def prime5 : Mark := (5,1,1)
def prime13 : Mark := (13,1,1)
def comp245 : Mark := (245,2,1)
def comp325 : Mark := (325,2,1)

theorem no_left_inverse_of_collision {α β : Type} (f : α → β) {a b : α}
    (hne : a ≠ b) (heq : f a = f b) : ¬ ∃ g : β → α, Function.LeftInverse g f := by
  rintro ⟨g,hg⟩
  apply hne
  calc
    a = g (f a) := (hg a).symm
    _ = g (f b) := congrArg g heq
    _ = b := hg b

theorem grade_prime_collision : gradeReadout prime5 = gradeReadout prime13 := rfl
theorem grade_composite_collision : gradeReadout comp245 = gradeReadout comp325 := rfl

theorem no_grade_only_mark_inverse :
    ¬ ∃ g : ℕ × ℤ → Mark, Function.LeftInverse g gradeReadout :=
  no_left_inverse_of_collision gradeReadout (a := prime5) (b := prime13)
    (by norm_num [prime5, prime13]) grade_prime_collision

-- Exact live tile: 475=5^2*19, 385=5*7*11; ranks 2 and 3.
theorem pole_tile_arithmetic : (475 : ℕ) = 5*5*19 ∧ 385 = 5*7*11 ∧
    384 ≤ 475 ∧ 475 < 480 ∧ 384 ≤ 385 ∧ 385 < 480 ∧
    475 % 4 = 3 ∧ 385 % 4 = 1 := by norm_num

theorem live_pole_moments : (-1:ℚ)+1 = 0 ∧ 2*(-1:ℚ)+3*1 = 1 := by norm_num

theorem no_finite_geode_at_live_pole :
    ¬ ∃ G : ℚ, (1-(2*(-1)+3*1))*G = 1 := by
  rintro ⟨G,h⟩; norm_num at h

-- The polynomial fixed point itself survives. Only the reciprocal chart fails.
theorem pole_fixed_point_survives : (1:ℚ) = 1 + (-1)*1^2 + 1*1^3 := by norm_num

theorem signed_same_grade_cancellation (S : ℚ) : (-1)*S^2 + S^2 = 0 := by ring

-- The centered pole is a double root, not an impossible fixed point.
theorem live_pole_newtonian_factor (h : ℚ) :
    h - ((-1)*(1+h)^2 + (1+h)^3) = -(h*h)*(h+2) := by ring

theorem regularized_pole_coefficient_nonzero : (-(0+2) : ℚ) ≠ 0 := by norm_num

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SkillG8FinalCarrierFixedPointOrObstructionBridge
