import Goldbach.Research.CubicRSC.OperationalBlockSums
import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open CubicRSCTrapezoidGrammar Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open Finset

variable {X r d p u N : ℕ}

/-- Full factor gap 2r. Moving the lower endpoint into the doubled sum exchanges the exposed factor. -/
theorem trim_exchange (h : 2*r < X) :
    2 * (∑ k ∈ Icc (r+1) (X-(r+1)), k) + X = X*(X-2*r) ∧
    2 * (∑ k ∈ Ico r (X-r), k) + (X-2*r) = X*(X-2*r) := by
  have hi := yTrim_identity (X := X) (y := r+1) (by linarith)
  have hl : r ≤ X-r := le_tsub_of_add_le_left (by linarith)
  have hh := trapezoidSum_eq_sq_diff hl
  unfold yTrimSum at hi
  unfold trapezoidSum at hh
  rw [show X-r-r = X-2*r by rw [Nat.sub_sub, two_mul]] at hh
  have h1 := Nat.sub_add_cancel (show r ≤ X by linarith)
  have h2 := Nat.sub_add_cancel h.le
  constructor
  · nlinarith only [hi,congrArg (fun t => X*t) h2]
  · nlinarith only [hh,congrArg (fun t => X*t) h2,congrArg (fun t : ℕ => t*t) h1,
      congrArg (fun t => 2*r*t) h1]

theorem trim_odd_gap (h : 2*r+1 < X) :
    2 * yTrimSum X (r+1) = X*(X-(2*r+1)) := by
  have hi := yTrim_identity (X := X) (y := r+1) (by linarith)
  nlinarith only [hi,congrArg (fun t => X*t) (Nat.sub_add_cancel h.le)]

theorem translated_trapezoid (p r : ℕ) :
    trapezoidSum r (r+p) = p*(p+2*r) := by
  have h := trapezoidSum_eq_sq_diff (Nat.le_add_right r p)
  nlinarith only [h]

theorem diagonal_shift (p r h : ℕ) :
    trapezoidSum (r+h) (r+h+p) = trapezoidSum r (r+p) + 2*p*h := by
  rw [translated_trapezoid,translated_trapezoid]
  ring

/-- At a prime cube the starting radius is the half-sum. Both directions use addition. -/
theorem translated_cube (hp : p.Prime) (r : ℕ) :
    trapezoidSum r (r+p) + 2*p*x2HalfSum p = p^3 + 2*p*r := by
  have h := (prime_cube_block_chart hp).2.1.trans (x3SumAlt0_add_x2HalfSum_add_self p)
  rw [← diagonal_shift, add_comm r, diagonal_shift, h]

theorem shear_odd_column (w : WaveShearQuotientWitness) (hz : w.isZeroFiberHit)
    (hd : Odd w.d) (hu : Odd w.u_cof) (hl : w.d ≤ w.u_cof) :
    let a := (w.u_cof-w.d)/2
    w.cardinal = trapezoidSum a (a+w.d) ∧
      w.cardinal + 2*w.d*x2HalfSum w.d = w.d^3 + 2*w.d*a := by
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := hu
  dsimp only
  have hc : w.u_cof-w.d = 2*(j-i) := by
    rw [Nat.sub_eq_iff_eq_add hl]
    nlinarith only [hi,hj,Nat.sub_add_cancel (show i ≤ j by linarith)]
  rw [hz.2, hc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), translated_trapezoid]
  have he : w.d+2*(j-i) = w.u_cof := by linarith [Nat.sub_add_cancel hl]
  rw [he]
  refine ⟨rfl, ?_⟩
  nlinarith only [congrArg (fun t => w.d*t) (two_mul_x2HalfSum_add_self w.d),
    congrArg (fun t => w.d*t) he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
