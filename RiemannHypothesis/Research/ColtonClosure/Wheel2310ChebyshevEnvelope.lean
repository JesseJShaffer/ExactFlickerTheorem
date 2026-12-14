module

public import RiemannHypothesis.Research.ColtonClosure.Wheel2310Growth
public import RiemannHypothesis.Research.ColtonClosure.WheelBaseCases

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

theorem log_past_base {n : ℕ} (hn : 800000 ≤ n) :
    log (n:ℝ) ≤ 14 + ((n:ℝ)-800000)/800000 := by
  have h : (800000:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ := log_le_log (show 0 < (800000:ℝ) by norm_num)
    (show (800000:ℝ) ≤ 2^20 by norm_num)
  rw [log_pow] at h₀
  push_cast at h₀
  linarith [log_two_lt_d9,log_tangent (show (0:ℝ)<800000 by norm_num)
    (show (0:ℝ) < n by linarith)]

theorem wheel2310_induction {n : ℕ} (hn : 800000 ≤ n) (ih : ∀ m < n, NatPsi m) :
    0.957*n - 3 ≤ ψ (n:ℝ) ∧ ψ (n:ℝ) ≤ 1.0435*n := by
  have hp : 0 < n := by linarith
  have a := (jumps14 n hp ih loUp (by rfl)).1
  have b := (jumps14 n hp ih loDn (by rfl)).2
  have c := (jumps14 n hp ih hiUp (by rfl)).2
  have d := (jumps14 n hp ih hiDn (by rfl)).1
  rw [show credit14 loUp = 237912924 by rfl, show loUp.length = 22 by rfl] at a
  rw [show debit14 loDn = 248050275 by rfl] at b
  rw [show debit14 hiUp = 301101734 by rfl] at c
  rw [show credit14 hiDn = 225599136 by rfl,show hiDn.length = 15 by rfl] at d
  push_cast at a b c d
  have h : (800000:ℝ) ≤ n := by exact_mod_cast hn
  have e := log_past_base hn
  constructor <;> linarith [wheel2310_identity n,wheel2310_balance hp]

theorem wheel2310_nat (n : ℕ) : NatPsi n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 800000 with h|h
    · rcases Nat.eq_zero_or_pos n with hz|hp
      · subst n
        norm_num [NatPsi,psi]
      have ha := to800000.2 n (by exact_mod_cast (show 1 ≤ n from hp))
        (by push_cast; exact_mod_cast h.trans_le (Nat.le_succ 800000))
      unfold PsiBounds at ha
      unfold NatPsi
      constructor <;> linarith
    · have hh := wheel2310_induction h ih
      exact ⟨by linarith,hh.2⟩

/-- Uniform over real arguments, including the open interval after each integer. -/
theorem wheel2310_chebyshev_psi_certified (x : ℝ) (hx : 1 ≤ x) :
    (957/1000:ℝ)*x - 4 ≤ ψ x ∧ ψ x ≤ (2087/2000:ℝ)*x := by
  by_cases hb : x < (↑(800000:ℕ):ℝ)+1
  · exact to800000.2 x hx hb
  have ha : 800000 ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
  have h := wheel2310_induction ha (fun m _ => wheel2310_nat m)
  rw [psi_eq_psi_coe_floor]
  constructor <;> linarith [Nat.lt_floor_add_one x,Nat.floor_le (by linarith : 0 ≤ x)]

open FlickerWaveform.EuclideanAnchorBridge
open RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

theorem log_anchor14 {n : ℕ} (h : 1 ≤ n) :
    957/1000*(n:ℝ) - 4 ≤ log (lcmAnchorNat n : ℝ) ∧
    log (lcmAnchorNat n : ℝ) ≤ 2087/2000 * n := by
  have e := wheel2310_chebyshev_psi_certified n (by exact_mod_cast h)
  rwa [chebyshev_psi_eq_log_lcmAnchor] at e

end
end
end ExactFlickerTheorem.Research.PegBoard
