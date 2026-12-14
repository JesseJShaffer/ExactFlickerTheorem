module

public import NewtonFactorialShell
public import JointReciprocalPrimePlacement

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge

/-- The index is fixed on the four original labels. It can be used on either
side of the marked divisor split without looking at the terminal factor. -/
def successorBankTick (N K D : ℕ) : ℕ :=
  eMaxExec (additiveRung K D) (N+1)

theorem successor_bank_bracket {N K D : ℕ} (hN : 1 ≤ N) (hK : N < K) (hD : 0 < D) :
    (N+1) ^ successorBankTick N K D ≤ K ^ D ∧
    K ^ D < (N+1) ^ (successorBankTick N K D + 1) := by
  have hk : 2 ≤ K := by linarith
  have h : 2 ≤ additiveRung K D := by
    rw [additiveRung_eq_radix K (by linarith) D, radixAnchor_prod]
    exact hk.trans (by simpa using Nat.pow_le_pow_right (by linarith : 0 < K) hD)
  have br := (newton_height_anchor h (by linarith : 2 ≤ N+1)).2
  unfold successorBankTick
  rw [additiveRung_eq_radix K (by linarith) D, radixAnchor_prod] at br ⊢
  exact br

/-- Bounds on the integer price denominator on every physically placed row. -/
theorem successor_bank_tick_range {N K u D : ℕ} (hN : 1 ≤ N) (hK : N < K)
    (hu : 1 ≤ u) (hD : 0 < D) (hU : K*u < (N+1)^2) :
    D ≤ successorBankTick N K D ∧ successorBankTick N K D < 2*D := by
  obtain ⟨ha,hb⟩ := successor_bank_bracket hN hK hD
  constructor
  · by_contra! he
    exact hb.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos _) he).trans
      (Nat.pow_le_pow_left hK D))
  · have ht : K < (N+1)^2 := (Nat.le_mul_of_pos_right K hu).trans_lt hU
    have hl := ha.trans_lt (Nat.pow_lt_pow_left ht hD.ne')
    rw [← pow_mul] at hl
    exact lt_of_not_ge fun he => hl.not_ge (Nat.pow_le_pow_right (Nat.succ_pos _) he)

/-- The exact log payment is bounded by the original negative quintet.
This integer comparison also holds at exact successor-rung equality. -/
theorem successor_bank_payment {N K u D : ℕ} (hN : 1 ≤ N) (hK : N < K)
    (hu : 1 ≤ u) (hD : 0 < D) (hU : K*u < (N+1)^2) :
    u ^ (2*D) ≤ (K*u) ^ (2*D - successorBankTick N K D) := by
  let i := successorBankTick N K D
  have hi : i < 2*D := (successor_bank_tick_range hN hK hu hD hU).2
  have hx : 0 < K*u := Nat.mul_pos (by linarith) hu
  have hv : (K*u)^i ≤ K^(2*D) := by
    calc
      _ ≤ ((N+1)^2)^i := Nat.pow_le_pow_left hU.le i
      _ = ((N+1)^i)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 i]
      _ ≤ (K^D)^2 := Nat.pow_le_pow_left (successor_bank_bracket hN hK hD).1 _
      _ = _ := by rw [← pow_mul, Nat.mul_comm D 2]
  apply le_of_mul_le_mul_left _ (Nat.pow_pos (n := i) hx)
  change (K*u)^i * u^(2*D) ≤ (K*u)^i * (K*u)^(2*D-i)
  rw [← pow_add, Nat.add_sub_of_le hi.le, mul_pow K u (2*D)]
  exact Nat.mul_le_mul_right _ hv

/-- One successor rung and the exact shell dilation bound the unspent part. -/
theorem successor_bank_remainder {N K u D : ℕ} (hN : 1 ≤ N) (hK : N < K)
    (hu : 1 ≤ u) (hD : 0 < D) (hL : N^2 < K*u) (hU : K*u < (N+1)^2) :
    let j := successorBankTick N K D + 1
    (K*u) ^ (2*D-j) * N ^ (2*j) < u ^ (2*D) * (N+1) ^ (2*j) := by
  let j := successorBankTick N K D + 1
  have hj : j ≤ 2*D := (successor_bank_tick_range hN hK hu hD hU).2
  have hv : K^(2*D) < (N+1)^(2*j) := by
    rw [Nat.mul_comm 2 D, Nat.mul_comm 2 j, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (successor_bank_bracket hN hK hD).2 (by norm_num)
  change (K*u)^(2*D-j) * N^(2*j) < _
  rw [pow_mul N]
  calc
    _ ≤ (K*u)^(2*D-j) * (K*u)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL.le _)
    _ = u^(2*D) * K^(2*D) := by rw [← pow_add, Nat.sub_add_cancel hj, mul_pow, Nat.mul_comm]
    _ < u^(2*D) * (N+1)^(2*j) := Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos hu)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
