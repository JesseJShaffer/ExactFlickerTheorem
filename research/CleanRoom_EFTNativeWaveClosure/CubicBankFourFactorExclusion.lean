module

public import Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge

@[expose] public section

/-- The two cube frontiers cross beyond the shell index.  This is an
integer statement, with no scale approximation. -/
theorem cubic_frontier_crosses_shell_index {N K z U : ℕ}
    (hN : 0 < N) (hL : N ^ 2 ≤ U)
    (hz : U < (z + 1) ^ 3) (hK : N < (K + 1) ^ 3) :
    N + 1 ≤ (z + 1) * (K + 1) := by
  have hz0 : 0 < (z + 1) ^ 3 := by positivity
  have hlarge : N ^ 3 < (z + 1) ^ 3 * (K + 1) ^ 3 := by
    calc
      N ^ 3 = N ^ 2 * N := by ring
      _ ≤ U * N := Nat.mul_le_mul_right N hL
      _ < (z + 1) ^ 3 * N := Nat.mul_lt_mul_of_pos_right hz hN
      _ < (z + 1) ^ 3 * (K + 1) ^ 3 := Nat.mul_lt_mul_of_pos_left hK hz0
  by_contra hnot
  have hle : (z + 1) * (K + 1) ≤ N := Nat.lt_succ_iff.mp (lt_of_not_ge hnot)
  have hpow := Nat.pow_le_pow_left hle 3
  have heq : ((z + 1) * (K + 1)) ^ 3 = (z + 1) ^ 3 * (K + 1) ^ 3 := by ring
  rw [heq] at hpow
  exact (not_lt_of_ge hpow) hlarge

/-- At `K = floor(cuberoot N)` and `z = floor(cuberoot U)`, the source
`p > z` cannot carry a cofactor with four `K`-rough factors. -/
theorem cubic_bank_four_factor_product_excluded {N K z U p u : ℕ}
    (hN : 0 < N) (hL : N ^ 2 ≤ U) (hU : U < (N + 1) ^ 2)
    (hz : U < (z + 1) ^ 3) (hK : N < (K + 1) ^ 3)
    (hp : z < p) (hpu : p * u ≤ U) :
    u < (K + 1) ^ 4 := by
  have hcross := cubic_frontier_crosses_shell_index hN hL hz hK
  have hK3 : N + 1 ≤ (K + 1) ^ 3 := Nat.succ_le_of_lt hK
  have hprod : (N + 1) ^ 2 ≤ (z + 1) * (K + 1) ^ 4 := by
    calc
      (N + 1) ^ 2 = (N + 1) * (N + 1) := by ring
      _ ≤ ((z + 1) * (K + 1)) * ((K + 1) ^ 3) := Nat.mul_le_mul hcross hK3
      _ = (z + 1) * (K + 1) ^ 4 := by ring
  by_contra hnot
  have hu : (K + 1) ^ 4 ≤ u := Nat.le_of_not_gt hnot
  have hlow : (z + 1) * (K + 1) ^ 4 ≤ p * u :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hp) hu
  exact (not_lt_of_ge (hlow.trans hpu)) (lt_of_lt_of_le hU hprod)

/-- Exact species consequence: the late source has a cofactor with at
most three prime factors counted with multiplicity. -/
theorem cubic_bank_cofactor_factor_count_le_three {N K z U p u : ℕ}
    (hN : 0 < N) (hL : N ^ 2 ≤ U) (hU : U < (N + 1) ^ 2)
    (hz : U < (z + 1) ^ 3) (hK : N < (K + 1) ^ 3)
    (hp : z < p) (hpu : p * u ≤ U) (hu : 0 < u)
    (hrough : ∀ d : ℕ, Nat.Prime d → d ∣ u → K + 1 ≤ d) :
    u.primeFactorsList.length ≤ 3 :=
  primeFactorsList_length_le_of_lt_pow hu hrough
    (cubic_bank_four_factor_product_excluded hN hL hU hz hK hp hpu)

/-- The crossed cube frontiers forbid two late sources together with two
remaining rough factors on one physical shell address. -/
theorem cubic_bank_two_late_two_rough_excluded {N K z U p₁ p₂ q₁ q₂ : ℕ}
    (hN : 0 < N) (hL : N ^ 2 ≤ U) (hU : U < (N + 1) ^ 2)
    (hz : U < (z + 1) ^ 3) (hK : N < (K + 1) ^ 3)
    (hp₁ : z < p₁) (hp₂ : z < p₂)
    (hq₁ : K < q₁) (hq₂ : K < q₂)
    (hprod : p₁ * p₂ * q₁ * q₂ ≤ U) : False := by
  have hcross := cubic_frontier_crosses_shell_index hN hL hz hK
  have hsquare : (N + 1) ^ 2 ≤
      ((z + 1) * (K + 1)) * ((z + 1) * (K + 1)) := by
    calc
      (N + 1) ^ 2 = (N + 1) * (N + 1) := by ring
      _ ≤ ((z + 1) * (K + 1)) * ((z + 1) * (K + 1)) :=
        Nat.mul_le_mul hcross hcross
  have ha : (z + 1) * (K + 1) ≤ p₁ * q₁ :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hp₁) (Nat.succ_le_of_lt hq₁)
  have hb : (z + 1) * (K + 1) ≤ p₂ * q₂ :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hp₂) (Nat.succ_le_of_lt hq₂)
  have hfour : ((z + 1) * (K + 1)) * ((z + 1) * (K + 1)) ≤
      p₁ * p₂ * q₁ * q₂ := by
    calc
      ((z + 1) * (K + 1)) * ((z + 1) * (K + 1)) ≤
          (p₁ * q₁) * (p₂ * q₂) := Nat.mul_le_mul ha hb
      _ = p₁ * p₂ * q₁ * q₂ := by ring
  exact (not_lt_of_ge (hfour.trans hprod)) (lt_of_lt_of_le hU hsquare)

/-- The cube frontier itself allows no three late factors on one address.
Combined with the preceding theorem, duplicate late-source counting can
occur only on three-factor rows. -/
theorem cubic_frontier_three_late_excluded {z U p₁ p₂ p₃ : ℕ}
    (hz : U < (z + 1) ^ 3)
    (hp₁ : z < p₁) (hp₂ : z < p₂) (hp₃ : z < p₃)
    (hprod : p₁ * p₂ * p₃ ≤ U) : False := by
  have hlow : (z + 1) ^ 3 ≤ p₁ * p₂ * p₃ := by
    calc
      (z + 1) ^ 3 = ((z + 1) * (z + 1)) * (z + 1) := by ring
      _ ≤ (p₁ * p₂) * p₃ :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.succ_le_of_lt hp₁) (Nat.succ_le_of_lt hp₂))
          (Nat.succ_le_of_lt hp₃)
      _ = p₁ * p₂ * p₃ := by ring
  exact (not_lt_of_ge (hlow.trans hprod)) hz

/-- A nontrivial residual after two late factors is forced to be prime.
This is the exact three-factor double-late overlap geometry. -/
theorem cubic_bank_two_late_residual_prime {N K z U p₁ p₂ u : ℕ}
    (hN : 0 < N) (hL : N ^ 2 ≤ U) (hU : U < (N + 1) ^ 2)
    (hz : U < (z + 1) ^ 3) (hK : N < (K + 1) ^ 3)
    (hp₁ : z < p₁) (hp₂ : z < p₂)
    (hu : 2 ≤ u) (hrough : K < u.minFac)
    (hprod : p₁ * p₂ * u ≤ U) : Nat.Prime u := by
  by_contra hcomp
  have hsq : u.minFac * u.minFac ≤ u := by
    simpa only [pow_two] using
      Nat.minFac_sq_le_self (lt_of_lt_of_le (by norm_num) hu) hcomp
  have hsmall : p₁ * p₂ * u.minFac * u.minFac ≤ U := by
    calc
      p₁ * p₂ * u.minFac * u.minFac = (p₁ * p₂) * (u.minFac * u.minFac) := by ring
      _ ≤ (p₁ * p₂) * u := Nat.mul_le_mul_left _ hsq
      _ ≤ U := hprod
  exact cubic_bank_two_late_two_rough_excluded hN hL hU hz hK hp₁ hp₂
    hrough hrough hsmall

/-- The prime residual of a double-late row lies strictly between the
small bank and the cube frontier, so it is the unique first owner. -/
theorem cubic_bank_two_late_middle_owner {N K z U p₁ p₂ u : ℕ}
    (hN : 0 < N) (hL : N ^ 2 ≤ U) (hU : U < (N + 1) ^ 2)
    (hz : U < (z + 1) ^ 3) (hK : N < (K + 1) ^ 3)
    (hp₁ : z < p₁) (hp₂ : z < p₂)
    (hu : 2 ≤ u) (hrough : K < u.minFac)
    (hprod : p₁ * p₂ * u ≤ U) :
    Nat.Prime u ∧ K < u ∧ u ≤ z := by
  have hprime := cubic_bank_two_late_residual_prime hN hL hU hz hK
    hp₁ hp₂ hu hrough hprod
  have hmiddle : u ≤ z := by
    by_contra hnot
    have hlate : z < u := lt_of_not_ge hnot
    exact cubic_frontier_three_late_excluded hz hp₁ hp₂ hlate hprod
  exact ⟨hprime, by simpa only [hprime.minFac_eq] using hrough, hmiddle⟩

/-- The quotient bank makes the three-factor cofactor horizon an exact
integer inequality, without a real cube-root approximation. -/
theorem adaptive_cubic_quotient_guard {z K U : ℕ}
    (hquot : U / (z + 1) < (K + 1) ^ 3) :
    U < (z + 1) * (K + 1) ^ 3 := by
  simpa only [Nat.succ_eq_add_one, mul_comm] using
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos z)).mp hquot

/-- A late source above the cube frontier has only a subcubic cofactor
when the smaller quotient-adaptive bank is cleared. -/
theorem adaptive_bank_cofactor_lt_cube {z K U p u : ℕ}
    (hguard : U < (z + 1) * (K + 1) ^ 3)
    (hp : z < p) (hprod : p * u ≤ U) :
    u < (K + 1) ^ 3 := by
  by_contra hnot
  have hu : (K + 1) ^ 3 ≤ u := Nat.le_of_not_gt hnot
  have hlow : (z + 1) * (K + 1) ^ 3 ≤ p * u :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hp) hu
  exact (not_lt_of_ge (hlow.trans hprod)) hguard

/-- The adaptive bank removes every cofactor of three or more prime
factors. Its excess consists of three-prime physical products only. -/
theorem adaptive_bank_cofactor_factor_count_le_two {z K U p u : ℕ}
    (hguard : U < (z + 1) * (K + 1) ^ 3)
    (hp : z < p) (hprod : p * u ≤ U) (hu : 0 < u)
    (hrough : ∀ d : ℕ, Nat.Prime d → d ∣ u → K + 1 ≤ d) :
    u.primeFactorsList.length ≤ 2 :=
  primeFactorsList_length_le_of_lt_pow hu hrough
    (adaptive_bank_cofactor_lt_cube hguard hp hprod)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
