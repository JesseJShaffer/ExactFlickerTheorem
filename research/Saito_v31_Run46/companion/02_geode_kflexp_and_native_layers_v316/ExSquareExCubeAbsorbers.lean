module

public import ExactSpecies.PrimeEX.PrimeExDefinitions
public import Topologies.AbsorbersNeutralElementsAndExclusions

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers

@[expose] public section

def localRFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.linExp e
def localSFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.sqExp e
def localCFactor (p e : ℕ) : ℕ := p ^ PrimeExDefinitions.cbExp e

/-- Squarefree-core absorber map `(R, S, C) ↦ (A_sq, T) = (D, U) = (R * C, S * C)` satisfying `A_sq * T^2 = R * S^2 * C^3`. -/
def toSquareAbsorberPair (R S C : ℕ) : ℕ × ℕ := (R * C, S * C)

/-- **Reversible Square-Root Bridge Inverse (`(A_sq, T) = (D, U) ↦ (R, S, C)` via `C = gcd(T, A_sq)`, `PrimeEX` §7):** -/
def fromSquareAbsorberPair (A_sq T : ℕ) : ℕ × ℕ × ℕ :=
  let C := Nat.gcd T A_sq
  (A_sq / C, T / C, C)

/-- Truncated prime-local 7-species polynomial terms at `z : R` up to geometric horizon `B_max` (`ExactExtract.md` §2). -/
def localSQBTrunc {R : Type*} [CommRing R] (z : R) (B_max : ℕ) : R :=
  ∑ b ∈ Finset.Icc 2 B_max, z ^ (2 * b)

def localSQBCATrunc {R : Type*} [CommRing R] (z : R) (B_max : ℕ) : R :=
  ∑ b ∈ Finset.Icc 2 B_max, z ^ (2 * b + 3)

theorem local_factors_prod_eq_pow (p e : ℕ) :
    localRFactor p e * (localSFactor p e) ^ 2 * (localCFactor p e) ^ 3 = p ^ e := by
  unfold localRFactor localSFactor localCFactor
  have hexp :
      p ^ PrimeExDefinitions.linExp e * (p ^ PrimeExDefinitions.sqExp e) ^ 2 *
        (p ^ PrimeExDefinitions.cbExp e) ^ 3 =
      p ^ (PrimeExDefinitions.linExp e + 2 * PrimeExDefinitions.sqExp e +
        3 * PrimeExDefinitions.cbExp e) := by
    rw [← pow_mul, ← pow_mul, mul_comm (PrimeExDefinitions.sqExp e) 2,
      mul_comm (PrimeExDefinitions.cbExp e) 3, ← pow_add, ← pow_add]
  rw [hexp, (PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e).1]

private theorem squarefree_mul_of_coprime {a b : ℕ}
    (hcop : Nat.Coprime a b) (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a * b) := by
  intro x hx
  by_cases hx1 : x ≤ 1
  · rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hpos
    · simp only [zero_mul, zero_dvd_iff, mul_eq_zero] at hx
      rcases hx with rfl | rfl
      · exact ha 0 (dvd_zero 0)
      · exact hb 0 (dvd_zero 0)
    · have hx_eq1 : x = 1 := le_antisymm hx1 (Nat.succ_le_of_lt hpos)
      subst hx_eq1
      exact isUnit_one
  · exfalso
    have hx2 : 2 ≤ x := Nat.lt_of_not_ge hx1
    set p := x.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
    have hp_dvd_x : p ∣ x := Nat.minFac_dvd x
    have hp_sq_dvd : p * p ∣ a * b := dvd_trans (mul_dvd_mul hp_dvd_x hp_dvd_x) hx
    have hp_dvd_prod : p ∣ a * b := dvd_trans (dvd_mul_left p p) hp_sq_dvd
    rcases hp.dvd_mul.mp hp_dvd_prod with hpa | hpb
    · have hp_not_b : ¬ (p ∣ b) := fun hpb => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      have hcop_p2_b : Nat.Coprime (p * p) b := by
        have hc1 : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hp_not_b
        exact Nat.Coprime.mul_left hc1 hc1
      have hp2_a : p * p ∣ a := hcop_p2_b.dvd_of_dvd_mul_right hp_sq_dvd
      have hunit := ha p hp2_a
      exact hp.ne_one (Nat.isUnit_iff.mp hunit)
    · have hp_not_a : ¬ (p ∣ a) := fun hpa => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      have hcop_p2_a : Nat.Coprime (p * p) a := by
        have hc1 : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hp_not_a
        exact Nat.Coprime.mul_left hc1 hc1
      have hp2_b : p * p ∣ b := hcop_p2_a.dvd_of_dvd_mul_left hp_sq_dvd
      have hunit := hb p hp2_b
      exact hp.ne_one (Nat.isUnit_iff.mp hunit)

/-- **Lossless `(R, S, C) ↔ (A_sq, T) = (D, U)` Bijection (`504 = 7 * 3^2 * 2^3 = 14 * 6^2`, `32 = 1 * 2^2 * 2^3 = 2 * 4^2`):**
    For every canonical triple (`1 ≤ R, S, C`, `Squarefree R`, `Squarefree C`, `Coprime R (S * C)`),
    `A_sq = R * C` is squarefree, `Nat.gcd T A_sq = C`, and `fromSquareAbsorberPair A_sq T = (R, S, C)`! -/
theorem squareAbsorber_global_and_gcd_recovery {R S C : ℕ}
    (_hR1 : 1 ≤ R) (_hS1 : 1 ≤ S) (hC1 : 1 ≤ C)
    (hR_sqf : Squarefree R) (hC_sqf : Squarefree C)
    (hR_cop : Nat.Coprime R (S * C)) :
    let (A_sq, T) := toSquareAbsorberPair R S C
    A_sq * T ^ 2 = R * S ^ 2 * C ^ 3 ∧
    Nat.Coprime R C ∧
    Squarefree A_sq ∧
    Nat.gcd T A_sq = C ∧
    fromSquareAbsorberPair A_sq T = (R, S, C) := by
  unfold toSquareAbsorberPair
  dsimp only
  have hRC_cop : Nat.Coprime R C := hR_cop.coprime_mul_left_right
  have hRS_cop : Nat.Coprime R S := hR_cop.coprime_mul_right_right
  have hSR_cop : Nat.Coprime S R := hRS_cop.symm
  have h_prod : R * C * (S * C) ^ 2 = R * S ^ 2 * C ^ 3 := by ring
  have h_sqf : Squarefree (R * C) := squarefree_mul_of_coprime hRC_cop hR_sqf hC_sqf
  have h_gcd : Nat.gcd (S * C) (R * C) = C := by
    rw [Nat.gcd_mul_right, hSR_cop.gcd_eq_one, one_mul]
  have h_rec : fromSquareAbsorberPair (R * C) (S * C) = (R, S, C) := by
    unfold fromSquareAbsorberPair
    dsimp only
    rw [h_gcd, Nat.mul_div_left R hC1, Nat.mul_div_left S hC1]
  exact ⟨h_prod, hRC_cop, h_sqf, h_gcd, h_rec⟩

/-- `ExactSpeciesGlobalFactorization` §1: Ring-generic 7-state prime-local factorization `1 + P + SQ_A + SQ_B + C_A + SQA_CA + SQB_CA = (1 + P)*(1 + Q)`. -/
theorem local_seven_species_factorization {R : Type*} [CommRing R]
    (P Q C SQ_A SQ_B C_A SQA_CA SQB_CA : R)
    (hQ : Q = SQ_A + SQ_B) (hC : C = C_A + SQA_CA + SQB_CA) (hPC : C = P * Q) :
    1 + P + SQ_A + SQ_B + C_A + SQA_CA + SQB_CA = (1 + P) * (1 + Q) := by
  calc
    1 + P + SQ_A + SQ_B + C_A + SQA_CA + SQB_CA
        = 1 + P + (SQ_A + SQ_B) + (C_A + SQA_CA + SQB_CA) := by ring
    _ = 1 + P + Q + C := by rw [← hQ, ← hC]
    _ = 1 + P + Q + P * Q := by rw [hPC]
    _ = (1 + P) * (1 + Q) := by ring

/-- Cleared-denominator `ExactExtract.md` §2 closed forms `(1 - z^2)*Q = z^2`, `(1 - z^2)*C = z^3`, and `(1 - z)*(1 + P + Q + C) = 1`. -/
theorem local_seven_species_cleared_geometric_sum {R : Type*} [CommRing R]
    (z Q C SQ_B SQB_CA : R)
    (hSQB : (1 - z ^ 2) * SQ_B = z ^ 4)
    (hSQBCA : (1 - z ^ 2) * SQB_CA = z ^ 7)
    (hQ : Q = z ^ 2 + SQ_B)
    (hC : C = z ^ 3 + z ^ 5 + SQB_CA) :
    (1 - z ^ 2) * Q = z ^ 2 ∧
    (1 - z ^ 2) * C = z ^ 3 ∧
    (1 - z ^ 2) * (1 - z) * (1 + z + Q + C) = 1 - z ^ 2 := by
  have hQ_cl : (1 - z ^ 2) * Q = z ^ 2 := by
    calc
      (1 - z ^ 2) * Q = (1 - z ^ 2) * z ^ 2 + (1 - z ^ 2) * SQ_B := by rw [hQ]; ring
      _ = (1 - z ^ 2) * z ^ 2 + z ^ 4 := by rw [hSQB]
      _ = z ^ 2 := by ring
  have hC_cl : (1 - z ^ 2) * C = z ^ 3 := by
    calc
      (1 - z ^ 2) * C = (1 - z ^ 2) * (z ^ 3 + z ^ 5) + (1 - z ^ 2) * SQB_CA := by rw [hC]; ring
      _ = (1 - z ^ 2) * (z ^ 3 + z ^ 5) + z ^ 7 := by rw [hSQBCA]
      _ = z ^ 3 := by ring
  refine ⟨hQ_cl, hC_cl, ?_⟩
  calc
    (1 - z ^ 2) * (1 - z) * (1 + z + Q + C)
        = (1 - z) * ((1 - z ^ 2) * (1 + z) + (1 - z ^ 2) * Q + (1 - z ^ 2) * C) := by ring
    _ = (1 - z) * ((1 - z ^ 2) * (1 + z) + z ^ 2 + z ^ 3) := by rw [hQ_cl, hC_cl]
    _ = 1 - z ^ 2 := by ring

end

end ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
