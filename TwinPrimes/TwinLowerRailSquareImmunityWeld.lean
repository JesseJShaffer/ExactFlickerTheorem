module

public import Operations.OMC.NegativePseudoPrimeParityBridge
public import Operations.OMC.SignedPvenFTDMBridge
public import TwinPrimes.TwinMod24ParityExclusion

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.TwinLowerRailSquareImmunityWeld

@[expose] public section

open ExactFlickerTheorem.ExactSpecies.SignedPvenDefinitions
  (inSignedPvenComp)
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
  (pos_six_k_add_five_not_sq)
open ExactFlickerTheorem.Operations.OMC.SignedPvenFTDMBridge
  (DualBandpassPvenLedger)
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
  (TwinMinus)
open ExactFlickerTheorem.TwinPrimes.TwinMod24ParityExclusion
  (twin_minus_chain2_pseudoSquare_immune)

/-- Lower-Rail Composite Distinct-Factor P-ven Law (`6k + 5` = `TwinMinus (k + 1)`):
    Every composite `m = 6k + 5` is strictly square-free of perfect-square hits (`SQ-A` and
    Chain-2 `PS_SQ`), so its first-owner prime divisor `d = m.minFac` and cofactor `u = m / d`
    satisfy `5 <= d < u`, `inSignedPvenComp d m`, and `7 <= d` whenever `k % 5 != 0`. -/
theorem lower_twin_rail_composite_strictly_distinct_factor_pven (k : Nat)
    (h_comp : Not (Nat.Prime (6 * k + 5))) :
    let m : Nat := 6 * k + 5
    let d : Nat := m.minFac
    let u : Nat := m / d
    Nat.Prime d /\ 5 <= d /\ d < u /\ inSignedPvenComp d (m : Int) /\
    (Ne (k % 5) 0 -> 7 <= d) := by
  intro m d u
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_ne1 : Ne m 1 := by dsimp only [m]; linarith
  have hd_prime : Nat.Prime d := Nat.minFac_prime hm_ne1
  have hd_dvd : Dvd.dvd d m := Nat.minFac_dvd m
  have h_fac : d * u = m := Nat.mul_div_cancel' hd_dvd
  have hd_sq_le : d * d <= m := by simpa [sq] using Nat.minFac_sq_le_self hm_pos h_comp
  have hm_mod2 : m % 2 = 1 := by
    have h_rw : m = 1 + (3 * k + 2) * 2 := by dsimp only [m]; ring
    rw [h_rw, Nat.add_mul_mod_self_right]
  have hm_mod3 : m % 3 = 2 := by
    have h_rw : m = 2 + (2 * k + 1) * 3 := by dsimp only [m]; ring
    rw [h_rw, Nat.add_mul_mod_self_right]
  have hd_ne2 : Ne d 2 := by
    intro h2
    have h2_dvd : Dvd.dvd 2 m := by rw [<- h2]; exact hd_dvd
    have hm0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd
    rw [hm_mod2] at hm0; norm_num at hm0
  have hd_ne3 : Ne d 3 := by
    intro h3
    have h3_dvd : Dvd.dvd 3 m := by rw [<- h3]; exact hd_dvd
    have hm0 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
    rw [hm_mod3] at hm0; norm_num at hm0
  have hd_ne4 : Ne d 4 := by
    intro h4
    rw [h4] at hd_prime
    have h_np : Not (Nat.Prime 4) := by norm_num
    exact h_np hd_prime
  have hd_ge5 : 5 <= d := by
    have hd2 := hd_prime.two_le
    by_cases hlt : d < 5
    . rcases d with _ | _ | _ | _ | _ | d'
      . linarith
      . linarith
      . exact False.elim (hd_ne2 rfl)
      . exact False.elim (hd_ne3 rfl)
      . exact False.elim (hd_ne4 rfl)
      . linarith
    . exact le_of_not_gt hlt
  have hd_lt_u : d < u := by
    by_cases hu_le : u <= d
    . have hm_le_sq : m <= d * d := by
        rw [<- h_fac]
        exact Nat.mul_le_mul_left d hu_le
      have hm_eq_sq : m = d * d := le_antisymm hm_le_sq hd_sq_le
      exact False.elim (pos_six_k_add_five_not_sq k d hm_eq_sq)
    . exact lt_of_not_ge hu_le
  have hd_lt_m : d < m := by
    calc
      d = d * 1 := (Nat.mul_one d).symm
      _ < d * u := Nat.mul_lt_mul_of_pos_left (lt_trans hd_prime.one_lt hd_lt_u) hd_prime.pos
      _ = m := h_fac
  have hin_pven : inSignedPvenComp d (m : Int) := by
    unfold inSignedPvenComp
    rw [Int.natAbs_natCast]
    exact And.intro hd_lt_m rfl
  refine And.intro hd_prime (And.intro hd_ge5 (And.intro hd_lt_u (And.intro hin_pven ?_)))
  intro hk5
  have hd_ne5 : Ne d 5 := by
    intro h5
    have h5_dvd : Dvd.dvd 5 m := by rw [<- h5]; exact hd_dvd
    have hm0 : m % 5 = 0 := Nat.mod_eq_zero_of_dvd h5_dvd
    have h_rw : m = k + (k + 1) * 5 := by dsimp only [m]; ring
    rw [h_rw, Nat.add_mul_mod_self_right] at hm0
    exact hk5 hm0
  have hd_ne6 : Ne d 6 := by
    intro h6
    rw [h6] at hd_prime
    have h_np : Not (Nat.Prime 6) := by norm_num
    exact h_np hd_prime
  by_cases hlt7 : d < 7
  . have h_cases : d = 5 \/ d = 6 := by
      have hd_sub : d - 5 < 2 := Nat.sub_lt_left_of_lt_add hd_ge5 hlt7
      rcases hsub : d - 5 with _ | _ | r
      . left; have := Nat.add_sub_of_le hd_ge5; linarith
      . right; have := Nat.add_sub_of_le hd_ge5; linarith
      . rw [hsub] at hd_sub; linarith
    cases h_cases with
    | inl h5 => exact False.elim (hd_ne5 h5)
    | inr h6 => exact False.elim (hd_ne6 h6)
  . exact le_of_not_gt hlt7

/-- Lower-Rail (`6k + 5`) Asymmetric Dual-Bandpass P-ven Ledger with structural `sqaCount = 0`. -/
structure TwinLowerRailAsymmetricLedger where
  baseLedger   : DualBandpassPvenLedger
  sqaCount     : Nat
  h_sqa_zero   : sqaCount = 0
  h_rail_clean : forall k T : Nat, Ne (6 * k + 5) (T * T)

/-- Twin-Bracket Asymmetric `SQ-A` Ledger Weld:
    Packages any Stage-7 `#138` `DualBandpassPvenLedger` over `6k + 5` with structural `sqaCount = 0`,
    coupling `#140`'s square immunity directly to `#117`'s `TwinMinus` `.PS_SQ` exclusion. -/
theorem twin_bracket_asymmetric_sqa_ledger (L : DualBandpassPvenLedger) :
    Nonempty TwinLowerRailAsymmetricLedger /\
    (forall k : Nat, 6 * k + 5 = TwinMinus (k + 1) /\
      ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf (TwinMinus (k + 1)) != .PS_SQ) := by
  have h_led : TwinLowerRailAsymmetricLedger :=
    { baseLedger := L
      sqaCount := 0
      h_sqa_zero := rfl
      h_rail_clean := pos_six_k_add_five_not_sq }
  refine And.intro (Nonempty.intro h_led) ?_
  intro k
  have h_eq : 6 * k + 5 = TwinMinus (k + 1) := by
    unfold TwinMinus
    have h_rw : 6 * (k + 1) = (6 * k + 5) + 1 := by ring
    rw [h_rw, Nat.add_sub_cancel]
  have h_ne := twin_minus_chain2_pseudoSquare_immune (Nat.succ_pos k)
  exact And.intro h_eq (bne_iff_ne.mpr h_ne)

end

#print axioms lower_twin_rail_composite_strictly_distinct_factor_pven
#print axioms twin_bracket_asymmetric_sqa_ledger

end ExactFlickerTheorem.TwinPrimes.TwinLowerRailSquareImmunityWeld
