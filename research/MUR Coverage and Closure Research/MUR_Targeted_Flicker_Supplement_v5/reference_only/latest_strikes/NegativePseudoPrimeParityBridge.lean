module

public import ExactSpecies.SignedPseudoRSC_AbsorberBridge
public import Operations.OMC.SignedPvenFTDMBridge
public import Operations.OvercomingSelbergParity

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
  (neg_coprime_six_sq_mod_6_12_24 neg_coprime_thirty_sq_mod_30_and_120)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
  (signedOMCComplement)

/-- The 8 coprime Mod-30 wheel lanes `U_30 = {1, 7, 11, 13, 17, 19, 23, 29}` in `Int`. -/
def mod30WheelLanes : Finset Int :=
  {1, 7, 11, 13, 17, 19, 23, 29}

/-- The at-most-2 Mod-30 lanes reachable by lower OMC partners `E - T^2` of rough
    upper PseudoSquares `+T^2` (`gcd(T, 30) = 1`). -/
def omcUpperSqStruckLanes (E : Int) : Finset Int :=
  {(E + 11) % 30, (E + 29) % 30}

/-- Twin-Prime Lower-Rail (`6k + 5`, i.e., `6m - 1`) Positive PseudoSquare Immunity:
    No positive square `T^2` (`SQ-A` or composite Chain-2 `PS_SQ`) can ever hit `6k + 5`. -/
theorem pos_six_k_add_five_not_sq (k T : Nat) :
    Ne (6 * k + 5) (T * T) := by
  have h_lhs : (6 * k + 5) % 3 = 2 := by
    have h_rw : 6 * k + 5 = 2 + (2 * k + 1) * 3 := by ring
    rw [h_rw, Nat.add_mul_mod_self_right]
  have h_div : 3 * (T / 3) + T % 3 = T := Nat.div_add_mod T 3
  have h_lt : T % 3 < 3 := Nat.mod_lt T (by norm_num)
  intro h_eq
  have h_mod_eq : (6 * k + 5) % 3 = (T * T) % 3 := congrArg (fun n => n % 3) h_eq
  rw [h_lhs] at h_mod_eq
  match hr : T % 3 with
  | 0 =>
    rw [hr] at h_div
    have hT_sq : T * T = 0 + (3 * (T / 3) * (T / 3)) * 3 := by
      calc
        T * T = (3 * (T / 3) + 0) * (3 * (T / 3) + 0) := by rw [h_div]
        _ = 0 + (3 * (T / 3) * (T / 3)) * 3 := by ring
    rw [hT_sq, Nat.add_mul_mod_self_right] at h_mod_eq
    norm_num at h_mod_eq
  | 1 =>
    rw [hr] at h_div
    have hT_sq : T * T = 1 + (3 * (T / 3) * (T / 3) + 2 * (T / 3)) * 3 := by
      calc
        T * T = (3 * (T / 3) + 1) * (3 * (T / 3) + 1) := by rw [h_div]
        _ = 1 + (3 * (T / 3) * (T / 3) + 2 * (T / 3)) * 3 := by ring
    rw [hT_sq, Nat.add_mul_mod_self_right] at h_mod_eq
    norm_num at h_mod_eq
  | 2 =>
    rw [hr] at h_div
    have hT_sq : T * T = 1 + (3 * (T / 3) * (T / 3) + 4 * (T / 3) + 1) * 3 := by
      calc
        T * T = (3 * (T / 3) + 2) * (3 * (T / 3) + 2) := by rw [h_div]
        _ = 1 + (3 * (T / 3) * (T / 3) + 4 * (T / 3) + 1) * 3 := by ring
    rw [hT_sq, Nat.add_mul_mod_self_right] at h_mod_eq
    norm_num at h_mod_eq
  | _ + 3 =>
    rw [hr] at h_lt
    linarith

/-- Conversely, every rough Negative PseudoPrime `-T^2` (`gcd(T, 6) = 1`, `S = +-i * T`)
    lands directly on residue `5 mod 6` (the `!0`-reflected `6k - 1` rail). -/
theorem neg_rough_pseudosquare_mod_six_eq_five (T : Nat)
    (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) :
    (-((T * T : Nat) : Int)) % 6 = 5 :=
  (neg_coprime_six_sq_mod_6_12_24 h2 h3).1

/-- Goldbach OMC 2-Lane Quarantine Theorem:
    For ANY integer target `E : Int` and ANY Mod-30 rough upper PseudoSquare `+T^2`
    (`SQ-A` `p^2` for `p >= 7`, or Chain-2 `PS_SQ` `T^2`), its OMC lower partner
    `E - T^2 = E + (iT)^2` is confined strictly to the two shifted lanes
    `(E + 11) % 30` and `(E + 29) % 30`. -/
theorem omc_upper_pseudosquare_confined_to_two_mod30_lanes (E : Int) (T : Nat)
    (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) (h5 : Ne (T % 5) 0) :
    signedOMCComplement E ((T * T : Nat) : Int) % 30 = (E + 11) % 30 \/
    signedOMCComplement E ((T * T : Nat) : Int) % 30 = (E + 29) % 30 := by
  unfold signedOMCComplement
  have h_div : 30 * ((-((T * T : Nat) : Int)) / 30) + (-((T * T : Nat) : Int)) % 30 =
      -((T * T : Nat) : Int) := Int.mul_ediv_add_emod (-((T * T : Nat) : Int)) 30
  cases (neg_coprime_thirty_sq_mod_30_and_120 h2 h3 h5).1 with
  | inl h11 =>
    rw [h11] at h_div
    have h_rw : E - ((T * T : Nat) : Int) =
        (E + 11) + ((-((T * T : Nat) : Int)) / 30) * 30 := by linarith
    rw [h_rw, Int.add_mul_emod_self_right]
    exact Or.inl rfl
  | inr h29 =>
    rw [h29] at h_div
    have h_rw : E - ((T * T : Nat) : Int) =
        (E + 29) + ((-((T * T : Nat) : Int)) / 30) * 30 := by linarith
    rw [h_rw, Int.add_mul_emod_self_right]
    exact Or.inr rfl

/-- Goldbach OMC 6-of-8 Mod-30 Wheel Lane Immunity Theorem:
    For EVERY target `E : Int`:
    1. `mod30WheelLanes` has exact cardinality `8`;
    2. `omcUpperSqStruckLanes E` has cardinality `<= 2`;
    3. The immune wheel subset `sdiff mod30WheelLanes (omcUpperSqStruckLanes E)` has
       cardinality `>= 6`; and
    4. Every lane `r` in that immune subset is NEVER hit by `signedOMCComplement E (T^2) % 30`
       for ANY rough root `T` (`gcd(T, 30) = 1`). -/
theorem mod30_wheel_at_least_six_sqa_immune_lanes (E : Int) :
    mod30WheelLanes.card = 8 /\
    (omcUpperSqStruckLanes E).card <= 2 /\
    6 <= (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card /\
    (forall r : Int, Membership.mem (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)) r ->
      forall T : Nat, Ne (T % 2) 0 -> Ne (T % 3) 0 -> Ne (T % 5) 0 ->
        Ne (signedOMCComplement E ((T * T : Nat) : Int) % 30) r) := by
  have hcard8 : mod30WheelLanes.card = 8 := by
    unfold mod30WheelLanes
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; norm_num)]
    rw [Finset.card_singleton]
  have hstruck_le2 : (omcUpperSqStruckLanes E).card <= 2 := by
    unfold omcUpperSqStruckLanes
    calc
      (insert ((E + 11) % 30) {(E + 29) % 30} : Finset Int).card
          <= ({(E + 29) % 30} : Finset Int).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]
  have hinter_le :=
    le_trans (Finset.card_le_card (@Finset.inter_subset_right Int _ mod30WheelLanes (omcUpperSqStruckLanes E)))
      hstruck_le2
  have hpart := Finset.card_sdiff_add_card_inter mod30WheelLanes (omcUpperSqStruckLanes E)
  have hge6 : 6 <= (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card := by
    linarith
  refine And.intro hcard8 (And.intro hstruck_le2 (And.intro hge6 ?_))
  intro r hr T h2 h3 h5 h_hit
  have hnot_mem : Not (Membership.mem (omcUpperSqStruckLanes E) r) :=
    (Finset.mem_sdiff.mp hr).2
  cases omc_upper_pseudosquare_confined_to_two_mod30_lanes E T h2 h3 h5 with
  | inl h11 =>
    apply hnot_mem
    unfold omcUpperSqStruckLanes
    rw [Finset.mem_insert]
    exact Or.inl (h_hit.symm.trans h11)
  | inr h29 =>
    apply hnot_mem
    unfold omcUpperSqStruckLanes
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (h_hit.symm.trans h29)

/-- Exact `3-ven` Total Square-Absorption Law on `E % 6 = 4`:
    Whenever `E % 6 = 4` (`E % 30` in `{4, 10, 16, 22, 28}`), EVERY rough upper PseudoSquare `T^2`
    (`gcd(T, 6) = 1`) reflects under `signedOMCComplement E (T^2)` directly into `3-vens` (`% 3 = 0`),
    leaving ALL `8 / 8` Mod-30 wheel lanes 100% square-free. -/
theorem omc_upper_pseudosquare_absorbed_by_threevens_of_mod6_eq_four
    (E : Int) (hE : E % 6 = 4) (T : Nat)
    (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) :
    signedOMCComplement E ((T * T : Nat) : Int) % 3 = 0 := by
  unfold signedOMCComplement
  have hE_div : 6 * (E / 6) + E % 6 = E := Int.mul_ediv_add_emod E 6
  rw [hE] at hE_div
  have hT_mod6 := neg_rough_pseudosquare_mod_six_eq_five T h2 h3
  have hT_div : 6 * ((-((T * T : Nat) : Int)) / 6) + (-((T * T : Nat) : Int)) % 6 =
      -((T * T : Nat) : Int) := Int.mul_ediv_add_emod (-((T * T : Nat) : Int)) 6
  rw [hT_mod6] at hT_div
  have h_mult3 : E - ((T * T : Nat) : Int) =
      (2 * (E / 6) + 2 * ((-((T * T : Nat) : Int)) / 6) + 3) * 3 := by linarith
  rw [h_mult3, Int.mul_emod_left]

/-- Exact `5-ven` Half-Lane Absorption Law on `E % 5 in {1, 4}`:
    - If `E % 5 = 1`, `(E + 29) % 5 = 0` (`5-ven` absorbed).
    - If `E % 5 = 4`, `(E + 11) % 5 = 0` (`5-ven` absorbed). -/
theorem omc_struck_lane_absorbed_by_fivevens (E : Int) :
    (E % 5 = 1 -> (E + 29) % 5 = 0) /\
    (E % 5 = 4 -> (E + 11) % 5 = 0) := by
  have hE_div : 5 * (E / 5) + E % 5 = E := Int.mul_ediv_add_emod E 5
  apply And.intro
  . intro h1
    rw [h1] at hE_div
    have h_rw : E + 29 = (E / 5 + 6) * 5 := by linarith
    rw [h_rw, Int.mul_emod_left]
  . intro h4
    rw [h4] at hE_div
    have h_rw : E + 11 = (E / 5 + 3) * 5 := by linarith
    rw [h_rw, Int.mul_emod_left]

/-- Exact `8 / 8` Mod-30 Wheel Square-Immunity Cardinality Corollary on `E % 6 = 4`:
    Because both struck lanes `(E + 11) % 30` and `(E + 29) % 30` are divisible by `3`,
    `omcUpperSqStruckLanes E` is disjoint from `mod30WheelLanes`, leaving all `8` wheel lanes immune. -/
theorem mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four (E : Int) (hE : E % 6 = 4) :
    (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card = 8 := by
  have hE_div : 6 * (E / 6) + E % 6 = E := Int.mul_ediv_add_emod E 6
  rw [hE] at hE_div
  have h11_mod3 : ((E + 11) % 30) % 3 = 0 := by
    have hd30 : 30 * ((E + 11) / 30) + (E + 11) % 30 = E + 11 := Int.mul_ediv_add_emod (E + 11) 30
    have h_rw : (E + 11) % 30 = (2 * (E / 6) + 5 - 10 * ((E + 11) / 30)) * 3 := by linarith
    rw [h_rw, Int.mul_emod_left]
  have h29_mod3 : ((E + 29) % 30) % 3 = 0 := by
    have hd30 : 30 * ((E + 29) / 30) + (E + 29) % 30 = E + 29 := Int.mul_ediv_add_emod (E + 29) 30
    have h_rw : (E + 29) % 30 = (2 * (E / 6) + 11 - 10 * ((E + 29) / 30)) * 3 := by linarith
    rw [h_rw, Int.mul_emod_left]
  have hdisj : Disjoint mod30WheelLanes (omcUpperSqStruckLanes E) := by
    rw [Finset.disjoint_left]
    intro r hr_w hr_s
    have hr_mod3_ne : Ne (r % 3) 0 := by
      unfold mod30WheelLanes at hr_w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_w
      rcases hr_w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    unfold omcUpperSqStruckLanes at hr_s
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_s
    cases hr_s with
    | inl h11 => rw [h11] at hr_mod3_ne; exact hr_mod3_ne h11_mod3
    | inr h29 => rw [h29] at hr_mod3_ne; exact hr_mod3_ne h29_mod3
  rw [Finset.sdiff_eq_self_of_disjoint hdisj]
  exact (mod30_wheel_at_least_six_sqa_immune_lanes E).1

end

#print axioms pos_six_k_add_five_not_sq
#print axioms neg_rough_pseudosquare_mod_six_eq_five
#print axioms omc_upper_pseudosquare_confined_to_two_mod30_lanes
#print axioms mod30_wheel_at_least_six_sqa_immune_lanes
#print axioms omc_upper_pseudosquare_absorbed_by_threevens_of_mod6_eq_four
#print axioms omc_struck_lane_absorbed_by_fivevens
#print axioms mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four

end ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
