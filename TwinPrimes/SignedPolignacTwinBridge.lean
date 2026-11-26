module

public import Topologies.SignedModularSignatures
public import ExactSpecies.SignedPvenDefinitions
public import Operations.OMC.SignedPvenFTDMBridge
public import Operations.OMC.NegativePseudoPrimeParityBridge
public import TwinPrimes.TwinLowerRailSquareImmunityWeld

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.SignedModularSignatures
  (signedQRSignatureOf reconstruct_signedQRSignatureOf signedQRSignatureOf_rem_lt)
open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
  (neg_coprime_thirty_sq_mod_30_and_120)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
  (signedOMCComplement)
open ExactFlickerTheorem.Operations.OMC.SignedPvenFTDMBridge
  (signed_omc_sync_iff_dvd_target)
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
  (mod30WheelLanes)

-- ============================================================================
-- SECTION 1: MASTER SIGNED OMC PRIME-SEED TARGET RELATION & `!0` TRICHOTOMY
-- ============================================================================

/-- Unified Signed OMC Target Pair (`GUARD-24` & `GUARD-44` Compliant):
    `p_1` is a positive prime and `signedOMCComplement E (p_1 : Int) = E - p_1` is a signed
    prime seed (`|E - p_1|` prime), preserving its full `SignedQRSignature` quotient.
    - Pre-`!0` branch (`p_1 < E`): classical Binary Goldbach (`E = p_1 + p_2`, `p_2 > 0`).
    - Post-`!0` branch (`E < p_1`): Polignac prime difference (`E = p_1 - p_2`, Twin Primes at `E = 2`). -/
def IsSignedOMCTargetPair (E : Int) (p_1 : Nat) : Prop :=
  Nat.Prime p_1 /\ Nat.Prime (signedOMCComplement E (p_1 : Int)).natAbs

/-- The at-most-2 Mod-30 residue lanes reachable by primary primes `p_1 = E + T^2` when their
    post-`!0` OMC complement `E - p_1 = -T^2 = (iT)^2` is a 30-rough Negative PseudoPrime
    (exact `!0` mirror of `#140`'s pre-`!0` `{(E + 11) % 30, (E + 29) % 30}` law). -/
def postBangZeroNegSqStruckLanes (E : Int) : Finset Int :=
  {(E + 1) % 30, (E + 19) % 30}

/-- **Strict `!0` Horizon Trichotomy & Sign-Pinned Branch Separation (`Stage 8` vs `Stage 9`):**
    For every `IsSignedOMCTargetPair E p_1` and every modulus `W >= 1`:
    1. `p_1 != E` (the `!0` absorber `0` is never a prime seed);
    2. Either the **Pre-`!0` Positive Branch** holds:
       `(p_1 : Int) < E`, `0 < signedOMCComplement E (p_1 : Int)`,
       `0 <= (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient`,
       and `exists p_2 : Nat, Nat.Prime p_2 /\ 0 < p_2 /\ E = (p_1 : Int) + (p_2 : Int)`;
    3. Or the **Post-`!0` Negative Branch** holds:
       `E < (p_1 : Int)`, `signedOMCComplement E (p_1 : Int) < 0`,
       `(signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient < 0`,
       and `exists p_2 : Nat, Nat.Prime p_2 /\ 0 < p_2 /\ E = (p_1 : Int) - (p_2 : Int)`
       (which at `E = 2` is identically the Twin Prime pair `p_1 = p_2 + 2`). -/
theorem signedOMCTargetPair_trichotomy_across_bangZero (E : Int) (p_1 W : Nat)
    (hW : 1 <= W) (hpair : IsSignedOMCTargetPair E p_1) :
    Ne (p_1 : Int) E /\
    (((p_1 : Int) < E /\
      0 < signedOMCComplement E (p_1 : Int) /\
      0 <= (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient /\
      Exists (fun p_2 : Nat => Nat.Prime p_2 /\ 0 < p_2 /\ E = (p_1 : Int) + (p_2 : Int))) \/
     (E < (p_1 : Int) /\
      signedOMCComplement E (p_1 : Int) < 0 /\
      (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient < 0 /\
      Exists (fun p_2 : Nat => Nat.Prime p_2 /\ 0 < p_2 /\ E = (p_1 : Int) - (p_2 : Int)))) := by
  have hW_pos : 0 < W := lt_of_lt_of_le Nat.zero_lt_one hW
  have hne : Ne (p_1 : Int) E := by
    intro heq
    have hcomp0 : signedOMCComplement E (p_1 : Int) = 0 := by
      unfold signedOMCComplement; linarith
    have hpr := hpair.2
    rw [hcomp0] at hpr
    exact Nat.not_prime_zero hpr
  refine And.intro hne ?_
  have hrec := reconstruct_signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W hW_pos
  have hrem_lt := signedQRSignatureOf_rem_lt (signedOMCComplement E (p_1 : Int)) W hW_pos
  rcases lt_trichotomy (p_1 : Int) E with hlt | heq | hgt
  . left
    have hpos : 0 < signedOMCComplement E (p_1 : Int) := by
      unfold signedOMCComplement; linarith
    have hq_nn : 0 <= (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient := by
      have hW_int : (0 : Int) < (W : Int) := Int.natCast_pos.mpr hW_pos
      have hrem_lt_int : ((signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).remainder : Int) < (W : Int) :=
        Int.ofNat_lt.mpr hrem_lt
      unfold Topologies.SignedModularSignatures.reconstructSignedCoord at hrec
      by_contra hq_neg
      have hq_le : (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient <= -1 := by
        have hlt0 : (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient < 0 := lt_of_not_ge hq_neg
        exact Int.le_sub_one_of_lt hlt0
      have hmul : (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient * (W : Int) <= -(W : Int) := by
        nlinarith
      linarith
    let p_2 : Nat := (signedOMCComplement E (p_1 : Int)).natAbs
    have hp2_pr : Nat.Prime p_2 := hpair.2
    have hp2_pos : 0 < p_2 := hp2_pr.pos
    have hp2_int : (p_2 : Int) = signedOMCComplement E (p_1 : Int) := Int.natAbs_of_nonneg (le_of_lt hpos)
    have hsum : E = (p_1 : Int) + (p_2 : Int) := by
      rw [hp2_int]; unfold signedOMCComplement; ring
    exact And.intro hlt (And.intro hpos (And.intro hq_nn (Exists.intro p_2 (And.intro hp2_pr (And.intro hp2_pos hsum)))))
  . exact False.elim (hne heq)
  . right
    have hneg : signedOMCComplement E (p_1 : Int) < 0 := by
      unfold signedOMCComplement; linarith
    have hq_neg : (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient < 0 := by
      have hW_int : (0 : Int) < (W : Int) := Int.natCast_pos.mpr hW_pos
      have hrem_nn : (0 : Int) <= ((signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).remainder : Int) :=
        Int.natCast_nonneg _
      unfold Topologies.SignedModularSignatures.reconstructSignedCoord at hrec
      by_contra hq_nn
      have hq_ge0 : 0 <= (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient := le_of_not_gt hq_nn
      have hmul : 0 <= (signedQRSignatureOf (signedOMCComplement E (p_1 : Int)) W).quotient * (W : Int) :=
        mul_nonneg hq_ge0 (le_of_lt hW_int)
      linarith
    let p_2 : Nat := (signedOMCComplement E (p_1 : Int)).natAbs
    have hp2_pr : Nat.Prime p_2 := hpair.2
    have hp2_pos : 0 < p_2 := hp2_pr.pos
    have hp2_int : (p_2 : Int) = -(signedOMCComplement E (p_1 : Int)) := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
    have hdiff : E = (p_1 : Int) - (p_2 : Int) := by
      rw [hp2_int]; unfold signedOMCComplement; ring
    exact And.intro hgt (And.intro hneg (And.intro hq_neg (Exists.intro p_2 (And.intro hp2_pr (And.intro hp2_pos hdiff)))))

/-- Twin-Prime Specialization at `E = 2`: every post-`!0` `IsSignedOMCTargetPair 2 p_1` with `2 < p_1`
    yields an exact Twin Prime pair `(p_2, p_2 + 2)` with `p_1 = p_2 + 2`. -/
theorem signedOMCTargetPair_two_postBangZero_eq_twinPrime (p_1 : Nat)
    (hgt : (2 : Int) < (p_1 : Int)) (hpair : IsSignedOMCTargetPair 2 p_1) :
    Exists (fun p_2 : Nat => Nat.Prime p_2 /\ Nat.Prime (p_2 + 2) /\ p_1 = p_2 + 2) := by
  have htri := (signedOMCTargetPair_trichotomy_across_bangZero 2 p_1 1 le_rfl hpair).2
  cases htri with
  | inl hpre => linarith [hpre.1]
  | inr hpost =>
    rcases hpost.2.2.2 with ⟨p_2, hp2_pr, _, hdiff⟩
    have hp1_eq : p_1 = p_2 + 2 := by
      have hInt : (p_1 : Int) = ((p_2 + 2 : Nat) : Int) := by push_cast; linarith
      exact Int.ofNat.inj hInt
    exact Exists.intro p_2 (And.intro hp2_pr (And.intro (hp1_eq ▸ hpair.1) hp1_eq))

-- ============================================================================
-- SECTION 2: POST-`!0` NEGATIVE PSEUDOPRIME 2-LANE MIRROR & 8/8 TWIN IMMUNITY
-- ============================================================================

/-- **Post-`!0` Negative PseudoPrime 2-Lane Mirror Law:**
    Whenever `E - p_1 = -T^2 = (iT)^2` with `gcd(T, 30) = 1`, the primary prime `p_1 = E + T^2`
    is confined strictly to the two mirrored Mod-30 lanes `{(E + 1) % 30, (E + 19) % 30}`
    (the exact `!0` mirror of `#140`'s pre-`!0` `{(E + 11) % 30, (E + 29) % 30}` law). -/
theorem postBangZero_neg_pseudoprime_mod30_struck_lanes (E : Int) (p_1 T : Nat)
    (h2 : Ne (T % 2) 0) (h3 : Ne (T % 3) 0) (h5 : Ne (T % 5) 0)
    (hhit : signedOMCComplement E (p_1 : Int) = -((T * T : Nat) : Int)) :
    (p_1 : Int) % 30 = (E + 1) % 30 \/ (p_1 : Int) % 30 = (E + 19) % 30 := by
  unfold signedOMCComplement at hhit
  have hp1_eq : (p_1 : Int) = E + ((T * T : Nat) : Int) := by linarith
  have hneg := (neg_coprime_thirty_sq_mod_30_and_120 h2 h3 h5).1
  have h_div : 30 * ((-((T * T : Nat) : Int)) / 30) + (-((T * T : Nat) : Int)) % 30 =
      -((T * T : Nat) : Int) := Int.mul_ediv_add_emod (-((T * T : Nat) : Int)) 30
  cases hneg with
  | inl h11 =>
    rw [h11] at h_div
    have h_rw : (p_1 : Int) = (E + 19) + (-((-((T * T : Nat) : Int)) / 30) - 1) * 30 := by linarith
    rw [h_rw, Int.add_mul_emod_self_right]
    exact Or.inr rfl
  | inr h29 =>
    rw [h29] at h_div
    have h_rw : (p_1 : Int) = (E + 1) + (-((-((T * T : Nat) : Int)) / 30) - 1) * 30 := by linarith
    rw [h_rw, Int.add_mul_emod_self_right]
    exact Or.inl rfl

/-- **Post-`!0` Exact `8 / 8` Mod-30 Wheel Negative-PseudoPrime Square Immunity on `E % 6 = 2`:**
    Whenever `E % 6 = 2` (`E % 30` in `{2, 8, 14, 20, 26}` — including **`E = 2` Twin Primes**!),
    BOTH `(E + 1) % 30` and `(E + 19) % 30` are divisible by `3` (`3-ven` absorbed!), so:
    1. `postBangZeroNegSqStruckLanes E` is disjoint from `mod30WheelLanes`;
    2. All `8 / 8` Mod-30 coprime wheel lanes are 100% immune (`card = 8`);
    3. NO primary prime `p_1` on `mod30WheelLanes` can EVER satisfy `E - p_1 = -T^2` for any
       30-rough `T` (in particular, at `E = 2`, 30-rough Twin Prime candidates suffer ZERO
       Negative PseudoPrime pure-square obstructions!). -/
theorem postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two
    (E : Int) (hE : E % 6 = 2) :
    ((E + 1) % 30) % 3 = 0 /\
    ((E + 19) % 30) % 3 = 0 /\
    (sdiff mod30WheelLanes (postBangZeroNegSqStruckLanes E)).card = 8 /\
    (forall (p_1 T : Nat), Membership.mem mod30WheelLanes ((p_1 : Int) % 30) ->
      Ne (T % 2) 0 -> Ne (T % 3) 0 -> Ne (T % 5) 0 ->
      Ne (signedOMCComplement E (p_1 : Int)) (-((T * T : Nat) : Int))) := by
  have hE_div : 6 * (E / 6) + E % 6 = E := Int.mul_ediv_add_emod E 6
  rw [hE] at hE_div
  have h1_mod3 : ((E + 1) % 30) % 3 = 0 := by
    have hd30 : 30 * ((E + 1) / 30) + (E + 1) % 30 = E + 1 := Int.mul_ediv_add_emod (E + 1) 30
    have h_rw : (E + 1) % 30 = (2 * (E / 6) + 1 - 10 * ((E + 1) / 30)) * 3 := by linarith
    rw [h_rw, Int.mul_emod_left]
  have h19_mod3 : ((E + 19) % 30) % 3 = 0 := by
    have hd30 : 30 * ((E + 19) / 30) + (E + 19) % 30 = E + 19 := Int.mul_ediv_add_emod (E + 19) 30
    have h_rw : (E + 19) % 30 = (2 * (E / 6) + 7 - 10 * ((E + 19) / 30)) * 3 := by linarith
    rw [h_rw, Int.mul_emod_left]
  have hwheel_not_mod3 : forall r : Int, Membership.mem mod30WheelLanes r -> Ne (r % 3) 0 := by
    intro r hr
    unfold mod30WheelLanes at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hdisj : Disjoint mod30WheelLanes (postBangZeroNegSqStruckLanes E) := by
    rw [Finset.disjoint_left]
    intro r hr_w hr_s
    unfold postBangZeroNegSqStruckLanes at hr_s
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_s
    rcases hr_s with rfl | rfl
    . exact hwheel_not_mod3 _ hr_w h1_mod3
    . exact hwheel_not_mod3 _ hr_w h19_mod3
  have hcard8 : (sdiff mod30WheelLanes (postBangZeroNegSqStruckLanes E)).card = 8 := by
    rw [Finset.sdiff_eq_self_of_disjoint hdisj]
    exact (Operations.OMC.NegativePseudoPrimeParityBridge.mod30_wheel_at_least_six_sqa_immune_lanes E).1
  refine And.intro h1_mod3 (And.intro h19_mod3 (And.intro hcard8 ?_))
  intro p_1 T hp_w h2 h3 h5 hhit
  cases postBangZero_neg_pseudoprime_mod30_struck_lanes E p_1 T h2 h3 h5 hhit with
  | inl h1 =>
    exact hwheel_not_mod3 ((p_1 : Int) % 30) hp_w (by rw [h1]; exact h1_mod3)
  | inr h19 =>
    exact hwheel_not_mod3 ((p_1 : Int) % 30) hp_w (by rw [h19]; exact h19_mod3)

/-- Explicit Twin-Prime (`E = 2`) Specialization + Shared Master OMC Sieve Sync/Desync Law (`#138`):
    At `E = 2`, ALL `8 / 8` Mod-30 wheel lanes are immune to 30-rough Negative PseudoPrime square
    obstructions on the post-`!0` ray, and every divisor `d | p_1` divides `2 - p_1` iff `d | 2`. -/
theorem twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync :
    (sdiff mod30WheelLanes (postBangZeroNegSqStruckLanes 2)).card = 8 /\
    (forall (p_1 T : Nat), Membership.mem mod30WheelLanes ((p_1 : Int) % 30) ->
      Ne (T % 2) 0 -> Ne (T % 3) 0 -> Ne (T % 5) 0 ->
      Ne (signedOMCComplement 2 (p_1 : Int)) (-((T * T : Nat) : Int))) /\
    (forall (p_1 d : Nat), Dvd.dvd (d : Int) (p_1 : Int) ->
      (Dvd.dvd (d : Int) (signedOMCComplement 2 (p_1 : Int)) <-> Dvd.dvd (d : Int) (2 : Int))) := by
  have h2 := postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two 2 (by norm_num)
  exact And.intro h2.2.2.1 (And.intro h2.2.2.2 (fun p_1 d hd => signed_omc_sync_iff_dvd_target 2 (p_1 : Int) d hd))

end

#print axioms signedOMCTargetPair_trichotomy_across_bangZero
#print axioms signedOMCTargetPair_two_postBangZero_eq_twinPrime
#print axioms postBangZero_neg_pseudoprime_mod30_struck_lanes
#print axioms postBangZero_eight_of_eight_wheel_sqa_immune_of_mod_six_eq_two
#print axioms twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync

end ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge
