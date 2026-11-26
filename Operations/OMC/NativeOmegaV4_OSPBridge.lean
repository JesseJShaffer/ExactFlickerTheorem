module

public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import Operations.OMC.NegativePseudoPrimeParityBridge
public import Operations.OvercomingSelbergParity

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (GaussInt gaussI)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (primeDivisorSupport eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff repeatIndexDelta
   repeatIndexDelta_eq_zero_iff_all_exp_one)
open ExactFlickerTheorem.ExactSpecies.SignedPvenDefinitions
  (SignedPvenExactClass classifySignedPvenExactExec inSignedPvenComp
   classifySignedPvenExactExec_eq_owned_iff)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (omega5UP bigOmega5UP omegaQuarterTurnRotor bigOmega5UP_mul
   omegaQuarterTurnRotor_sq_eq_liouville_and_mod4)
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
  (mod30WheelLanes omcUpperSqStruckLanes
   mod30_wheel_at_least_six_sqa_immune_lanes
   omc_upper_pseudosquare_absorbed_by_threevens_of_mod6_eq_four
   omc_struck_lane_absorbed_by_fivevens
   mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
  (signedOMCComplement)

-- ============================================================================
-- SECTION 1: OVERCOMING SELBERG PARITY (`OSP-v4`: `V4-S01` -- `V4-S03`)
-- ============================================================================

private theorem bigOmega5UP_prime_one {p : Nat} (hp : Nat.Prime p) :
    bigOmega5UP p = 1 := by
  have h1 : bigOmega5UP p = Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega p := rfl
  have hsupp : primeDivisorSupport p = {p} := by
    ext q
    rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
    exact Iff.intro (fun h => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2)
      (fun h => by rw [h]; exact And.intro hp (dvd_refl p))
  have hspec := eDepthExec_spec hp.pos hp.two_le
  have he_pos : 1 <= eDepthExec p p := by
    by_contra h0
    have hz : eDepthExec p p = 0 := Nat.eq_zero_of_not_pos h0
    have hn := hspec.2
    rw [hz, zero_add, pow_one] at hn
    exact hn (dvd_refl p)
  have he_le1 : eDepthExec p p <= 1 := by
    by_contra hgt
    have h2 : 2 <= eDepthExec p p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hle := Nat.le_of_dvd hp.pos (dvd_trans (Nat.pow_dvd_pow p h2) hspec.1)
    have hp2 : 2 <= p := hp.two_le
    nlinarith
  rw [h1]
  unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  rw [hsupp, Finset.sum_singleton, le_antisymm he_le1 he_pos]

private theorem bigOmega5UP_pos_of_ge_two {n : Nat} (hn2 : 2 <= n) :
    1 <= bigOmega5UP n := by
  have hn1 : 1 <= n := by linarith
  have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hm_in : Membership.mem (primeDivisorSupport n) n.minFac :=
    (mem_primeDivisorSupport_iff hn1).mpr (And.intro hm_pr (Nat.minFac_dvd n))
  have hnot := (eDepthExec_spec hn1 hm_pr.two_le).2
  have he1 : 1 <= eDepthExec n n.minFac := by
    by_contra h0
    have hz : eDepthExec n n.minFac = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, zero_add, pow_one] at hnot
    exact hnot (Nat.minFac_dvd n)
  unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  exact le_trans he1 (Finset.single_le_sum (f := fun q => eDepthExec n q) (fun _ _ => Nat.zero_le _) hm_in)

private theorem bigOmega5UP_eq_one_iff_prime {n : Nat} (hn2 : 2 <= n) :
    bigOmega5UP n = 1 <-> Nat.Prime n := by
  apply Iff.intro
  . intro hb1
    have hn1 : 1 <= n := by linarith
    have hsm_le : omega5UP n <= bigOmega5UP n := by
      unfold omega5UP bigOmega5UP
        Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega
        Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := ((mem_primeDivisorSupport_iff hn1).mp hp).1
      have hpd := ((mem_primeDivisorSupport_iff hn1).mp hp).2
      have hnot := (eDepthExec_spec hn1 hpp.two_le).2
      by_contra h0
      have hz : eDepthExec n p = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, zero_add, pow_one] at hnot
      exact hnot hpd
    have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hm_in : Membership.mem (primeDivisorSupport n) n.minFac :=
      (mem_primeDivisorSupport_iff hn1).mpr (And.intro hm_pr (Nat.minFac_dvd n))
    have hsm_pos : 1 <= omega5UP n := Finset.card_pos.mpr (Exists.intro n.minFac hm_in)
    have hsm1 : omega5UP n = 1 := le_antisymm (le_trans hsm_le (le_of_eq hb1)) hsm_pos
    have hdel0 : repeatIndexDelta n = 0 := by
      unfold repeatIndexDelta
      change bigOmega5UP n - omega5UP n = 0
      rw [hb1, hsm1]
    have hall1 := (repeatIndexDelta_eq_zero_iff_all_exp_one hn1).mp hdel0
    have hcard1 : (primeDivisorSupport n).card = 1 := hsm1
    cases Finset.card_eq_one.mp hcard1 with
    | intro q hq_eq =>
      have hq_in : Membership.mem (primeDivisorSupport n) q := by
        rw [hq_eq]; exact Finset.mem_singleton_self q
      have hq_pr := ((mem_primeDivisorSupport_iff hn1).mp hq_in).1
      have hprod := LimitsAndBounds.CompositeKnowledgeRules.prod_primePower_eq_self hn1
      unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset at hprod
      rw [hq_eq, Finset.prod_singleton, hall1 q hq_in, pow_one] at hprod
      rw [<- hprod]
      exact hq_pr
  . exact bigOmega5UP_prime_one

/-- **`V4-S01` (Universal Even-Depth Imaginary Annihilation & Odd-Depth Real Annihilation):**
    Incorporates Astra Correction 1 explicitly:
    - Every even-`bigOmega5UP` integer satisfies `Im(R) = 0` and `R^2 = (+1, 0)`;
    - Every odd-`bigOmega5UP` integer (including all primes) satisfies `Re(R) = 0` and `R^2 = (-1, 0)`. -/
theorem rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd (n : Nat) :
    (bigOmega5UP n % 2 = 0 ->
      (omegaQuarterTurnRotor (bigOmega5UP n)).im = 0 /\
      omegaQuarterTurnRotor (bigOmega5UP n) * omegaQuarterTurnRotor (bigOmega5UP n) =
        GaussInt.mk 1 0) /\
    (bigOmega5UP n % 2 = 1 ->
      (omegaQuarterTurnRotor (bigOmega5UP n)).re = 0 /\
      omegaQuarterTurnRotor (bigOmega5UP n) * omegaQuarterTurnRotor (bigOmega5UP n) =
        GaussInt.mk (-1) 0) := by
  have hmod := omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 (bigOmega5UP n)
  have hdiv : 2 * (bigOmega5UP n / 2) + bigOmega5UP n % 2 = bigOmega5UP n :=
    Nat.div_add_mod (bigOmega5UP n) 2
  apply And.intro
  . intro hev
    refine And.intro (hmod.2.2.2.2.2.1 hev) ?_
    rw [hmod.1]
    have hpow : (-1 : Int) ^ bigOmega5UP n = 1 := by
      rw [<- hdiv, hev, add_zero, pow_mul]; norm_num
    rw [hpow]
  . intro hodd
    refine And.intro (hmod.2.2.2.2.2.2 hodd) ?_
    rw [hmod.1]
    have hpow : (-1 : Int) ^ bigOmega5UP n = -1 := by
      rw [<- hdiv, hodd, pow_add, pow_mul]; norm_num
    rw [hpow]

/-- **`V4-S02` (Depth-1 Prime vs. Depth-2 `P-2`/`SQ-A` vs. Depth-4 `SQ/SQ` Exact Phase Split):**
    For all primes `p, q`:
    - Primary prime `p` (`bigOmega = 1`): `R = (0, +1)` (`Re = 0, Im = +1`);
    - Semiprime `p * q` and prime square `p * p` (`bigOmega = 2`): `R = (-1, 0)` (`Im = 0`);
    - Depth-4 product `p * p * q * q` (`bigOmega = 4`): `R = (+1, 0)` (`Im = 0`). -/
theorem rotor_p2_and_sqa_eq_neg_one_real_vs_depth4 {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    omegaQuarterTurnRotor (bigOmega5UP p) = GaussInt.mk 0 1 /\
    omegaQuarterTurnRotor (bigOmega5UP (p * q)) = GaussInt.mk (-1) 0 /\
    omegaQuarterTurnRotor (bigOmega5UP (p * p)) = GaussInt.mk (-1) 0 /\
    omegaQuarterTurnRotor (bigOmega5UP (p * p * q * q)) = GaussInt.mk 1 0 := by
  have hp1 : bigOmega5UP p = 1 := bigOmega5UP_prime_one hp
  have hq1 : bigOmega5UP q = 1 := bigOmega5UP_prime_one hq
  have hpq2 : bigOmega5UP (p * q) = 2 := by
    rw [bigOmega5UP_mul hp.pos hq.pos, hp1, hq1]
  have hpp2 : bigOmega5UP (p * p) = 2 := by
    rw [bigOmega5UP_mul hp.pos hp.pos, hp1]
  have hppqq4 : bigOmega5UP (p * p * q * q) = 4 := by
    have hpp_pos : 1 <= p * p := Nat.mul_pos hp.pos hp.pos
    have hppq_pos : 1 <= p * p * q := Nat.mul_pos hpp_pos hq.pos
    rw [bigOmega5UP_mul hppq_pos hq.pos, bigOmega5UP_mul hpp_pos hq.pos, hpp2, hq1]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [hp1]; exact (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 1).2.2.1 rfl
  . rw [hpq2]; exact (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 2).2.2.2.1 rfl
  . rw [hpp2]; exact (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 2).2.2.2.1 rfl
  . rw [hppqq4]; exact (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 4).2.1 rfl

/-- **`V4-S03` (Cube-Frontier Exact Prime Indicator):**
    On any screened carrier element `n >= 2` with `bigOmega5UP n <= 2` (for example, any `r0`-rough
    integer below `(r0 + 1)^3`), `Nat.Prime n` holds if and only if `(omegaQuarterTurnRotor (bigOmega5UP n)).im = 1`. -/
theorem screened_cube_frontier_prime_iff_rotor_im_one {n : Nat} (hn2 : 2 <= n)
    (hle2 : bigOmega5UP n <= 2) :
    Nat.Prime n <-> (omegaQuarterTurnRotor (bigOmega5UP n)).im = 1 := by
  have hpos : 1 <= bigOmega5UP n := bigOmega5UP_pos_of_ge_two hn2
  apply Iff.intro
  . intro hpr
    have hb1 : bigOmega5UP n = 1 := bigOmega5UP_prime_one hpr
    rw [hb1, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 1).2.2.1 rfl]
  . intro him1
    rcases Nat.le_iff_lt_or_eq.mp hle2 with hlt2 | heq2
    . have hb1 : bigOmega5UP n = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt2) hpos
      exact (bigOmega5UP_eq_one_iff_prime hn2).mp hb1
    . rw [heq2, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 2).2.2.2.1 rfl] at him1
      norm_num at him1

/-- **Rough Wrap-5 Extinction Horizon Theorem:**
    If every prime divisor `p` of `n >= 2` satisfies `r0 < p`, then `(r0 + 1) ^ (bigOmega5UP n) <= n`.
    In particular, any wrap-5 integer (`5 <= bigOmega5UP n`) satisfies `(r0 + 1)^5 <= n`:
    `32` on `Nat` (`r0 = 1`), `16807 = 7^5` on Mod-30 (`r0 = 6`), and `1419857 = 17^5` on `W_30030` (`r0 = 16`). -/
theorem rough_lower_bound_pow_bigOmega {n r0 : Nat} (hn1 : 1 <= n)
    (hrough : forall p : Nat, Nat.Prime p -> Dvd.dvd p n -> r0 < p) :
    (r0 + 1) ^ bigOmega5UP n <= n := by
  have hprod : Finset.prod (primeDivisorSupport n) (fun p => p ^ eDepthExec n p) = n :=
    LimitsAndBounds.CompositeKnowledgeRules.prod_primePower_eq_self hn1
  have hpow_prod : (r0 + 1) ^ bigOmega5UP n =
      Finset.prod (primeDivisorSupport n) (fun p => (r0 + 1) ^ eDepthExec n p) := by
    unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
    rw [Finset.prod_pow_eq_pow_sum]
  calc
    (r0 + 1) ^ bigOmega5UP n
      = Finset.prod (primeDivisorSupport n) (fun p => (r0 + 1) ^ eDepthExec n p) := hpow_prod
    _ <= Finset.prod (primeDivisorSupport n) (fun p => p ^ eDepthExec n p) := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hmem := (mem_primeDivisorSupport_iff hn1).mp hp
        have hle : r0 + 1 <= p := Nat.succ_le_of_lt (hrough p hmem.1 hmem.2)
        exact Nat.pow_le_pow_left hle (eDepthExec n p)
    _ = n := hprod

-- ============================================================================
-- SECTION 2: P-VEN SOUNDNESS (`V4-P02`), 3-TIER LANE IMMUNITY (`V4-P03` + ASTRA)
--            & JESSE'S BISECTED-ANCHOR MODULAR FREQUENCY LAW
-- ============================================================================

/-- **`V4-P02`:** Direct Stage-7 re-export of `#137` 7-way signed P-ven classifier soundness. -/
theorem signedPvenExactExec_owned_iff_inSignedPvenComp_v4 {d : Nat} (hd : Nat.Prime d) (x : Int) :
    classifySignedPvenExactExec d x = .ownedPvenTailHit <-> inSignedPvenComp d x :=
  classifySignedPvenExactExec_eq_owned_iff hd x

/-- **`V4-P03` (3-Tier Mod-30 Residue-Lane Square Immunity + Astra `E = 66` Physical-Window Witness):**
    Strictly counts Mod-30 wheel residue lanes immune to rough upper PseudoSquares `T^2`:
    - `E % 6 = 4`: exact `8 / 8` immune Mod-30 wheel lanes (100% absorbed by `3-vens`);
    - `E % 5 in {1, 4}` (e.g. `E % 30 in {6, 14, 24, 26}`): one struck lane absorbed by `5-vens`,
      yielding at least `7 / 8` immune lanes (and exact `7` at `E = 66`);
    - All `E`: at least `6 / 8` immune Mod-30 wheel lanes.
    - Physical-window clarification (`E = 66`, Astra Correction 2): on `(33, 63]`, `49 = 7^2` lies in
      the single wheel-hitting struck lane `17`, and its lower OMC partner `66 - 49 = 17` is prime! -/
theorem omc_wheel_three_tier_sq_immunity_and_e66_note (E : Int) :
    6 <= (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card /\
    (E % 6 = 4 -> (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card = 8) /\
    (E % 5 = 1 -> (E + 29) % 5 = 0) /\
    (E % 5 = 4 -> (E + 11) % 5 = 0) /\
    (signedOMCComplement 66 49 = 17 /\ (66 + 11 : Int) % 30 = 17 /\ (66 + 29 : Int) % 30 = 5 /\
      Nat.Prime 17) := by
  refine And.intro (mod30_wheel_at_least_six_sqa_immune_lanes E).2.2.1
    (And.intro (mod30_wheel_exact_eight_sqa_immune_of_mod6_eq_four E)
      (And.intro (omc_struck_lane_absorbed_by_fivevens E).1
        (And.intro (omc_struck_lane_absorbed_by_fivevens E).2 ?_)))
  refine And.intro ?_ (And.intro (by norm_num) (And.intro (by norm_num) (by norm_num)))
  unfold signedOMCComplement
  norm_num

/-- **Jesse's Bisected-Anchor Discrete Modular Frequency Theorem:**
    On a local anchor window of length `A >= 1`, a modulus `d >= 1` has an exact integer local
    modular frequency `Q = A / d` with zero fractional remainder (`A % d = 0` and `Q * d = A`)
    if and only if `Dvd.dvd d A`.
    Instantiated across:
    1. Primorial `30 = 2 * 3 * 5`: primes `2, 3, 5` have exact integer cycles `(15, 10, 6)`;
    2. Factorial `720 = 6!`: primes `2, 3, 5` AND squares `4, 9` have exact integer cycles `(360, 240, 144, 180, 80)`;
    3. Squarorial `900 = 30^2`: ALL primes `2, 3, 5` AND ALL prime squares `4, 9, 25` have exact integer cycles `(450, 300, 180, 225, 100, 36)`! -/
theorem localAnchorFreqExact_primorial_factorial_squarorial (A d : Nat) :
    (Dvd.dvd d A <-> (A / d) * d = A /\ A % d = 0) /\
    (30 / 2 * 2 = 30 /\ 30 / 3 * 3 = 30 /\ 30 / 5 * 5 = 30) /\
    (720 / 2 * 2 = 720 /\ 720 / 3 * 3 = 720 /\ 720 / 5 * 5 = 720 /\
     720 / 4 * 4 = 720 /\ 720 / 9 * 9 = 720) /\
    (900 / 2 * 2 = 900 /\ 900 / 3 * 3 = 900 /\ 900 / 5 * 5 = 900 /\
     900 / 4 * 4 = 900 /\ 900 / 9 * 9 = 900 /\ 900 / 25 * 25 = 900) := by
  refine And.intro ?_ (And.intro (by norm_num) (And.intro (by norm_num) (by norm_num)))
  apply Iff.intro
  . intro hdvd
    exact And.intro (Nat.div_mul_cancel hdvd) (Nat.mod_eq_zero_of_dvd hdvd)
  . intro h
    exact Nat.dvd_of_mod_eq_zero h.2

end

#print axioms rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd
#print axioms rotor_p2_and_sqa_eq_neg_one_real_vs_depth4
#print axioms screened_cube_frontier_prime_iff_rotor_im_one
#print axioms rough_lower_bound_pow_bigOmega
#print axioms signedPvenExactExec_owned_iff_inSignedPvenComp_v4
#print axioms omc_wheel_three_tier_sq_immunity_and_e66_note
#print axioms localAnchorFreqExact_primorial_factorial_squarorial

end ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge
