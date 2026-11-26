import Operations.OMC.NativeOmegaV4_OSPBridge
import Goldbach.Research.PairedContinuation.SignedPvenFoldLedger
import Goldbach.Research.ForwardBitmapStepping
import Goldbach.Research.PrimorialContinuation
import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet

/-! The first composite with the prime's rotor phase has five contributions.
    The square absorber makes these five distinct on the remaining carrier. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ScreenedRotorFold

open ExactSpecies.NativeOmegaV4_QuarterTurnRotor
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
open Operations.OMC.NativeOmegaV4_OSPBridge (rough_lower_bound_pow_bigOmega)
open Topologies.Domains.ExactExponentDomains_PrimeEx
open LimitsAndBounds.GPFownershipRules (bigOmega_prime_eq_one bigOmega_eq_one_imp_prime)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (derivedGeneratorFinset)
open SignedFold (ownerBand mem_ownerBand)

theorem rotor_im_one_iff (k : Nat) : (omegaQuarterTurnRotor k).im = 1 <-> k % 4 = 1 := by
  have turn := omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 k
  constructor
  . intro flag
    have bound := Nat.mod_lt k (by norm_num : 0 < 4)
    generalize phase : k % 4 = r at bound
    interval_cases r
    . rw [turn.2.1 phase] at flag; contradiction
    . rfl
    . rw [turn.2.2.2.1 phase] at flag; contradiction
    . rw [turn.2.2.2.2.1 phase] at flag; contradiction
  . intro phase
    rw [turn.2.2.1 phase]

private theorem depth_one_of_lt_five {k : Nat} (depth : k < 5) (phase : k % 4 = 1) :
    k = 1 := by interval_cases k <;> norm_num at *

/-- The signed imaginary component already distinguishes a triple product from a prime. -/
theorem prime_iff_rotor_below_fifth_power {z n : Nat} (hn : 2 <= n)
    (rough : forall p, Nat.Prime p -> Dvd.dvd p n -> z < p) (below : n < (z+1)^5) :
    Nat.Prime n <-> (omegaQuarterTurnRotor (bigOmega5UP n)).im = 1 := by
  rw [rotor_im_one_iff]
  constructor
  . intro hp
    change bigOmega n % 4 = 1
    rw [bigOmega_prime_eq_one hp]
  . intro flag
    apply bigOmega_eq_one_imp_prime hn
    apply depth_one_of_lt_five _ flag
    by_contra! many
    exact below.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos z) many).trans
      (rough_lower_bound_pow_bigOmega (by linarith : 1 <= n) rough))

private theorem sample_depths {A n : Nat} (hA : 0 < A) (hn : 2 <= n) :
    (decodeFTDMSample A n).bigOmega = bigOmega5UP n /\
      (decodeFTDMSample A n).repeatDelta = repeatIndexDelta n := by
  have h := (decodeFTDMSample_reconstruct_and_rsc_sound hA hn).2.2.2.2.2.2.2.1
  exact And.intro h.1 h.2.2

/-- The repeat field in a full physical FTDM sample detects every prime-square divisor. -/
theorem sample_repeat_zero_iff {A n : Nat} (hA : 0 < A) (hn : 2 <= n) :
    (decodeFTDMSample A n).repeatDelta = 0 <->
      forall p, Nat.Prime p -> Not (Dvd.dvd (p^2) n) := by
  have pos : 1 <= n := by linarith
  rw [(sample_depths hA hn).2, repeatIndexDelta_eq_zero_iff_all_exp_one pos]
  constructor
  . intro allOne p hp square
    have divides := dvd_trans (dvd_pow_self p (by norm_num : Ne 2 0)) square
    have inside := (mem_primeDivisorSupport_iff pos).mpr (And.intro hp divides)
    have next := (eDepthExec_spec pos hp.two_le).2
    rw [allOne p inside] at next
    exact next square
  . intro clear p inside
    have factor := (mem_primeDivisorSupport_iff pos).mp inside
    have exactDepth := eDepthExec_spec pos factor.1.two_le
    cases d : eDepthExec n p with
    | zero =>
      have next := exactDepth.2
      rw [d, zero_add, pow_one] at next
      exact False.elim (next factor.2)
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        have two : 2 <= eDepthExec n p := by rw [d]; linarith
        exact False.elim (clear p factor.1 ((Nat.pow_dvd_pow p two).trans exactDepth.1))

private theorem distinct_depth_of_repeat_zero {n : Nat} (hn : 1 <= n) (h : repeatIndexDelta n = 0) :
    bigOmega5UP n = n.primeFactors.card := by
  have allOne := (repeatIndexDelta_eq_zero_iff_all_exp_one hn).mp h
  have support : primeDivisorSupport n = n.primeFactors := by
    ext q
    rw [mem_primeDivisorSupport_iff hn, Nat.mem_primeFactors_of_ne_zero (by linarith)]
  unfold bigOmega5UP bigOmega
  rw [Finset.sum_congr rfl allOne, Finset.sum_const, Nat.nsmul_eq_mul, mul_one, support]

/-- The cheapest eligible distinct contributors after the screened head. -/
def eligiblePrefix (z B : Nat) : Finset Nat := (derivedGeneratorFinset B).filter (fun p => z < p)

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff exists_unique_nextPrimeAboveCutoff mem_derivedGeneratorFinset_iff_prime)

/-- Growing the generator prefix to its immediate successor adds exactly one contributor. -/
theorem eligible_prefix_step {z B q : Nat} (base : z <= B) (next : IsNextPrimeAboveCutoff B q) :
    eligiblePrefix z q = insert q (eligiblePrefix z B) := by
  ext p
  simp only [eligiblePrefix, Finset.mem_filter, Finset.mem_insert, mem_derivedGeneratorFinset_iff_prime]
  constructor
  . intro h
    by_cases old : p <= B
    . exact Or.inr (And.intro (And.intro old h.1.2) h.2)
    . apply Or.inl
      apply le_antisymm h.1.1
      by_contra! interior
      exact next.2.2 p (Nat.lt_of_not_ge old) interior h.1.2
  . intro h
    cases h with
    | inl eq => rw [eq]; exact And.intro (And.intro (le_refl _) next.1) (base.trans_lt next.2.1)
    | inr h => exact And.intro (And.intro (h.1.1.trans next.2.1.le) h.1.2) h.2

private theorem exists_eligible_prefix (z k : Nat) :
    Exists (fun B => z <= B /\ (eligiblePrefix z B).card = k) := by
  induction k with
  | zero =>
    refine Exists.intro z (And.intro (le_refl _) ?_)
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p h
    have row := Finset.mem_filter.mp h
    exact row.2.not_ge (mem_derivedGeneratorFinset_iff_prime.mp row.1).1
  | succ k ih =>
    cases ih with
    | intro B selection =>
      cases (exists_unique_nextPrimeAboveCutoff B).exists with
      | intro q next =>
        refine Exists.intro q (And.intro (selection.1.trans next.2.1.le) ?_)
        have fresh : Not (Membership.mem (eligiblePrefix z B) q) := fun h =>
          next.2.1.not_ge (mem_derivedGeneratorFinset_iff_prime.mp (Finset.mem_filter.mp h).1).1
        rw [eligible_prefix_step selection.1 next, Finset.card_insert_of_notMem fresh, selection.2]

/-- Check the signed owner band, then the repeat and rotor fields of the same FTDM address. -/
abbrev screenedSample (A z n : Nat) : Prop :=
  Not (Membership.mem (ownerBand {(n : Int)} 0 z) (n : Int)) /\
    (decodeFTDMSample A n).repeatDelta = 0 /\
    (omegaQuarterTurnRotor (decodeFTDMSample A n).bigOmega).im = 1

/-- All seeds survive their own head channels. A repeated contribution is erased before
    applying the primorial bound for the first five distinct remaining contributors. -/
theorem prime_iff_screened_sample {A z B n : Nat} (hA : 0 < A) (hB : 1 <= B)
    (hn : 2 <= n) (five : (eligiblePrefix z B).card = 5)
    (below : n < (eligiblePrefix z B).prod id) :
    Nat.Prime n <-> screenedSample A z n := by
  have pos : 1 <= n := by linarith
  have depths := sample_depths hA hn
  constructor
  . intro hp
    refine And.intro (fun hit => (mem_ownerBand.mp hit).2.2.1 hp) (And.intro ?_ ?_)
    . apply (sample_repeat_zero_iff hA hn).mpr
      intro p prime square
      have unit := hp.prime.squarefree p (by simpa only [pow_two] using square)
      exact prime.ne_one (Nat.isUnit_iff.mp unit)
    . rw [depths.1, rotor_im_one_iff]
      change bigOmega n % 4 = 1
      rw [bigOmega_prime_eq_one hp]
  . intro read
    by_contra np
    have head : z < n.minFac := by
      by_contra! early
      apply read.1
      exact mem_ownerBand.mpr (And.intro (Finset.mem_singleton_self _) (And.intro hn
        (And.intro np (And.intro (Nat.minFac_pos n) early))))
    have count := distinct_depth_of_repeat_zero pos (depths.2.symm.trans read.2.1)
    have cap : bigOmega5UP n < 5 := by
      by_contra! many
      apply below.not_ge
      apply PrimorialContinuation.eligible_primorial_le_cofactor (fun p => z < p)
        hB pos n.primeFactors (fun _ h => h)
      . intro p h
        have factor := (Nat.mem_primeFactors_of_ne_zero (by linarith)).mp h
        exact head.trans_le (Nat.minFac_le_of_dvd factor.1.two_le factor.2)
      . change (eligiblePrefix z B).card <= n.primeFactors.card
        rw [five, <- count]
        exact many
    have flag := read.2.2
    rw [depths.1, rotor_im_one_iff] at flag
    exact np (bigOmega_eq_one_imp_prime hn (depth_one_of_lt_five cap flag))

private theorem prime_product_depth (S : Finset Nat) (primes : forall p, Membership.mem S p -> Nat.Prime p) :
    bigOmega5UP (S.prod id) = S.card := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert p T fresh ih =>
    have hp := primes p (Finset.mem_insert_self p T)
    have rest (q : Nat) (hq : Membership.mem T q) := primes q (Finset.mem_insert_of_mem hq)
    have pos : 0 < T.prod id := Finset.prod_pos (fun q hq => (rest q hq).pos)
    rw [Finset.prod_insert fresh, id_eq, bigOmega5UP_mul hp.pos pos,
      ih rest, Finset.card_insert_of_notMem fresh]
    change bigOmega p + T.card = T.card + 1
    rw [bigOmega_prime_eq_one hp, Nat.add_comm]

/-- At the five-prime product itself all three tests pass on a composite.
    This proves the strict endpoint is sharp for every such eligible prefix. -/
theorem composite_at_five_prime_boundary {A z B : Nat} (hA : 0 < A)
    (five : (eligiblePrefix z B).card = 5) :
    let K := (eligiblePrefix z B).prod id
    Not (Nat.Prime K) /\ screenedSample A z K := by
  let S := eligiblePrefix z B
  let K := S.prod id
  have primes (p : Nat) (hp : Membership.mem S p) : Nat.Prime p :=
    (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp
      (Finset.mem_filter.mp hp).1).2
  have card : S.card = 5 := five
  have large : 2 <= K := by
    have pos : 0 < S.prod id := Finset.prod_pos (fun p hp => (primes p hp).pos)
    cases Finset.card_pos.mp (show 0 < S.card by rw [card]; norm_num) with
    | intro p inside =>
      exact (primes p inside).two_le.trans (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem id inside))
  have depth : bigOmega5UP K = 5 := (prime_product_depth S primes).trans card
  have sf : Squarefree K := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p hp => (primes p hp).prime.squarefree)
    intro p hp q hq different d dp dq
    cases (Nat.dvd_prime (primes p hp)).mp dp with
    | inl one => rw [one]; exact isUnit_one
    | inr owner =>
      rw [owner] at dq
      exact False.elim (different ((Nat.prime_dvd_prime_iff_eq (primes p hp) (primes q hq)).mp dq))
  change Not (Nat.Prime K) /\ screenedSample A z K
  constructor
  . intro hp
    have one : bigOmega5UP K = 1 := bigOmega_prime_eq_one hp
    linarith
  . refine And.intro ?_ (And.intro ?_ ?_)
    . intro hit
      have early : K.minFac <= z := (mem_ownerBand.mp hit).2.2.2.2
      have hp := Nat.minFac_prime (show Ne K 1 by linarith)
      cases (hp.prime.dvd_finsetProd_iff id).mp (Nat.minFac_dvd K) with
      | intro p mem =>
        have eqp := (Nat.prime_dvd_prime_iff_eq hp (primes p mem.1)).mp mem.2
        exact (not_lt_of_ge early) (eqp.symm.subst (motive := fun q => z < q) (Finset.mem_filter.mp mem.1).2)
    . apply (sample_repeat_zero_iff hA large).mpr
      intro p hp divides
      exact hp.ne_one (Nat.isUnit_iff.mp (sf p (by simpa only [pow_two] using divides)))
    . rw [(sample_depths hA large).1, depth, rotor_im_one_iff]

/-- Separate positive-imaginary tests on the physical lower and reflected upper samples.
    Finite clipping can select any rail or primorial phase and can include the midpoint. -/
theorem frame_winners_from_screened_samples {A z B E : Nat} (hA : 0 < A) (hB : 1 <= B)
    (five : (eligiblePrefix z B).card = 5) (C : Finset Nat)
    (physical : forall a, Membership.mem C a ->
      2 <= a /\ a <= E/2 /\ E-a < (eligiblePrefix z B).prod id) :
    C.filter (fun a => Membership.mem (FlickerFTDMTransmission.frameWinners A E) a) =
      C.filter (fun a => screenedSample A z a /\ screenedSample A z (E-a)) := by
  ext a
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro ha
  have bounds := physical a ha
  have room := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp bounds.2.1
  have order : a <= E-a := Nat.le_sub_of_add_le (by linarith)
  rw [ForwardBitmapStepping.mem_frameWinners hA]
  simp only [bounds.1, bounds.2.1, true_and]
  exact and_congr (prime_iff_screened_sample hA hB bounds.1 five (order.trans_lt bounds.2.2))
    (prime_iff_screened_sample hA hB (bounds.1.trans order) five bounds.2.2)

/-- Five native successor steps always supply the cutoff. A fifth-root head is
    sufficient for the equality of folded sets at every physical target. -/
theorem fold_with_five_successors {A E z : Nat} (hA : 0 < A) (hz : 1 <= z)
    (height : E <= (z+1)^5) (C : Finset Nat)
    (physical : forall a, Membership.mem C a -> 2 <= a /\ a <= E/2) :
    Exists (fun B => z <= B /\ (eligiblePrefix z B).card = 5 /\
      E <= (eligiblePrefix z B).prod id /\
      C.filter (fun a => Membership.mem (FlickerFTDMTransmission.frameWinners A E) a) =
        C.filter (fun a => screenedSample A z a /\ screenedSample A z (E-a))) := by
  cases exists_eligible_prefix z 5 with
  | intro B selection =>
    have cost : (z+1)^5 <= (eligiblePrefix z B).prod id := by
      rw [<- selection.2]
      exact Finset.pow_card_le_prod _ id _ (fun _ h => (Finset.mem_filter.mp h).2)
    refine Exists.intro B (And.intro selection.1 (And.intro selection.2 (And.intro (height.trans cost) ?_)))
    apply frame_winners_from_screened_samples hA (hz.trans selection.1) selection.2
    intro a ha
    have row := physical a ha
    have bound := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp row.2
    have pos : 0 < E := by linarith [row.1]
    exact And.intro row.1 (And.intro row.2
      ((Nat.sub_lt pos (by linarith [row.1] : 0 < a)).trans_le (height.trans cost)))

/-- Compute the eligible prefix by the prime-generator membership theorem. -/
theorem prefix_after_thirteen :
    (eligiblePrefix 13 31).card = 5 /\ (eligiblePrefix 13 31).prod id = 6678671 := by
  have slots : eligiblePrefix 13 31 = {17,19,23,29,31} := by
    ext p
    simp only [eligiblePrefix, Finset.mem_filter,
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    . intro h
      have upper := h.1.1
      have lower := h.2
      interval_cases p <;> norm_num at *
    . intro h
      rcases h with h|h|h|h|h <;> subst p <;> norm_num
  rw [slots]
  exact And.intro rfl rfl

/-- At this even target the two tests accept the seed 3 and a composite on its other arm.
    The strict local cutoff in the fold theorem prevents this first squarefree alias. -/
theorem boundary_row_after_thirteen {A : Nat} (hA : 0 < A) :
    screenedSample A 13 3 /\ screenedSample A 13 (6678674-3) /\
      Not (Membership.mem (FlickerFTDMTransmission.frameWinners A 6678674) 3) := by
  have K := prefix_after_thirteen
  have boundary := composite_at_five_prime_boundary hA K.1
  dsimp only at boundary
  rw [K.2] at boundary
  have seed := (prime_iff_screened_sample hA (by norm_num : 1 <= 31) (by norm_num : 2 <= 3)
    K.1 (by rw [K.2]; norm_num)).mp (by norm_num)
  exact And.intro seed (And.intro boundary.2
    (fun hit => boundary.1 ((ForwardBitmapStepping.mem_frameWinners hA).mp hit).2.2))

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ScreenedRotorFold
