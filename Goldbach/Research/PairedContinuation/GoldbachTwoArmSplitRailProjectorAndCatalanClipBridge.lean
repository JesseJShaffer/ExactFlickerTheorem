module

public import LimitsAndBounds.UniversalExactSpeciesDensities
public import ExactSpecies.Catalan.CatalanWeightingFunctions
public import Mathlib.Data.Rat.Lemmas

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachTwoArmSplitRailProjectorAndCatalanClipBridge

open scoped BigOperators
open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec bigOmega smallOmega eDepthExec_spec)
open Topologies.ModularSignatures (chi4Nat)
open ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp sqInd sharedInd)
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple indexedRSC5Of)
open ExactSpecies.Catalan.CatalanWeightingFunctions (catalanWeightQ)
open LimitsAndBounds.CompositeKnowledgeRules (prod_primePower_eq_self)
open LimitsAndBounds.LPFownershipRules (lpfOf lpfSignature)
open LimitsAndBounds.GPFownershipRules (gpfOf mem_primeSupportFinset_iff bigOmega_prime_eq_one bigOmega_mul_prime_gpf bigOmega_eq_one_imp_prime gpfOf_mul_transfer_and_dual_depth_envelope)
open LimitsAndBounds.PseudoGPFownershipRules (permFinsetAux permFinsetAux_spec_and_card evalPrimeSig_of_n)
open LimitsAndBounds.UniversalExactSpeciesDensities (interiorPrimeCount jointLPFGPFPatternCount joint_lpf_gpf_support_depth_and_pattern_counts)

@[expose] public section

/-!
# `28-M3c` — Two-Arm Split-Rail Product Law, `V60`/`V69A`, Bilateral Quadratic Projector, Joint-Owner Pattern Cap & Clipped Catalan Mass Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`, `Run 27` / Pillar 20):
1. Two-arm split-rail product law, `V60A/V60B` side-incidence conservation (`|I_side| = |B_M| + X + |D|`), & `V69A` short-wave slot GCD + cross-side transfer `q ∣ E - h * A`;
2. Bilateral proper-rough quadratic projector `∑_r (s - 3)(s - 4) = 2 * G(2M)` on `s ∈ {2, 3, 4}` & expanded second moment;
3. Exact joint-owner `(LPF, GPF)` pattern integral count, quotient identity, filtered balance & physical injective cap;
4. Standalone pure-`ℚ`/`ℕ` clipped masked-species Catalan mass upper bound `nativeMaskedSpeciesCatalanMass_le_clippedClosedCount`.
-/

-- SECTION 1: TWO-ARM SPLIT-RAIL PRODUCT LAW, `V60A/V60B` CONSERVATION & `V69A` SHORT-WAVE TRANSFER

def activeK2Cut (M : ℕ) : ℕ := (M - 1) / 3
def lowerRailContributors (M : ℕ) (P : Finset ℕ) (r : ℕ) : Finset ℕ := P.filter (fun p => p ∣ M - r)
def upperRailContributors (M : ℕ) (P : Finset ℕ) (r : ℕ) : Finset ℕ := P.filter (fun p => p ∣ M + r)
def IsSplitRailRealizable (M : ℕ) (P : Finset ℕ) : Prop :=
  ∃ S_lo S_hi : Finset ℕ, S_lo ∪ S_hi = P ∧ (∏ p ∈ S_lo, p) ≤ M - 1 ∧ (∏ p ∈ S_hi, p) ≤ M + activeK2Cut M ∧ S_lo ∩ S_hi ⊆ P.filter (fun p => p ∣ M)
def dualRailStrikePairs (C Q : Finset ℕ) (M : ℕ) : Finset (ℕ × ℕ) := (C ×ˢ Q).filter (fun rq => rq.2 ∣ M - rq.1 ∧ rq.2 ∣ M + rq.1)
def twoRailBlockedUnion (C Q : Finset ℕ) (M : ℕ) : Finset ℕ := C.filter (fun r => ∃ q ∈ Q, q ∣ M - r ∨ q ∣ M + r)
def twoRailUnionExcess (C Q : Finset ℕ) (M : ℕ) : ℕ := (∑ q ∈ Q, (C.filter (fun r => q ∣ M - r ∨ q ∣ M + r)).card) - (twoRailBlockedUnion C Q M).card
def sideIncidenceCount (C Q : Finset ℕ) (M : ℕ) : ℕ := ∑ q ∈ Q, ((C.filter (fun r => q ∣ M - r)).card + (C.filter (fun r => q ∣ M + r)).card)

private theorem prod_distinct_primes_dvd (S : Finset ℕ) {n : ℕ} (hpr : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]; have ha_pr := hpr a (Finset.mem_insert_self a s); have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    exact (Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr fun heq => ha (heq ▸ hp)).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s)) (ih hs_pr fun p hp => hdvd p (Finset.mem_insert_of_mem hp))

/-- **1. Two-Arm Split-Rail Product & Shared-Intersection Law:** `∏_{S_lo} p ≤ M - 1`, `∏_{S_hi} p ≤ M + activeK2Cut M`, `S_lo ∩ S_hi ⊆ {p ∣ M}`. -/
theorem splitRail_product_and_intersection_law {M r : ℕ} {P : Finset ℕ}
    (hr1 : 1 ≤ r) (hrCut : r ≤ activeK2Cut M) (hP_odd : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) (h_hits : ∀ p ∈ P, p ∣ M - r ∨ p ∣ M + r) :
    let S_lo := lowerRailContributors M P r; let S_hi := upperRailContributors M P r
    S_lo ∪ S_hi = P ∧ (∏ p ∈ S_lo, p) ∣ M - r ∧ (∏ p ∈ S_hi, p) ∣ M + r ∧
    (∏ p ∈ S_lo, p) ≤ M - 1 ∧ (∏ p ∈ S_hi, p) ≤ M + activeK2Cut M ∧ S_lo ∩ S_hi ⊆ P.filter (fun p => p ∣ M) ∧ IsSplitRailRealizable M P := by
  dsimp only; let S_lo := lowerRailContributors M P r; let S_hi := upperRailContributors M P r
  have h3r : 3 * r ≤ M - 1 := (Nat.mul_le_mul_left 3 hrCut).trans (Nat.mul_div_le (M - 1) 3)
  have hM1 : 1 ≤ M := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at h3r; change 3 * r ≤ 0 at h3r; linarith
  have hMsub : (M - 1) + 1 = M := Nat.sub_add_cancel hM1; have hr_lt : r < M := by linarith
  have h_union : S_lo ∪ S_hi = P := Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ P) (Finset.filter_subset _ P))
    fun p hp => (h_hits p hp).elim (fun hl => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hl⟩)) (fun hu => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hu⟩))
  have h_dvd_lo : (∏ p ∈ S_lo, p) ∣ M - r := prod_distinct_primes_dvd S_lo (fun p hp => (hP_odd p (Finset.mem_filter.mp hp).1).1) (fun p hp => (Finset.mem_filter.mp hp).2)
  have h_dvd_hi : (∏ p ∈ S_hi, p) ∣ M + r := prod_distinct_primes_dvd S_hi (fun p hp => (hP_odd p (Finset.mem_filter.mp hp).1).1) (fun p hp => (Finset.mem_filter.mp hp).2)
  have h_prod_lo : (∏ p ∈ S_lo, p) ≤ M - 1 := (Nat.le_of_dvd (Nat.sub_pos_of_lt hr_lt) h_dvd_lo).trans (Nat.sub_le_sub_left hr1 M)
  have h_prod_hi : (∏ p ∈ S_hi, p) ≤ M + activeK2Cut M := (Nat.le_of_dvd (by linarith) h_dvd_hi).trans (Nat.add_le_add_left hrCut M)
  have h_inter : S_lo ∩ S_hi ⊆ P.filter (fun p => p ∣ M) := fun p hp_int => by
    obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_inter.mp hp_int; obtain ⟨hpP, hd_lo⟩ := Finset.mem_filter.mp hp_lo
    obtain ⟨_, hd_hi⟩ := Finset.mem_filter.mp hp_hi; obtain ⟨hp_p, hp3⟩ := hP_odd p hpP
    have h2M : (M - r) + (M + r) = 2 * M := by linarith [Nat.sub_add_cancel (le_of_lt hr_lt)]
    rcases hp_p.dvd_mul.mp (h2M ▸ Nat.dvd_add hd_lo hd_hi) with hp2 | hpM
    · exfalso; linarith [Nat.le_of_dvd (by norm_num : 0 < 2) hp2]
    · exact Finset.mem_filter.mpr ⟨hpP, hpM⟩
  exact ⟨h_union, h_dvd_lo, h_dvd_hi, h_prod_lo, h_prod_hi, h_inter, ⟨S_lo, S_hi, h_union, h_prod_lo, h_prod_hi, h_inter⟩⟩

/-- **2. `V60A/V60B` Side-Incidence Dual-Strike Conservation:** `|I_side| = |B_M| + X + |D|` and `D = ∅` when `∀ q ∈ Q, ¬ q ∣ 2 * M`. -/
theorem side_incidence_dual_strike_conservation (C Q : Finset ℕ) (M : ℕ) :
    sideIncidenceCount C Q M = (twoRailBlockedUnion C Q M).card + twoRailUnionExcess C Q M + (dualRailStrikePairs C Q M).card ∧
    ((∀ r ∈ C, r ≤ M) → (∀ q ∈ Q, ¬ (q ∣ 2 * M)) →
      dualRailStrikePairs C Q M = ∅ ∧ sideIncidenceCount C Q M = (twoRailBlockedUnion C Q M).card + twoRailUnionExcess C Q M) := by
  have h_per_q : ∀ q : ℕ, (C.filter (fun r => q ∣ M - r)).card + (C.filter (fun r => q ∣ M + r)).card =
      (C.filter (fun r => q ∣ M - r ∨ q ∣ M + r)).card + (C.filter (fun r => q ∣ M - r ∧ q ∣ M + r)).card := fun q => by
    let L_q := C.filter (fun r => q ∣ M - r); let U_q := C.filter (fun r => q ∣ M + r)
    rw [show C.filter (fun r => q ∣ M - r ∨ q ∣ M + r) = L_q ∪ U_q by ext r; simp only [L_q, U_q, Finset.mem_union, Finset.mem_filter]; exact ⟨fun ⟨hC, h⟩ => h.elim (fun hl => Or.inl ⟨hC, hl⟩) (fun hu => Or.inr ⟨hC, hu⟩), fun h => h.elim (fun ⟨hC, hl⟩ => ⟨hC, Or.inl hl⟩) (fun ⟨hC, hu⟩ => ⟨hC, Or.inr hu⟩)⟩,
        show C.filter (fun r => q ∣ M - r ∧ q ∣ M + r) = L_q ∩ U_q by ext r; simp only [L_q, U_q, Finset.mem_inter, Finset.mem_filter]; exact ⟨fun ⟨hC, hl, hu⟩ => ⟨⟨hC, hl⟩, ⟨hC, hu⟩⟩, fun ⟨⟨hC, hl⟩, ⟨_, hu⟩⟩ => ⟨hC, hl, hu⟩⟩]
    exact (Finset.card_union_add_card_inter L_q U_q).symm
  have h_dual : (∑ q ∈ Q, (C.filter (fun r => q ∣ M - r ∧ q ∣ M + r)).card) = (dualRailStrikePairs C Q M).card := by
    unfold dualRailStrikePairs; simp_rw [Finset.card_filter]; rw [Finset.sum_product_right]
  have h_blk : (twoRailBlockedUnion C Q M).card ≤ ∑ q ∈ Q, (C.filter (fun r => q ∣ M - r ∨ q ∣ M + r)).card := by
    rw [show twoRailBlockedUnion C Q M = Q.biUnion (fun q => C.filter (fun r => q ∣ M - r ∨ q ∣ M + r)) by
      ext r; simp only [twoRailBlockedUnion, Finset.mem_filter, Finset.mem_biUnion]; exact ⟨fun ⟨hC, q, hq, hh⟩ => ⟨q, hq, hC, hh⟩, fun ⟨q, hq, hC, hh⟩ => ⟨hC, q, hq, hh⟩⟩]
    exact Finset.card_biUnion_le
  have h_main : sideIncidenceCount C Q M = (twoRailBlockedUnion C Q M).card + twoRailUnionExcess C Q M + (dualRailStrikePairs C Q M).card := by
    unfold sideIncidenceCount twoRailUnionExcess; rw [Finset.sum_congr rfl fun q _ => h_per_q q, Finset.sum_add_distrib, Nat.add_sub_of_le h_blk, h_dual]
  refine ⟨h_main, fun hC_le hQ_ndvd => ?_⟩
  have h_emp : dualRailStrikePairs C Q M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨r, q⟩ hrq => by
    obtain ⟨hrq_p, hd_lo, hd_hi⟩ := Finset.mem_filter.mp hrq; obtain ⟨hrC, hqQ⟩ := Finset.mem_product.mp hrq_p
    exact hQ_ndvd q hqQ ((show (M - r) + (M + r) = 2 * M by linarith [Nat.sub_add_cancel (hC_le r hrC)]) ▸ Nat.dvd_add hd_lo hd_hi)
  exact ⟨h_emp, by rw [h_main, h_emp, Finset.card_empty, Nat.add_zero]⟩

/-- **3. `V69A` Short-Wave Slot Coprimality & Reflected Cross-Side Transfer:**
    `Nat.Coprime (j * A + u) A ↔ Nat.Coprime u A`, `Nat.gcd (j * A + u) ((j + h) * A + u) = Nat.gcd (j * A + u) h`, & `q ∣ E ∓ h * A`, `q ∣ 2 * M ∓ h * A`. -/
theorem short_wave_coprime_iff_slot_coprime (A u j : ℕ) : Nat.Coprime (j * A + u) A ↔ Nat.Coprime u A :=
  ⟨fun h => Nat.coprime_of_dvd fun _p hp hpu hpA => hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_add (dvd_mul_of_dvd_right hpA j) hpu) hpA),
   fun h => Nat.coprime_of_dvd fun _p hp hpx hpA => hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.add_sub_cancel_left (j * A) u) ▸ Nat.dvd_sub hpx (dvd_mul_of_dvd_right hpA j)) hpA)⟩

theorem short_wave_slot_gcd_coprime_and_cross_side_transfer {A u j h : ℕ} (hcop_xA : Nat.Coprime (j * A + u) A) :
    Nat.gcd (j * A + u) ((j + h) * A + u) = Nat.gcd (j * A + u) h ∧ Nat.Coprime (j * A + u) ((j + 1) * A + u) ∧
    (∀ p_min : ℕ, (∀ p : ℕ, Nat.Prime p → p ∣ j * A + u → p_min ≤ p) → 1 ≤ h → h < p_min → Nat.Coprime (j * A + u) ((j + h) * A + u)) ∧
    (∀ E q : ℕ, (j + h) * A + u ≤ E → q ∣ j * A + u → q ∣ E - ((j + h) * A + u) → q ∣ E - h * A) ∧
    (∀ E q : ℕ, j * A + u ≤ E → q ∣ (j + h) * A + u → q ∣ E - (j * A + u) → q ∣ E + h * A) ∧
    (∀ M q : ℕ, (j + h) * A + u ≤ M → q ∣ M - ((j + h) * A + u) → q ∣ M + (j * A + u) → q ∣ 2 * M - h * A) ∧
    (∀ M q : ℕ, j * A + u ≤ M → q ∣ M - (j * A + u) → q ∣ M + ((j + h) * A + u) → q ∣ 2 * M + h * A) := by
  let x := j * A + u
  have h_gcd : Nat.gcd x ((j + h) * A + u) = Nat.gcd x h := by
    rw [show (j + h) * A + u = x + h * A by dsimp only [x]; ring, Nat.gcd_self_add_right]; apply Nat.dvd_antisymm
    · have hd_x := Nat.gcd_dvd_left x (h * A)
      exact Nat.dvd_gcd hd_x ((hcop_xA.coprime_dvd_left hd_x).dvd_of_dvd_mul_left (Nat.mul_comm h A ▸ Nat.gcd_dvd_right x (h * A)))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left x h) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right x h) A)
  have h_consec : Nat.Coprime x ((j + 1) * A + u) := by
    rw [Nat.coprime_iff_gcd_eq_one, show (j + 1) * A + u = x + A by dsimp only [x]; ring, Nat.gcd_self_add_right]; exact hcop_xA.gcd_eq_one
  have hexp : (j + h) * A = j * A + h * A := by ring
  refine ⟨h_gcd, h_consec, fun p_min hmin hh1 hh_lt => ?_, fun E q hle hd1 hd2 => ?_, fun E q hle hd1 hd2 => ?_, fun M q hle hd1 hd2 => ?_, fun M q hle hd1 hd2 => ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, h_gcd, ← Nat.coprime_iff_gcd_eq_one]
    exact Nat.coprime_of_dvd fun p hp hpx hph => (Nat.not_lt_of_ge ((hmin p hp hpx).trans (Nat.le_of_dvd (by linarith) hph))) hh_lt
  · have h_hA : h * A ≤ E := ((Nat.mul_le_mul_right A (Nat.le_add_left h j)).trans (Nat.le_add_right _ u)).trans hle
    exact (Nat.add_right_cancel (show ((j * A + u) + (E - ((j + h) * A + u))) + h * A = (E - h * A) + h * A by linarith [Nat.sub_add_cancel hle, Nat.sub_add_cancel h_hA, hexp])) ▸ Nat.dvd_add hd1 hd2
  · exact (show ((j + h) * A + u) + (E - (j * A + u)) = E + h * A by linarith [Nat.sub_add_cancel hle, hexp]) ▸ Nat.dvd_add hd1 hd2
  · have h_hA : h * A ≤ 2 * M := ((Nat.mul_le_mul_right A (Nat.le_add_left h j)).trans (Nat.le_add_right _ u)).trans (hle.trans (by linarith))
    exact (Nat.add_right_cancel (show ((M - ((j + h) * A + u)) + (M + (j * A + u))) + h * A = (2 * M - h * A) + h * A by linarith [Nat.sub_add_cancel hle, Nat.sub_add_cancel h_hA, hexp])) ▸ Nat.dvd_add hd1 hd2
  · exact (show (M - (j * A + u)) + (M + ((j + h) * A + u)) = 2 * M + h * A by linarith [Nat.sub_add_cancel hle, hexp]) ▸ Nat.dvd_add hd1 hd2

-- SECTION 2: BILATERAL ROUGH-SHELL QUADRATIC PROJECTOR `∑ (s - 3)(s - 4) = 2 * G(2M)`

def isProperRough (z n : ℕ) : Prop := ∀ p ∈ Finset.Icc 2 z, Nat.Prime p → p < n → ¬ (p ∣ n)
instance decIsProperRough (z n : ℕ) : Decidable (isProperRough z n) := by unfold isProperRough; infer_instance
def goldbachWitnessRadii (M : ℕ) : Finset ℕ := (Finset.Icc 0 (M - 2)).filter (fun r => Nat.Prime (M - r) ∧ Nat.Prime (M + r))
def bilateralProperRoughShell (M z : ℕ) : Finset ℕ := (Finset.Icc 0 (M - 2)).filter (fun r => isProperRough z (M - r) ∧ isProperRough z (M + r))
def pairBigOmega (M r : ℕ) : ℕ := bigOmega (M - r) + bigOmega (M + r)
def pairQuadraticProjector (M r : ℕ) : ℤ := ((pairBigOmega M r : ℤ) - 3) * ((pairBigOmega M r : ℤ) - 4)

/-- Cubic proper-rough depth dichotomy: `2 ≤ n < (z + 1)^3` and `isProperRough z n` imply `bigOmega n ∈ {1, 2}` and `bigOmega n = 1 ↔ Nat.Prime n`. -/
theorem properRough_cubic_bigOmega_in_one_two {z n : ℕ} (hn2 : 2 ≤ n) (hcut : n < (z + 1) ^ 3) (hrough : isProperRough z n) :
    (bigOmega n = 1 ∨ bigOmega n = 2) ∧ (bigOmega n = 1 ↔ Nat.Prime n) := by
  refine ⟨?_, ⟨bigOmega_eq_one_imp_prime hn2, bigOmega_prime_eq_one⟩⟩
  by_cases hpr : Nat.Prime n
  · exact Or.inl (bigOmega_prime_eq_one hpr)
  · right; have hmp : Nat.Prime n.minFac := Nat.minFac_prime (by linarith); have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hq1 : 1 ≤ n / n.minFac := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; linarith
    have h1 : 1 ≤ bigOmega n := by have h := bigOmega_mul_prime_gpf hmp hq1; rw [hmul] at h; linarith
    have hne1 : bigOmega n ≠ 1 := fun h => hpr (bigOmega_eq_one_imp_prime hn2 h)
    have hmin_ge : z + 1 ≤ n.minFac := by
      by_contra hlt; exact hrough n.minFac (Finset.mem_Icc.mpr ⟨hmp.two_le, Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)⟩) hmp
        (lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun heq => hpr (heq ▸ hmp)) (Nat.minFac_dvd n)
    have hle2 : bigOmega n ≤ 2 := by
      by_contra hgt2
      have h3 : (z + 1) ^ 3 ≤ n := ((Nat.pow_le_pow_right (Nat.succ_pos z) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt2))).trans
        (Nat.pow_le_pow_left hmin_ge (bigOmega n))).trans (gpfOf_mul_transfer_and_dual_depth_envelope hn2 hn2 hn2).2.1
      linarith
    have h2 : 2 ≤ bigOmega n := Nat.succ_le_of_lt (lt_of_le_of_ne h1 hne1.symm); linarith

/-- **4. Bilateral Rough-Shell Quadratic Projector Theorem:** `∑_r (s - 3)(s - 4) = 2 * G(2M)` on `s ∈ {2, 3, 4}`, resonant depth-4 zeroing, & expanded moment. -/
theorem bilateral_roughShell_quadratic_projector_sum {M z : ℕ} (hM : 2 ≤ M) (hcube : 2 * M ≤ (z + 1) ^ 3) :
    (∀ r ∈ bilateralProperRoughShell M z, (pairBigOmega M r = 2 ∨ pairBigOmega M r = 3 ∨ pairBigOmega M r = 4) ∧
      pairQuadraticProjector M r = if r ∈ goldbachWitnessRadii M then 2 else 0) ∧
    (∀ r ∈ bilateralProperRoughShell M z, ¬ Nat.Prime (M - r) → ¬ Nat.Prime (M + r) → pairBigOmega M r = 4 ∧ pairQuadraticProjector M r = 0) ∧
    (∑ r ∈ bilateralProperRoughShell M z, pairQuadraticProjector M r) = 2 * ((goldbachWitnessRadii M).card : ℤ) ∧
    (∑ r ∈ bilateralProperRoughShell M z, (pairBigOmega M r : ℤ) ^ 2) - 7 * (∑ r ∈ bilateralProperRoughShell M z, (pairBigOmega M r : ℤ)) +
      12 * ((bilateralProperRoughShell M z).card : ℤ) = 2 * ((goldbachWitnessRadii M).card : ℤ) := by
  have hM2 : (M - 2) + 2 = M := Nat.sub_add_cancel hM
  have hprime_rough : ∀ {n : ℕ}, Nat.Prime n → isProperRough z n := fun hpn p _ hp hlt hdvd => (hpn.eq_one_or_self_of_dvd p hdvd).elim hp.ne_one fun heq => by linarith
  have hpt_depths : ∀ r ∈ bilateralProperRoughShell M z,
      ((bigOmega (M - r) = 1 ∨ bigOmega (M - r) = 2) ∧ (bigOmega (M - r) = 1 ↔ Nat.Prime (M - r))) ∧
      ((bigOmega (M + r) = 1 ∨ bigOmega (M + r) = 2) ∧ (bigOmega (M + r) = 1 ↔ Nat.Prime (M + r))) := fun r hr => by
    obtain ⟨hrIcc, hrL, hrU⟩ := Finset.mem_filter.mp hr; have hr_le := (Finset.mem_Icc.mp hrIcc).2; have hMr : (M - r) + r = M := Nat.sub_add_cancel (by linarith)
    exact ⟨properRough_cubic_bigOmega_in_one_two (by linarith) (by linarith) hrL, properRough_cubic_bigOmega_in_one_two (by linarith) (by linarith) hrU⟩
  have hpt : ∀ r ∈ bilateralProperRoughShell M z, (pairBigOmega M r = 2 ∨ pairBigOmega M r = 3 ∨ pairBigOmega M r = 4) ∧
      pairQuadraticProjector M r = if r ∈ goldbachWitnessRadii M then 2 else 0 := fun r hr => by
    have hrIcc := (Finset.mem_filter.mp hr).1; obtain ⟨⟨hL, hLi⟩, ⟨hU, hUi⟩⟩ := hpt_depths r hr
    rcases hL with hL1 | hL2 <;> rcases hU with hU1 | hU2
    · have hW : r ∈ goldbachWitnessRadii M := Finset.mem_filter.mpr ⟨hrIcc, hLi.mp hL1, hUi.mp hU1⟩; have hs : pairBigOmega M r = 2 := by unfold pairBigOmega; rw [hL1, hU1]
      exact ⟨Or.inl hs, by unfold pairQuadraticProjector; rw [hs, ite_eq_left hW]; norm_num⟩
    · have hnW : r ∉ goldbachWitnessRadii M := fun hW => by linarith [hUi.mpr (Finset.mem_filter.mp hW).2.2]
      have hs : pairBigOmega M r = 3 := by unfold pairBigOmega; rw [hL1, hU2]
      exact ⟨Or.inr (Or.inl hs), by unfold pairQuadraticProjector; rw [hs, ite_eq_right hnW]; norm_num⟩
    · have hnW : r ∉ goldbachWitnessRadii M := fun hW => by linarith [hLi.mpr (Finset.mem_filter.mp hW).2.1]
      have hs : pairBigOmega M r = 3 := by unfold pairBigOmega; rw [hL2, hU1]
      exact ⟨Or.inr (Or.inl hs), by unfold pairQuadraticProjector; rw [hs, ite_eq_right hnW]; norm_num⟩
    · have hnW : r ∉ goldbachWitnessRadii M := fun hW => by linarith [hLi.mpr (Finset.mem_filter.mp hW).2.1]
      have hs : pairBigOmega M r = 4 := by unfold pairBigOmega; rw [hL2, hU2]
      exact ⟨Or.inr (Or.inr hs), by unfold pairQuadraticProjector; rw [hs, ite_eq_right hnW]; norm_num⟩
  have hres : ∀ r ∈ bilateralProperRoughShell M z, ¬ Nat.Prime (M - r) → ¬ Nat.Prime (M + r) → pairBigOmega M r = 4 ∧ pairQuadraticProjector M r = 0 := fun r hr hnpL hnpU => by
    obtain ⟨⟨hL, hLi⟩, ⟨hU, hUi⟩⟩ := hpt_depths r hr
    have hs : pairBigOmega M r = 4 := by unfold pairBigOmega; rw [hL.resolve_left fun h1 => hnpL (hLi.mp h1), hU.resolve_left fun h1 => hnpU (hUi.mp h1)]
    exact ⟨hs, by unfold pairQuadraticProjector; rw [hs]; norm_num⟩
  have hfilt : (bilateralProperRoughShell M z).filter (fun r => r ∈ goldbachWitnessRadii M) = goldbachWitnessRadii M := by
    ext r; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun hW => by obtain ⟨hrIcc, hpL, hpU⟩ := Finset.mem_filter.mp hW; exact ⟨Finset.mem_filter.mpr ⟨hrIcc, hprime_rough hpL, hprime_rough hpU⟩, hW⟩⟩
  have hsum : (∑ r ∈ bilateralProperRoughShell M z, pairQuadraticProjector M r) = 2 * ((goldbachWitnessRadii M).card : ℤ) :=
    calc ∑ r ∈ bilateralProperRoughShell M z, pairQuadraticProjector M r
        = ∑ r ∈ bilateralProperRoughShell M z, if r ∈ goldbachWitnessRadii M then (2 : ℤ) else 0 := Finset.sum_congr rfl fun r hr => (hpt r hr).2
      _ = ∑ _r ∈ (bilateralProperRoughShell M z).filter (fun r => r ∈ goldbachWitnessRadii M), (2 : ℤ) := (Finset.sum_filter _ _).symm
      _ = 2 * ((goldbachWitnessRadii M).card : ℤ) := by rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmom : (∑ r ∈ bilateralProperRoughShell M z, (pairBigOmega M r : ℤ) ^ 2) - 7 * (∑ r ∈ bilateralProperRoughShell M z, (pairBigOmega M r : ℤ)) +
      12 * ((bilateralProperRoughShell M z).card : ℤ) = 2 * ((goldbachWitnessRadii M).card : ℤ) := by
    rw [← hsum]
    calc _ = ∑ r ∈ bilateralProperRoughShell M z, ((pairBigOmega M r : ℤ) ^ 2 - 7 * (pairBigOmega M r : ℤ) + 12) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ r ∈ bilateralProperRoughShell M z, pairQuadraticProjector M r := Finset.sum_congr rfl fun _ _ => by unfold pairQuadraticProjector; ring
  exact ⟨hpt, hres, hsum, hmom⟩

-- SECTION 3: EXACT JOINT-OWNER `(LPF, GPF)` PATTERN INTEGRAL COUNT & PHYSICAL INJECTIVE CAP

def patternDenominator (P : Multiset ℕ) : ℕ := ∏ e ∈ P.toFinset, (P.count e).factorial
def jointOwnerPatternRows (lp gp t : ℕ) (P : Multiset ℕ) : Finset ℕ :=
  (Finset.Icc 2 (gp ^ t)).filter (fun n => lpfOf n = lp ∧ gpfOf n = gp ∧ Multiset.ofList ((lpfSignature n).map Prod.snd) = P)

private theorem sum_toFinset_count_local (M : Multiset ℕ) : (∑ x ∈ M.toFinset, M.count x) = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.toFinset_cons]; by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha, Multiset.count_cons_self]
      have hcongr : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x = ∑ x ∈ s.toFinset.erase a, s.count x :=
        Finset.sum_congr rfl fun x hx => Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1 s
      rw [hcongr, Multiset.card_cons, ← ih, ← Finset.add_sum_erase _ _ ha]; ring
    · rw [Finset.sum_insert ha, Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp ha), zero_add]
      have hcongr : ∑ x ∈ s.toFinset, (a ::ₘ s).count x = ∑ x ∈ s.toFinset, s.count x :=
        Finset.sum_congr rfl fun x hx => Multiset.count_cons_of_ne (fun h => ha (by rw [← h]; exact hx)) s
      rw [hcongr, ih, Multiset.card_cons, add_comm]

theorem joint_owner_pattern_member {lp gp t n : ℕ} {P : Multiset ℕ} (hn : n ∈ jointOwnerPatternRows lp gp t P) :
    2 ≤ n ∧ lpfOf n = lp ∧ gpfOf n = gp ∧ smallOmega n = P.card ∧ bigOmega n = P.sum ∧ Multiset.ofList ((lpfSignature n).map Prod.snd) = P := by
  obtain ⟨hnIcc, hlpf, hgpf, hpat⟩ := Finset.mem_filter.mp hn; have hn2 := (Finset.mem_Icc.mp hnIcc).1; obtain ⟨_, hlen, hsum, _⟩ := evalPrimeSig_of_n hn2
  exact ⟨hn2, hlpf, hgpf, by rw [← hlen, ← Multiset.coe_card, hpat], by rw [← hsum, ← Multiset.sum_coe, hpat], hpat⟩

/-- **5. Exact Joint-Owner Pattern Integral & Quotient Identity:** `rows.card * patternDenominator P = choose (interiorPrimeCount lp gp) (k - 2) * k!`. -/
theorem joint_owner_pattern_count_integral_and_quotient {lp gp k t : ℕ}
    (hlp : Nat.Prime lp) (hgp : Nat.Prime gp) (hlt : lp < gp) (hk : 2 ≤ k) (ht : k ≤ t)
    (P : Multiset ℕ) (hpos : ∀ e ∈ P, 1 ≤ e) (hcard : P.card = k) (hsum : P.sum = t) :
    (jointOwnerPatternRows lp gp t P).card * patternDenominator P = Nat.choose (interiorPrimeCount lp gp) (k - 2) * Nat.factorial k ∧
    (jointOwnerPatternRows lp gp t P).card = (Nat.choose (interiorPrimeCount lp gp) (k - 2) * Nat.factorial k) / patternDenominator P := by
  obtain ⟨hperm_mem, hperm_card⟩ := permFinsetAux_spec_and_card k P hcard
  have hperm_pos : 0 < (permFinsetAux k P).card := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hperm_card; linarith [Nat.factorial_pos k]
  obtain ⟨pat, hpat_mem⟩ := Finset.card_pos.mp hperm_pos; have hpat_eq : Multiset.ofList pat = P := (hperm_mem pat).mp hpat_mem
  have hpat_len : pat.length = k := (Multiset.coe_card pat).symm.trans ((congrArg Multiset.card hpat_eq).trans hcard)
  have hpat_sum : pat.sum = t := by rw [← Multiset.sum_coe, hpat_eq, hsum]
  let mults : List ℕ := (P.toFinset.sort (· ≤ ·)).map (fun e => P.count e)
  have hmults_val : Multiset.ofList mults = P.toFinset.val.map (fun e => P.count e) := by
    dsimp only [mults]; rw [← Multiset.map_coe, Finset.sort_eq P.toFinset (· ≤ ·)]
  have hmults_freq : Multiset.ofList mults = (Multiset.ofList pat).dedup.map (fun e => (Multiset.ofList pat).count e) := by rw [hpat_eq]; exact hmults_val
  have hmults_sum : mults.sum = pat.length := by rw [← Multiset.sum_coe, hmults_val]; exact (sum_toFinset_count_local P).trans (hcard.trans hpat_len.symm)
  have hdenom_eq : (mults.map Nat.factorial).prod = patternDenominator P := by rw [← Multiset.prod_coe, ← Multiset.map_coe, hmults_val, Multiset.map_map]; rfl
  have hquot := (joint_lpf_gpf_support_depth_and_pattern_counts (k := k) (k_g := k) (t := t) pat mults hlp hgp hlt ⟨by linarith, ht⟩ ⟨hk, ht⟩
    (hpat_len.symm ▸ hk) (fun e he => hpos e (hpat_eq ▸ Multiset.mem_coe.mpr he)) hmults_sum hmults_freq).2.2.1
  unfold jointLPFGPFPatternCount at hquot; rw [hpat_sum, hpat_eq, hpat_len, hdenom_eq] at hquot
  have hquot' : (jointOwnerPatternRows lp gp t P).card = (Nat.choose (interiorPrimeCount lp gp) (k - 2) * Nat.factorial k) / patternDenominator P := hquot
  exact ⟨by rw [hquot']; exact Nat.div_mul_cancel (dvd_mul_of_dvd_right ⟨(permFinsetAux k P).card, by rw [mul_comm]; exact hperm_card.symm⟩ _), hquot'⟩

/-- **6. Physical Joint-Owner Pattern Injective Cap & Filtered Balance:** `S.card * patternDenominator P ≤ choose (interiorPrimeCount lp gp) (k - 2) * k!`. -/
theorem physical_joint_owner_pattern_cap (S : Finset ℕ) (value : ℕ → ℕ)
    {lp gp k t : ℕ} (hlp : Nat.Prime lp) (hgp : Nat.Prime gp) (hlt : lp < gp) (hk : 2 ≤ k) (ht : k ≤ t)
    (P : Multiset ℕ) (hpos : ∀ e ∈ P, 1 ≤ e) (hcard : P.card = k) (hsum : P.sum = t)
    (hInj : Set.InjOn value (↑S : Set ℕ)) (hSrc : ∀ r ∈ S, value r ∈ jointOwnerPatternRows lp gp t P) (keep : ℕ → Prop) [DecidablePred keep] :
    S.card * patternDenominator P ≤ Nat.choose (interiorPrimeCount lp gp) (k - 2) * Nat.factorial k ∧
    (((jointOwnerPatternRows lp gp t P).filter keep).card + ((jointOwnerPatternRows lp gp t P).filter (fun n => ¬ keep n)).card) *
      patternDenominator P = Nat.choose (interiorPrimeCount lp gp) (k - 2) * Nat.factorial k := by
  have hinteg := (joint_owner_pattern_count_integral_and_quotient hlp hgp hlt hk ht P hpos hcard hsum).1
  have hsub : S.image value ⊆ jointOwnerPatternRows lp gp t P := fun n hn => by obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn; exact hSrc r hr
  have hbal := Finset.sum_filter_add_sum_filter_not (jointOwnerPatternRows lp gp t P) keep (fun _ => (1 : ℕ))
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one] at hbal
  exact ⟨(Nat.mul_le_mul_right _ ((Finset.card_image_of_injOn hInj).symm.trans_le (Finset.card_le_card hsub))).trans_eq hinteg, by rw [hbal, hinteg]⟩

-- SECTION 4: STANDALONE PURE-`ℚ`/`ℕ` CLIPPED MASKED-SPECIES CATALAN MASS UPPER BOUND

def clippedUpperWindow (M lo hi : ℕ) : Finset ℕ := ((Finset.Icc 1 (M - 3)).filter (fun r => lo ≤ r ∧ r ≤ hi)).image (fun r => M + r)
def nativeSourcePermitted (keep : ℕ → Bool) (n : ℕ) : Prop := ∀ p ∈ primeSupportFinset n, keep p = true
instance decNativeSourcePermitted (keep : ℕ → Bool) (n : ℕ) : Decidable (nativeSourcePermitted keep n) := by unfold nativeSourcePermitted; infer_instance
def permittedPrimeSources (keep : ℕ → Bool) (U : ℕ) : Finset ℕ := (Finset.Icc 2 U).filter (fun p => Nat.Prime p ∧ keep p = true)
def sourceMaskedPopulation (I : Finset ℕ) (keep : ℕ → Bool) : Finset ℕ := I.filter (fun n => 0 < n ∧ nativeSourcePermitted keep n)
def nativeSpeciesSlice (I : Finset ℕ) (spec : IndexedRSC5Tuple) : Finset ℕ := I.filter (fun n => 0 < n ∧ indexedRSC5Of n = spec)
def listRSC5 (es : List ℕ) : IndexedRSC5Tuple :=
  let k := (es.map linExp).sum; let j := (es.map sqInd).sum; let ell := (es.map cbExp).sum; let s := (es.map sharedInd).sum
  { k := k, j := j, j0 := j - s, ell := ell, c0 := ell - s, s := s, B := (es.map sqExp).sum }
def exponentBoxLists : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | N + 1, H => (Finset.range (H + 1)).biUnion fun e => (exponentBoxLists N H).image (e :: ·)
def closedSpeciesCount (N H : ℕ) (spec : IndexedRSC5Tuple) : ℕ := ((exponentBoxLists N H).filter (fun es => listRSC5 es = spec)).card
def finiteAbsMass (I : Finset ℕ) (w : ℕ → ℚ) : ℚ := ∑ n ∈ I, |w n|

private theorem le_two_pow (k : ℕ) : k ≤ 2 ^ k := by
  induction k with | zero => norm_num | succ k ih => rw [pow_succ]; linarith [Nat.one_le_pow k 2 (by norm_num)]

private theorem mem_exponentBoxLists (N H : ℕ) : ∀ es : List ℕ, es ∈ exponentBoxLists N H ↔ es.length = N ∧ ∀ e ∈ es, e ≤ H := by
  induction N with
  | zero => intro es; simp only [exponentBoxLists, Finset.mem_singleton]; exact ⟨by rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩, fun ⟨hl, _⟩ => List.length_eq_zero_iff.mp hl⟩
  | succ N ih =>
    intro es; simp only [exponentBoxLists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨e, he_lt, tl, htl, rfl⟩; obtain ⟨hl, hbd⟩ := (ih tl).mp htl
      exact ⟨by rw [List.length_cons, hl], fun x hx => (List.mem_cons.mp hx).elim (by rintro rfl; exact Nat.lt_succ_iff.mp he_lt) (hbd x)⟩
    · rintro ⟨hl, hbd⟩; cases es with
      | nil => cases hl
      | cons e tl =>
        rw [List.length_cons, Nat.succ.injEq] at hl
        exact ⟨e, Nat.lt_succ_of_le (hbd e List.mem_cons_self), tl, (ih tl).mpr ⟨hl, fun x hx => hbd x (List.mem_cons_of_mem e hx)⟩, rfl⟩

/-- Clipped upper-window bounds (`4 ≤ M`), pure-`ℚ` mass triangle inequality, & `|catalanWeightQ n| ≤ 1 / L^2`. -/
theorem clippedUpperWindow_bounds {M lo hi : ℕ} (hM : 4 ≤ M) :
    ∀ n ∈ clippedUpperWindow M lo hi, M + max 1 lo ≤ n ∧ n ≤ min (M + hi) (2 * M - 3) := by
  intro n hn; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn; obtain ⟨hrIcc, hlo, hhi⟩ := Finset.mem_filter.mp hr; obtain ⟨hr1, hr3⟩ := Finset.mem_Icc.mp hrIcc
  have hM3 : (M - 3) + 3 = M := Nat.sub_add_cancel (by linarith); have h2M3 : (2 * M - 3) + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
  exact ⟨Nat.add_le_add_left (max_le hr1 hlo) M, le_min (Nat.add_le_add_left hhi M) (by linarith)⟩

theorem abs_sum_le_finiteAbsMass (I : Finset ℕ) (w : ℕ → ℚ) : 0 ≤ finiteAbsMass I w ∧ |∑ n ∈ I, w n| ≤ finiteAbsMass I w := by
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩; unfold finiteAbsMass
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; linarith [abs_add_le (w a) (∑ x ∈ s, w x)]

theorem catalanWeightQ_abs_le_inv_sq {L n : ℕ} (hL : 0 < L) (hn : L ≤ n) : |catalanWeightQ n| ≤ 1 / (L : ℚ) ^ 2 := by
  have hLQ : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr hL; have hnQ : (L : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
  have hL2 : (0 : ℚ) < (L : ℚ) ^ 2 := sq_pos_of_pos hLQ; have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hLQ hnQ)
  have hinv : (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (L : ℚ) ^ 2 := (div_le_div_iff₀ hn2 hL2).mpr (by nlinarith)
  unfold catalanWeightQ chi4Nat; by_cases h2 : (n % 2 == 0) = true
  · rw [ite_eq_left h2]; simp only [Int.cast_zero, zero_div, abs_zero]; exact div_nonneg (by norm_num) hL2.le
  · rw [ite_eq_right h2]; by_cases h4 : (n % 4 == 1) = true
    · rw [ite_eq_left h4]; simp only [Int.cast_one]; rw [abs_of_nonneg (div_nonneg (by norm_num) hn2.le)]; exact hinv
    · rw [ite_eq_right h4]; simp only [Int.cast_neg, Int.cast_one, neg_div, abs_neg]; rw [abs_of_nonneg (div_nonneg (by norm_num) hn2.le)]; exact hinv

/-- **7. Pure-`ℚ`/`ℕ` Masked Species Cardinality Cap & Clipped Catalan Mass Upper Bounds (`nativeMaskedSpeciesCatalanMass_le_clippedClosedCount`):** -/
theorem finiteMaskedSpecies_card_le_closedCount (I : Finset ℕ) (U : ℕ) (keep : ℕ → Bool) (spec : IndexedRSC5Tuple) (hI : ∀ n ∈ I, 0 < n ∧ n ≤ U) :
    (nativeSpeciesSlice (sourceMaskedPopulation I keep) spec).card ≤ closedSpeciesCount (permittedPrimeSources keep U).card U spec := by
  set P := permittedPrimeSources keep U; set ps := P.sort (· ≤ ·); set S := nativeSpeciesSlice (sourceMaskedPopulation I keep) spec
  have hP_pr : ∀ p ∈ P, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1; have hsort : Multiset.ofList ps = P.val := Finset.sort_eq P (· ≤ ·)
  have hzip_fn : ∀ (l : List ℕ) (f : ℕ → ℕ), l.zipWith (fun p e => p ^ e) (l.map f) = l.map (fun p => p ^ f p) := fun l f => by induction l with | nil => rfl | cons x xs ih => simp [ih]
  have hrec : ∀ n ∈ S, ps.map (eDepthExec n) ∈ (exponentBoxLists P.card U).filter (fun es => listRSC5 es = spec) ∧
      (ps.zipWith (fun p e => p ^ e) (ps.map (eDepthExec n))).prod = n := fun n hn => by
    obtain ⟨hn_mask, hn_pos, hspec⟩ := Finset.mem_filter.mp hn; obtain ⟨hnI, _, hperm⟩ := Finset.mem_filter.mp hn_mask; have hnU := (hI n hnI).2
    have hsub : primeSupportFinset n ⊆ P := fun p hp => by
      obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeSupportFinset_iff hn_pos).mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, (Nat.le_of_dvd hn_pos hp_dvd).trans hnU⟩, hp_pr, hperm p hp⟩
    have he0 : ∀ p ∈ P, p ∉ primeSupportFinset n → eDepthExec n p = 0 := fun p hp hnot => by
      have hp_pr := hP_pr p hp; obtain ⟨hd, _⟩ := eDepthExec_spec hn_pos hp_pr.two_le
      by_contra hne0; exact hnot ((mem_primeSupportFinset_iff hn_pos).mpr ⟨hp_pr, dvd_trans (dvd_pow_self p hne0) hd⟩)
    have hsum_reg : ∀ f : ℕ → ℕ, f 0 = 0 → ((ps.map (eDepthExec n)).map f).sum = ∑ p ∈ primeSupportFinset n, f (eDepthExec n p) := fun f hf0 => by
      rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, hsort]
      exact (Finset.sum_subset hsub fun p hp hnot => by simp only [Function.comp_apply, he0 p hp hnot, hf0]).symm
    have hrsc : listRSC5 (ps.map (eDepthExec n)) = spec := by
      rw [← hspec]; unfold listRSC5 indexedRSC5Of; rw [hsum_reg linExp rfl, hsum_reg sqInd rfl, hsum_reg cbExp rfl, hsum_reg sharedInd rfl, hsum_reg sqExp rfl]
    have hbox : ps.map (eDepthExec n) ∈ exponentBoxLists P.card U :=
      (mem_exponentBoxLists P.card U _).mpr ⟨by rw [List.length_map, Finset.length_sort], fun e he => by
        obtain ⟨p, hp_ps, rfl⟩ := List.mem_map.mp he; have hp_pr := hP_pr p ((Finset.mem_sort (· ≤ ·)).mp hp_ps)
        exact ((le_two_pow (eDepthExec n p)).trans (Nat.pow_le_pow_left hp_pr.two_le (eDepthExec n p))).trans ((Nat.le_of_dvd hn_pos (eDepthExec_spec hn_pos hp_pr.two_le).1).trans hnU)⟩
    have hprod : (ps.zipWith (fun p e => p ^ e) (ps.map (eDepthExec n))).prod = n := by
      rw [hzip_fn, ← Multiset.prod_coe, ← Multiset.map_coe, hsort]
      exact (Finset.prod_subset hsub fun p hp hnot => by rw [he0 p hp hnot, pow_zero]).symm.trans (prod_primePower_eq_self hn_pos)
    exact ⟨Finset.mem_filter.mpr ⟨hbox, hrsc⟩, hprod⟩
  have hinj : Set.InjOn (fun n => ps.map (eDepthExec n)) (↑S : Set ℕ) := fun n₁ h₁ n₂ h₂ heq => by dsimp only at heq; rw [← (hrec n₁ h₁).2, ← (hrec n₂ h₂).2, heq]
  have hsub_img : S.image (fun n => ps.map (eDepthExec n)) ⊆ (exponentBoxLists P.card U).filter (fun es => listRSC5 es = spec) :=
    fun es hes => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hes; exact (hrec n hn).1
  exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub_img)

theorem finiteMaskedSpeciesCatalanMass_le_closedCount (I : Finset ℕ) (U L : ℕ)
    (keep : ℕ → Bool) (spec : IndexedRSC5Tuple) (hL : 0 < L) (hI : ∀ n ∈ I, L ≤ n ∧ n ≤ U) :
    finiteAbsMass (nativeSpeciesSlice (sourceMaskedPopulation I keep) spec) catalanWeightQ ≤
      (closedSpeciesCount (permittedPrimeSources keep U).card U spec : ℚ) / (L : ℚ) ^ 2 := by
  have hcap := finiteMaskedSpecies_card_le_closedCount I U keep spec (fun n hn => ⟨lt_of_lt_of_le hL (hI n hn).1, (hI n hn).2⟩)
  have hmass : finiteAbsMass (nativeSpeciesSlice (sourceMaskedPopulation I keep) spec) catalanWeightQ ≤
      ((nativeSpeciesSlice (sourceMaskedPopulation I keep) spec).card : ℚ) / (L : ℚ) ^ 2 := by
    unfold finiteAbsMass
    calc ∑ n ∈ nativeSpeciesSlice (sourceMaskedPopulation I keep) spec, |catalanWeightQ n|
        ≤ ∑ _n ∈ nativeSpeciesSlice (sourceMaskedPopulation I keep) spec, ((1 : ℚ) / (L : ℚ) ^ 2) :=
          Finset.sum_le_sum fun n hn => catalanWeightQ_abs_le_inv_sq hL (hI n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
      _ = ((nativeSpeciesSlice (sourceMaskedPopulation I keep) spec).card : ℚ) / (L : ℚ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul, ← div_eq_mul_inv]
  exact hmass.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcap) (sq_nonneg (L : ℚ)))

theorem nativeMaskedSpeciesCatalanMass_le_clippedClosedCount (keep : ℕ → Bool) {M lo hi : ℕ} (hM : 4 ≤ M) (spec : IndexedRSC5Tuple) :
    finiteAbsMass (nativeSpeciesSlice (sourceMaskedPopulation (clippedUpperWindow M lo hi) keep) spec) catalanWeightQ ≤
      (closedSpeciesCount (permittedPrimeSources keep (min (M + hi) (2 * M - 3))).card (min (M + hi) (2 * M - 3)) spec : ℚ) / ((M + max 1 lo : ℕ) : ℚ) ^ 2 :=
  finiteMaskedSpeciesCatalanMass_le_closedCount (clippedUpperWindow M lo hi) (min (M + hi) (2 * M - 3)) (M + max 1 lo) keep spec (by linarith [le_max_left 1 lo]) (clippedUpperWindow_bounds hM)

-- SECTION 5: MASTER EXPORT BUNDLE (`28-M3c` / PILLAR 20)

/-- **`28-M3c` Master Export Bundle (`GoldbachTwoArmSplitRailProjectorBundle`):** unifies all four pure-discrete pillars. -/
def GoldbachTwoArmSplitRailProjectorBundle : Prop :=
  (∀ {M r : ℕ} {P : Finset ℕ}, 1 ≤ r → r ≤ activeK2Cut M → (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) → (∀ p ∈ P, p ∣ M - r ∨ p ∣ M + r) →
    (∏ p ∈ lowerRailContributors M P r, p) ≤ M - 1 ∧ (∏ p ∈ upperRailContributors M P r, p) ≤ M + activeK2Cut M ∧ lowerRailContributors M P r ∩ upperRailContributors M P r ⊆ P.filter (fun p => p ∣ M)) ∧
  (∀ (C Q : Finset ℕ) (M : ℕ), sideIncidenceCount C Q M = (twoRailBlockedUnion C Q M).card + twoRailUnionExcess C Q M + (dualRailStrikePairs C Q M).card) ∧
  (∀ {A u j h : ℕ}, Nat.Coprime (j * A + u) A → Nat.gcd (j * A + u) ((j + h) * A + u) = Nat.gcd (j * A + u) h ∧
    (∀ E q : ℕ, (j + h) * A + u ≤ E → q ∣ j * A + u → q ∣ E - ((j + h) * A + u) → q ∣ E - h * A)) ∧
  (∀ {M z : ℕ}, 2 ≤ M → 2 * M ≤ (z + 1) ^ 3 → (∑ r ∈ bilateralProperRoughShell M z, pairQuadraticProjector M r) = 2 * ((goldbachWitnessRadii M).card : ℤ)) ∧
  (∀ {lp gp k t : ℕ} (P : Multiset ℕ), Nat.Prime lp → Nat.Prime gp → lp < gp → 2 ≤ k → k ≤ t → (∀ e ∈ P, 1 ≤ e) → P.card = k → P.sum = t →
    (jointOwnerPatternRows lp gp t P).card * patternDenominator P = Nat.choose (interiorPrimeCount lp gp) (k - 2) * Nat.factorial k) ∧
  (∀ {M lo hi : ℕ} (keep : ℕ → Bool) (spec : IndexedRSC5Tuple), 4 ≤ M →
    finiteAbsMass (nativeSpeciesSlice (sourceMaskedPopulation (clippedUpperWindow M lo hi) keep) spec) catalanWeightQ ≤
      (closedSpeciesCount (permittedPrimeSources keep (min (M + hi) (2 * M - 3))).card (min (M + hi) (2 * M - 3)) spec : ℚ) / ((M + max 1 lo : ℕ) : ℚ) ^ 2)

/-- Unconditional constructive proof of `GoldbachTwoArmSplitRailProjectorBundle` (`28-M3c`). -/
theorem goldbach_twoArm_splitRail_projector_bundle : GoldbachTwoArmSplitRailProjectorBundle :=
  ⟨fun hr1 hrCut hP hhits => let h := splitRail_product_and_intersection_law hr1 hrCut hP hhits; ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
   fun C Q M => (side_incidence_dual_strike_conservation C Q M).1,
   fun hcop => let h := short_wave_slot_gcd_coprime_and_cross_side_transfer hcop; ⟨h.1, h.2.2.2.1⟩,
   fun hM hcube => (bilateral_roughShell_quadratic_projector_sum hM hcube).2.2.1,
   fun P hlp hgp hlt hk ht hpos hcard hsum => (joint_owner_pattern_count_integral_and_quotient hlp hgp hlt hk ht P hpos hcard hsum).1,
   fun keep spec hM => nativeMaskedSpeciesCatalanMass_le_clippedClosedCount keep hM spec⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachTwoArmSplitRailProjectorAndCatalanClipBridge
