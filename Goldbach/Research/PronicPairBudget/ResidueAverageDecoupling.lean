module

public import Goldbach.Research.PronicPairBudget.ExtremisPairBudget
public import Goldbach.Research.PronicPairBudget.PronicRungBracket
public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
public import ExactSpecies.RSC_canonicalDefinitions
public import ExactSpecies.PrimeEX.DehydratingPrimeEx
public import LimitsAndBounds.GPFownershipRules
public import Operations.OMC.OMC5iBER_Definition
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.GoldbachPronicPairBudget

@[expose] public section

open Finset
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
open ExactSpecies.RSC_canonicalDefinitions ExactSpecies.PrimeEX.DehydratingPrimeEx
open LimitsAndBounds.GPFownershipRules Operations.OMC.OMC5iBER_Definition
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

/-- Fixed on a cube-root rung. The two-arm filter is imposed only on the carrier. -/
def P_ext (E : ℕ) : Finset ℕ :=
  (Ico 7 (extremisP0 E ^ 2)).filter fun x => x.Prime ∧ icbrtNat E < x
def residueFiber (P : Finset ℕ) (q r : ℕ) := P.filter fun x => x % q = r
def residuePairs (P : Finset ℕ) (q r : ℕ) := orderedMass (residueFiber P q r).card
/-- Symmetric natural difference. Either orientation of an ordered pair counts. -/
def coincidentPairs (P : Finset ℕ) (q : ℕ) :=
  P.offDiag.filter fun a => q ∣ (a.1 - a.2) + (a.2 - a.1)
def residueAverageRat (P Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q, (q:ℚ) * (∑ r ∈ Ico 1 q, residuePairs P q r : ℕ) / (q - 1 : ℚ)
def headPrimorial (E : ℕ) := primorialUpTo (icbrtNat E)

variable {P Q S : Finset ℕ} {E E' q x : ℕ}

theorem fixed_prime_rung (h : icbrtNat E = icbrtNat E') : P_ext E = P_ext E' := by
  simp only [P_ext,extremisP0,h]

theorem indexed_singleton (hp : x.Prime) : IsPurePk 1 x := by
  have hs : primeSupportFinset x = {x} := by
    ext r
    rw [mem_singleton,mem_primeSupportFinset_iff hp.pos]
    exact ⟨fun ⟨hr,hd⟩ => (Nat.prime_dvd_prime_iff_eq hr hp).mp hd,
      by rintro rfl; exact ⟨hp,dvd_refl _⟩⟩
  simp only [IsPurePk,indexedRSC5Of,hs,sum_singleton,eDepthExec_prime_eq hp hp]
  exact ⟨hp.pos,rfl,rfl,rfl⟩

theorem extremis_subset_P_ext (E : ℕ) : extremisCarrierV E ⊆ P_ext E := by
  intro x hx
  have hp := (extremis_lower_prime_and_Lcd_eq_zero E).2.1 x hx
  obtain ⟨hr,_,hb,_⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hr,hp,lt_of_not_ge fun h =>
    (bilatHeadRough_iff _ _).mp hb x hp h (dvd_refl _)⟩

theorem carrier_indexed_one (h : x ∈ extremisCarrierV E) : IsPurePk 1 x :=
  indexed_singleton (mem_filter.mp (extremis_subset_P_ext E h)).2.1

theorem pairMass_mono (hs : S ⊆ P) (E : ℕ) (Q : Finset ℕ) :
    pairMassRat S E Q ≤ pairMassRat P E Q := by
  refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  have h : armRightCount S E q ≤ armRightCount P E q :=
    card_le_card fun _ hx => mem_filter.mpr ⟨hs (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right h _)

theorem carrier_pairMass_le (E : ℕ) (Q : Finset ℕ) :
    pairMassRat (extremisCarrierV E) E Q ≤ pairMassRat (P_ext E) E Q :=
  pairMass_mono (extremis_subset_P_ext E) E Q

theorem symmetric_step_iff (x y q : ℕ) :
    q ∣ (x-y)+(y-x) ↔ x%q = y%q := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,← Nat.modEq_iff_dvd' h]
    rfl
  · rw [Nat.sub_eq_zero_of_le h,add_zero,← Nat.modEq_iff_dvd' h,eq_comm]
    rfl

theorem residue_average_identity (P : Finset ℕ) (hq : 0 < q) :
    ∑ r ∈ range q, residuePairs P q r = (coincidentPairs P q).card := by
  let A := coincidentPairs P q
  calc
    _ = ∑ r ∈ range q, (A.filter fun a => a.1 % q = r).card := by
      refine sum_congr rfl fun r _ => ?_
      have he : (A.filter fun a => a.1 % q = r) = (residueFiber P q r).offDiag := by
        ext ⟨x,y⟩
        simp only [A,coincidentPairs,residueFiber,mem_filter,mem_offDiag,symmetric_step_iff]
        exact ⟨fun ⟨⟨⟨hx,hy,hn⟩,hm⟩,hr⟩ => ⟨⟨hx,hr⟩,⟨hy,hm.symm.trans hr⟩,hn⟩,
          fun ⟨⟨hx,hr⟩,⟨hy,hs⟩,hn⟩ => ⟨⟨⟨hx,hy,hn⟩,hr.trans hs.symm⟩,hr⟩⟩
      rw [he,offDiag_card,residuePairs,orderedMass,Nat.mul_sub,mul_one]
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter A (range q) (fun a => a.1 % q),
        filter_true_of_mem (fun a _ => mem_range.mpr (Nat.mod_lt a.1 hq))]

theorem zero_residue_pairs (E : ℕ) (hp : q.Prime) : residuePairs (P_ext E) q 0 = 0 := by
  have he : ∀ a ∈ residueFiber (P_ext E) q 0, q = a :=
    fun _ ha => (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp (mem_filter.mp ha).1).2.1).mp
      (Nat.dvd_of_mod_eq_zero (mem_filter.mp ha).2)
  have h : (residueFiber (P_ext E) q 0).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => (he a ha).symm.trans (he b hb)
  rw [residuePairs,orderedMass,Nat.sub_eq_zero_of_le h,mul_zero]

theorem nonzero_residue_average (E : ℕ) (hp : q.Prime) :
    ∑ r ∈ Ico 1 q, residuePairs (P_ext E) q r = (coincidentPairs (P_ext E) q).card := by
  rw [← residue_average_identity _ hp.pos,range_eq_Ico,← insert_Ico_add_one_left_eq_Ico hp.pos,
    sum_insert (by simp),zero_residue_pairs E hp,zero_add]
  rfl

theorem residue_average_pairs (E : ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    residueAverageRat (P_ext E) Q =
      ∑ q ∈ Q, (q:ℚ) * (coincidentPairs (P_ext E) q).card / (q - 1 : ℚ) := by
  refine sum_congr rfl fun q h => ?_
  rw [nonzero_residue_average E (hQ _ h)]

theorem active_residue (he : 50 ≤ E) (h : q ∈ extremisLateUnshieldedBank E) :
    E % q ∈ Ico 1 q ∧ armRightHits (P_ext E) E q = residueFiber (P_ext E) q (E % q) := by
  obtain ⟨hp,_,_,hd⟩ := late_prime_bounds h
  refine ⟨mem_Ico.mpr ⟨Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd),Nat.mod_lt _ hp.pos⟩,?_⟩
  ext x
  simp only [armRightHits,residueFiber,mem_filter]
  refine and_congr_right fun hx => ?_
  have hl := (mem_Ico.mp (mem_filter.mp hx).1).2
  have hxE := (hl.trans_le (extremisP0_sq_le_half_of_ge_50 he)).le.trans (Nat.div_le_self E 2)
  exact (Nat.modEq_iff_dvd' hxE).symm

theorem late_head_coprime (h : q ∈ extremisLateUnshieldedBank E) :
    (∀ p : ℕ, p.Prime → p ≤ icbrtNat E → q.Coprime p) ∧ q.Coprime (headPrimorial E) := by
  obtain ⟨hp,hc,_⟩ := late_prime_bounds h
  exact ⟨fun p hpp hl => (Nat.coprime_primes hp hpp).mpr (hl.trans_lt hc).ne',
    hp.coprime_iff_not_dvd.mpr fun hd => hc.not_ge ((prime_dvd_primorialUpTo_iff hp).mp hd)⟩

/-- Read the OMC complementary coordinate before lifting it to the entire head wave. -/
theorem orthogonal_quotient_lift (x : ℕ) (h : q ∈ extremisLateUnshieldedBank E) :
    let W := headPrimorial E
    let a := (mkOMCComplementFiberEntry (E-x) q).qr
    q.Coprime W ∧ W*q * (a.1 / W) + (a.2 + q*(a.1 % W)) = E-x ∧ a.2 + q*(a.1 % W) < W*q :=
  ⟨(late_head_coprime h).2, lifted_quotient_remainder_identity (E-x) q (headPrimorial E)
    (late_prime_bounds h).1.pos (primorialUpTo_pos _)⟩

theorem P_ext_active_mass (he : 50 ≤ E) :
    pairMassRat (P_ext E) E (extremisLateUnshieldedBank E) =
      ∑ q ∈ extremisLateUnshieldedBank E, (q:ℚ) * residuePairs (P_ext E) q (E%q) := by
  refine sum_congr rfl fun q hq => ?_
  rw [armRightCount,(active_residue he hq).2]
  rfl

/-- A late modulus owns either order of a given pair of the fixed set exclusively. -/
theorem fixed_disjoint (E : ℕ) : (↑(extremisLateUnshieldedBank E) : Set ℕ).PairwiseDisjoint
    (coincidentPairs (P_ext E)) := by
  intro a ha b hb hab
  obtain ⟨pa,_,la,_⟩ := late_prime_bounds ha
  obtain ⟨pb,_,lb,_⟩ := late_prime_bounds hb
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  obtain ⟨h,hd⟩ := mem_filter.mp hx
  obtain ⟨hm,hn,hne⟩ := mem_offDiag.mp h
  have hdiv := ((Nat.coprime_primes pa pb).mpr hab).mul_dvd_of_dvd_of_dvd hd (mem_filter.mp hy).2
  have lux := (mem_Ico.mp (mem_filter.mp hm).1).2
  have luy := (mem_Ico.mp (mem_filter.mp hn).1).2
  rw [pow_two] at lux luy
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · rw [Nat.sub_eq_zero_of_le hxy.le,zero_add] at hdiv
    exact luy.not_ge ((Nat.mul_le_mul la lb).trans
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hdiv).trans (Nat.sub_le _ _)))
  · rw [Nat.sub_eq_zero_of_le hyx.le,add_zero] at hdiv
    exact lux.not_ge ((Nat.mul_le_mul la lb).trans
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt hyx) hdiv).trans (Nat.sub_le _ _)))

theorem total_residue_cap (E : ℕ) :
    ∑ q ∈ extremisLateUnshieldedBank E, ∑ r ∈ Ico 1 q, residuePairs (P_ext E) q r ≤
      orderedMass (P_ext E).card := by
  have h : (extremisLateUnshieldedBank E).biUnion (coincidentPairs (P_ext E)) ⊆
      (P_ext E).offDiag := fun _ ha => by
    obtain ⟨_,_,hb⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hb).1
  have ht := card_le_card h
  rw [card_biUnion (fixed_disjoint E),offDiag_card] at ht
  rw [orderedMass,Nat.mul_sub,mul_one]
  exact le_trans (sum_le_sum fun q hq => (nonzero_residue_average E
    (late_prime_bounds hq).1).le) ht

end

end ExactFlickerTheorem.Research.GoldbachPronicPairBudget
