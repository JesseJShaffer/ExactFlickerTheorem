module

public import Goldbach.Research.PairedContinuation.GoldbachExtremisWeightedGramCSAndSignedOMCBridge
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import Goldbach.Research.PronicPairBudget.ResidueAverageDecoupling
public import ExactSpecies.RSC_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.V331
@[expose] public section

open Finset GoldbachPronicPairBudget
open Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactSpecies.RSC_canonicalDefinitions

variable {E x q : ℕ}

/-- A divisor of the target and upper arm must be the lower P-1 address itself. -/
theorem extremis_divisor_strike_iff (hx : x ∈ extremisCarrierV E)
    (hq : q ∈ extremisLateDivisorBank E) :
    q ∣ E - x ↔ q = x ∧ IsPurePk 1 x := by
  obtain ⟨hbank,hd⟩ := mem_filter.mp hq
  have hp : q.Prime := (mem_filter.mp hbank).2
  have px := (extremis_lower_prime_and_Lcd_eq_zero E).2.1 x hx
  have hle : x ≤ E := by
    have h := (mem_filter.mp hx).2.1
    exact (Nat.lt_of_sub_pos (lt_of_lt_of_le (by norm_num : 0 < 2) h)).le
  rw [Nat.dvd_sub_iff_right hle hd, Nat.prime_dvd_prime_iff_eq hp px]
  exact ⟨fun h => ⟨h,indexed_singleton px⟩,And.left⟩

theorem extremisDivisorHits_eq_inter (E : ℕ) :
    extremisDivisorHits E = extremisLateDivisorBank E ∩ extremisCarrierV E := by
  ext x
  rw [extremisDivisorHits,upperCompositeHits,mem_filter,mem_inter]
  constructor
  · rintro ⟨hx,q,hq,hdiv⟩
    exact ⟨(extremis_divisor_strike_iff hx hq |>.mp hdiv).1 ▸ hq,hx⟩
  · rintro ⟨hq,hx⟩
    exact ⟨hx,x,hq,Nat.dvd_sub (mem_filter.mp hq).2 (dvd_refl x)⟩

theorem extremisDivisorHits_subset_lateDivisorBank (E : ℕ) :
    extremisDivisorHits E ⊆ extremisLateDivisorBank E := by
  rw [extremisDivisorHits_eq_inter]
  exact inter_subset_left

/-- The product uses each prime once, even when the target has repeated factors. -/
theorem extremisLateDivisorBank_card_le_two (E : ℕ) :
    (extremisLateDivisorBank E).card ≤ 2 := by
  let F := extremisLateDivisorBank E
  rcases F.eq_empty_or_nonempty with h|⟨p,hp⟩
  · change F.card ≤ 2
    rw [h,card_empty]
    exact Nat.zero_le _
  have spec (q : ℕ) (hq : q ∈ F) : q.Prime ∧ q ∣ E ∧ icbrtNat E < q ∧ q*q ≤ E := by
    obtain ⟨hb,hd⟩ := mem_filter.mp hq
    obtain ⟨hi,hpr⟩ := mem_filter.mp hb
    exact ⟨hpr,hd,(mem_Ioc.mp hi).1,Nat.le_sqrt.mp (mem_Ioc.mp hi).2⟩
  have ep : 0 < E := (Nat.mul_pos (spec p hp).1.pos (spec p hp).1.pos).trans_le
    (spec p hp).2.2.2
  have hsub : F ⊆ E.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(spec q hq).1,(spec q hq).2.1,ep.ne'⟩
  have hd : (∏ q ∈ F, q) ∣ E :=
    (prod_dvd_prod_of_subset F E.primeFactors (fun q => q) hsub).trans (Nat.prod_primeFactors_dvd E)
  have hpow : extremisP0 E ^ F.card ≤ E := by
    rw [← prod_const]
    exact le_trans (prod_le_prod fun q hq =>
      (nextPrimeAbove_spec _).2.1 q (spec q hq).1 (spec q hq).2.2.1) (Nat.le_of_dvd ep hd)
  apply le_of_not_gt
  intro ht
  exact (extremisP0_cube_gt E).not_ge
    ((Nat.pow_le_pow_right (nextPrimeAbove_spec _).1.1.pos ht).trans hpow)

theorem extremisDivisorHits_card_le_two (E : ℕ) : (extremisDivisorHits E).card ≤ 2 :=
  (card_le_card (extremisDivisorHits_subset_lateDivisorBank E)).trans
    (extremisLateDivisorBank_card_le_two E)

theorem extremis_alpha0_denom_lower (hs : 2 ≤ (extremisCarrierV E).card) :
    (1 - (2:ℚ) / (extremisCarrierV E).card)^2 ≤
      (1 - ((extremisDivisorHits E).card:ℚ) / (extremisCarrierV E).card)^2 := by
  have hs' : (2:ℚ) ≤ (extremisCarrierV E).card := by exact_mod_cast hs
  have hd : ((extremisDivisorHits E).card:ℚ) ≤ 2 := by
    exact_mod_cast extremisDivisorHits_card_le_two E
  have hp : (0:ℚ) < (extremisCarrierV E).card := lt_of_lt_of_le (by norm_num) hs'
  exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hp).mpr hs'))
    (sub_le_sub_left (div_le_div_of_nonneg_right hd hp.le) _) 2

end
end ExactFlickerTheorem.Research.V331
