import Goldbach.Research.PairedContinuation.TargetEnvelopeBisection
import Goldbach.Research.PairedContinuation.PeanoOwnerBand

/-! The prime cofactor and primorial bisection sharpen the ten-owner
bound on the band to five physical products per prescribed target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.PairedFTDMWave (pulsePrimePairs_iff_goldbach)
open Goldbach.Research.TernaryContinuance (ThirdAt ternary_through_109783779)
open Goldbach.TernaryCrossover (IsThreeUnifiedPrimeSum)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

private def bandProducts := upperProducts 3701 (13783770-7401) 14294279
private def grids := [510510,30030,2310,210,30,6,2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checked_product_tree :
    bisectProductCap bandProducts 7401 5 grids 12 13783770 14294280 = true := by decide +kernel

/-- At most five placements of the last owners can fit opposite the
entire lower bank at one target. Squares enter once at their exact location. -/
theorem five_products_per_target {E : ℕ} (hlo : 13783770 ≤ E) (hhi : E < 14294280) :
    (productEnvelope (upperProducts 3701 (13783770-7401) 14294279) 7401 E (E+1)).card ≤ 5 :=
  bisectProductCap_sound hlo hhi checked_product_tree

set_option maxRecDepth 8192 in
/-- Exact global product and square counts from the small prime factor lists. -/
theorem band_product_and_square_counts :
    (upperProducts 3701 (13783770-7401) 14294279).card = 94 ∧
    ((upperProducts 3701 (13783770-7401) 14294279).filter fun n => n.sqrt^2 = n).card = 8 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- At this target five different products face five certified lower
primes. One is 3779 squared. All five are genuine losses in the full bank. -/
theorem five_occupied_product_rows :
    let P := productEnvelope (upperProducts 3701 (13783770-7401) 14294279) 7401 14286828 14286829
    P = {14280517, 14280841, 14283359, 14285591, 14286719} ∧
    P.card = 5 ∧ ∀ n ∈ P, (14286828-n).Prime := by
  let P := productEnvelope bandProducts 7401 14286828 14286829
  change P = _ ∧ P.card = 5 ∧ ∀ n ∈ P, (14286828-n).Prime
  have placed : P = {14280517, 14280841, 14283359, 14285591, 14286719} ∧ P.card = 5 := by
    decide +kernel
  refine ⟨placed.1, placed.2, ?_⟩
  rw [placed.1]
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- No choice of cuts or additional depth can lower the band cap to four. -/
theorem cap_four_fails (gs : List ℕ) (depth : ℕ) :
    bisectProductCap (upperProducts 3701 (13783770-7401) 14294279)
      7401 4 gs depth 13783770 14294280 = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have bad := bisectProductCap_sound (E := 14286828) (by decide) (by decide) ok
  change (productEnvelope (upperProducts 3701 (13783770-7401) 14294279) 7401 14286828 14286829).card ≤ 4 at bad
  rw [five_occupied_product_rows.2.1] at bad
  omega

/-- Six distinct winning lower addresses up to 7401 on every even target
of this band. The product cap was certified before testing the final upper pulses. -/
theorem six_winners_per_target {A E : ℕ} (hA : 0 < A) (hlo : 13783770 ≤ E)
    (hhi : E < 14294280) (he : E%2 = 0) :
    6 ≤ ((frameWinners A E).filter fun a => a ≤ 7401).card := by
  classical
  obtain ⟨block, _, hg⟩ := eleven_parent_groups (A := A) hlo hhi he
  choose a ha using hg
  have inj : Function.Injective a := by
    intro g k eqn
    exact Fin.ext ((ha g).2.2.2.1.symm.trans (eqn ▸ (ha k).2.2.2.1))
  let C := Finset.univ.image a
  have count : C.card = 11 := by simp [C, Finset.card_image_of_injective _ inj]
  have mem {p : ℕ} (hp : p ∈ C) : 3 ≤ p ∧ p ≤ 7401 ∧
      p.Prime ∧ earlierOwnersClear A 3701 (E-p) := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hb, ho, hpr, _, hc⟩ := ha g
    exact ⟨by lia [hpr.two_le], hb, hpr, hc⟩
  have b := bisected_frame_budget (A := A) (E := E) (z := 3701) (L := 13783770-7401)
    (H := 14294279) C hA (by decide) (by decide) hlo hhi checked_product_tree
    (fun p hp => by
      obtain ⟨h₃, hb, hpr, hc⟩ := mem hp
      exact ⟨hpr, h₃, hb, by omega, by omega, by omega, hc⟩)
  omega

theorem binary_from_activation_above_7147139
    (h : ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove 7147139) :
    ∀ E : ℕ, 4 ≤ E → E%2 = 0 → Nonempty (GoldbachPrimePair E) := by
  apply ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_wave_activation_and_ftdm_selector
    (A := 1) (W := 1) le_rfl Nat.one_pos _ h
  intro M hlo hhi
  exact goldbach_through_14294278 (by lia) (by lia) (by omega)

/-- For all odd targets beyond the small seeds in this range the third
prime can in fact be 7, since the verified binary interval covers N-7. -/
theorem three_small_primes_through_14294285 {A B N : ℕ} (hn : 7 ≤ N) (hi : N ≤ 14294285)
    (ho : N%2 = 1) : ∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B N c := by
  by_cases small : N < 11
  · exact TernaryContinuance.three_small_primes_through_13783771 hn (by omega) ho
  · exact ⟨7, by simp, by decide, by omega, (pulsePrimePairs_iff_goldbach ..).mpr
      (goldbach_through_14294278 (by omega) (by omega) (by omega))⟩

theorem ternary_through_110294289 {N : ℕ} (hn : 7 ≤ N) (hi : N ≤ 110294289)
    (ho : N%2 = 1) : IsThreeUnifiedPrimeSum N := by
  by_cases old : N ≤ 109783779
  · exact ternary_through_109783779 hn old ho
  · obtain ⟨w⟩ := goldbach_through_14294278 (E := N-96000011) (by omega) (by omega) (by omega)
    exact ⟨96000011, w.p₁, w.p₂, by change Nat.Prime 96000011; norm_num, w.hp₁, w.hp₂, by lia [w.h_sum]⟩

/-- The larger binary band advances the existing unrestricted Threeven handoff. -/
theorem ternary_from_remaining_threeven {N : ℕ}
    (cover : TernaryContinuance.ThreevenMURCoverageFrom 110294286)
    (hn : 7 ≤ N) (ho : N%2 = 1) : IsThreeUnifiedPrimeSum N := by
  by_cases hi : N ≤ 110294289
  · exact ternary_through_110294289 hn hi ho
  obtain ⟨hs, hp, hlo, hm⟩ := TernaryContinuance.threeven_selector (by omega : 9 ≤ N) ho
  have big : 110294286 ≤ N-TernaryContinuance.threevenTernaryPrime N := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  exact TernaryContinuance.ternary_of_third (A := 1) (B := 1)
    (c := TernaryContinuance.threevenTernaryPrime N)
    ⟨hp, by omega, TernaryContinuance.threeven_pair_of_MUR_shifts cover (by omega) big hm⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
