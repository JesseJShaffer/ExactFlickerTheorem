module

public import SharedPhysicalCutoff

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
open Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge

@[expose] public section

def lowPairSourceLabels (K Y x : ℕ) : Finset ℕ :=
  x.primeFactors.filter (fun p => K < p ∧ p ≤ Y)

private theorem low_pair_subset_product {K Y x : ℕ} {S : Finset ℕ}
    (hS : S ⊆ lowPairSourceLabels K Y x) :
    (K + 1) ^ S.card ≤ (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ≤ Y ^ S.card ∧
      (∏ p ∈ S, p) ∣ x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp (hS hp)).2.1
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp (hS hp)).2.2
  · exact (Finset.prod_dvd_prod_of_subset S x.primeFactors id
      (fun p hp => (Finset.mem_filter.mp (hS hp)).1)).trans (Nat.prod_primeFactors_dvd x)

private theorem screened_cofactor_minFac {K x v : ℕ} (hK : K < x.minFac)
    (hv : 1 < v) (hvd : v ∣ x) : K + 1 ≤ v.minFac :=
  hK.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime hv.ne').two_le
    ((Nat.minFac_dvd v).trans hvd))

private theorem low_pair_sources_proper {K Y N x : ℕ} (hx : N ^ 2 < x)
    (hYN : Y ≤ N) : lowPairSourceLabels K Y x ⊆ actualProperSources x := by
  intro p hp
  obtain ⟨hmx, _, hmy⟩ := Finset.mem_filter.mp hp
  have hpr := Nat.mem_primeFactors.mp hmx
  have hpn := hmy.trans hYN
  have hx' : N * N ≤ x := by simpa only [pow_two] using hx.le
  exact (mem_actualProperSources_iff (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hx))).mpr
    ⟨hpr.1, (Nat.mul_le_mul hpn hpn).trans hx', hpr.2.1⟩

private theorem low_pair_sources_card_le_three {K Y N x : ℕ} (hx : N ^ 2 < x)
    (hY : Y ^ 4 ≤ N ^ 2) (hK : K < x.minFac) (hwall : x < (K + 1) ^ 5) :
    (lowPairSourceLabels K Y x).card ≤ 3 := by
  by_contra! hfour
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hfour
  obtain ⟨hlo, hhi, hd⟩ := low_pair_subset_product hS
  rw [hcard] at hlo hhi
  obtain ⟨v, hv⟩ := hd
  have hv1 : 1 < v := by
    by_contra! hle
    have hb := Nat.mul_le_mul hhi hle
    rw [mul_one, ← hv] at hb
    exact (not_lt_of_ge (hb.trans hY)) hx
  have hvl := (screened_cofactor_minFac hK hv1 ⟨_, hv.trans (mul_comm _ _)⟩).trans
    (Nat.minFac_le (Nat.zero_lt_of_lt hv1))
  have hb := Nat.mul_le_mul hlo hvl
  rw [← pow_succ, ← hv] at hb
  exact (not_lt_of_ge hb) hwall

private theorem low_pair_third_forces_fourth {K Y N x : ℕ}
    (hx : N ^ 2 < x) (hY : Y ^ 4 ≤ N ^ 2) (hY1 : 1 ≤ Y) (hYN : Y ≤ N)
    (hK : K < x.minFac) (hwall : x < (K + 1) ^ 5) (hproper : x ≤ (K + 1) ^ 3 * N)
    (hcard : (lowPairSourceLabels K Y x).card = 3) :
    4 ≤ (actualProperSources x).card := by
  let S := lowPairSourceLabels K Y x
  obtain ⟨hlo, hhi, hd⟩ := low_pair_subset_product (S := S) Finset.Subset.rfl
  change S.card = 3 at hcard
  rw [hcard] at hlo hhi
  obtain ⟨v, hv⟩ := hd
  have hvY : Y < v := by
    by_contra! hle
    have hb := Nat.mul_le_mul hhi hle
    rw [← pow_succ, ← hv] at hb
    exact (not_lt_of_ge (hb.trans hY)) hx
  have hv1 := hY1.trans_lt hvY
  have hmin := screened_cofactor_minFac hK hv1 ⟨_, hv.trans (mul_comm _ _)⟩
  have hp : v.Prime := by
    by_contra hcomp
    have hsq := (Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hv1) hcomp)
    have hb := Nat.mul_le_mul hlo hsq
    rw [← pow_add, ← hv] at hb
    exact (not_lt_of_ge hb) hwall
  have hvr : v ≤ N := by
    by_contra! hvN
    have hb := Nat.mul_lt_mul_of_pos_left hvN (show 0 < (K + 1) ^ 3 by positivity)
    exact (not_lt_of_ge hproper)
      (hb.trans_le (hv.symm ▸ Nat.mul_le_mul_right v hlo))
  have hx1 : 1 ≤ x := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hx)
  have hx' : N * N ≤ x := by simpa only [pow_two] using hx.le
  have hvs : v ∈ actualProperSources x :=
    (mem_actualProperSources_iff hx1).mpr
      ⟨hp, (Nat.mul_le_mul hvr hvr).trans hx', ⟨_, hv.trans (mul_comm _ _)⟩⟩
  have hsub : insert v S ⊆ actualProperSources x := by
    intro p hpS
    rcases Finset.mem_insert.mp hpS with rfl | hm
    · exact hvs
    · exact low_pair_sources_proper hx hYN hm
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem
      (fun hm => (not_lt_of_ge (Finset.mem_filter.mp hm).2.2) hvY), hcard] at hle
  exact hle

/-- Every pair in the low-source catalog earns one full unit of the V3
repeat credit on a screened row. A row with three selected sources has
a fourth proper source by the product wall. -/
theorem low_pair_unit_repeat_credit {K Y N x : ℕ}
    (hx : N ^ 2 < x) (hY : Y ^ 4 ≤ N ^ 2) (hY1 : 1 ≤ Y) (hYN : Y ≤ N)
    (hK : K < x.minFac) (hwall : x < (K + 1) ^ 5) (hproper : x ≤ (K + 1) ^ 3 * N) :
    (lowPairSourceLabels K Y x).card.choose 2 ≤ shadowMMinus x x - 1 := by
  have hx1 := Nat.succ_le_of_lt (Nat.zero_lt_of_lt hx)
  rw [← wave_geode_rank_eq_native_shadow hx1]
  have hcap := low_pair_sources_card_le_three hx hY hK hwall
  by_cases h : (lowPairSourceLabels K Y x).card = 3
  · rw [h]
    norm_num [Nat.choose_two_right]
    exact Nat.le_sub_of_add_le (low_pair_third_forces_fourth hx hY hY1 hYN hK hwall hproper h)
  · have hc := Finset.card_le_card (low_pair_sources_proper (K := K) hx hYN)
    have hlt := hcap.lt_of_ne h
    interval_cases (lowPairSourceLabels K Y x).card <;> norm_num [Nat.choose_two_right] at *
    exact Nat.le_sub_of_add_le hc

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
