import NetPairRows
import PairExposure
import LagOwnerSplit
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import PairDuplicateCost
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {A S : Finset ℕ} {N b p : ℕ} {f : ℕ → ℤ}

theorem net_pair_cover (ha : A ⊆ shellSet N) (hs : ∀ q ∈ S, q.Prime) (hp : p ∈ S) :
    (netRows A f p).offDiag ⊆ ownedPairs A S f p ∪
      (S.filter (p < ·)).biUnion (fun q => commonPairs N (p*q)) := by
  intro xy hxy
  by_cases h : ∀ q ∈ S, q ∣ xy.1 → q ∣ xy.2 → q ≤ p
  · exact mem_union_left _ (mem_filter.mpr ⟨hxy,h⟩)
  push Not at h
  obtain ⟨q,hq,hx,hy,hlt⟩ := h
  have hc := (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hlt.ne
  obtain ⟨hh,hk,he⟩ := mem_offDiag.mp hxy
  obtain ⟨a,d,_⟩ := net_row_mem hh
  obtain ⟨b,e,_⟩ := net_row_mem hk
  exact mem_union_right _ (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,hlt⟩,
    mem_offDiag.mpr ⟨mem_filter.mpr ⟨ha a,hc.mul_dvd_of_dvd_of_dvd d hx⟩,
      mem_filter.mpr ⟨ha b,hc.mul_dvd_of_dvd_of_dvd e hy⟩,he⟩⟩)

theorem lost_pairs_one (ha : A ⊆ shellSet N) (hs : ∀ q ∈ S, q.Prime)
    (hf : ∀ x, f x ≤ 1) (hp : p ∈ S) :
    ((p * (netSlots A f p * (netSlots A f p-1)):ℕ):ℚ) ≤
      ((p*(ownedPairs A S f p).card:ℕ):ℚ) + 8*(N:ℚ)^2*(1/(p:ℚ)^2) := by
  let U := S.filter (p < ·)
  have he := (card_le_card (net_pair_cover (f:=f) ha hs hp)).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [offDiag_card,net_row_count A p hf,←Nat.mul_sub_one] at he
  have hm := Nat.mul_le_mul_left p he
  rw [mul_add,mul_sum] at hm
  apply le_trans (Nat.cast_le (α:=ℚ) |>.mpr hm)
  rw [Nat.cast_add,Nat.cast_sum]
  apply add_le_add le_rfl
  have hp0 := (hs p hp).pos
  refine le_trans (b:=∑ q ∈ U, (8*(N:ℚ)^2/p)*(1/(q:ℚ)^2)) (sum_le_sum ?_) ?_
  · intro q hq
    rw [Nat.cast_mul]
    exact common_pairs_charge N hp0 (hs q (mem_filter.mp hq).1).pos
  rw [←mul_sum]
  have hw : ∑ q ∈ U, 1/(q:ℚ)^2 ≤ 1/(p:ℚ) :=
    finite_inverse_squares hp0 (fun _ h => (mem_filter.mp h).2)
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 8*(N:ℚ)^2/p)).trans_eq (by ring)

theorem split_pair_price (h2 : 2 ≤ b) (hs : S ⊆ gapPrimes b N)
    (hf : ∀ x, f x ≤ 1) :
    let A := headRows N b
    (pairExposure A S f:ℚ) ≤ ownedExposure A S f +
      8*(N:ℚ)^2*(∑ p ∈ S with p ≤ N.sqrt, 1/(p:ℚ)^2) := by
  dsimp only
  rw [pairExposure,ownedExposure,Nat.cast_sum,Nat.cast_sum,mul_sum,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  split
  · exact lost_pairs_one (show headRows N b ⊆ shellSet N from filter_subset ..)
      (fun q hq => (mem_filter.mp (hs hq)).2) hf hp
  · rename_i hbig
    rw [large_net_kept h2 hs hp (lt_of_not_ge hbig),offDiag_card,net_row_count _ _ hf,
      Nat.mul_sub_one,add_zero]

theorem disjoint_pair_price (h2 : 2 ≤ b) (hs : S ⊆ gapPrimes b N)
    (hf : ∀ x, f x ≤ 1) :
    let A := headRows N b
    (pairExposure A S f:ℚ) ≤ ownedExposure A S f + 8*(N:ℚ)^2/b := by
  refine le_trans (split_pair_price h2 hs hf) (add_le_add le_rfl ?_)
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (finite_inverse_squares (by linarith : 0 < b)
      (fun _ h => (mem_Ioc.mp (mem_filter.mp (hs (mem_filter.mp h).1)).1).1)) (by positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
