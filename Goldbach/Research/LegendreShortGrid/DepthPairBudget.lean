import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
variable {N b x p q : ℕ}

def rungShare (N p : ℕ) : ℚ := (Nat.log 2 p:ℚ) / Nat.log 2 (N*N+2*N)

def rungPair (N p q : ℕ) : ℚ :=
  if p ≠ q ∧ (p*q)^6 ≤ N^7 then rungShare N p else 0

theorem rung_pair_nonneg : 0 ≤ rungPair N p q := by
  unfold rungPair rungShare
  split <;> positivity

theorem rung_pair_le : rungPair N p q ≤ rungShare N p := by
  unfold rungPair rungShare
  split <;> first | exact le_rfl | positivity

theorem rung_support (hx : x ∈ headRows N b) :
    (gapPrimes b N).filter (· ∣ x) = actualProperSources x := by
  obtain ⟨ha,hr⟩ := mem_filter.mp hx
  ext p
  simp only [gapPrimes,mem_filter,mem_Ioc,proper_read_on_shell ha]
  exact ⟨fun h => ⟨h.1.2,h.1.1.2,h.2⟩, fun h =>
    ⟨⟨⟨above_bank_iff.mp hr p h.1 h.2.2,h.2.1⟩,h.1⟩,h.2.2⟩⟩

/-- The entire simultaneous proper-source column costs at most one binary height. -/
theorem rung_share_budget (hx : x ∈ headRows N b) :
    ∑ p ∈ actualProperSources x, rungShare N p ≤ 1 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  have hx0 := (Nat.zero_le _).trans_lt hl
  have hs : actualProperSources x ⊆ x.primeFactors := by
    intro p hp
    obtain ⟨pp,_,dp⟩ := (proper_read_on_shell (mem_filter.mp hx).1).mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,dp,hx0.ne'⟩
  have hp : 2^(∑ p ∈ actualProperSources x, Nat.log 2 p) ≤ N*N+2*N := by
    rw [←prod_pow_eq_pow_sum]
    refine le_trans (b:=∏ p ∈ actualProperSources x, p)
      (prod_le_prod fun p h => Nat.pow_log_le_self _
        ((Nat.mem_primeFactors.mp (hs h)).1.ne_zero)) ?_
    exact (Nat.le_of_dvd hx0 ((prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans
      (Nat.prod_primeFactors_dvd _))).trans hu
  unfold rungShare
  simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum]
  rw [←div_eq_mul_inv]
  by_cases h : Nat.log 2 (N*N+2*N) = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity : (0:ℚ) < Nat.log 2 (N*N+2*N)),one_mul]
  exact_mod_cast Nat.le_log_of_pow_le (by norm_num : 1 < (2:ℕ)) hp

theorem rung_row_bound (hx : x ∈ headRows N b) :
    let S := (gapPrimes b N).filter (· ∣ x)
    1 + (∑ p ∈ S, ∑ q ∈ S, rungPair N p q) ≤
      (if x.Prime then (1:ℚ) else 0) + S.card := by
  dsimp only
  rw [rung_support hx]
  let S := actualProperSources x
  by_cases he : S = ∅
  · have hp : x.Prime := (band_empty_iff (z:=0) (mem_filter.mp hx).1).mp
      (by simp [lowerBand,upperBand,show actualProperSources x = ∅ from he])
    simp [hp,show actualProperSources x = ∅ from he]
  have hs : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have h (p : ℕ) (hp : p ∈ S) :
      ∑ q ∈ S, rungPair N p q ≤ (↑(S.card-1):ℚ)*rungShare N p := by
    rw [←sum_erase_add _ _ hp,show rungPair N p p = 0 by simp [rungPair],add_zero]
    refine (sum_le_sum fun q (_ : q ∈ S.erase p) => rung_pair_le).trans ?_
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hp]
  have hi := sum_le_sum h
  rw [←mul_sum] at hi
  have hq := hi.trans (mul_le_mul_of_nonneg_left (rung_share_budget hx) (by positivity))
  rw [Nat.cast_sub hs,Nat.cast_one,mul_one] at hq
  change 1 + (∑ p ∈ S, ∑ q ∈ S, rungPair N p q) ≤ _ + (S.card:ℚ)
  split <;> linarith only [hq]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
