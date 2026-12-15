import PronicFixedMass
import FixedScreenColumns
import RemainingCrossings
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.GoldbachCondX1RowSpaceAndBDHFano.GoldbachCondX1RowSpaceDualAndSignedCrossRoom
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhRelayAnchors

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FirstWave CubicRSCTrapezoidGrammar GoldbachCondX1RowSpaceAndBDHFano
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b : ℕ}

def activeMiddle (N b : ℕ) :=
  (Ico b (gridRoot N)).filter (fun t => fixedCharge N (t+1) ≠ 0)

def crossingWeight (N b : ℕ) :=
  signMass (activeMiddle N b) (fun t => (fixedCharge N (t+1):ℚ)) (fun t => 1/(t:ℚ))

theorem crossing_weight_lt_one (hn : 16 ≤ N) (hb : N.sqrt ≤ b) :
    crossingWeight N b < 1 := by
  have hs : 4 ≤ N.sqrt := Nat.le_sqrt.mpr hn
  have hz : N.sqrt ≤ gridRoot N := outer_cut_ge N
  have hu : (gridRoot N)^3 ≤ (N.sqrt+1)^4 := by
    have hl : N+1 ≤ (N.sqrt+1)*(N.sqrt+1) := Nat.lt_succ_sqrt N
    apply le_trans (icbrtNat_spec (N*N+2*N)).1
    nlinarith only [Nat.mul_le_mul hl hl]
  have hh (T : Finset ℕ) (ht : T ⊆ activeMiddle N b) : (∑ t ∈ T, (1:ℚ)/t) < 1 := by
    apply predecessor_mass_lt_one hs hz hu
    · exact fun i hi => mem_Ico.mpr ⟨hb.trans (mem_Ico.mp (mem_filter.mp (ht hi)).1).1,
        (mem_Ico.mp (mem_filter.mp (ht hi)).1).2⟩
    intro t h
    obtain ⟨hi,hc⟩ := mem_filter.mp (ht h)
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    exact by_contra fun hp => hc (charge_composite_zero (by linarith) (hb.trans l) r hp)
  exact max_lt (hh _ (filter_subset _ _)) (hh _ (filter_subset _ _))

theorem crossing_signed_square (hn : 4 ≤ N) (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) :
    (unspent N b:ℚ)^2 ≤ crossingWeight N b * (fixedMoment N b:ℚ) := by
  let S := activeMiddle N b
  have hpos (t) (ht : t ∈ S) : 0 < (1:ℚ)/t := by
    have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr hn
    have h0 : 0 < t := (show 0 < b by linarith).trans_le (mem_Ico.mp (mem_filter.mp ht).1).1
    positivity
  have hh := signed_mass_cs S (fun t => (fixedCharge N (t+1):ℚ)) (fun t => 1/(t:ℚ))
    (fun t h => (hpos t h).le) (fun t h he => False.elim ((hpos t h).ne' he))
  have he : ∑ t ∈ S, (fixedCharge N (t+1):ℚ) = (unspent N b:ℚ) := by
    rw [fixed_column_suffix hn hb hz,Int.cast_sum]
    apply sum_subset (filter_subset _ _)
    intro t ht h
    have hz' : fixedCharge N (t+1) = 0 := by_contra fun he => h (mem_filter.mpr ⟨ht,he⟩)
    simp [hz']
  have hd : ∑ t ∈ S, (fixedCharge N (t+1):ℚ)^2 / (1/(t:ℚ)) = (fixedMoment N b:ℚ) := by
    simp only [fixedMoment,Int.cast_sum,Int.cast_pow,Int.cast_mul,Int.cast_natCast,
      div_div_eq_mul_div,div_one,mul_comm _ (_:ℚ)]
    apply sum_subset (filter_subset _ _)
    intro t ht h
    have hz' : fixedCharge N (t+1) = 0 := by_contra fun he => h (mem_filter.mpr ⟨ht,he⟩)
    simp [hz']
  rw [he,hd] at hh
  exact hh

theorem crossing_integer_square (hn : 16 ≤ N) (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N)
    (hu : unspent N b ≠ 0) : (unspent N b)^2 < fixedMoment N b := by
  have h := crossing_signed_square (by linarith) hb hz
  have he : 0 < (fixedMoment N b:ℚ) := by
    have hh : 0 ≤ (fixedMoment N b:ℚ) := by
      simp only [fixedMoment,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
      exact sum_nonneg fun _ _ => by positivity
    exact lt_of_le_of_ne hh fun e => by
      rw [←e,mul_zero] at h
      exact (sq_pos_of_ne_zero (show (unspent N b:ℚ) ≠ 0 by exact_mod_cast hu)).not_ge h
  exact_mod_cast h.trans_lt (mul_lt_of_lt_one_left he (crossing_weight_lt_one hn hb))

/-- Every empty shell forces this strict opposite inequality at every nonzero supply. -/
theorem missed_crossing_square (hn : 1 ≤ N) (hm : ¬ShellPrime N)
    (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N)
    (hs : (headRows N b).card ≠ bilateralGrid N b N) :
    ((headRows N b).card - (bilateralGrid N b N:ℤ))^2 < fixedMoment N b := by
  have h16 : 16 ≤ N := by
    have h30 : 30 ≤ N := le_of_not_gt fun h => hm (first_thirty_shells hn h)
    linarith
  have h0 : ((shellSet N).filter Nat.Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hx,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact hm ⟨p,hp,hl,by nlinarith⟩
  have he := unspent_grid_step hb hz
  rw [h0,card_empty,Int.natCast_zero,zero_add] at he
  rw [he]
  apply crossing_integer_square h16 hb hz
  rw [←he]
  exact sub_ne_zero.mpr (by exact_mod_cast hs)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
