import ExactSpecies.SignedRSC_CarrierBridge
import AnalyticColumnLift
import AnalyticBandGrid
import PureColumnInjection
import PureOwnerFold
import StablePrimeRanks
import RankRulerSchedule
import UnitColumnPacking
import GatedColumn
import PackedUnitBudget
import ChargedColumns
import OwnerPairs
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource

open Topologies.Domains.ExactExponentDomains_PrimeEx

theorem whole_column_reach {N d : ℕ} (hd : 1 ≤ d) (hn : d ≤ N) :
    N ≤ d*(markedColumn (N*N) (2*N) d).card := by
  have h := gated_single_shift hd (N*N) (2*N)
  have hm : (gatedColumn (N*N) (2*N) 1 d).card = (markedColumn (N*N) (2*N) d).card := by
    rw [markedColumn,Nat.card_Ioc]
    rw [←ExactSpecies.SignedRSC_CarrierBridge.powerStrikeInterval_card_eq_floor_diff
      (Nat.le_add_right _ _) hd]
    simp [gatedColumn,ExactSpecies.SignedRSC_CarrierBridge.powerStrikeInterval]
  rw [hm] at h
  linarith only [h,hn,Nat.mod_lt (N*N+2*N) hd,Nat.zero_le (N*N%d)]

theorem stacked_short_bill {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    bankExponent N*(∑ v ∈ pureOwners N (rankRuler N), (shortFaces v).card) ≤
      5*unitVisits N (primorialUpTo (rankRuler N)) := by
  let W := primorialUpTo (rankRuler N)
  have hz := (rank_ruler_under hl).2
  apply (Nat.mul_le_mul_left _ (short_face_transpose hz)).trans
  have hs : unitColumns W N.sqrt ⊆ unitColumns W N := fun i hi => mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hi).1).trans_le (Nat.sqrt_le_self _)),
     (mem_filter.mp hi).2⟩
  rw [unitVisits]
  apply le_trans _ (Nat.mul_le_mul_left 5
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ht,hc⟩ := mem_filter.mp hi
  have hd := Nat.succ_pos i
  have hu : i+1 ≤ N.sqrt := mem_range.mp ht
  have hp := short_stack_cap hl hd hu hc
  have he := whole_column_reach hd (hu.trans (Nat.sqrt_le_self _))
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith only [he,hp]

theorem pure_exponential_bill {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) :
    (bankExponent N)^2 * (∑ v ∈ pureOwners N (rankRuler N), 2^bigOmega (pairAddress v)) ≤
      240*N*(Nat.log 2 N+1) := by
  have he := sum_congr rfl (fun v hv => pure_short_faces (N:=N) (z:=rankRuler N) (v:=v) hv)
  rw [←he,←mul_sum]
  have hx := Nat.mul_le_mul_left (bankExponent N) (stacked_short_bill hl)
  have hh := packed_bank_visits (b:=bankExponent N) (rank_ruler_under hl).2
  change (bankExponent N+2)*unitVisits N (primorialUpTo (rankRuler N)) ≤ _ at hh
  linarith only [hx,hh,Nat.zero_le (unitVisits N (primorialUpTo (rankRuler N)))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
