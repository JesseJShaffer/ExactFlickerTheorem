import ArcGrid
import ArcRuler
import ArcDenominator
import ArcMultiplicity
import CrossoverFloor
import RailCells
import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
variable {N H K x : ℕ}

theorem arc_fiber_inj (hn : H ≤ N) :
    Set.InjOn (fun v : ℕ × ℕ => arcPoint N v.1 v.2) ↑(arcSheet N H K) := by
  rintro ⟨t,i⟩ h ⟨u,j⟩ g he
  have ha : t < H := mem_range.mp (mem_product.mp (mem_filter.mp h).1).1
  have hb : u < H := mem_range.mp (mem_product.mp (mem_filter.mp g).1).1
  change arcPoint N t i = arcPoint N u j at he
  have ht : N-t=N-u := congrArg Prod.snd he
  have hu : t=u := by
    linarith only [ht,Nat.sub_add_cancel (ha.le.trans hn),Nat.sub_add_cancel (hb.le.trans hn)]
  subst u
  have hi : arcStart N (N-t)+2*i=arcStart N (N-t)+2*j := congrArg Prod.fst he
  exact Prod.ext rfl (show i=j by linarith only [hi])

theorem arc_fiber_bound (hh : H ≤ N) (hn : 8*K^2*H ≤ N) (x : ℕ) :
    ((arcSheet N H K).filter fun v => arcDen N v = x).card ≤ (fullCells N x).card := by
  refine card_le_card_of_injOn (fun v => arcPoint N v.1 v.2) ?_
    ((arc_fiber_inj hh).mono (Finset.coe_subset.mpr (filter_subset ..)))
  intro v hv
  obtain ⟨ha,rfl⟩ := mem_filter.mp hv
  obtain ⟨hx,hc,hu⟩ := arc_read hn ha
  have hi := (mem_filter.mp (mem_filter.mp hx).1).1
  exact mem_filter.mpr ⟨(mem_rail_cells hi _).mpr hc,hu⟩

theorem arc_cell_balance (hh : H ≤ N) (hn : 8*K^2*H ≤ N) :
    (arcSheet N H K).card ≤ ∑ x ∈ arcRows N H K, (fullCells N x).card := by
  have ht := sum_le_sum (s := arcRows N H K) fun x _ => arc_fiber_bound hh hn x
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr
    (fun v h => (show arcDen N v ∈ arcRows N H K from mem_image_of_mem _ h))] at ht
  exact ht

/-- A lower bound on distinct physical addresses. No primality assumption
is made about the addresses, their coordinates or the shell. -/
theorem arc_address_supply (hh : H ≤ N) (hk : K ≤ H)
    (hw : 4*plog N ≤ K) (hn : 8*K^2*H ≤ N) :
    H*K ≤ 2*(arcRows N H K).card*2^plog (N*N+2*N) := by
  have h := sum_le_sum (s := arcRows N H K) (fun _ hu => rail_ruler_capacity (arc_full hn hu))
  rw [←mul_sum,sum_const,smul_eq_mul] at h
  linarith only [arc_quarter_supply hh hk hw,arc_cell_balance hh hn,h]

theorem arc_full_supply (hh : H ≤ N) (hk : K ≤ H)
    (hw : 4*plog N ≤ K) (hn : 8*K^2*H ≤ N) :
    H*K ≤ 2*(fullRows N).card*2^plog (N*N+2*N) :=
  (arc_address_supply hh hk hw hn).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_card (arc_full hn))))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
