import RemoteColumns
import OwnerPairs
import EarlierLabelCells
import ChargedColumns
import StablePrimeRanks
import GatedColumn
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource

def heldDemand (N z D d : ℕ) :=
  ∑ v ∈ (remoteOwners N z D).filter (fun v => d ∣ v.2+1), heldTime N v.1 v.2

/-- Actual hits on each of the shifted windows, retaining their physical
address, before summing the multiplicities of the holds. -/
theorem held_demand_fits {N z : ℕ} (hz : z ≤ N) (D d : ℕ) :
    heldDemand N z D d ≤ ∑ s ∈ range (N/3),
      (gatedColumn (N*N+s) (2*N-N/3) (primorialUpTo z) d).card := by
  simp only [heldDemand,heldTime,card_filter]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  rw [←card_filter]
  apply card_le_card_of_injOn pairAddress
  · intro v hv
    obtain ⟨he,hp⟩ := mem_filter.mp hv
    obtain ⟨hr,hd⟩ := mem_filter.mp he
    obtain ⟨ha,hc⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hr).1).1
    obtain ⟨hn,hq,_⟩ := paid_pair_spec ha
    have hg := hq.coprime_iff_not_dvd.mpr (mt (prime_dvd_primorialUpTo_iff hq).mp
      (hz.trans_lt hn).not_ge)
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
    have hj := Nat.succ_pos v.2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hj).mp hl,
      (Nat.le_div_iff_mul_le hj).mp hu⟩,Nat.coprime_mul_iff_left.mpr ⟨hg,hc⟩,
      dvd_mul_of_dvd_right hd _⟩
  exact (paid_address_unique N).mono (fun _ h =>
    (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1).1)

theorem held_demand_active {N z D d : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ remoteOwners N z D) (hd : d ∣ v.2+1) :
    heldTime N v.1 v.2 ≤ heldDemand N z D d :=
  single_le_sum (f:=fun v : ℕ × ℕ => heldTime N v.1 v.2)
    (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hv,hd⟩)
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
