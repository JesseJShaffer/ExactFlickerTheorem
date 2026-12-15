import OwnerDividendColumns
import OwnerPairs
import StablePrimeRanks
import RimCut
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def remoteOwners (N z D : ℕ) :=
  (pureOwners N z).filter (fun v => N*D < v.1)

def remoteColumns (N z J : ℕ) :=
  (properColumns N z).filter (fun d => d ≤ J)

theorem remote_owner_column {N z D : ℕ} (hd : 1 ≤ D) {v : ℕ × ℕ}
    (hv : v ∈ remoteOwners N z D) : v.2+1 ≤ rimCut N D := by
  obtain ⟨h,hp⟩ := mem_filter.mp hv
  exact le_of_not_gt fun he => hp.not_ge
    (near_owner_source hd (mem_filter.mp (mem_sdiff.mp h).1).1 he)

theorem remote_faces_identical {N z D : ℕ} (hd : 1 ≤ D) {v : ℕ × ℕ}
    (hv : v ∈ remoteOwners N z D) :
    properFaces N z v =
      (remoteColumns N z (rimCut N D)).filter (fun d => d ∣ v.2+1) := by
  ext d
  simp only [properFaces,remoteColumns,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,(Nat.le_of_dvd (Nat.succ_pos _) h.2).trans
    (remote_owner_column hd hv)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem remote_columns_partition {N z J : ℕ} (hj : 1 ≤ J) :
    (properColumns N z).filter (fun d => J < d) =
      (Ioc J N).filter (fun d => d.Coprime (PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo z)) := by
  ext d
  simp only [properColumns,mem_filter,mem_Ioc,mem_Icc]
  exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h =>
    ⟨⟨⟨by linarith only [h.1.1,hj],h.1.2⟩,h.2⟩,h.1.1⟩⟩
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
