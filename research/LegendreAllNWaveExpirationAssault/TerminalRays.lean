import RemoteColumns
import OwnerDividendColumns
import OwnerPairs
import StablePrimeRanks
import EarlierLabelCells
import RimCut
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


def terminalRays (N z D j : ℕ) :=
  (remoteOwners N z D).filter (fun v => v.2+1=j)

def liveRays (N z D j : ℕ) :=
  (terminalRays N z D j).filter (fun v => 0 < heldTime N v.1 v.2)

theorem terminal_mark_mem {N z D : ℕ} (hd : 1 ≤ D) {v : ℕ × ℕ}
    (hv : v ∈ remoteOwners N z D) : v.2+1 ∈ remoteColumns N z (rimCut N D) := by
  obtain ⟨he,hc⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1
  obtain ⟨_,_,h1,h2,_⟩ := paid_pair_spec he
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,hc⟩,remote_owner_column hd hv⟩

theorem terminal_ray_partition {M : Type*} [AddCommMonoid M] {N z D : ℕ} (hd : 1 ≤ D)
    (f : ℕ × ℕ → M) :
    (∑ j ∈ remoteColumns N z (rimCut N D), ∑ v ∈ terminalRays N z D j, f v) =
      ∑ v ∈ remoteOwners N z D, f v := by
  simp only [terminalRays,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  simp [terminal_mark_mem hd hv]

theorem terminal_ray_spec {N z D j : ℕ} {v : ℕ × ℕ} (hv : v ∈ terminalRays N z D j) :
    v.1.Prime ∧ N*D < v.1 ∧ N*N < v.1*j ∧ v.1*j ≤ N*N+2*N := by
  obtain ⟨h,rfl⟩ := mem_filter.mp hv
  obtain ⟨he,hp⟩ := mem_filter.mp h
  obtain ⟨_,hq,_,_,hl,hu⟩ := paid_pair_spec (mem_filter.mp (mem_sdiff.mp he).1).1
  exact ⟨hq,hp,hl,hu⟩

theorem ray_owner_injective (N z D j : ℕ) : Set.InjOn (fun v : ℕ × ℕ => v.1) (terminalRays N z D j) := by
  intro a ha b hb he
  exact Prod.ext he (Nat.add_right_cancel (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm))

theorem ray_difference_limit {N z D j : ℕ} {v w : ℕ × ℕ}
    (hv : v ∈ terminalRays N z D j) (hw : w ∈ terminalRays N z D j) :
    (v.1-w.1)*j < 2*N := by
  rw [Nat.sub_mul]
  obtain ⟨_,_,h,hu⟩ := terminal_ray_spec hv
  have hl := (terminal_ray_spec hw).2.2.1
  rcases le_total (v.1*j) (w.1*j) with he | he
  · rw [Nat.sub_eq_zero_of_le he]
    linarith only [h,hu]
  linarith only [hu,hl,Nat.sub_add_cancel he]

theorem remote_card (N z D : ℕ) : (remoteOwners N z D).card ≤ 2*N := by
  have hs : remoteOwners N z D ⊆ ownerPairs N :=
    fun _ h => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
  have h : (remoteOwners N z D).card ≤ (Ioc (N*N) (N*N+2*N)).card := by
    apply card_le_card_of_injOn pairAddress _ ((paid_address_unique N).mono hs)
    exact fun _ hv => mem_Ioc.mpr (paid_pair_spec (hs hv)).2.2.2.2
  simpa using h
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
