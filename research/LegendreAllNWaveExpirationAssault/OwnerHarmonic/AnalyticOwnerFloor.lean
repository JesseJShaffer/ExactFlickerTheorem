import OwnerPacket
import OwnerRemainder
import OwnerTail
import OwnerTelescope
import LagScale
import AnalyticLagHeight
import HeightInterior
import HeightRungs
import AnalyticHeightPrice
import KorialContacts
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {N b P : ℕ}

theorem live_rate_fit (hn : 1 < N) (hs : heightStart N) (hp : P≤N) :
    heightRate (gapPrimes (heightRoot N^7) P) ≤ 999/1000 := by
  have he : gapPrimes (heightRoot N^7) P = heightInterior N (heightRoot N^7) P := by
    ext p
    simp only [gapPrimes,heightInterior,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.trans hp⟩,h.2⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩⟩
  rw [he]
  exact height_rate_limit hn hs P

theorem live_reduced_energy (hn : 1<N) (hs : heightStart N) :
    let b := heightRoot N^7
    let P := heightCut N (heightSpan N)
    liveEnergy N b P ≤ openEnergy N b P (lagStop N) + 1/40 := by
  intro b P
  obtain ⟨hb,hsq,_⟩ := lag_ruler_fit hn hs
  obtain ⟨_,hv,hl,hp⟩ := live_cut_fit hn hs hsq
  have hm := lag_ruler_supply hn hs
  have h0 : 0 < liveCount N b :=
    Nat.pos_of_mul_pos_left ((Nat.zero_lt_of_lt hn).trans_le hm)
  have h1 := sleeve_paid hn hs hsq hm
  refine (open_energy_bound ((by norm_num : 2≤3).trans hb) hv h0 hl hp (lagStop N)).trans ?_
  apply add_le_add le_rfl
  rw [←mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr h0)]
  have hh : (sleeve N b P (lagStop N):ℚ)*655360 ≤ liveCount N b := by exact_mod_cast h1
  linarith only [hh]

/-- Failure forces a large contribution from pairs with common
divisor exactly p and a cofactor shift exceeding twice the cutoff. -/
theorem live_open_floor (hn : 1<N) (hs : heightStart N) :
    let b := heightRoot N^7
    let P := heightCut N (heightSpan N)
    0 < ((shellSet N).filter Nat.Prime).card ∨
      49024/1000 ≤ openEnergy N b P (lagStop N) := by
  intro b P
  by_cases ht : 0 < ((shellSet N).filter Nat.Prime).card
  · exact Or.inl ht
  obtain ⟨_,hv,hl,hp⟩ := live_cut_fit hn hs (lag_ruler_fit hn hs).2.1
  have hm : 0 < liveCount N b :=
    Nat.pos_of_mul_pos_left ((Nat.zero_lt_of_lt hn).trans_le (lag_ruler_supply hn hs))
  have he := live_late_count hn hl
  rw [Nat.eq_zero_of_le_zero (le_of_not_gt ht),Nat.cast_zero,zero_add] at he
  have hh : (liveCount N P:ℚ) ≤ (liveCount N b:ℚ)/2000 :=
    he.trans (height_tail_share hn hs)
  rw [le_div_iff₀ (by norm_num),mul_comm] at hh
  have hu := live_emergency hm hl hp (by exact_mod_cast hh)
  have hr := live_rate_fit hn hs hp
  have hw := live_reduced_energy hn hs
  right
  unfold P b at *
  linarith only [hu,hr,hw]

theorem live_shell_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      (heightStart N ∧
        openEnergy N (heightRoot N^7) (heightCut N (heightSpan N)) (lagStop N) < 49024/1000) ∨
      ∃ b : ℕ, b ≤ N ∧ 0 < liveCount N b ∧
        liveEnergy N b N + 49*heightRate (gapPrimes b N) < 98) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hn
  by_cases hc : 30 ≤ N
  · have ht : 0 < ((shellSet N).filter Nat.Prime).card := by
      rcases h N hc with ⟨hs,he⟩|⟨b,hb,hm,he⟩
      · exact (live_open_floor (by linarith) hs).resolve_right he.not_ge
      exact Nat.pos_of_mul_pos_left (hm.trans (live_full_test (by linarith) hm hb he))
    obtain ⟨p,hp⟩ := card_pos.mp ht
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact ⟨p,hb,(mem_Ioc.mp ha).1,by nlinarith [(mem_Ioc.mp ha).2]⟩
  exact FirstWave.first_thirty_shells hn (lt_of_not_ge hc)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
