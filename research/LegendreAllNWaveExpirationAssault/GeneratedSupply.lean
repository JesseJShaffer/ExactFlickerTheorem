import Mathlib.NumberTheory.PrimeCounting
import Goldbach.Research.JhObstruction.JhBoard
import Goldbach.Research.JhObstruction.JhCapacity
import Goldbach.Research.JhObstruction.JhSquareGap
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.JhObstruction.JhOptionC
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- The far mark is composite. The left edge, even for the ruler 2, is excluded. -/
theorem supply_lanes {W t h : ℕ} (hw : 2 ≤ W) (ht : 1 ≤ t) (hh : 1 ≤ h) :
    ((t+h)*W).primesLE \ (t*W).primesLE ⊆ primeLanes (board W t h) := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨hy,ha⟩ := Nat.mem_primesLE.mp h1
  have hb : t*W < p := lt_of_not_ge (fun hle => h2 (Nat.mem_primesLE.mpr ⟨hle,ha⟩))
  have hc : p < (t+h)*W := by
    refine lt_of_le_of_ne hy ?_
    intro he
    subst p
    exact Nat.not_prime_mul (by linarith) (by linarith) ha
  have hd : W < p := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right W ht) hb
  exact (prime_lane_mem ha.two_le).mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hb.le,hc⟩,
    ha.coprime_iff_not_dvd.mpr (fun hdiv => hd.not_ge (Nat.le_of_dvd (by linarith) hdiv))⟩,ha⟩

theorem generated_supply {K M : ℕ}
    (hs : ∀ X Y : ℕ, M ≤ X → X < Y → X ≤ K*(Y-X) →
      Y-X < (Nat.log 2 Y+1)*(Y.primesLE \ X.primesLE).card)
    {n t h : ℕ} (hn : M ≤ n) (ht : 1 ≤ t) (hh : 1 ≤ h) (htk : t ≤ K*h) :
    h*genPrimorial n <
      (Nat.log 2 ((t+h)*genPrimorial n)+1)*blockPure (genPrimorial n) t h := by
  have hw := genPrimorial_two_le n
  have hw' : 0 < genPrimorial n := by linarith
  have hx : M ≤ t*genPrimorial n := le_trans
    (show M ≤ genPrimorial n by linarith [ruler_unbounded n])
    (by simpa using Nat.mul_le_mul_right (genPrimorial n) ht)
  have hy := Nat.mul_lt_mul_of_pos_right (show t < t+h by linarith) hw'
  have hd : (t+h)*genPrimorial n - t*genPrimorial n = h*genPrimorial n := by
    rw [add_mul,Nat.add_sub_cancel_left]
  have hi := hs _ _ hx hy (by rw [hd,← mul_assoc]; exact Nat.mul_le_mul_right _ htk)
  rw [hd] at hi
  rw [← prime_fiber_count hw']
  exact hi.trans_le (Nat.mul_le_mul_left _ (card_le_card (supply_lanes hw ht hh)))

theorem generated_limit {K M : ℕ}
    (hs : ∀ X Y : ℕ, M ≤ X → X < Y → X ≤ K*(Y-X) →
      Y-X < (Nat.log 2 Y+1)*(Y.primesLE \ X.primesLE).card)
    {n h : ℕ} (hn : M ≤ n) (hh : 1 ≤ h) :
    K*h+1 ≤ Jh (genPrimorial n) h ∧ K*h+1 ≤ JhSq (genPrimorial n) h := by
  have hw := genPrimorial_two_le n
  have hl : K*h+1 ≤ Jh (genPrimorial n) h := by
    apply first_lower_bound hw hh
    intro t ht hu hb
    have hi := generated_supply hs hn ht hh (Nat.le_of_lt_succ hu)
    rw [← prime_fiber_count (show 0 < genPrimorial n by linarith)] at hi
    have hpos := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hi)
    obtain ⟨p,hp⟩ := card_pos.mp hpos
    have he := (mem_filter.mp hp).1
    have hy := (board_lower hw ht he).2
    exact hb p (mem_filter.mp he).1 ((prime_lane_mem hy).mp hp).2
  exact ⟨hl,hl.trans (Jh_le_JhSq hw hh)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
