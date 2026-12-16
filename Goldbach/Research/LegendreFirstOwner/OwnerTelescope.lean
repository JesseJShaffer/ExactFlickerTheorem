import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreFirstOwner.OwnerScale
import Goldbach.Research.LegendreFirstOwner.OwnerRung
import Goldbach.Research.LegendreKorialRows.KorialContacts
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

def liveCount (N b : ℕ) := (bundleRows N b).card
def liveCut (N M p : ℕ) : ℕ := liveRung M (liveCount N p)
def liveGauge (N M p : ℕ) := liveWeight M (liveCount N (p-1)) (liveCount N p)
def liveEnergy (N b P : ℕ) : ℚ :=
  ∑ p ∈ gapPrimes b P, p * (liveGauge N (liveCount N b) p * (liveFiber N b p).card^2)

theorem live_telescope (h : b ≤ P) (f : ℕ → ℚ) :
    ∑ p ∈ gapPrimes b P, (f (liveCount N (p-1)) - f (liveCount N p)) =
      f (liveCount N b) - f (liveCount N P) := by
  rw [gapPrimes,sum_filter]
  induction P,h using Nat.le_induction with
  | base => simp
  | succ P hp ih =>
    rw [sum_Ioc_succ_top hp,ih,Nat.add_sub_cancel]
    split
    · ring
    next hnp =>
      have he := live_rung_skip (N:=N) hnp
      rw [Nat.add_sub_cancel] at he
      simp only [liveCount,he,add_zero]

theorem live_owner_tick (hp : p ∈ gapPrimes b P) (hP : P≤N) :
    liveCount N p + (liveFiber N b p).card = liveCount N (p-1) :=
  live_rung_tick (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1,
    (mem_Ioc.mp (mem_filter.mp hp).1).2.trans hP⟩,(mem_filter.mp hp).2⟩)

theorem live_cost_sum (hm : 0 < M) (hb : b ≤ P) (hp : P ≤ N) :
    ∑ p ∈ gapPrimes b P, liveGauge N M p * (liveFiber N b p).card ≤
      16384/(M:ℚ) := by
  have he : ∑ p ∈ gapPrimes b P, liveGauge N M p * (liveFiber N b p).card =
      65536 * (1/(liveCut N M P:ℚ) - 1/(liveCut N M b:ℚ)) := by
    have h := live_telescope (N:=N) hb (fun a => -(1/(liveRung M a:ℚ)))
    rw [neg_sub_neg] at h
    unfold liveCut
    rw [←h,mul_sum]
    refine sum_congr rfl fun p hq => ?_
    rw [neg_sub_neg]
    exact live_cost_tick hm (live_owner_tick hq hp)
  rw [he]
  have hl : 4*(M:ℚ) ≤ liveCut N M P := by
    unfold liveCut liveRung
    push_cast
    linarith [Nat.cast_nonneg (α:=ℚ) (liveCount N P)]
  have hi := one_div_le_one_div_of_le (by positivity) hl
  have hu : 65536*(1/(4*(M:ℚ))) = 16384/(M:ℚ) := by ring
  linarith only [hu,hi,show (0:ℚ) ≤ 1/liveCut N M b by positivity]

theorem live_harmonic_energy (hm : 0 < liveCount N b) (hb : b ≤ P) (hp : P ≤ N) :
    let m := liveCount N b
    14*(harmonicQ (liveCut N m b) - harmonicQ (liveCut N m P)) ≤
      liveEnergy N b P + 49 * heightRate (gapPrimes b P) := by
  intro m
  unfold liveCut liveEnergy heightRate
  rw [←live_telescope (N:=N) hb (fun a => harmonicQ (liveRung m a)),mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun p h => live_energy_tick hm (live_owner_tick h hp) (mem_filter.mp h).2.pos

theorem live_emergency (hm : 0 < liveCount N b) (hb : b ≤ P) (hp : P ≤ N)
    (he : 2000 * liveCount N P ≤ liveCount N b) :
    98 ≤ liveEnergy N b P + 49 * heightRate (gapPrimes b P) := by
  have hi := live_harmonic_energy hm hb hp
  dsimp only [liveCut,liveRung] at hi
  linarith only [hi,jump_seven hm he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
