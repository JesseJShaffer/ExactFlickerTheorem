import Goldbach.Research.LegendreReciprocalBands.ReciprocalBandBalance
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPlacedPairs
import Goldbach.Research.JhObstruction.JhHeadTurnover
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N W t h y z : ℕ} {A : Finset ℕ}

def crossTable (A : Finset ℕ) (z : ℕ) := A.biUnion (crossedAt z)
def sourceBill (A : Finset ℕ) (z : ℕ) :=
  (∑ x ∈ A, (lowerBand z x).card) + ∑ x ∈ A, (upperBand z x).card

theorem cross_table_card (ha : ∀ x ∈ A, x ∈ shellSet N ∧ Odd x ∧ isZRough y x)
    (he : N < (y+1)*(z+1)) :
    (crossTable A z).card = ∑ x ∈ A, (lowerBand z x).card * (upperBand z x).card := by
  rw [crossTable,card_biUnion (crossed_unique_on_clip ha he)]
  exact sum_congr rfl fun _ _ => card_product _ _

theorem cross_table_partial_head (ha : ∀ x ∈ A, x ∈ shellSet N ∧ Odd x ∧ isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : N*N+2*N < (z+1)^3) :
    (A.filter Nat.Prime).card + sourceBill A z =
      A.card + (crossTable A z).card + ∑ x ∈ A, missedLowerRepeats z x := by
  have e := sum_congr (s₁ := A) rfl (fun x hx =>
    reciprocal_band_account (ha x hx).1 (ha x hx).2.2 he hu)
  rw [sourceBill, ← add_assoc, card_filter, cross_table_card ha he]
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using e

theorem cross_table_exact (ha : ∀ x ∈ A, x ∈ shellSet N ∧ Odd x ∧ isZRough N.sqrt x) :
    let z := icbrtNat (N*N+2*N)
    (A.filter Nat.Prime).card + sourceBill A z = A.card + (crossTable A z).card := by
  intro z
  have e := sum_congr (s₁ := A) rfl (fun x hx =>
    reciprocal_band_exact (ha x hx).1 (ha x hx).2.1 (ha x hx).2.2)
  rw [sourceBill, ← add_assoc,card_filter,cross_table_card ha (shell_cross_cut N)]
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using e

/-- Every prime on the board is retained at every shorter bank. -/
theorem screened_prime_read (hw : 0 < W) (hf : board W t h ⊆ shellSet N) (hy : y ≤ N) :
    (((board W t h).filter (isZRough y)).filter Nat.Prime).card = blockPure W t h := by
  rw [← prime_fiber_count hw]
  apply congrArg Finset.card
  ext x
  constructor
  · intro h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact (prime_lane_mem hp.two_le).mpr ⟨(mem_filter.mp h).1,hp⟩
  · intro h
    have hb := (mem_filter.mp h).1
    have hp := ((prime_lane_mem (shell_bounds (hf hb)).1).mp h).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hb,above_bank_iff.mpr ?_⟩, hp⟩
    intro p hp' hd
    rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd]
    exact (hy.trans (show N ≤ N*N by nlinarith)).trans_lt (mem_Ioc.mp (hf hb)).1

theorem screen_on_grid (hW : 2 ∣ W) (hf : board W t h ⊆ shellSet N) :
    ∀ x ∈ (board W t h).filter (isZRough y), x ∈ shellSet N ∧ Odd x ∧ isZRough y x := by
  intro x hx
  obtain ⟨hb,hc⟩ := mem_filter.mp hx
  exact ⟨hf hb,Nat.coprime_two_right.mp ((mem_filter.mp hb).2.of_dvd_right hW),hc⟩

theorem crossed_wave_balance (hw : 0 < W) (hW : 2 ∣ W) (hf : board W t h ⊆ shellSet N) :
    let A := (board W t h).filter (isZRough N.sqrt)
    let z := icbrtNat (N*N+2*N)
    blockPure W t h + sourceBill A z = A.card + (crossTable A z).card := by
  have hy : N.sqrt ≤ N := (show N.sqrt ≤ N.sqrt*N.sqrt by nlinarith).trans (Nat.sqrt_le N)
  rw [← screened_prime_read hw hf hy]
  exact cross_table_exact (screen_on_grid hW hf)

/-- On the entire odd shell the mixed-table margin is exact. -/
theorem shell_prime_cross_iff (hn : 2 ≤ N) :
    let A := pulse1Survivors 2 N N.sqrt
    let z := icbrtNat (N*N+2*N)
    ShellPrime N ↔ sourceBill A z < A.card + (crossTable A z).card := by
  intro A z
  have ha : ∀ x ∈ A, x ∈ shellSet N ∧ Odd x ∧ isZRough N.sqrt x := by
    intro x hx
    obtain ⟨hb,hc⟩ := mem_filter.mp hx
    obtain ⟨hs,hw⟩ := mem_filter.mp hb
    exact ⟨hs,Nat.coprime_two_right.mp hw,hc⟩
  have h := cross_table_exact ha
  change (A.filter Nat.Prime).card + sourceBill A z = A.card + (crossTable A z).card at h
  rw [← h, lt_add_iff_pos_left,card_pos]
  constructor
  · rintro ⟨p,hp,hl,hu⟩
    have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by nlinarith))
    have hs : p ∈ shellSet N := mem_Ioc.mpr ⟨hl,by nlinarith⟩
    have hr : isZRough N.sqrt p := by
      refine above_bank_iff.mpr fun q hq hd => ?_
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
      exact (Nat.sqrt_le_self N).trans_lt (by nlinarith)
    exact ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨hs,Nat.coprime_two_right.mpr ho⟩,hr⟩,hp⟩⟩
  · rintro ⟨p,hp⟩
    obtain ⟨he,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (ha p he).1
    exact ⟨p,hp,hl,by nlinarith⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
