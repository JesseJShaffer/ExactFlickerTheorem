import Goldbach.Research.PairedContinuation.PrimorialWaveSteps
import Goldbach.Research.ProofPathChecks.SegmentedRailCoverage

/-! A bank of primes immediately before a primorial boundary. Every boundary
in a stage reads the same lower waveform at its own transmitted distances. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveBank

open Goldbach.Research.PairedContinuation.PrimorialWaveSteps (boundary_winner)
open Goldbach.Research.ProofPathChecks.SegmentedRailCoverage (segmentPrime segmentPrime_bit)
open Goldbach.Research.SquareTailCoverage (joinRays joinRays_bit pulseTrain pulseTrain_bit)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open Goldbach.limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- Keys k encode the retained prime at B-D+k, at distance D-k from B. -/
def bankKeys (B D : ℕ) :=
  let flags := segmentPrime (B-D) D
  (List.range D).filter fun k => flags.testBit k

/-- At offset i inside the child beginning at physical phase t, read t+i+D-k. -/
def covered (lower B D : ℕ) := joinRays (bankKeys B D) fun k => lower >>> (D-k)

def evenBits (w : ℕ) := (2^w-1) &&& pulseTrain 2 (w.log2+1)

theorem evenBits_iff (w i : ℕ) : (evenBits w).testBit i = true ↔ i < w ∧ 2 ∣ i := by
  rw [evenBits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    pulseTrain_bit Nat.zero_lt_two]
  have hlog : w < 2 ^ (w.log2 + 1) := Nat.lt_log2_self
  constructor
  · rintro ⟨hlt, _, hdvd⟩
    exact ⟨by simpa using hlt, hdvd⟩
  · rintro ⟨hlt, hdvd⟩
    have h2pow : i < 2 * 2 ^ (w.log2 + 1) := by linarith
    refine ⟨by simpa using hlt, h2pow, hdvd⟩

theorem covered_iff {B D t w i : ℕ} (hD : D ≤ B) (hi : i < w) :
    (covered (segmentPrime t (w+D)) B D).testBit i = true ↔
      ∃ d, 0 < d ∧ d ≤ D ∧ (B-d).Prime ∧ (t+i+d).Prime := by
  rw [covered, joinRays_bit]
  simp only [bankKeys, List.mem_filter, List.mem_range, segmentPrime_bit,
    Nat.testBit_shiftRight]
  constructor
  · rintro ⟨k, ⟨hk,_,hg⟩,_,hp⟩
    refine ⟨D-k, by lia, by lia, ?_, ?_⟩
    · rwa [show B-(D-k) = B-D+k by lia]
    · convert hp using 1
      lia
  · rintro ⟨d,hd,hmax,hg,hp⟩
    refine ⟨D-d,⟨by lia,by lia,?_⟩,by lia,?_⟩
    · rwa [show B-D+(D-d) = B-d by lia]
    · convert hp using 1
      lia

/-- Test the same child of width w in each of copies 1 through count. -/
def checkCopies (W D t w count : ℕ) :=
  let lower := segmentPrime t (w+D)
  let mask := evenBits w
  (List.range count).all fun b => (covered lower ((b+1)*W) D &&& mask) == mask

theorem checkCopies_sound {W D t w count b i : ℕ} (hW : 0 < W) (hD : D ≤ (b+1)*W)
    (hb : b < count) (hi : i < w) (he : 2 ∣ i)
    (hc : checkCopies W D t w count = true) :
    ∃ d, 0 < d ∧ d ≤ D ∧ ((b+1)*W-d).Prime ∧
      min ((b+1)*W-d) (t+i+d) ∈ frameWinners W ((b+1)*W+(t+i)) := by
  have eqn := List.all_eq_true.mp hc b (List.mem_range.mpr hb)
  have hbit := congrArg (fun n : ℕ => n.testBit i) (beq_iff_eq.mp eqn)
  change (_ &&& evenBits w).testBit i = _ at hbit
  rw [Nat.testBit_and, (evenBits_iff ..).mpr ⟨hi,he⟩, Bool.and_true] at hbit
  obtain ⟨d,hd,hm,hg,hp⟩ := (covered_iff hD hi).mp hbit
  exact ⟨d,hd,hm,hg,(boundary_winner hW (hm.trans hD) hg).2 hp⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialWaveBank
