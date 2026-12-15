import InteriorPrice
import OwnerPrice
import PriceShift
import SignedCrest
import PowerChange
import OrderedPayments
import ExteriorGrid
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- Shift the right endpoint back by i. Clamping at zero gives zero trace. -/
def backwardValue (N i : ℕ) := priceTrace N (shellTop N - i)

def clipWidth (N : ℕ) := 2*N - N/25
def clipScore (N i : ℕ) := backwardValue N i - backwardValue N (i+clipWidth N)
def clipMass (N m : ℕ) := ∑ i ∈ range m, clipScore N i

theorem backward_nonpos (N i : ℕ) : backwardValue N i ≤ 0 := by
  unfold backwardValue priceTrace
  apply sum_nonpos
  intro p _
  apply mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
  have h := crest_values (max 5 (min N ((shellTop N - i)/p)))
  rcases h with h|h <;> linarith

theorem backward_zero {N i : ℕ} (hi : shellTop N ≤ i) : backwardValue N i = 0 := by
  norm_num [backwardValue,priceTrace,Nat.sub_eq_zero_of_le hi,crest30]

theorem price_trace_position {N x : ℕ} (hn : 10 ≤ N) (hl : N*N ≤ x) (hu : x ≤ shellTop N) :
    priceTrace N x = (sumPrice N x : ℤ) - ∑ p ∈ oldExterior N, (ownerPrice p : ℤ) := by
  rw [priceTrace,sumPrice,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,hy,hp'⟩ := exterior_source hp
  have ht := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mp hy
  rw [shell_top_eval] at ht
  have h1 : 5 ≤ x/p := (Nat.le_div_iff_mul_le hp'.pos).mpr
    (by nlinarith only [hl,ht,Nat.mul_le_mul_right N hn])
  have h2 := (Nat.div_le_div_right hu).trans (exterior_ceiling hp).2
  rw [min_eq_right h2,max_eq_right h1,Nat.cast_mul,first_cast,mul_sub,mul_one]

theorem clip_forced {N i : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N) (hi : i ≤ N/25) :
    (N:ℤ)-19 < clipScore N i := by
  have hv : 25*(N/25) ≤ N := Nat.mul_div_le N 25
  have hw : clipWidth N + N/25 = 2*N := Nat.sub_add_cancel (by linarith)
  have ht := shell_top_eval N
  have h0 := Nat.zero_le (N*N)
  have h1 : N*N ≤ shellTop N - (i+clipWidth N) := Nat.le_sub_of_add_le (by linarith)
  have h2 : N*N ≤ shellTop N - i := Nat.le_sub_of_add_le (by linarith)
  have ha := Nat.sub_add_cancel (show i+clipWidth N ≤ shellTop N by linarith)
  have hb := Nat.sub_add_cancel (show i ≤ shellTop N by linarith)
  have h := interior_price hn hd h1 (Nat.sub_le (shellTop N) i) (by linarith)
  rw [clipScore,backwardValue,backwardValue,
    price_trace_position (by linarith) h2 (Nat.sub_le _ _),
    price_trace_position (by linarith) h1 (Nat.sub_le _ _)]
  linarith only [h]

theorem reverse_mass_commute (N m : ℕ) :
    clipMass N m = ∑ i ∈ range (clipWidth N), (backwardValue N i - backwardValue N (i+m)) := by
  have h := sum_range_add (backwardValue N) m (clipWidth N)
  rw [Nat.add_comm m, sum_range_add] at h
  simp only [add_comm m,add_comm (clipWidth N)] at h
  unfold clipMass clipScore
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith only [h]

theorem mass_terminal {N m : ℕ} (hm : shellTop N ≤ m) : clipMass N m ≤ 0 := by
  rw [reverse_mass_commute]
  refine sum_nonpos fun i _ => ?_
  rw [backward_zero (hm.trans (Nat.le_add_left _ _)),sub_zero]
  exact backward_nonpos _ _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
