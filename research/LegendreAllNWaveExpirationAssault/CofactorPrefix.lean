import OrderedPayments
import ExteriorGrid
import SignedCrest
import ShellPressure
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.PairedContinuation.LegendreWaveAbelCC7AbsorberAndCubeDebitBridge
import Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open Goldbach.Research.PairedContinuation.LegendreWaveAbelCC7AbsorberAndCubeDebitBridge
open Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge

def markStep (i : ℕ) := crest30 (i+1) - crest30 i

theorem mark_classes (i : ℕ) :
    markStep i = (if (i+1).Coprime 30 then (1:ℤ) else 0) -
      (if 6 ∣ i+1 ∨ 10 ∣ i+1 ∨ 15 ∣ i+1 then 1 else 0) :=
  (crest30_step_eq_coprime_sub_overlap i).2

def signedPrefix (N K : ℕ) : ℤ :=
  ∑ q ∈ oldExterior N, ∑ i ∈ cofactorCells N q, if i < K then markStep i else 0

theorem first_read {N : ℕ} (hn : 2 ≤ N) (q : ℕ) :
    (firstMark (shellTop N) q : ℤ) - firstMark (N*N) q =
    ∑ i ∈ cofactorCells N q, markStep i := by
  rw [first_signed (top_bounds hn).1,clippedJumps,zero_max]
  rfl

/-- At the common boundary include the whole cofactor row for positive
sign and exclude it otherwise. This deals with every tied source at once. -/
def cutAt (k : ℕ) := if 0 ≤ markStep (k-1) then k else k-1

theorem edge_sign {i k : ℕ} {P : Prop} [Decidable P]
    (hl : P → i+1 ≤ k) (hu : ¬P → k ≤ i+1) :
    (if P then markStep i else 0) ≤ (if i < cutAt k then markStep i else 0) := by
  rcases lt_trichotomy (i+1) k with h|h|h
  · have hp : P := of_not_not fun e => h.not_ge (hu e)
    have hv : i < cutAt k := by
      unfold cutAt
      split
      · linarith
      · exact Nat.lt_sub_of_add_lt h
    rw [ite_eq_left hp,ite_eq_left hv]
  · subst k
    simp only [cutAt,Nat.add_sub_cancel]
    split_ifs <;> first | rfl | linarith
  · have hp : ¬P := fun e => h.not_ge (hl e)
    have hv : ¬i < cutAt k := by
      have he : cutAt k ≤ k := by unfold cutAt; split <;> simp
      linarith
    rw [ite_eq_right hp,ite_eq_right hv]

theorem threshold_prefix {N p : ℕ} (hN : 2 ≤ N) (hp : p ∈ oldExterior N) :
    (∑ q ∈ oldExterior N with p ≤ q, ((firstMark (shellTop N) q : ℤ) - firstMark (N*N) q)) ≤
    signedPrefix N (cutAt (shellTop N/p)) := by
  have hp' := (exterior_source hp).2.2.pos
  rw [signedPrefix,sum_filter]
  refine sum_le_sum fun q hq => ?_
  rw [first_read hN]
  have he : (if p ≤ q then ∑ i ∈ cofactorCells N q, markStep i else 0) =
      ∑ i ∈ cofactorCells N q, if p ≤ q then markStep i else 0 := by
    by_cases hh : p ≤ q <;> simp [hh]
  rw [he]
  refine sum_le_sum fun i hi => edge_sign (fun hl => ?_) (fun hu => ?_)
  · exact (mem_Ico.mp hi).2.trans_le (Nat.div_le_div_left hl hp')
  · have hx := mem_Ioc.mp ((grid_cell_iff (exterior_source hq).2.2.pos).mp hi)
    exact shell_product_order hx.1 (Nat.mul_div_le _ _) (lt_of_not_ge hu)

/-- A missed square shell forces an unweighted prefix surplus on actual
top-down cofactor cells. The cut has no dependence on a prime in the shell. -/
theorem missed_prefix {N : ℕ} (hN : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    ∃ K ∈ Icc 5 N, (prefixRoom N : ℤ) < signedPrefix N K := by
  obtain ⟨p,hp,h⟩ := exterior_threshold hN hd
  obtain ⟨hl,hu⟩ := exterior_ceiling hp
  refine ⟨cutAt (shellTop N/p),?_,lt_of_lt_of_le ?_
    (threshold_prefix (by linarith) hp)⟩
  · rw [mem_Icc,cutAt]
    split
    · constructor <;> linarith
    · exact ⟨Nat.le_sub_of_add_le hl,(Nat.sub_le _ _).trans hu⟩
  · rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,lt_sub_iff_add_lt,add_comm]
    exact_mod_cast h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
