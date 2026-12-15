import Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
variable {N b p q : ℕ} {S : Finset ℕ}

def commonPairs (N d : ℕ) := ((shellSet N).filter (d ∣ ·)).offDiag

theorem common_pairs_area {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (commonPairs N d).card * d^2 ≤ 8*N^2 := by
  let m := ((shellSet N).filter (d ∣ ·)).card
  have hc : m = (N*N+2*N)/d-N*N/d :=
    divisible_Ioc_card_eq _ _ _ (Nat.le_add_right ..) hd
  have ha : m*d < 2*N+d := by
    have hq := Nat.div_le_div_right (c:=d) (Nat.le_add_right (N*N) (2*N))
    have hm := Nat.mul_div_le (N*N+2*N) d
    have hl := Nat.lt_mul_div_succ (N*N) hd
    have he := congrArg (d * ·) (Nat.sub_add_cancel hq)
    rw [mul_add,←hc] at he
    linarith only [hm,hl,he]
  rw [commonPairs,offDiag_card,←Nat.mul_sub_one]
  change m*(m-1)*d^2 ≤ _
  rcases Nat.eq_zero_or_pos (m-1) with h|h
  · simp [h]
  have he : m = (m-1)+1 := (Nat.sub_add_cancel (h.trans_le (Nat.sub_le m 1))).symm
  have h1 : (m-1)*d ≤ 2*N := by
    have e := congrArg (· *d) he
    linarith
  have h2 : m*d ≤ 4*N := by
    have h3 : d ≤ (m-1)*d := by simpa using Nat.mul_le_mul_right d h
    linarith
  nlinarith only [Nat.mul_le_mul h1 h2]

theorem common_pairs_charge (N : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (p:ℚ) * (commonPairs N (p*q)).card ≤
      (8*(N:ℚ)^2/p) * (1/(q:ℚ)^2) := by
  have hc : ((commonPairs N (p*q)).card:ℚ)*((p:ℚ)*q)^2 ≤ 8*(N:ℚ)^2 := by
    exact_mod_cast common_pairs_area (Nat.mul_pos hp hq) N
  field_simp
  linarith only [hc]

theorem finite_inverse_squares (hb : 0 < b) (hs : ∀ p ∈ S, b < p) :
    ∑ p ∈ S, 1/(p:ℚ)^2 ≤ 1/(b:ℚ) := by
  let u := max b (S.sup id)
  have hbu : b ≤ u := le_max_left ..
  have hsub : S ⊆ Ioc b u := fun p h => mem_Ioc.mpr
    ⟨hs p h, (show p ≤ S.sup id from le_sup (f:=id) h).trans (le_max_right ..)⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (f:=fun p : ℕ => 1/(p:ℚ)^2)
    (fun _ _ _ => by positivity))
  rw [←Ico_add_one_add_one_eq_Ioc,←sum_Ico_add']
  let f := fun k : ℕ => -(1/(k:ℚ))
  refine le_trans (b:=∑ i ∈ Ico b u, (f (i+1) - f i)) (sum_le_sum ?_) ?_
  · intro i hi
    have hi' := hb.trans_le (mem_Ico.mp hi).1
    unfold f
    push_cast
    field_simp
    linarith
  rw [sum_Ico_sub _ hbu]
  unfold f
  linarith [show 0 ≤ 1/(u:ℚ) by positivity]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
