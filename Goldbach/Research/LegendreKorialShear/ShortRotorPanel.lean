import Goldbach.Research.LegendreShortGrid.ShortRotorCount
import Goldbach.Research.LegendreShortGrid.ShortOwnerCrossing
import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreKorialShear.TensorMean
import Goldbach.Research.LegendreKorialShear.PhaseSupply

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b : ℕ}

def edgeWeight (N p q : ℕ) : ℚ := if p ≠ q ∧ p*q ≤ N then 1/2 else 0

def edgeReference (N b : ℕ) : ℚ :=
  1-gapRate b N + ∑ p ∈ gapPrimes b N, ∑ q ∈ gapPrimes b N,
    edgeWeight N p q * (1/(p:ℚ)) * (1/(q:ℚ))

def edgeReturn (N b : ℕ) : ℚ :=
  let A := headRows N b
  (∑ p ∈ gapPrimes b N, ∑ q ∈ gapPrimes b N,
    edgeWeight N p q * (1/(p:ℚ)) * (1/(q:ℚ)) * (compensation (fun _ => 1) A (p*q):ℚ)) -
    phaseReturn A b N (fun _ => 1)

theorem short_edges_swap (A : Finset ℕ) :
    (∑ x ∈ A, ((shortEdges N b x).card:ℚ)) =
      ∑ p ∈ gapPrimes b N, ∑ q ∈ gapPrimes b N, edgeWeight N p q * (strikeOn A (p*q)).card := by
  let S := gapPrimes b N
  let v (x p q : ℕ) : ℚ := if p < q ∧ p*q ≤ N ∧ p ∣ x ∧ q ∣ x then 1 else 0
  have hv (x : ℕ) : ((shortEdges N b x).card:ℚ) = ∑ p ∈ S, ∑ q ∈ S, v x p q := by
    rw [←sum_product']
    simp only [v,sum_boole,shortEdges,digitSet,S]
    congr 2
    ext ⟨p,q⟩
    simp only [mem_filter,mem_product]
    tauto
  have h (x p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
      v x p q + v x q p =
      2 * (if p*q ∣ x then edgeWeight N p q else 0) := by
    by_cases he : p = q
    · simp [v,edgeWeight,he]
    have hc := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr he
    have hd : p*q ∣ x ↔ p ∣ x ∧ q ∣ x :=
      ⟨fun hv => ⟨(dvd_mul_right p q).trans hv,(dvd_mul_left q p).trans hv⟩,
       fun hv => hc.mul_dvd_of_dvd_of_dvd hv.1 hv.2⟩
    simp only [hd]
    rcases lt_or_gt_of_ne he with h|h
    all_goals simp only [v,edgeWeight,h,not_lt_of_ge h.le,Nat.mul_comm q p]
    all_goals split_ifs <;> norm_num <;> tauto
  have h1 (x : ℕ) : ((shortEdges N b x).card:ℚ) =
      ∑ p ∈ S, ∑ q ∈ S, if p*q ∣ x then edgeWeight N p q else 0 := by
    have he := sum_congr (s₁:=S) rfl fun p hp => sum_congr (s₁:=S) rfl (h x p hp)
    simp only [sum_add_distrib,←mul_sum] at he
    rw [sum_comm (f:=fun p q => v x q p)] at he
    rw [hv]
    linarith only [he]
  rw [sum_congr rfl (fun x _ => h1 x),sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem short_reference_balance (N b : ℕ) :
    let A := headRows N b
    edgeReference N b * A.card - edgeReturn N b =
      (A.card:ℚ) - labelHits A b N + ∑ x ∈ A, ((shortEdges N b x).card:ℚ) := by
  let A := headRows N b
  let S := gapPrimes b N
  let w (p q : ℕ) := edgeWeight N p q * (1/(p:ℚ)) * (1/(q:ℚ))
  have h (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
      w p q * (compensation (fun _ => 1) A (p*q):ℚ) =
        w p q * A.card - edgeWeight N p q * (strikeOn A (p*q)).card := by
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
    have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast (mem_filter.mp hq).2.ne_zero
    simp only [compensation,strikeMass,sum_const,nsmul_eq_mul,mul_one,w]
    push_cast
    field_simp
  have hs := sum_congr (s₁:=S) rfl fun p hp => sum_congr (s₁:=S) rfl (h p hp)
  simp only [sum_sub_distrib,←sum_mul,w,A,S] at hs
  dsimp only [edgeReference,edgeReturn]
  rw [hs,mean_marginal,short_edges_swap]
  ring

theorem short_rotor_floor (hb : N < (b+1)^3) :
    let A := headRows N b
    edgeReference N b * A.card + 2 * (crossedRows N b).card ≤
      ((A.filter Nat.Prime).card:ℚ) + edgeReturn N b + rotorTax N b := by
  have h := short_total_balance hb
  dsimp only at h ⊢
  linarith only [h,short_reference_balance N b]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
