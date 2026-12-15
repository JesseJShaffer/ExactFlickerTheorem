import SupportCombs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

theorem comb_divisor_price {D i : ℕ} (hi : i < D) :
    D/(i+1)*combLength (i+1).primeFactors ≤
      ∑ j ∈ range D, if j+1 ∣ i+1 then D/(j+1) else 0 := by
  let S := (i+1).primeFactors
  let v := fun T : Finset ℕ => ∏ p ∈ T, p
  have hp (T : Finset ℕ) (ht : T ∈ S.powerset) : 0 < v T :=
    prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h)).pos
  have hd (T : Finset ℕ) (ht : T ∈ S.powerset) : v T ∣ i+1 :=
    (prod_dvd_prod_of_subset T S (fun p => p) (mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd _)
  have hw : combLength S = ∑ T ∈ S.powerset, v (S \ T) := by
    simpa [combLength, v, Nat.add_comm] using prod_add (fun _ : ℕ => (1:ℕ)) (fun p => p) S
  change D/(i+1)*combLength S ≤ _
  rw [hw,mul_sum]
  apply sum_le_sum_of_injOn (fun T => v T - 1)
  · intro U hU T hT he
    have hv : v U = v T := by
      simpa [Nat.sub_add_cancel (hp _ hU),Nat.sub_add_cancel (hp _ hT)] using congrArg Nat.succ he
    have hf (R : Finset ℕ) (hr : R ∈ S.powerset) : (v R).primeFactors = R :=
      Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hr h)
    exact (hf U hU).symm.trans ((congrArg Nat.primeFactors hv).trans (hf T hT))
  · intro j hj
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr ((Nat.sub_lt (hp T ht) Nat.one_pos).trans_le
      ((Nat.le_of_dvd (Nat.succ_pos _) (hd T ht)).trans hi))
  · intro T ht
    rw [Nat.sub_add_cancel (hp T ht),ite_eq_left (hd T ht),Nat.le_div_iff_mul_le (hp T ht),mul_assoc]
    have hv : v (S \ T)*v T = v S := prod_sdiff (mem_powerset.mp ht)
    rw [hv]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.succ_pos i)
      (Nat.prod_primeFactors_dvd _))).trans (Nat.div_mul_le_self ..)
  exact fun _ _ _ => Nat.zero_le _

theorem comb_price_transpose (D j : ℕ) :
    (∑ i ∈ range D, if j+1 ∣ i+1 then D/(j+1) else 0) ≤ (D/(j+1))^2 := by
  rw [←sum_filter,sum_const,smul_eq_mul,sq]
  apply Nat.mul_le_mul_right
  apply le_trans _ (card_range (D/(j+1))).le
  apply card_le_card_of_injOn (fun i => (i+1)/(j+1)-1)
  · intro i hi
    obtain ⟨hh,hd⟩ := mem_filter.mp hi
    have hp := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hd) (Nat.succ_pos _)
    exact mem_range.mpr ((Nat.sub_lt hp Nat.one_pos).trans_le
      (Nat.div_le_div_right (show i+1 ≤ D from mem_range.mp hh)))
  intro i hi k hk he
  have eq (i : ℕ) (hi : j+1 ∣ i+1) :
      ((i+1)/(j+1)-1+1)*(j+1) = i+1 := by
    rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hi) (Nat.succ_pos _)),
      Nat.div_mul_cancel hi]
  apply Nat.succ.inj
  exact (eq _ (mem_filter.mp hi).2).symm.trans ((congrArg (fun i => (i+1)*(j+1)) he).trans
    (eq _ (mem_filter.mp hk).2))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
