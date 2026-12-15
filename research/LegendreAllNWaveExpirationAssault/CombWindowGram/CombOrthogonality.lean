import Mathlib.Algebra.Order.Ring.Abs
import SupportCombs
import CombClip

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
section
variable {p G F M V L U : ℤ}

theorem two_clip_remainder {p : ℕ} (hp : 0 < p) (A B : ℕ) :
    |(p:ℤ)*((↑(B/p):ℤ)-↑(A/p)) - ((B:ℤ)-A)| ≤ p := by
  have h (r : ℕ) : (p:ℤ)*↑(r/p) ≤ r ∧ (r:ℤ) < (p:ℤ)*↑(r/p)+p := by
    exact_mod_cast And.intro (Nat.mul_div_le r p)
      (show r < p*(r/p)+p from by simpa [mul_comm] using (Nat.lt_div_mul_add (a:=r) hp))
  rw [abs_le]
  constructor <;> linarith only [(h A).1,(h A).2,(h B).1,(h B).2]

theorem single_comb_error (hp : 2 ≤ p) (hm : 0 ≤ M) (h : |p*U-L| ≤ p)
    (hG : |G-L*M|+M ≤ V) (hF : |F-U*M|+M ≤ V) :
    |G-p*F| ≤ (p+1)*V := by
  have he : G-p*F = (G-L*M)-(p*(F-U*M)+(p*U-L)*M) := by ring
  rw [he]
  apply (abs_sub ..).trans
  apply (add_le_add_right (abs_add_le ..) _).trans
  rw [abs_mul, abs_mul,abs_of_nonneg (show 0 ≤ p by linarith),abs_of_nonneg hm]
  linarith only [hm,hG,mul_le_mul_of_nonneg_left hF (show 0 ≤ p by linarith),
    mul_le_mul_of_nonneg_right h hm]

theorem double_comb_error (hp : 2 ≤ p) (hm : 0 ≤ M) (h : |p*U-L| ≤ p)
    (hG : |G-L*M|+M ≤ V) (hF : |F-U*M|+M ≤ V) :
    |G+p*(p-2)*F-L*((p-1)*M)|+(p-1)*M ≤ (p+1)*(p+1)*V := by
  have he : G+p*(p-2)*F-L*((p-1)*M) =
      (G-L*M)+(p*(p-2)*(F-U*M)+(p-2)*(p*U-L)*M) := by ring
  have ha : 0 ≤ p-2 := sub_nonneg.mpr hp
  have h0 : 0 ≤ p := by linarith
  have hV : 0 ≤ V := by linarith [abs_nonneg (G-L*M)]
  rw [he]
  rw [←le_sub_iff_add_le]
  apply (abs_add_le ..).trans
  apply (add_le_add_right (abs_add_le ..) _).trans
  rw [abs_mul, abs_mul (a:=(p-2)*(p*U-L)), abs_mul (a:=p-2) (b:=p*U-L),
    abs_of_nonneg (mul_nonneg h0 ha),abs_of_nonneg ha,abs_of_nonneg hm]
  linarith only [hG,mul_le_mul_of_nonneg_left hF (mul_nonneg h0 ha),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ha) hm,
    mul_nonneg h0 hV, hm, mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (G-L*M)] : M ≤ V) h0]

end
variable {S T : Finset ℕ} {p : ℕ}

def combClipLaw (S T : Finset ℕ) : Prop :=
  ∀ A B : ℕ, A ≤ B →
    |combGram S T A B - ((B:ℤ)-A)*jointLevel S T| + jointLevel S T ≤
      (combLength S:ℤ)*combLength T

theorem clip_left_right (hS : primeRails S) (hT : primeRails T)
    (hp : p.Prime) (hs : p ∉ S) (ht : p ∉ T) (hi : combClipLaw S T) :
    combClipLaw (insert p S) T ∧ combClipLaw (insert p S) (insert p T) := by
  have h : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  constructor <;> intro A B hAB
  · rw [(comb_gram_step hS hT hp hs ht A B).1, (joint_turn hs ht).1,
      comb_length_step hs, Nat.cast_zero, mul_zero, sub_zero,add_zero,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one, mul_assoc]
    exact single_comb_error h (Int.natCast_nonneg _) (two_clip_remainder hp.pos A B)
      (hi A B hAB) (hi _ _ (Nat.div_le_div_right hAB))
  rw [(comb_gram_step hS hT hp hs ht A B).2, (joint_turn hs ht).2,
    comb_length_step hs,comb_length_step ht]
  push_cast [Nat.cast_sub (show 1 ≤ p from hp.pos)]
  rw [mul_mul_mul_comm]
  exact double_comb_error h (Int.natCast_nonneg _) (two_clip_remainder hp.pos A B)
    (hi A B hAB) (hi _ _ (Nat.div_le_div_right hAB))

theorem clip_symmetric (h : combClipLaw S T) : combClipLaw T S := by
  have he : jointLevel T S = jointLevel S T := by
    by_cases hh : S = T
    · rw [hh]
    simp [jointLevel,hh,Ne.symm hh]
  intro A B hAB
  rw [comb_gram_swap,he,mul_comm (combLength T:ℤ)]
  exact h A B hAB

theorem comb_gram_clip (hS : primeRails S) (hT : primeRails T) : combClipLaw S T := by
  have h0 : primeRails ∅ := by simp [primeRails]
  induction S using Finset.induction_on generalizing T with
  | empty =>
    apply clip_symmetric
    induction T using Finset.induction_on with
    | empty =>
      intro A B hAB
      simp [combGram,combTrack,jointLevel,combLoad,combLength,Nat.cast_sub hAB]
    | @insert p T hp ih =>
      have ht : primeRails T := fun q hq => hT q (mem_insert_of_mem hq)
      exact (clip_left_right ht h0 (hT p (mem_insert_self ..)) hp (notMem_empty _)
        (ih ht)).1
  | @insert p S hp ih =>
    have hs : primeRails S := fun q hq => hS q (mem_insert_of_mem hq)
    have h := hS p (mem_insert_self ..)
    by_cases ht : p ∈ T
    · have hu : primeRails (T.erase p) := fun q hq => hT q (mem_of_mem_erase hq)
      have he := (clip_left_right hs hu h hp (notMem_erase p T) (ih hs hu)).2
      rwa [insert_erase ht] at he
    exact (clip_left_right hs hT h hp ht (ih hs hT)).1

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
