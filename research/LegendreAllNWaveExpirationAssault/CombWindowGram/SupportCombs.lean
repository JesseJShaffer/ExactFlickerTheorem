import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
variable {S T : Finset ℕ} {p x : ℕ}

def primeRails (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p

def combTrack (S : Finset ℕ) (x : ℕ) : ℤ :=
  ∏ p ∈ S, -wOrth p x 0

def combLength (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p+1)

def combLoad (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p-1)

def jointLevel (S T : Finset ℕ) := if S = T then combLoad S else 0

theorem comb_insert (h : p ∉ S) (x : ℕ) :
    combTrack (insert p S) x =
      (if p ∣ x then 1 - (p:ℤ) else 1) * combTrack S x := by
  rw [combTrack,prod_insert h]
  apply congrArg (· * combTrack S x)
  simp only [wOrth, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]
  split <;> simp

theorem comb_unit (h : ∀ p ∈ S, ¬ p ∣ x) : combTrack S x = 1 := by
  apply prod_eq_one
  intro p hp
  have hl := h p hp
  simp [wOrth,Nat.dvd_iff_mod_eq_zero.mpr.mt hl]

theorem comb_remove (hS : primeRails S) (hp : p.Prime) (h : p ∉ S) (x : ℕ) :
    combTrack S (p*x) = combTrack S x := by
  apply prod_congr rfl
  intro q hq
  have hne : ¬ q ∣ p := fun hd => h (((Nat.prime_dvd_prime_iff_eq
    (hS q hq) hp).mp hd) ▸ hq)
  simp only [wOrth,Nat.zero_mod,←Nat.dvd_iff_mod_eq_zero,(hS q hq).dvd_mul,hne,false_or]

theorem comb_length_step (h : p ∉ S) : combLength (insert p S) = (p+1)*combLength S :=
  by unfold combLength; rw [prod_insert h]

theorem comb_load_step (h : p ∉ S) : combLoad (insert p S) = (p-1)*combLoad S :=
  by unfold combLoad; rw [prod_insert h]

theorem joint_turn (h : p ∉ S) (h' : p ∉ T) :
    jointLevel (insert p S) T = 0 ∧
      jointLevel (insert p S) (insert p T) = (p-1)*jointLevel S T := by
  have hne : insert p S ≠ T := by
    intro he
    exact h' (he ▸ mem_insert_self ..)
  have heq : insert p S = insert p T ↔ S = T := by
    constructor
    · intro he
      simpa [h,h'] using congrArg (fun R : Finset ℕ => R.erase p) he
    exact congrArg _
  simp [jointLevel,hne,heq,comb_load_step h,mul_ite]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
