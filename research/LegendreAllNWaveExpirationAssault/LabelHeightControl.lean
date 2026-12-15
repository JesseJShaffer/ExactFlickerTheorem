import OwnerPrice
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem price_height_flex {N U : ℕ} (hu : U ≤ N^2) :
    ownerPrice U ≤ 40*(Nat.log 2 N+2) ∧ Nat.log 2 U+2 ≤ 2*(Nat.log 2 N+2) := by
  have hl : U ≤ 2^(2*(Nat.log 2 N+1)) := by
    rw [mul_comm 2 _,pow_mul]
    exact hu.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num : 1<2) N).le 2)
  constructor
  · have h := Nat.pow_le_pow_left hl 20
    rw [←pow_mul] at h
    apply (Nat.log_mono_right (b:=2) h).trans
    rw [Nat.log_pow (by norm_num : 1<2)]
    linarith
  have hh := Nat.log_mono_right (b:=2) hl
  rw [Nat.log_pow (by norm_num : 1<2)] at hh
  linarith

theorem label_height {F N U : ℕ} (hf : 2 ≤ F) (hn : F^2 ≤ N) (hu : U ≤ 2*F*N) :
    U ≤ N^2 := by
  rw [sq] at hn ⊢
  exact hu.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right F hf).trans hn))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
