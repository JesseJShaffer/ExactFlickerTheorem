import OwnerPrice
import FrozenAddress
import FrozenTrace
import OrderedPayments
import ExteriorGrid
import MovingOwners
import PowerChange
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def priceTrace (N z : ℕ) : ℤ :=
  ∑ p ∈ oldExterior N, (ownerPrice p : ℤ) * (crest30 (max 5 (min N (z/p))) - 1)

theorem price_jump {N : ℕ} (hn : 2 ≤ N) (x : ℕ) :
    |priceTrace N (x+1) - priceTrace N x| ≤ 40*(Nat.log 2 N : ℤ) := by
  rw [priceTrace,priceTrace,← sum_sub_distrib]
  simp_rw [← mul_sub,trace_source_step]
  by_cases h : ∃ p ∈ oldExterior N, p ∣ x+1 ∧ 5 ≤ x/p ∧ x/p < N
  · obtain ⟨p,hp,hd,he,hu⟩ := h
    rw [sum_eq_single_of_mem p hp,ite_eq_left ⟨hd,he,hu⟩,abs_mul,Int.abs_natCast]
    · have hm : |crest30 (x/p+1) - crest30 (x/p)| ≤ 1 := by
        rcases crest_values (x/p+1) with a|a <;> rcases crest_values (x/p) with b|b <;>
          norm_num [a,b]
      have hl : (ownerPrice p : ℤ) ≤ 40*(Nat.log 2 N : ℤ) := by exact_mod_cast price_height hn hp
      exact (mul_le_of_le_one_right (Int.natCast_nonneg _) hm).trans hl
    · intro q hq heq
      rw [ite_eq_right (fun ht => heq (one_frozen_read (le_refl N) hp hq hd ht.1 hu)),mul_zero]
  · have he (p : ℕ) (hp : p ∈ oldExterior N) : ¬(p ∣ x+1 ∧ 5 ≤ x/p ∧ x/p < N) :=
      fun ht => h ⟨p,hp,ht⟩
    rw [sum_eq_zero (fun p hp => by rw [ite_eq_right (he p hp),mul_zero]),abs_zero]
    positivity

theorem price_displacement {N : ℕ} (hn : 2 ≤ N) (z i : ℕ) :
    |priceTrace N (z+i) - priceTrace N z| ≤ 40*(Nat.log 2 N : ℤ)*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := abs_le.mp (price_jump hn (z+i))
    rw [Nat.add_succ,Nat.cast_succ]
    exact abs_le.mpr ⟨by linarith only [abs_le.mp ih,h],by linarith only [abs_le.mp ih,h]⟩

theorem price_trace_diff {N z : ℕ} (hz : z ≤ N*N) :
    priceWave N z = priceTrace N (z+2*N) - priceTrace N z := by
  rw [priceTrace,priceTrace,priceWave,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hu : (z+2*N)/p ≤ N :=
    (Nat.div_le_div_right (show z+2*N ≤ shellTop N by rw [shell_top_eval]; linarith)).trans
      (exterior_ceiling hp).2
  rw [← mul_sub,sub_sub_sub_cancel_right,min_eq_right hu,
      min_eq_right ((Nat.div_le_div_right (Nat.le_add_right _ _)).trans hu),sourceSwing]

theorem missed_price_ramp {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N)
    {i : ℕ} (hi : 100 * (Nat.log 2 N) * i ≤ N) (hfit : i ≤ N*N) :
    (N : ℤ) < priceWave N (N*N-i) := by
  let z := N*N-i
  have hz : z+i = N*N := Nat.sub_add_cancel hfit
  have ha := abs_le.mp (price_displacement (show 2 ≤ N by linarith) (z+2*N) i)
  have hb := abs_le.mp (price_displacement (show 2 ≤ N by linarith) z i)
  rw [show z+2*N+i=N*N+2*N by linarith only [hz]] at ha
  rw [hz] at hb
  have he := missed_price hn hd
  rw [price_trace_diff (le_refl (N*N))] at he
  rw [price_trace_diff (Nat.sub_le _ _)]
  have hc : 100 * (Nat.log 2 N : ℤ) * i ≤ N := by exact_mod_cast hi
  unfold z at ha hb
  linarith only [ha,hb,hc,he,hn]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
