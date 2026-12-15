import TransferCredit
import CofactorPrefix
import ExteriorFloor
import OrderedPayments
import ExteriorGrid
import SignedCrest
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem last_prefix {N : ℕ} (hn : 2 ≤ N) :
    signedPrefix N N = (↑(∑ q ∈ oldExterior N, firstMark (shellTop N) q) : ℤ) -
      ↑(∑ q ∈ oldExterior N, firstMark (N*N) q) := by
  rw [signedPrefix,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [first_read hn]
  refine sum_congr rfl fun i hi => ite_eq_left ?_
  exact (mem_Ico.mp hi).2.trans_le (exterior_ceiling hq).2

theorem exterior_octave {N p : ℕ} (hn : 2 ≤ N) (hp : p ∈ oldExterior N) :
    2^(Nat.log 2 N) < p ∧ p ≤ (2^(Nat.log 2 N))^2 := by
  obtain ⟨hu,hv,_⟩ := exterior_source hp
  have ha := Nat.pow_log_le_self 2 (show N ≠ 0 by linarith)
  have hb := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  rw [pow_succ] at hb
  have hh : N+1 ≤ 2^(Nat.log 2 N)*2 := hb
  have ht := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mp hv
  have hc : shellTop N ≤ (N+1)*(N+1) := Nat.sub_le _ _
  exact ⟨ha.trans_lt hu,by nlinarith only [ht,hc,Nat.mul_le_mul hh hh]⟩

def balanceRoom (N : ℕ) := (N/5)/(Nat.log 2 N)

/-- Every empty shell in this range forces a simultaneous overrun:
the signed terminal value is added to a prefix at the same physical origin. -/
theorem missed_balance {N : ℕ} (hN : 2^25 ≤ N) (hd : ¬ShellPrime N) :
    ∃ K ∈ Icc 5 N, (balanceRoom N : ℤ) < signedPrefix N N + signedPrefix N K := by
  by_contra! h
  have hn : 2 ≤ N := by linarith
  let ell := Nat.log 2 N
  let A := 2^ell
  let S := oldExterior N
  let u := firstMark (shellTop N)
  let v := firstMark (N*N)
  let F := ∑ q ∈ S, u q
  let G := ∑ q ∈ S, v q
  let R := balanceRoom N
  have ht : signedPrefix N N = (F:ℤ) - G := last_prefix hn
  have hl : F ≤ R+G := by
    have he : signedPrefix N N + signedPrefix N N ≤ (R:ℤ) := h N (mem_Icc.mpr ⟨by linarith,le_rfl⟩)
    have hf : (F:ℤ) ≤ R+ (G:ℤ) := by linarith
    exact_mod_cast hf
  let b := R + G - F
  have hb : F + b = R + G := Nat.add_sub_of_le hl
  have hc : (F:ℤ) + b = (R:ℤ) + G := by exact_mod_cast hb
  have hsum : ∀ p ∈ S, (∑ q ∈ S with p ≤ q, u q) ≤ (∑ q ∈ S with p ≤ q, v q) + b := by
    intro p hp
    have hk : cutAt (shellTop N/p) ∈ Icc 5 N := by
      obtain ⟨ha,hu⟩ := exterior_ceiling hp
      rw [mem_Icc,cutAt]
      split
      · constructor <;> linarith
      · exact ⟨Nat.le_sub_of_add_le ha,(Nat.sub_le _ _).trans hu⟩
    have he := h _ hk
    have hv := threshold_prefix hn hp
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum] at hv
    have hu : (↑(∑ q ∈ S with p ≤ q, u q) : ℤ) ≤ ↑(∑ q ∈ S with p ≤ q, v q) + (b:ℤ) := by
      change (↑(∑ q ∈ S with p ≤ q, u q) : ℤ) - ↑(∑ q ∈ S with p ≤ q, v q) ≤ _ at hv
      change _ ≤ (R:ℤ) at he
      linarith only [ht,hc,hv,he]
    exact_mod_cast hu
  have ha : 0 < A := pow_pos (by norm_num) _
  have hm := product_with_floor u v ha (fun _ hq => exterior_octave hn hq) hsum
  change A^G * (∏ p ∈ oldExterior N, p^firstMark (shellTop N) p) ≤
    A^(F+b) * (∏ p ∈ oldExterior N, p^firstMark (N*N) p) at hm
  rw [hb,add_comm R,pow_add,mul_assoc,← prod_exterior,← prod_exterior] at hm
  have hr : A^R ≤ 2^(N/5) := by
    unfold A R balanceRoom ell
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ _)
  exact (empty_shell_exterior hN hd).not_ge
    ((Nat.le_of_mul_le_mul_left hm (pow_pos ha _)).trans (Nat.mul_le_mul_right _ hr))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
