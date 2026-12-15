import StackedGridCost
import PrefixColumns
import SmallMarkBudget
import PowerChange
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem paid_ramp {N K b B : ℕ} (hn : 2^50 ≤ N)
    (hl : N ≤ 2*K) (hu : B*K ≤ N*N+2*N) (hb : b ≤ 33)
    {E : ℤ} (he : (44*(N:ℤ) - b*B + ↑(N/3) - 20)*↑(N/3) < E) :
    ((N:ℤ)^2)*(44*K-b*N) < 3*(K:ℤ)*E := by
  let m := N/3
  have h1 : 3*m ≤ N := Nat.mul_div_le N 3
  have h2 : N ≤ 3*m+2 := by
    unfold m
    linarith only [Nat.div_add_mod N 3,Nat.mod_lt N (by norm_num : 0 < 3)]
  have h3 : 1000 ≤ m := by linarith
  have h4 : b*B*K*(3*m) ≤ b*N*N*N + 66*N*N := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left b hu) h1
    linarith only [h,Nat.mul_le_mul_right (N*N) hb]
  have h5 : 3*(44*N+m)*m*K ≥ 44*N*N*K+66*N*N+60*m*K := by
    have hm : N ≤ 4*m := by linarith
    linarith only [Nat.mul_le_mul_left (N*K) h2,Nat.mul_le_mul_left N hl,
      Nat.mul_le_mul_left (m*K) h3,Nat.mul_le_mul_left K hm,Nat.zero_le (m*K)]
  have hi : 0 < (3:ℤ)*K := by
    have : 0 < K := by linarith
    positivity
  change (44*(N:ℤ)-b*B+(m:ℤ)-20)*m < E at he
  have h4' := Int.ofNat_le.mpr h4
  have h5' := Int.ofNat_le.mpr h5
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at h4' h5'
  linarith only [h4',h5',mul_lt_mul_of_pos_left he hi]

theorem stacked_pressure {N b : ℕ} (hn : 16*262144^33 ≤ N)
    (hd : ¬ ShellPrime N) (hb : b ≤ 33)
    (hc : ∀ x, N ≤ x → primorialUpTo x ≤ 2^(b*x/20))
    {K : ℕ} (hl : N ≤ 2*K) (hk : K ≤ N) :
    ((N:ℤ)^2)*(44*K-b*N) < 3*(K:ℤ)*cutExcess N K := by
  have hn' : 2^50 ≤ N := le_trans (by norm_num) hn
  let B := shellTop N/K
  have hp : 0 < K := by linarith only [hn',hl]
  have hB : N ≤ B := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_left N hk).trans (by rw [shell_top_eval];linarith))
  have ht : B*K ≤ N*N+2*N := by rw [←shell_top_eval]; exact Nat.div_mul_le_self _ _
  have hh : shellTop N < (K+1)*(B+1) := by
    have hh := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self B)
    nlinarith only [hh,Nat.zero_le B]
  have hw : N/262144 ≤ K := by linarith only [Nat.div_mul_le_self N 262144,hl,Nat.zero_le K]
  have hg := stacked_grid_gain hn hw hk
  unfold gridPrice at hg
  have hs := prefix_force hn' hd hB (hc _ hB) hk hh
  apply paid_ramp hn' hl ht hb
  have ht' := Nat.sub_add_cancel (show N/3 ≤ 2*N from
    (Nat.div_le_self N 3).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  have hm : (↑(2*N-N/3):ℤ) + ↑(N/3) = 2*(N:ℤ) := by exact_mod_cast ht'
  have hf : (20:ℤ)*↑(b*B/20) ≤ (b:ℤ)*B := by exact_mod_cast Nat.mul_div_le (b*B) 20
  linarith only [hg,hs,congrArg (fun x => x*(↑(N/3):ℤ)) hm,
    mul_le_mul_of_nonneg_right hf (Int.natCast_nonneg (N/3))]

theorem stacked_effective {N : ℕ} (hn : 16*262144^33 ≤ N)
    (hd : ¬ ShellPrime N) {K : ℕ} (hl : N ≤ 2*K) (hk : K ≤ N) :
    ((N:ℤ)^2)*(44*K-33*N) < 3*(K:ℤ)*cutExcess N K :=
  stacked_pressure hn hd le_rfl (fun _ hx => small_bank_limit
    ((show 2^25 ≤ N from le_trans (by norm_num) hn).trans hx)) hl hk

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
