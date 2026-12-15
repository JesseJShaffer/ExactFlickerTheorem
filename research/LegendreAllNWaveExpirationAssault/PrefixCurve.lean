import PrefixColumns
import GridCharge
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem cut_secants {N K v : ℕ} (hn : 2^50 ≤ N) (hv : v ≤ 7) (hk : K ≤ N)
    (hh : 5*N ≤ v*K) :
    let B := shellTop N / K
    N ≤ B ∧ 2^25 ≤ K ∧ shellTop N < (K+1)*(B+1) ∧
    5*B+v*K ≤ (5+v)*N+2*v ∧ v*K*K+5*N*N ≤ (5+v)*N*K := by
  intro B
  have hK : 2^25 ≤ K := by linarith [Nat.mul_le_mul_right K hv]
  have hp : 0 < K := by linarith
  have ht : N ≤ B := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_left N hk).trans (by rw [shell_top_eval];linarith))
  have he : B*K ≤ N*N+2*N := by rw [←shell_top_eval]; exact Nat.div_mul_le_self _ _
  refine ⟨ht,hK,?_,?_,?_⟩
  · have h := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self B)
    nlinarith
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < N by linarith)
    have h1 := Nat.mul_le_mul_right (B-N) hh
    have h2 := Nat.sub_add_cancel ht
    linarith only [h1,congrArg (fun b => 5*N*b) h2,congrArg (fun b => v*K*b) h2,
      Nat.mul_le_mul_left v he]
  · have he' := Nat.sub_add_cancel hk
    linarith only [Nat.mul_le_mul_right (N-K) hh,congrArg (fun b => 5*N*b) he',
      congrArg (fun b => v*K*b) he']

theorem cut_curve {N K B C : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N)
    (hb : N ≤ B) (hc : primorialUpTo B ≤ 2^C)
    (hl : 2^25 ≤ K) (hk : K ≤ N) (hy : shellTop N < (K+1)*(B+1)) :
    (53225*(N:ℤ)-24000-24000*C)*↑(N/3) <
      1200*cutExcess N K + 2349*(K:ℤ)*K := by
  let H := 2*N-N/3
  let m := N/3
  have h : (400:ℤ)*flatGrid K (N*N) H m ≤ -725*(m:ℤ)*H+783*(K:ℤ)*K := by
    have hv := grid_components hl (N*N) H m
    have hh : (400:ℚ)*flatGrid K (N*N) H m ≤ -725*(m:ℚ)*H+783*(K:ℚ)*K := by
      linarith only [hv]
    exact_mod_cast hh
  have hm : 5*(N:ℤ) ≤ 3*H := by
    exact_mod_cast (show 5*N ≤ 3*H by
      dsimp [H];linarith [Nat.mul_div_le N 3,Nat.sub_add_cancel
        (show N/3 ≤ 2*N by linarith [Nat.mul_div_le N 3])])
  have hp := prefix_force hn hd hb hc hk hy
  unfold H m at *
  linarith only [hp,h,mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg (N/3))]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
