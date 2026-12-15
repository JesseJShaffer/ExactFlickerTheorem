import PrefixCurve
import PrefixColumns
import SmallMarkBudget
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem cut_prices {N K B r v : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N)
    (hu : ∀ x, N ≤ x → primorialUpTo x ≤ 2^(r*x/20))
    (hv : v ≤ 7) (hk : K ≤ N) (hh : 5*N ≤ v*K) (he : B = shellTop N/K) :
    let m := N/3
    (53225*(N:ℤ)-24000-1200*r*B)*↑m < 1200*cutExcess N K + 2349*(K:ℤ)*K ∧
    (5*B+v*K)*m ≤ ((5+v)*N+2*v)*m ∧
    v*K*K+15*N*m ≤ (5+v)*3*K*m+96*m := by
  subst B
  intro m
  obtain ⟨hb,hl,hy,hb',hk'⟩ := cut_secants hn hv hk hh
  have hr := cut_curve hn hd hb (hu _ hb) hl hk hy
  have hm : N ≤ 3*m+2 := by
    dsimp [m];linarith [Nat.div_add_mod N 3,Nat.mod_lt N (by norm_num : 0<3)]
  have hN : N ≤ 4*m := by linarith
  have hm' : 3*m ≤ N := Nat.mul_div_le N 3
  refine ⟨?_,Nat.mul_le_mul_right m hb',?_⟩
  · unfold m
    have h0 := Nat.mul_le_mul_right (N/3) (Nat.div_mul_le_self (r*(shellTop N/K)) 20)
    push_cast at hr ⊢
    linarith only [hr,h0]
  · linarith only [hk',Nat.mul_le_mul_right N hm',
      Nat.mul_le_mul_left ((5+v)*K) hm,
      Nat.mul_le_mul (Nat.add_le_add_left hv 5) (hk.trans hN)]

theorem effective_ramp {N K : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N)
    (hk : K ≤ N) (hh : 5*N ≤ 6*K) :
    (174*(K:ℤ)-142*N)*↑(N/3) < 6*cutExcess N K := by
  obtain ⟨hp,hb,ha⟩ := cut_prices (r := 33) hn hd
    (fun _ h => small_bank_limit (by linarith)) (by norm_num) hk hh rfl
  push_cast at hp ⊢
  linarith only [hp,hb,ha,Nat.mul_le_mul_right (N/3) hn,Nat.mul_le_mul_right (N/3) hh,
    Nat.mul_le_mul_right (N/3) hk,Nat.zero_le (N/3)]

theorem upper_bank_ramp {N K : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N)
    (hu : ∀ x, N ≤ x → primorialUpTo x ≤ 2^(29*x/20)) (hk : K ≤ N) (hh : 5*N ≤ 7*K) :
    (210*(K:ℤ)-146*N)*↑(N/3) < 7*cutExcess N K := by
  obtain ⟨hp,hb,ha⟩ := cut_prices hn hd hu (by norm_num) hk hh rfl
  push_cast at hp ⊢
  linarith only [hp,hb,ha,Nat.mul_le_mul_right (N/3) hn,Nat.mul_le_mul_right (N/3) hh,
    Nat.mul_le_mul_right (N/3) hk,Nat.zero_le (N/3)]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
