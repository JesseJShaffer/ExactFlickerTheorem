import VerticalOverhang
import PriceShift
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import OwnerReserve
import SmallMarkBudget
import InteriorPressure
import PowerChange
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhShellGrid
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreM7.MultiRulerShieldFallback
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open FirstWave PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- One estimate of the earlier bank covers all the inner intervals, including
those which do not begin or end on a particular ruler. -/
theorem charged_edge {N x y : ℕ} (hn : 2^50 ≤ N) (hd : ¬ ShellPrime N)
    (hx : N*N < x) (hy : y ≤ (N+1)*(N+1)) (hw : 3*x+5*N ≤ 3*y) :
    10*(N:ℤ) - 19 < edgeCost N x y := by
  have hx0 : 1 ≤ x := (Nat.zero_le _).trans_lt hx
  have hp : 2^25 ≤ N := by linarith
  have he : chargedWidth N (x-1) (y-1) := Or.inr ⟨hn,by
    linarith [Nat.sub_add_cancel (show 1 ≤ x by linarith),Nat.sub_add_cancel
      (show 1 ≤ y by linarith)]⟩
  have hx' := Nat.sub_add_cancel (show 1 ≤ x by linarith)
  have hy' := Nat.sub_add_cancel (show 1 ≤ y by linarith)
  have hh := extended_reserve hp hd (by linarith : N*N ≤ x-1)
    (by rw [shell_top_eval];linarith : y-1 ≤ shellTop N) he le_rfl (small_bank_limit hp)
  rw [edgeCost]
  have hu : ((↑(y-1-(x-1))):ℤ) = (y:ℤ)-x := by
    rw [Int.ofNat_sub (by linarith),Int.ofNat_sub (by linarith),Int.ofNat_sub (by linarith)]
    ring
  have hl : 3*N ≤ 20*(3*N/20)+19 := by
    linarith [Nat.div_add_mod (3*N) 20,Nat.mod_lt (3*N) (by norm_num : 0<20)]
  rw [hu] at hh
  have hr : 3*(N:ℤ) ≤ 20*↑(3*N/20)+19 := by exact_mod_cast hl
  have hc : (↑(33*N/20):ℤ)*20 ≤ 33*N := by exact_mod_cast Nat.div_mul_le_self (33*N) 20
  linarith only [hh,hr,hc,Int.natCast_nonneg (bandPrice N N)]

theorem ruler_edges {N W : ℕ} (hw : 0 < W) (h : 6*W ≤ N) :
    let x := markStart W N*W
    let y := (N+1)*(N+1)/W*W
    N*N < x ∧ y ≤ (N+1)*(N+1) ∧ 3*x+5*N ≤ 3*y := by
  have hl : N*N < markStart W N*W :=
    (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (N*N/W))
  refine ⟨hl,Nat.div_mul_le_self _ _,?_⟩
  change 3*((N*N/W+1)*W)+5*N ≤ 3*((N+1)*(N+1)/W*W)
  linarith [Nat.div_mul_le_self (N*N) W,Nat.div_add_mod ((N+1)*(N+1)) W,
    Nat.mod_lt ((N+1)*(N+1)) hw]

theorem ruler_pressure {N W : ℕ} (hn : 2^50 ≤ N) (hd : ¬ ShellPrime N)
    (hw : 0 < W) (h : 6*W ≤ N) : 10*(N:ℤ)-19 < rulerCost N W := by
  obtain ⟨ha,hb,hc⟩ := ruler_edges hw h
  exact charged_edge hn hd ha hb hc

theorem shield_max_pressure {N n : ℕ} (hn : 2^50 ≤ N) (hd : ¬ ShellPrime N)
    (h : 6 * genPrimorial (n+1) ≤ N) :
    let W := genPrimorial n
    let V := genPrimorial (n+1)
    3 ≤ markHeight W N ∧
    10*(N:ℤ)-19 + max 0 (rulerCost N W - rulerCost N V) < rulerCost N W := by
  have hp : genPrimorial (n+1) ≤ N := by linarith
  have hi := LegendreM7.shield_triple_fit (Nat.succ_pos n) hp
  have hv : genPrimorial n ≤ genPrimorial (n+1) := by
    rw [genPrimorial_succ]
    exact Nat.le_mul_of_pos_left _ (genPrimeAt_prime _).pos
  have h1 := ruler_pressure hn hd (by linarith [genPrimorial_two_le n] : 0 < genPrimorial n)
    (by linarith)
  have h2 := ruler_pressure hn hd (by linarith [genPrimorial_two_le (n+1)] :
    0 < genPrimorial (n+1)) h
  refine ⟨hi,?_⟩
  rw [add_max]
  exact max_lt (by linarith) (by linarith)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
