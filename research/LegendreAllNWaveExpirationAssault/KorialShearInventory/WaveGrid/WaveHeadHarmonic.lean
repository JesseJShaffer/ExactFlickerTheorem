import WaveClipScales
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import WavePowerThreshold
import WaveScanScale
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
variable {n : ℕ}

theorem wave_harmonic_split (n : ℕ) :
    harmonicQ (2*n) = harmonicQ n + ∑ i ∈ Ioc n (2*n), 1/(i:ℚ) := by
  have hu : Icc 1 (2*n) = Icc 1 n ∪ Ioc n (2*n) := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt i n with h1|h1
      · exact Or.inl ⟨h.1,h1⟩
      · exact Or.inr ⟨h1,h.2⟩
    · rintro (h|h) <;> constructor <;> linarith
  have hd : Disjoint (Icc 1 n) (Ioc n (2*n)) :=
    disjoint_left.mpr fun _ hi hj => (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2
  unfold harmonicQ
  rw [hu,sum_union hd]

theorem wave_harmonic_step (hn : 1 ≤ n) : harmonicQ n + 1/2 ≤ harmonicQ (2*n) := by
  rw [wave_harmonic_split]
  refine add_le_add le_rfl ?_
  calc
    _ = ∑ _i ∈ Ioc n (2*n), 1/((2*n:ℕ):ℚ) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*n-n = n by rw [two_mul,Nat.add_sub_cancel]]
      have hp : 0 < (n:ℚ) := by exact_mod_cast hn
      push_cast
      field_simp
    _ ≤ _ := sum_le_sum fun i hi => one_div_le_one_div_of_le
      (Nat.cast_pos.mpr ((Nat.zero_le n).trans_lt (mem_Ioc.mp hi).1)) (Nat.cast_le.mpr (mem_Ioc.mp hi).2)

theorem wave_four_harmonic (k : ℕ) : (k:ℚ) ≤ harmonicQ (4^k) := by
  induction k with
  | zero => norm_num [harmonicQ]
  | succ k ih =>
    have he := wave_harmonic_step (show 1 ≤ 4^k by change 0 < _; positivity)
    have ht := wave_harmonic_step (show 1 ≤ 2*4^k by change 0 < _; positivity)
    rw [pow_succ',show 4*4^k = 2*(2*4^k) by ring,Nat.cast_succ]
    linarith only [he,ht,ih]

theorem wave_cube_room (hn : 3 ≤ n) : genPrimorial n < (scanY n 2+1)^3 := by
  apply lt_of_le_of_lt _ (wave_short_ceiling hn)
  let W := genPrimorial n
  let q := genPrimeAt (n+1)
  have hs : q^2 * W ≤ scanEnd n 2 := by
    rw [scanEnd,Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
    change q^2*W*4 ≤ (2+1)^2*q^2*W+3
    linarith only [Nat.zero_le (q^2*W)]
  have hw : 2 ≤ W := genPrimorial_two_le n
  have h1 : W ≤ scanEnd n 2 := (Nat.le_mul_of_pos_left W (pow_pos (genPrimeAt_prime _).pos 2)).trans hs
  apply Nat.le_sqrt.mpr
  change W*W ≤ (scanEnd n 2+2)*W-1
  exact Nat.le_sub_one_of_lt (by linarith only [hw,Nat.mul_le_mul_right W h1])

theorem wave_harmonic_depth (hn : 256 ≤ n) :
    3*(n:ℚ) ≤ 4*harmonicQ (scanY n 2) := by
  have h : 4^(n-64) ≤ scanY n 2 := by
    have he : 64^(n-64) ≤ genPrimorial n := by
      have hh := wave_prefix_lower (n-64)
      rw [Nat.add_sub_of_le (show 64 ≤ n by linarith)] at hh
      exact hh
    have hx : (4^(n-64))^3 < (scanY n 2+1)^3 := by
      rw [← pow_mul,mul_comm, pow_mul]
      exact he.trans_lt (wave_cube_room (by linarith))
    exact le_of_not_gt (fun hh => hx.not_ge (Nat.pow_le_pow_left hh _))
  have hl : harmonicQ (4^(n-64)) ≤ harmonicQ (scanY n 2) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun i _ _ => by positivity)
  have hu : 3*n ≤ 4*(n-64) := by linarith only [hn,Nat.sub_add_cancel (show 64 ≤ n by linarith)]
  exact le_trans (by exact_mod_cast hu : 3*(n:ℚ) ≤ 4*((n-64:ℕ):ℚ))
    (mul_le_mul_of_nonneg_left ((wave_four_harmonic _).trans hl) (by norm_num))


theorem wave_dyadic_upper (k : ℕ) : harmonicQ (2^k) ≤ (k:ℚ)+1 := by
  induction k with
  | zero => norm_num [harmonicQ]
  | succ k ih =>
    let d := 2^k
    have hd : 0 < (d:ℚ) := Nat.cast_pos.mpr (by unfold d; positivity)
    rw [pow_succ',wave_harmonic_split,Nat.cast_succ]
    refine add_le_add ih ?_
    calc
      _ ≤ ∑ _i ∈ Ioc d (2*d), 1/(d:ℚ) :=
        sum_le_sum fun i hi => one_div_le_one_div_of_le hd (Nat.cast_le.mpr (mem_Ioc.mp hi).1.le)
      _ = 1 := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*d-d = d by rw [two_mul,Nat.add_sub_cancel]]
        field_simp

open LegendreHeadCapAndAdaptiveGeode

theorem wave_rail_ceiling (n : ℕ) :
    genPrimeAt n ≤ 2^(n+1) ∧ genPrimorial n ≤ 2^((n+1)^2) := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    have hp := (genPrimeAt_lt_two_mul n).le.trans (Nat.mul_le_mul_left 2 ih.1)
    rw [← pow_succ'] at hp
    refine ⟨hp,?_⟩
    rw [genPrimorial_succ]
    apply (Nat.mul_le_mul hp ih.2).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem wave_harmonic_height (hn : 256 ≤ n) : harmonicQ (scanY n 2) ≤ ((n:ℚ)+2)^2 := by
  have h : scanY n 2 ≤ 2^((n+1)^2) := by
    have hl := (wave_clip_scales hn).1
    exact le_trans (by linarith only [hl]) (wave_rail_ceiling n).2
  have ht : harmonicQ (scanY n 2) ≤ harmonicQ (2^((n+1)^2)) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun i _ _ => by positivity)
  refine (ht.trans (wave_dyadic_upper _)).trans ?_
  push_cast
  linarith only [Nat.cast_nonneg (α := ℚ) n]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
