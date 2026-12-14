import Goldbach.Research.MirroredMUR.ShellPrimorialBisection
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! Growth of the actual square-shell surplus in each post-primorial half.
The analytic input is Mathlib's prime number theorem. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.PrimorialBisectionGrowth

open Filter Topology
open Goldbach.Research.MirroredMUR

def openShellSurplus (N : ℕ) : ℕ :=
  2*N - ((Finset.Ioo (N^2) ((N+1)^2)).filter fun n => scheduledHeadHits N n ≠ ∅).card

private theorem square_endpoint_composite (s : ℕ) : ¬ Nat.Prime (s^2) := by
  by_cases one : s = 1
  · subst s
    simpa only [one_pow] using Nat.not_prime_one
  · simpa only [sq] using Nat.not_prime_mul one one

/-- Summing the physical FTDM surplus over adjacent complete shells recovers
the prime-count difference. No prime is lost at an intervening square. -/
theorem consecutive_shell_surpluses {A B : ℕ} (pos : 1 ≤ A) (order : A ≤ B) :
    (A^2).primeCounting + ∑ s ∈ Finset.Ico A B, openShellSurplus s = (B^2).primeCounting := by
  induction B, order using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    rw [Finset.sum_Ico_succ_top ab, ← Nat.add_assoc, ih]
    have diff : ((b+1)^2).primesLE \ (b^2).primesLE =
        (Finset.Ioo (b^2) ((b+1)^2)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨upper,pp⟩,absent⟩
        have ne : p ≠ (b+1)^2 := fun eq => square_endpoint_composite (b+1) (eq ▸ pp)
        have lower : ¬p ≤ b^2 := fun h => absent ⟨h,pp⟩
        exact ⟨⟨Nat.lt_of_not_ge lower, Nat.lt_of_le_of_ne upper ne⟩, pp⟩
      · rintro ⟨⟨lo,hi⟩,pp⟩
        exact ⟨⟨hi.le,pp⟩,fun h => Nat.not_le_of_gt lo h.1⟩
    have sub := Nat.primesLE_mono (show b^2 ≤ (b+1)^2 by nlinarith)
    have cards := Finset.card_sdiff_add_card_eq_card sub
    rw [diff,full_shell_prime_subtraction (pos.trans ab)] at cards
    simpa only [openShellSurplus, Nat.primesLE_card_eq_primeCounting, Nat.add_comm] using cards

private theorem prime_count_log_ratio :
    Tendsto (fun n : ℕ => (n.primeCounting : ℝ)*Real.log n/n) atTop (𝓝 1) := by
  have base := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 1) (a := 0)
    (by simp)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, Nat.ModEq, Nat.mod_one, ← Nat.primesLE_eq_filter_Ioc_zero,
    Nat.primesLE_card_eq_primeCounting] using base

private theorem square_prime_count_scaled {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => (((k*n)^2).primeCounting : ℝ)*Real.log n/(n : ℝ)^2)
      atTop (𝓝 ((k:ℝ)^2/2)) := by
  have mono : StrictMono (fun n : ℕ => (k*n)^2) := by
    intro a b lt
    exact Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left lt hk) (by norm_num)
  have diag := prime_count_log_ratio.comp mono.tendsto_atTop
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have small : Tendsto (fun n : ℕ => Real.log k / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop logs
  have scaled := (diag.mul_const ((k:ℝ)^2/2)).div (small.add_const 1) (by norm_num : (0:ℝ)+1 ≠ 0)
  apply (show (1:ℝ)*((k:ℝ)^2/2)/(0+1)=(k:ℝ)^2/2 by ring) ▸ scaled.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have np : (1:ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_lt_two hn)
  have lp := Real.log_pos np
  have lk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hk : 1 ≤ k))
  have den : Real.log k/Real.log n + 1 ≠ 0 := by positivity
  change ((((k*n)^2).primeCounting : ℝ)*Real.log (((k*n)^2 : ℕ) : ℝ)/(((k*n)^2 : ℕ) : ℝ))*
    ((k:ℝ)^2/2)/(Real.log k/Real.log n+1) = _
  push_cast
  rw [Real.log_pow, Real.log_mul kp.ne' (by linarith : (n:ℝ) ≠ 0)]
  field_simp [den,lp.ne',kp.ne',show (n:ℝ) ≠ 0 by linarith]
  ring

/-- For any two fixed positive integer multiples of the shell-index scale,
the sum of actual surpluses has its prime-number-theorem asymptotic. -/
theorem scaled_shell_block_surplus {A B : ℕ} (pos : 0 < A) (lt : A < B) :
    Tendsto (fun t : ℕ => ((∑ s ∈ Finset.Ico (A*t) (B*t), openShellSurplus s : ℕ) : ℝ) *
      Real.log t/(t : ℝ)^2) atTop (𝓝 (((B:ℝ)^2-(A:ℝ)^2)/2)) := by
  have both := (square_prime_count_scaled (pos.trans lt)).sub (square_prime_count_scaled pos)
  have eq : (B:ℝ)^2/2-(A:ℝ)^2/2=((B:ℝ)^2-(A:ℝ)^2)/2 := by ring
  rw [← eq]
  apply both.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have sum := consecutive_shell_surpluses (show 1 ≤ A*t by exact Nat.mul_pos pos ht)
    (Nat.mul_le_mul_right t lt.le)
  have sumReal := congrArg (Nat.cast (R := ℝ)) sum
  simp only [Nat.cast_add] at sumReal
  change _ - _ = _
  rw [← sumReal]
  ring

/-- Every sufficiently large block of these proportions contains a complete
shell with more than any prescribed K actual primes. -/
theorem rich_shell_in_scaled_block {A B : ℕ} (pos : 0 < A) (lt : A < B) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ s ∈ Finset.Ico (A*t) (B*t), K < openShellSurplus s := by
  let c := ((B:ℝ)^2-(A:ℝ)^2)/2
  have less : (A:ℝ) < B := by exact_mod_cast lt
  have bigger : (A:ℝ)^2 < (B:ℝ)^2 := by gcongr
  have cp : 0 < c := by dsimp [c]; linarith
  have grow := (scaled_shell_block_surplus pos lt).eventually_const_lt (show c/2 < c by linarith)
  have rate : Tendsto (fun t : ℕ => Real.log t/(t:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := (rate.const_mul ((B:ℝ)*K)).eventually_lt_const (show (B:ℝ)*K*0 < c/2 by linarith)
  filter_upwards [grow,small,eventually_ge_atTop 2] with t high low ht
  by_contra! bounded
  have cap : (∑ s ∈ Finset.Ico (A*t) (B*t), openShellSurplus s) ≤ (B*t)*K := by
    calc
      _ ≤ ∑ _s ∈ Finset.Ico (A*t) (B*t), K := Finset.sum_le_sum bounded
      _ ≤ _ := by
        simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        exact Nat.mul_le_mul_right K (Nat.sub_le (B * t) (A * t))
  have realCap := (Nat.cast_le (α := ℝ)).mpr cap
  simp only [Nat.cast_mul] at realCap
  have tp : 0 < (t:ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two ht)
  have log0 := Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_lt_two ht).le)
  have capped := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right realCap log0)
    (sq_nonneg (t:ℝ))
  have cancel : ((B:ℝ)*t*K)*Real.log t/(t:ℝ)^2 = (B:ℝ)*K*(Real.log t/t) := by
    field_simp [tp.ne']
  change _ < ((∑ s ∈ Finset.Ico (A*t) (B*t), openShellSurplus s : ℕ) : ℝ)*Real.log t/(t:ℝ)^2 at high
  change (B:ℝ)*K*(Real.log t/t) < _ at low
  rw [cancel] at capped
  linarith

/-- Each half of a sufficiently large extension [W,(2h+1)W) contains a
complete square shell with more than K actual primes. The two indices can
depend on the stage. The statement applies to every primorial promotion
whose next prime is at least 11. -/
theorem rich_shell_in_both_post_primorial_halves (K : ℕ) :
    ∃ threshold : ℕ, ∀ W h : ℕ, 5 ≤ h → threshold ≤ (2*h+1)*W →
      ∃ L R : ℕ, W ≤ L^2 ∧ (L+1)^2 ≤ (h+1)*W ∧
        (h+1)*W ≤ R^2 ∧ (R+1)^2 ≤ (2*h+1)*W ∧
        K < openShellSurplus L ∧ K < openShellSurplus R := by
  obtain ⟨m₁,left⟩ := eventually_atTop.mp (rich_shell_in_scaled_block
    (A := 5) (B := 6) (by norm_num) (by norm_num) K)
  obtain ⟨m₂,right⟩ := eventually_atTop.mp (rich_shell_in_scaled_block
    (A := 8) (B := 9) (by norm_num) (by norm_num) K)
  let m := max 32 (max m₁ m₂)
  refine ⟨100*m^2,fun W h five big => ?_⟩
  let u := (2*h+1)*W
  let t := (u/100).sqrt
  have m_le : m ≤ t := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mpr
    (by simpa only [Nat.mul_comm 100] using big))
  have t32 : 32 ≤ t := (le_max_left ..).trans m_le
  have lo : t^2*100 ≤ u := (Nat.le_div_iff_mul_le (by norm_num : 0 < 100)).mp (Nat.sqrt_le' _)
  have hi : u < (t+1)^2*100 := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 100)).mp
    (Nat.lt_succ_sqrt' _)
  have slack := Nat.mul_le_mul_left t t32
  have tight : u < 110*t^2 := by nlinarith only [hi,t32,slack]
  have eleven : 11*W ≤ u := Nat.mul_le_mul_right W (by linarith only [five] : 11 ≤ 2*h+1)
  have wbound : W ≤ 10*t^2 :=
    Nat.le_of_mul_le_mul_left
      ((eleven.trans tight.le).trans_eq (show 110*t^2 = 11*(10*t^2) by ring))
      (by norm_num)
  have mid : 2*((h+1)*W) = u+W := by dsimp [u]; ring
  have mk₁ : m₁ ≤ t := (le_max_left m₁ m₂).trans ((le_max_right ..).trans m_le)
  have mk₂ : m₂ ≤ t := (le_max_right m₁ m₂).trans ((le_max_right ..).trans m_le)
  obtain ⟨L,hl,richL⟩ := left t mk₁
  obtain ⟨R,hr,richR⟩ := right t mk₂
  obtain ⟨l₁,l₂⟩ := Finset.mem_Ico.mp hl
  obtain ⟨r₁,r₂⟩ := Finset.mem_Ico.mp hr
  have llo := Nat.pow_le_pow_left l₁ 2
  have lhi := Nat.pow_le_pow_left (Nat.succ_le_of_lt l₂ : L+1 ≤ 6*t) 2
  have rlo := Nat.pow_le_pow_left r₁ 2
  have rhi := Nat.pow_le_pow_left (Nat.succ_le_of_lt r₂ : R+1 ≤ 9*t) 2
  exact ⟨L,R,by nlinarith only [wbound,llo],by nlinarith only [lo,mid,lhi],
    by nlinarith only [tight,wbound,mid,rlo],by change _ ≤ u; nlinarith only [lo,rhi],
    richL,richR⟩

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.PrimorialBisectionGrowth
