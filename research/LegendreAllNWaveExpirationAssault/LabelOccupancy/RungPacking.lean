import Mathlib.Data.Nat.Prime.Factorial
import Goldbach.Research.FLogCurves.RulerSandwich
import Goldbach.limits.PureNDyadicPrimeSupply

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FLogPLogGLogCurves
open Goldbach.limits.PureNDyadicPrimeSupply (centralBinomial)

/-- Doubling the rung d times. The residual product excludes all
copies of the starting factorial. -/
theorem doubled_rung (s d : ℕ) :
    ∃ R : ℕ, (2^d*s).factorial = R*s.factorial^(2^d) ∧ R ≤ 2^(d*(2^d*s)) := by
  induction d with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨R,he,hl⟩ := ih
    let M := 2^d*s
    have step : 2^(d+1)*s = 2*M := by simp [M,pow_succ]; ring
    refine ⟨centralBinomial M * R^2, ?_, ?_⟩
    · have h : (2*M).factorial = centralBinomial M * M.factorial^2 := by
        rw [centralBinomial,two_mul,pow_two,←mul_assoc,Nat.add_choose_mul_factorial_mul_factorial]
      rw [step,h,show M.factorial = _ from he,mul_pow,←pow_mul,pow_succ 2 d,mul_assoc]
    · rw [step,show (d+1)*(2*M) = 2*M+(d*M)*2 by ring,pow_add,pow_mul 2 2 M,pow_mul 2 (d*M) 2]
      exact Nat.mul_le_mul (central_range M).2 (Nat.pow_le_pow_left hl _)

variable {p s M : ℕ} {S : Finset ℕ}

theorem rung_pulse_dvd (hp : p.Prime) (M : ℕ) : p^(M/p) ∣ M.factorial := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_pos M).ne',
    Nat.factorization_factorial hp (show Nat.log p M < Nat.log p M+2 by linarith)]
  have h := single_le_sum (s:=Ico 1 (Nat.log p M+2))
    (f:=fun i => M/p^i) (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by linarith⟩)
  simpa only [pow_one] using h

theorem independent_rung_pulses {D : ℕ} {v : ℕ → ℕ}
    (hp : ∀ t ∈ S, (t+1).Prime)
    (hd : ∀ t ∈ S, (t+1)^(v t) ∣ D) : (∏ t ∈ S, (t+1)^(v t)) ∣ D := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h : (i+1).Prime := hp i (mem_insert_self ..)
    have hs (t) (ht : t ∈ S) := hp t (mem_insert_of_mem ht)
    rw [prod_insert hi]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (hd i (mem_insert_self ..))
      (ih hs fun t ht => hd t (mem_insert_of_mem ht))
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes h (hs t ht)).mpr
      fun he => hi (Nat.add_right_cancel he ▸ ht)

/-- Each unit of the floor is charged once, at a distinct prime coordinate. -/
theorem rung_floor_budget (d : ℕ) (ha : ∀ t ∈ S, s ≤ t)
    (hp : ∀ t ∈ S, (t+1).Prime) :
    (∏ t ∈ S, (t+1)^(2^d*s/(t+1))) ≤ 2^(d*(2^d*s)) := by
  obtain ⟨R,he,hl⟩ := doubled_rung s d
  have hr : 0 < R := Nat.pos_of_mul_pos_right (he ▸ Nat.factorial_pos _ :
    0 < R*s.factorial^(2^d))
  refine le_trans (Nat.le_of_dvd hr (independent_rung_pulses hp ?_)) hl
  intro t ht
  have hc := (hp t ht).coprime_iff_not_dvd.mpr
    (mt (hp t ht).dvd_factorial.mp (not_le.mpr (Nat.lt_succ_of_le (ha t ht))))
  apply ((hc.pow_right _).pow_left _).dvd_of_dvd_mul_right
  rw [←he]
  exact rung_pulse_dvd (hp t ht) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
