import PersistentWindow
import FrozenTrace
import ExteriorGrid
import OrderedPayments
import BalancedPrefix
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem trace_zero_before {N z : ℕ} (hz : z ≤ 2*N) (K : ℕ) : frozenTrace N K z = 0 := by
  refine sum_eq_zero fun p hp => ?_
  have h := (exterior_source hp).1
  have hu : z/p < 6 := (Nat.div_lt_iff_lt_mul (by linarith : 0 < p)).mpr (by linarith)
  rw [max_eq_left ((min_le_right K (z/p)).trans (Nat.le_of_lt_succ hu))]
  norm_num [crest30]

theorem trace_mean {N : ℕ} (K Z : ℕ) :
    ∑ x ∈ range Z, (frozenTrace N K (x+2*N) - frozenTrace N K x) ≤ 0 := by
  have ht := sum_range_add (frozenTrace N K) (2*N) Z
  have hz : ∑ x ∈ range (2*N), frozenTrace N K x = 0 :=
    sum_eq_zero fun x hx => trace_zero_before (mem_range.mp hx).le K
  rw [add_comm, sum_range_add _ Z, hz,zero_add] at ht
  have ha : ∑ x ∈ range (2*N), frozenTrace N K (Z+x) ≤ 0 :=
    sum_nonpos fun _ _ => trace_nonpos _ _ _
  rw [sum_sub_distrib]
  simp_rw [add_comm _ (2*N)]
  linarith only [ht,ha]

/-- One-sided centering over every full prefix of translated origins. -/
theorem prefix_mean_nonpos (N K Z : ℕ) :
    ∑ z ∈ range Z, windowTrace N K z ≤ 0 := by
  unfold windowTrace
  rw [sum_add_distrib]
  exact add_nonpos (trace_mean K Z) (trace_mean N Z)

def upperEnergy (N K : ℕ) :=
  ∑ z ∈ range (N*N+1), (windowTrace N K z).toNat ^ 4

/-- Quantitative necessary energy across actual earlier translates of any missed shell.
The cut is selected only once. There is no supremum over cuts inside the sum. -/
theorem missed_energy {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ ShellPrime N) :
    ∃ K ∈ Icc 5 N, (balanceRoom N/64+1) * (balanceRoom N/2+1)^4 ≤ upperEnergy N K := by
  obtain ⟨K,hk,hh⟩ := missed_ramp hn hd
  refine ⟨K,hk,?_⟩
  let M := balanceRoom N
  let S := range (M/64+1)
  let e := fun z => (windowTrace N K z).toNat ^ 4
  let f := fun i => N*N - 30*i
  have lim (i : ℕ) (hi : i ∈ S) : 64*i ≤ M := by
    have ha : i ≤ M/64 := Nat.le_of_lt_succ (mem_range.mp hi)
    simpa only [mul_comm] using (Nat.le_div_iff_mul_le (by norm_num : 0<64)).mp ha
  have hM : M ≤ N*N :=
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans (Nat.le_mul_of_pos_right _ (by linarith))
  have hfit (i : ℕ) (hi : i ∈ S) : 30*i ≤ N*N := by linarith only [lim i hi,hM]
  have hj : Set.InjOn f ↑S := by
    intro i hi j hj he
    unfold f at he
    have h1 := Nat.sub_add_cancel (hfit i hi)
    have h2 := Nat.sub_add_cancel (hfit j hj)
    linarith only [h1,h2,he]
  have hs : S.image f ⊆ range (N*N+1) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  calc
    _ = ∑ _i ∈ S, (M/2+1)^4 := by simp [S,M]
    _ ≤ ∑ i ∈ S, e (f i) := by
      refine sum_le_sum fun i hi => Nat.pow_le_pow_left (Nat.succ_le_of_lt (Int.lt_toNat.mpr ?_)) _
      have ht : (M : ℤ) < windowTrace N K (f i) + 32*i := (hh i).2 (hfit i hi)
      have hb : (64:ℤ)*i ≤ M := by exact_mod_cast lim i hi
      have hu : (↑(M/2) : ℤ)*2 ≤ M := by exact_mod_cast Nat.div_mul_le_self M 2
      linarith only [ht,hb,hu]
    _ = ∑ z ∈ S.image f, e z := (sum_image hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
