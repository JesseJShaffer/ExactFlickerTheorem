import OctaveFourth
import PrefixColumns
import PrefixRamps
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Finset

theorem broad_cut_cost {N K : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N) (hk : K ≤ N)
    (hl : 7*N ≤ 8*K) : (N:ℤ)^2 ≤ 2*cutExcess N K := by
  have h := effective_ramp hn hd hk (by linarith)
  have hg : 8*N ≤ 25*(N/3) := by
    linarith [Nat.div_add_mod N 3,Nat.mod_lt N (by norm_num : 0 < 3)]
  push_cast at h
  linarith only [h,Nat.mul_le_mul_right N hg,Nat.mul_le_mul_right (N/3) hl,
    Nat.zero_le (N*(N/3))]

theorem broad_cut_all_labels {Z N : ℕ} (hz : 2^128 ≤ Z)
    (hn : N ∈ Ico Z (2*Z)) (hd : ¬ShellPrime N) (K : ℕ → ℕ)
    (hs : ∀ t ∈ Ico Z (2*Z), 7*t ≤ 8*K t ∧ K t ≤ t) :
    (Z:ℤ)^8 < 33*octaveFour Z K := by
  have hp : 2^50 ≤ N := by linarith [(mem_Ico.mp hn).1]
  exact octave_forced hz (fun _ ht => (hs _ ht).2) hn
    (broad_cut_cost hp hd (hs _ hn).2 (hs _ hn).1)

theorem full_cut_cost {N : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N) :
    7*(N:ℤ)^2 ≤ 4*cutExcess N N := by
  have h := effective_ramp hn hd le_rfl (by linarith)
  have hg : 21*N ≤ 64*(N/3) := by
    linarith [Nat.div_add_mod N 3,Nat.mod_lt N (by norm_num : 0<3)]
  push_cast at h
  linarith only [h,Nat.mul_le_mul_right N hg]

theorem full_cut_all_labels {Z N : ℕ} (hz : 2^128 ≤ Z)
    (hn : N ∈ Ico Z (2*Z)) (hd : ¬ShellPrime N) :
    9*(Z:ℤ)^8 < 2*octaveFour Z id := by
  have hi := (mem_Ico.mp hn).1
  have hp : 2^50 ≤ N := by linarith
  have he := full_cut_cost hp hd
  have hc : (Z:ℤ)^2 ≤ (N:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hi 2
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 7*(Z:ℤ)^2)
    ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans he) 4
  have hs : cutExcess N N^4 ≤ ∑ t ∈ Ico Z (2*Z), cutExcess t t^4 :=
    single_le_sum (f := fun t => cutExcess t t^4) (fun _ _ => by positivity) hn
  have hv := octave_comparison hz (K := id) (fun _ _ => le_rfl)
  have ht : 0 < (Z:ℤ)^8 := pow_pos (by exact_mod_cast (show 0 < Z by linarith)) _
  simp only [id_eq] at hv
  linarith only [ht,h,hs,hv]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
