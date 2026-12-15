import AnalyticRamp
import OctaveFourth
import PrefixColumns
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave

theorem large_octave_conditions :
    ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z → ∀ N ∈ Ico Z (2*Z), ¬ShellPrime N →
      40*(Z:ℤ)^8 < octaveFour Z id ∧
      ∀ K : ℕ → ℕ, (∀ t ∈ Ico Z (2*Z), 3*t ≤ 4*K t ∧ K t ≤ t) →
        (Z:ℤ)^8 < 33*octaveFour Z K := by
  obtain ⟨M,h⟩ := eventual_prefix_pressure
  refine ⟨max M (2^128),fun Z hz N hn hd => ?_⟩
  obtain ⟨hm,hz⟩ := max_le_iff.mp hz
  have hi := (mem_Ico.mp hn).1
  have hp := h N (hm.trans hi) hd
  have hg : 21*N ≤ 64*(N/3) := by
    linarith [Nat.div_add_mod N 3,Nat.mod_lt N (by norm_num : 0<3)]
  constructor
  · have he : 3*(N:ℤ)^2 ≤ cutExcess N N := by
      have he := hp N (by linarith) le_rfl
      push_cast at he
      linarith only [he,Nat.mul_le_mul_right N hg]
    have hc : (Z:ℤ)^2 ≤ (N:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hi 2
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 3*(Z:ℤ)^2)
      ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans he) 4
    have hs : cutExcess N N^4 ≤ ∑ t ∈ Ico Z (2*Z), cutExcess t t^4 :=
      single_le_sum (f := fun t => cutExcess t t^4) (fun _ _ => by positivity) hn
    have hv := octave_comparison hz (K := id) (fun _ _ => le_rfl)
    have ht : 0 < (Z:ℤ)^8 := pow_pos (by exact_mod_cast (show 0 < Z by linarith)) _
    simp only [id_eq] at hv
    linarith only [h,ht,hs,hv]
  intro K hs
  obtain ⟨hl,hu⟩ := hs N hn
  apply octave_forced hz (fun _ ht => (hs _ ht).2) hn
  have he := hp (K N) (by linarith) hu
  push_cast at he
  linarith only [he,Nat.mul_le_mul_right N hg,Nat.mul_le_mul_right (N/3) hl,
    Nat.zero_le (N*(N/3))]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
