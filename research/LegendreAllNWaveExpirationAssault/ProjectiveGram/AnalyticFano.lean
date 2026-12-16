import AnalyticLagReceiver
import AnalyticToll
import AnalyticSparseLoss
import AnalyticPressure
import AnalyticDenseReceiver
import DirectedEnergy
import SignedPressure
import PairReceiver
import SparseContacts
import LagTranspose
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset
open CubicRSCTrapezoidGrammar
variable {N : ℕ}

/-- Only upwards deviations have a cost. The ratio compares them with
the dense diagonal scale, excluding the separately charged sparse part. -/
theorem directed_fano_floor (hn : 30 ≤ N) (hj : 53 ≤ Nat.log 2 (Nat.log 2 N))
    (hf : referenceCells N ≤ 2*conicFirst N N.sqrt)
    (he : 2*directedEnergy N ≤ 5*denseToll N) :
    referenceCells N ≤ 256*(((shellSet N).filter Nat.Prime).card:ℚ) := by
  have hs : 3 ≤ N.sqrt := Nat.le_sqrt.mpr (by linarith)
  have h1 : 1<N := by linarith
  have hb := directed_bill hs (projective_rate_cut N)
  rw [pressureCut,ite_eq_left (sparse_analytic_onset h1 hj)] at hb
  have ht := projective_reference_cost h1 hj
  rw [toll_split] at ht
  have h0 : 0 ≤ sparseContacts N :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => contact_nonneg ..
  have hp : (conicFirst N N.sqrt:ℚ) ≤ ((shellSet N).filter Nat.Prime).card +
      (conicBill N N.sqrt:ℚ) := by
    exact_mod_cast conic_mixed_floor (by linarith : 2 ≤ N) N.sqrt
  linarith only [hf,he,hb,ht,h0,hp]

/-- Two alternative sufficient estimates, each with the actual-shell
early supply. Both use only the primorial-screened, fixed-parent rows. -/
theorem projected_gram_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      if 53 ≤ Nat.log 2 (Nat.log 2 N) then
        (3*commonPrice N + 3/16*referenceCells N < 4*conicFirst N N.sqrt) ∨
        (referenceCells N ≤ 2*conicFirst N N.sqrt ∧ 2*directedEnergy N ≤ 5*denseToll N)
      else signedPressure N < (1-pressureCut N)*referenceCells N) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  intro N hn
  by_cases hc : 30 ≤ N
  · have hs : 3 ≤ N.sqrt := Nat.le_sqrt.mpr (by linarith)
    specialize h N hc
    have hp : 0 < (((shellSet N).filter Nat.Prime).card:ℚ) := by
      have hv : (conicFirst N N.sqrt:ℚ) ≤ ((shellSet N).filter Nat.Prime).card +
          (conicBill N N.sqrt:ℚ) := by
        exact_mod_cast conic_mixed_floor (by linarith : 2 ≤ N) N.sqrt
      split at h
      · rename_i hj
        rcases h with h|⟨hf,he⟩
        · rw [←lag_transpose] at h
          linarith only [h,projective_prime_floor hc hj]
        have h1 : 1<N := by linarith
        have hr : 0<(referenceCells N:ℝ) :=
          lt_of_lt_of_le (div_pos (by positivity)
            (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast h1))))
              (reference_linear_large (sparse_analytic_onset h1 hj))
        have ha : 0<referenceCells N := by exact_mod_cast hr
        linarith only [ha,directed_fano_floor hc hj hf he]
      linarith only [hv,h,signed_pressure_floor hs (projective_rate_cut N)]
    obtain ⟨p,hp⟩ := card_pos.mp (by exact_mod_cast hp : 0 < ((shellSet N).filter Nat.Prime).card)
    obtain ⟨hi,he⟩ := mem_filter.mp hp
    exact ⟨p,he,(mem_Ioc.mp hi).1,by nlinarith [(mem_Ioc.mp hi).2]⟩
  exact FirstWave.first_thirty_shells hn (lt_of_not_ge hc)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
