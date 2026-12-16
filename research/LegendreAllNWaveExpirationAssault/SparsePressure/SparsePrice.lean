import SparseContacts
import SparseSpace
import SparseBand
import ChartContacts
import ChartRate
import ChartCharacters
import ChartHead
import SignedPressure
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N j g : ℕ}

/-- The subunit condition is tested against the actual chart mass. Inactive
residue classes have zero contact and zero reference price on either side. -/
def denseExcess (N t : ℕ) : ℚ :=
  ∑ p ∈ (gapPrimes N.sqrt N).filter (fun p : ℕ => (p:ℚ)+1 ≤ 2*chartSupply N t N.sqrt),
    (chartContact N t N.sqrt p - chartRateAt t p * chartSupply N t N.sqrt)

def densePressure (N : ℕ) : ℚ :=
  ∑ t ∈ chartLabels, (denseExcess N t +
    (1-chartRate t N.sqrt N)*chartDrift N t N.sqrt)

theorem sparse_one_sided (N : ℕ) :
    signedPressure N ≤ densePressure N + sparseContacts N := by
  rw [signedPressure,densePressure,sparseContacts,←sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [add_right_comm (denseExcess ..),add_le_add_iff_right,denseExcess,chartExcess,
    ←sum_filter_add_sum_filter_not (gapPrimes N.sqrt N)
      (fun p : ℕ => (p:ℚ)+1 ≤ 2*chartSupply N t N.sqrt)]
  simp only [not_le]
  apply add_le_add_right
  exact sum_le_sum fun p _ => sub_le_self _ (mul_nonneg (chartRateAt_nonneg ..)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _))

theorem sparse_contact_bound (hj : 2 ≤ j) (hg : g=2^j) (hn : (4^g)^64 ≤ N) :
    sparseContacts N ≤ (40*(j:ℚ)+25)*N/(g:ℚ)^2 := by
  have hg4 : 4 ≤ g := hg ▸ Nat.pow_le_pow_right Nat.two_pos hj
  have hs := sparse_start hg4 rfl hn
  have h : N ≤ N/g^2 * 2^(2*j+1) := by
    rw [pow_succ' (2:ℕ) (2*j),mul_comm 2 j,pow_mul,←hg]
    exact hs
  have hb := sparse_band_total hg4 rfl hn hs (le_refl _) h
  have h0 : 0 < (g:ℚ) := by exact_mod_cast (by linarith : 0 < g)
  have hP : ((N/g^2:ℕ):ℚ) ≤ N/(g:ℚ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N (g^2)
  refine (sparse_fitted_price N (N/g^2)).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℚ)≤9/2))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ)≤4))).trans ?_)
  push_cast
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ (N:ℚ)*((g:ℚ)^2)⁻¹ by positivity]

theorem dense_upper (hj : 2 ≤ j) (hg : g=2^j) (hn : (4^g)^64 ≤ N) :
    signedPressure N ≤ densePressure N + (40*(j:ℚ)+25)*N/(g:ℚ)^2 :=
  (sparse_one_sided N).trans (add_le_add le_rfl (sparse_contact_bound hj hg hn))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
