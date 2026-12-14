module

public import HarmonicTerminalBudget

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section




open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- The conditional removes positive charges only. All negative contributions remain. -/
def slotResidual (N J a x : ℕ) : ℚ :=
  if slotLow J x ∨ slotTerminal N (2^a) x then min (taperedDebit N N.factorial x) 0
  else taperedDebit N N.factorial x

theorem terminal_triangle_cap {N a k : ℕ} (ha : 100 ≤ a) (hk : 1 ≤ k)
    (hon : 2^(40*(k*a)) ≤ N) :
    (4*(k:ℚ))*phaseTriangle (N*N) N (terminalPrice N (2^a)) ≤ (N:ℚ)^2 := by
  unfold phaseTriangle
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.range N,(N:ℚ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [slot_rank_translate]
      exact terminal_clip_cap ha hk hon (N*N+i)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,pow_two]

theorem slot_residual_address {N a J x : ℕ} (hn : 0 < N) (hz : 2^a ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    taperedDebit N N.factorial x ≤ slotResidual N J a x + slotLowCharge N J x +
      (↑N.factorial:ℚ)*N*terminalPrice N (2^a) x := by
  have hp := terminal_nonneg N (2^a) x
  have hz' : 0 ≤ (↑N.factorial:ℚ)*N*terminalPrice N (2^a) x := by positivity
  unfold slotResidual slotLowCharge
  by_cases h : slotLow J x
  · rw [ite_eq_left (Or.inl h),ite_eq_left h,min_add_max,add_zero]
    exact le_add_of_nonneg_right hz'
  rw [ite_eq_right h,add_zero]
  by_cases ht : slotTerminal N (2^a) x
  · rw [ite_eq_left (Or.inr ht)]
    have he := terminal_debit hn hz hl hu ht
    rcases le_total (taperedDebit N N.factorial x) 0 with h1|h1
    · rw [min_eq_left h1]
      exact le_add_of_nonneg_right hz'
    · rwa [min_eq_right h1,zero_add]
  rw [ite_eq_right (not_or.mpr ⟨h,ht⟩)]
  exact le_add_of_nonneg_right hz'

def slotFee (N k l : ℕ) : ℚ :=
  (↑N.factorial:ℚ)*(N:ℚ)^3/l + (↑N.factorial:ℚ)*(N:ℚ)^3/(4*k)

theorem slot_combined_bound {N J a k l : ℕ} (ha : 100 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (ho : 2^(40*(k*a)) ≤ N) (hs : 2^(5*slotOctave J l) ≤ N) :
    phaseTriangle (N*N) N (taperedDebit N N.factorial) ≤
      phaseTriangle (N*N) N (slotResidual N J a) + slotFee N k l := by
  have hn := (by positivity : 0 < (2:ℕ)^(40*(k*a))).trans_le ho
  have hz := (terminal_scale_binary ha hk ho).1
  have hc : phaseTriangle (N*N) N (taperedDebit N N.factorial) ≤
      phaseTriangle (N*N) N (slotResidual N J a) + phaseTriangle (N*N) N (slotLowCharge N J) +
      (↑N.factorial:ℚ)*N*phaseTriangle (N*N) N (terminalPrice N (2^a)) := by
    unfold phaseTriangle
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    obtain ⟨h1,h2⟩ := tapered_frame_address hi hj
    exact slot_residual_address hn hz h1 h2
  have hc1 : phaseTriangle (N*N) N (slotLowCharge N J) ≤ (↑N.factorial:ℚ)*(N:ℚ)^3/l := by
    apply (le_div_iff₀ (by exact_mod_cast hl : (0:ℚ)<l)).mpr
    rw [mul_comm]
    exact slot_low_positive_cap hs
  have hc2 : (↑N.factorial:ℚ)*N*phaseTriangle (N*N) N (terminalPrice N (2^a)) ≤
      (↑N.factorial:ℚ)*(N:ℚ)^3/(4*k) := by
    have hp : 0 < (k:ℚ) := by exact_mod_cast hk
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left (terminal_triangle_cap ha hk ho)
      (by positivity : 0 ≤ (↑N.factorial:ℚ)*N)
    linarith only [h]
  unfold slotFee
  linarith only [hc,hc1,hc2]

/-- A floor for the actual prime weight, charging the selected ranks and
terminal axes without invoking any distribution hypothesis. -/
theorem slot_residual_prime_floor {N J a k l : ℕ} (ha : 100 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (ho : 2^(40*(k*a)) ≤ N) (hs : 2^(5*slotOctave J l) ≤ N) :
    taperedFloor N N.factorial - slotFee N k l - phaseTriangle (N*N) N (slotResidual N J a) ≤
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have hn := (by positivity : 0 < (2:ℕ)^(40*(k*a))).trans_le ho
  linarith only [tapered_shell_floor hn N.factorial,slot_combined_bound ha hk hl ho hs]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
