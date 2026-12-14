module

public import CollarPairProjection

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def collarBudget (H a Z : ℕ) : ℚ :=
  (H:ℚ)/(1+(a:ℚ)/2) + (Z:ℚ)^2*((2^a:ℕ):ℚ)^4

theorem collar_cell_cost (L H Y Z a : ℕ) {t : Finset ℕ}
    (ht : t ∈ (collarBand Y Z).powersetCard 2) :
    (collarClearCount L H (∏ p ∈ t,p) (2^a):ℚ) ≤
      collarBudget H a Z * (1 / (↑(∏ p ∈ t,p):ℚ)) := by
  let m := ∏ p ∈ t,p
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
  have hm : 0 < m := Finset.prod_pos fun p h => (Finset.mem_filter.mp (hs h)).2.pos
  have hZ : m ≤ Z^2 := by
    rw [← hc,← Finset.prod_const]
    exact Finset.prod_le_prod fun p h => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs h)).1).2
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hZ' : (m:ℚ) ≤ (Z:ℚ)^2 := by exact_mod_cast hZ
  refine (collar_window_bound L H a hm).trans ?_
  change _ ≤ collarBudget H a Z * (1 / (m:ℚ))
  rw [collarBudget,add_mul]
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hm',mul_comm _ (m:ℚ)]
  exact mul_le_mul_of_nonneg_right hZ' (by positivity)

/-- Uniform for every physical subset of this clip. All parameters are integers. -/
theorem collar_dyadic_budget {N L H U A a b c : ℕ} (hA : 0 < A)
    (hy : 2^b*U ≤ A^2) (hz : U^2 ≤ 2^(b+c)*A^3)
    (hb : 0 < b) (hD : a ≤ b) (X : Finset ℕ)
    (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U ∧ L < x ∧ x ≤ L+H) :
    2 * (∑ x ∈ X,singleCost N x A) ≤
      collarBudget H a (2^(b+c)) * (2*(c:ℚ)/b)^2 := by
  let P := collarBand (2^b) (2^(b+c))
  let K := collarBudget H a (2^(b+c))
  have hk : 0 ≤ K := by unfold K collarBudget; positivity
  have hP : 0 ≤ bandReciprocals P := Finset.sum_nonneg fun _ _ => by positivity
  have hd := Nat.pow_le_pow_right (by norm_num : 0 < 2) hD
  have h := (collar_pair_projection hA hy hz hd X hx).trans
    (Finset.sum_le_sum fun _ ht => collar_cell_cost L H _ _ a ht)
  rw [← Finset.mul_sum] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 2))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((collar_pair_half P).trans
    (pow_le_pow_left₀ hP (collar_band_mass b c hb) 2)) hk

/-- A fixed rational comparison, using j as the integer scale index. -/
theorem collar_numeric_margin {H j b c Z : ℕ} (hj : 10 ≤ j)
    (hb : 1197*j ≤ b) (hc : c ≤ 6*j+1)
    (he : 100*(1+60*j)*(Z^2*(2^(120*j))^4) ≤ H) :
    (300:ℚ)*(3000*((j:ℚ)+1)) *
      (collarBudget H (120*j) Z * (2*(c:ℚ)/b)^2) ≤ 2*H := by
  have hj' : (10:ℚ) ≤ j := by exact_mod_cast hj
  have hp : (0:ℚ) < j := by linarith
  have hb' : 1197*(j:ℚ) ≤ b := by exact_mod_cast hb
  have hc' : (c:ℚ) ≤ 6*j+1 := by exact_mod_cast hc
  have he' : 100*(1+60*(j:ℚ))*((Z:ℚ)^2*((2^(120*j):ℕ):ℚ)^4) ≤ H := by exact_mod_cast he
  have hb0 : (0:ℚ) < b := by linarith
  have hratio : 2*(c:ℚ)/b ≤ 61/(5985:ℚ) := by
    rw [div_le_div_iff₀ hb0 (by norm_num)]
    linarith
  have hh : (j:ℚ)+1 ≤ 11/10*(j:ℚ) := by linarith
  have hcost : collarBudget H (120*j) Z ≤ 101*(H:ℚ)/(6000*j) := by
    unfold collarBudget
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have hE : (Z:ℚ)^2*((2^(120*j):ℕ):ℚ)^4 ≤ (H:ℚ)/(6000*j) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [he',show 0 ≤ (Z:ℚ)^2*((2^(120*j):ℕ):ℚ)^4 by positivity]
    have hF : (H:ℚ)/(1+120*(j:ℚ)/2) ≤ H/(60*(j:ℚ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    refine (add_le_add hF hE).trans_eq ?_
    ring
  have hk : 0 ≤ collarBudget H (120*j) Z := by unfold collarBudget; positivity
  have hsq := pow_le_pow_left₀ (by positivity) hratio 2
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℚ) ≤ 3000)) (by norm_num : (0:ℚ) ≤ 300))
    (mul_le_mul hcost hsq (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
