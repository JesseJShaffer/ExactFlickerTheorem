module

public import NewtonianCardanoWitness
public import Mathlib.Combinatorics.Enumerative.Stirling

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
open ZeroOracleShadowWeaveAndKorialCalculusBridge (korial korial_eq_factorial_mul_choose)
open KFlexpCrossoversAndKlein4Mod12Bridge (mur_allRadius_korial_prod_nat)
open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec)
set_option autoImplicit false
@[expose] public section

private theorem zero_start {j : ℕ} (hj : 0 < j) : korial 0 j = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hj) rfl

theorem radix_falling_korial (b j : ℕ) : korial (b+1-j) j = b.descFactorial j := by
  by_cases h : j ≤ b
  · have pos : 1 ≤ b+1-j := Nat.le_sub_of_add_le (by linarith)
    rw [korial_eq_factorial_mul_choose pos, Nat.descFactorial_eq_factorial_mul_choose,
      show b+1-j+j-1=b by
        rw [Nat.sub_add_cancel (le_trans h (Nat.le_succ b))]
        exact Nat.succ_sub_one b]
  · have lt : b < j := by linarith
    rw [Nat.sub_eq_zero_of_le (by linarith : b+1 ≤ j), zero_start (by linarith), Nat.descFactorial_of_lt lt]

theorem radix_stirling_expansion (b e : ℕ) :
    b^e = ∑ j ∈ Finset.range (e+1), Nat.stirlingSecond e j * korial (b+1-j) j := by
  simpa only [radix_falling_korial] using Nat.pow_eq_sum_stirlingSecond_mul_descFactorial b e

theorem radix_brackets_overlap {a b c d : ℕ} (ha : a < b) (hc : c < d) :
    (∃ x : ℕ, a ≤ x ∧ x < b ∧ c ≤ x ∧ x < d) ↔ a < d ∧ c < b := by
  constructor
  · rintro ⟨x, a₀, b₀, c₀, d₀⟩
    exact ⟨lt_of_le_of_lt a₀ d₀, lt_of_le_of_lt c₀ b₀⟩
  · rintro ⟨ad, cb⟩
    exact ⟨max a c, le_max_left _ _, max_lt ha cb, le_max_right _ _, max_lt ad hc⟩

theorem decimal_depth_eq_min {x : ℕ} (hx : 1 ≤ x) :
    eDepthExec x 10 = min (eDepthExec x 2) (eDepthExec x 5) := by
  have dvd (p k : ℕ) (hp : 2 ≤ p) : additiveRung p k ∣ x ↔ k ≤ eDepthExec x p := by
    have pp : 1 ≤ p := by linarith
    have pos : 1 ≤ additiveRung p k := by
      rw [additiveRung_eq_radix p pp, Topologies.EuclideanFractionSignatures.radixAnchor_prod]
      exact Nat.pow_pos pp
    exact (ZeroOracleShadowWeaveAndKorialCalculusBridge.b_pulse_z_eq_one_iff_dvd hx pos).symm.trans
      (atom_pulse_iff hx hp k)
  have both (k : ℕ) : k ≤ eDepthExec x 10 ↔ k ≤ min (eDepthExec x 2) (eDepthExec x 5) := by
    rw [← dvd 10 k (by norm_num), le_min_iff, ← dvd 2 k (by norm_num), ← dvd 5 k (by norm_num), decimal_rung]
    constructor
    · exact fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩
    · rintro ⟨a,b⟩
      have cop : (additiveRung 2 k).Coprime (additiveRung 5 k) := by
        rw [additiveRung_eq_radix 2 (by norm_num), additiveRung_eq_radix 5 (by norm_num),
          Topologies.EuclideanFractionSignatures.radixAnchor_prod, Topologies.EuclideanFractionSignatures.radixAnchor_prod]
        exact Nat.Coprime.pow k k (by norm_num)
      exact cop.mul_dvd_of_dvd_of_dvd a b
  exact le_antisymm ((both _).mp (le_refl _)) ((both _).mpr (le_refl _))

def centeredBank (M j : ℕ) : ℕ := korial (M-j) (2*j+1)

private theorem centered_zero {M j : ℕ} (h : M ≤ j) : centeredBank M j = 0 := by
  rw [centeredBank, Nat.sub_eq_zero_of_le h, zero_start (by linarith)]

theorem centered_bank_step (M j : ℕ) :
    M^2 * centeredBank M j = centeredBank M (j+1) + (j+1)^2 * centeredBank M j := by
  by_cases hj : j+1 < M
  · have prior : j < M := by linarith
    have hs := Nat.sub_add_cancel (Nat.pow_le_pow_left (le_of_lt hj) 2)
    have inc : centeredBank M (j+1) = centeredBank M j * (M^2-(j+1)^2) := by
      rw [centeredBank, mur_allRadius_korial_prod_nat hj, centeredBank, mur_allRadius_korial_prod_nat prior,
        Finset.prod_Icc_succ_top (by linarith)]
      ring
    rw [inc]
    nlinarith [congrArg (fun t : ℕ => t * centeredBank M j) hs]
  · by_cases eq : j+1 = M
    · rw [centered_zero (by linarith : M ≤ j+1), eq, zero_add]
    · have below : M < j+1 := lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm eq)
      rw [centered_zero (Nat.le_of_lt_succ below), centered_zero below.le]
      simp

def centeredCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | r+1, j+1 => centeredCoeff r j + (j+2)^2 * centeredCoeff r (j+1)

private theorem centeredCoeff_zero (r : ℕ) : centeredCoeff r 0 = 1 := by cases r <;> rfl

private theorem centeredCoeff_outside {r j : ℕ} (h : r < j) : centeredCoeff r j = 0 := by
  induction r generalizing j with
  | zero => cases j with
    | zero => linarith
    | succ j => rfl
  | succ r ih => cases j with
    | zero => linarith
    | succ j => simp [centeredCoeff, ih (by linarith : r < j), ih (by linarith : r < j+1)]

private def previous (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => centeredCoeff r j

private theorem coeff_step (r j : ℕ) :
    centeredCoeff (r+1) j = previous r j + (j+1)^2 * centeredCoeff r j := by
  cases j with
  | zero => simp [previous, centeredCoeff_zero]
  | succ j => rfl

theorem centered_odd_expansion (M r : ℕ) :
    M^(2*r+1) = ∑ j ∈ Finset.range (r+1), centeredCoeff r j * centeredBank M j := by
  induction r with
  | zero => simp [centeredCoeff, centeredBank, korial]
  | succ r ih =>
    have shift : (∑ j ∈ Finset.range (r+2), previous r j * centeredBank M j) =
        ∑ j ∈ Finset.range (r+1), centeredCoeff r j * centeredBank M (j+1) := by
      rw [Finset.sum_range_succ']
      simp [previous]
    have stay : (∑ j ∈ Finset.range (r+2), (j+1)^2 * centeredCoeff r j * centeredBank M j) =
        ∑ j ∈ Finset.range (r+1), (j+1)^2 * centeredCoeff r j * centeredBank M j := by
      rw [Finset.sum_range_succ, centeredCoeff_outside (Nat.lt_succ_self r)]
      simp
    rw [show 2*(r+1)+1=2*r+1+2 by ring, pow_add, ih, Finset.sum_mul]
    simp only [coeff_step, Nat.add_mul, Finset.sum_add_distrib]
    rw [shift, stay, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := congrArg (fun t : ℕ => centeredCoeff r j * t) (centered_bank_step M j)
    nlinarith

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
