module

public import CollarDyadicBudget

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def collarBlock (U : ℕ) : ℕ := Nat.log 2 U / 5

def collarStep (U : ℕ) : ℕ := collarBlock U / 1200

def collarCut (U : ℕ) : ℕ := 2^(3*(collarBlock U+1)-collarStep U)

theorem collar_scale_bounds {U : ℕ} (hu : 0 < U) :
    let t := collarBlock U
    let j := collarStep U
    2^(5*t) ≤ U ∧ U < 2^(5*(t+1)) ∧ 1200*j ≤ t ∧ t < 1200*(j+1) := by
  intro t j
  have he : 5*t ≤ Nat.log 2 U := Nat.mul_div_le _ _
  have hf : Nat.log 2 U < 5*(t+1) := by
    have h := Nat.mod_lt (Nat.log 2 U) (by norm_num : 0 < 5)
    unfold t collarBlock
    linarith only [h,Nat.div_add_mod (Nat.log 2 U) 5]
  refine ⟨Nat.pow_le_of_le_log hu.ne' he,Nat.lt_pow_of_log_lt (by norm_num) hf,
    Nat.mul_div_le _ _,?_⟩
  have h := Nat.mod_lt t (by norm_num : 0 < 1200)
  change t < 1200*(t/1200+1)
  linarith only [h,Nat.div_add_mod t 1200]

theorem collar_scale_geometry {N U : ℕ} (hn : 1 ≤ N) (hl : N*N ≤ U) :
    let t := collarBlock U
    let j := collarStep U
    let A := collarCut U
    0 < A ∧ N ≤ A ∧ U^5 ≤ A^9 ∧
    2^(t-3*j)*U ≤ A^2 ∧ U^2 ≤ 2^(t-3*j+(6*j+1))*A^3 := by
  intro t j A
  have hu := lt_of_lt_of_le (Nat.mul_pos hn hn) hl
  obtain ⟨_,hhi,hj,_⟩ := collar_scale_bounds hu
  let v := 3*(t+1)-j
  have hv : v+j = 3*(t+1) := Nat.sub_add_cancel (by change 1200*j ≤ t at hj; linarith)
  have hb : t-3*j+3*j = t := Nat.sub_add_cancel (by change 1200*j ≤ t at hj; linarith)
  change U < 2^(5*(t+1)) at hhi
  change 1200*j ≤ t at hj
  have h5 : 5*(t+1) ≤ v*2 := by linarith
  have h9 : 5*(t+1)*5 ≤ v*9 := by linarith
  have h2 : t-3*j+5*(t+1) ≤ v*2 := by linarith
  have h3 : 5*(t+1)*2 ≤ (t-3*j+(6*j+1))+v*3 := by linarith
  have ha : U ≤ A^2 := by
    change U ≤ (2^v)^2
    rw [← pow_mul]
    exact hhi.le.trans (Nat.pow_le_pow_right (by norm_num) h5)
  refine ⟨by unfold A collarCut; positivity,?_,?_,?_,?_⟩
  · exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by norm_num : 2 ≠ 0)).not_ge
      (by rw [pow_two N]; exact hl.trans ha)
  · change U^5 ≤ (2^v)^9
    apply (Nat.pow_le_pow_left hhi.le 5).trans
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) h9
  · change 2^(t-3*j)*U ≤ (2^v)^2
    apply (Nat.mul_le_mul_left _ hhi.le).trans
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) h2
  · change U^2 ≤ 2^(t-3*j+(6*j+1))*(2^v)^3
    apply (Nat.pow_le_pow_left hhi.le 2).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) h3

theorem collar_scale_rounding {U H t j : ℕ} (hj : 10 ≤ j) (ht : 1200*j ≤ t)
    (hl : 2^(5*t) ≤ U) (hH : U ≤ 16*H^2) :
    100*(1+60*j)*((2^(t-3*j+(6*j+1)))^2*(2^(120*j))^4) ≤ H := by
  have h1 : j+1 ≤ 2^j := Nat.lt_two_pow_self
  have h2 : 100*(1+60*j) ≤ 2^(100*j) := by
    calc
      _ ≤ 2^13*(j+1) := by linarith
      _ ≤ 2^13*2^j := Nat.mul_le_mul_left _ h1
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by linarith)
  refine (Nat.mul_le_mul_right _ h2).trans ?_
  by_contra! hh
  have he := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hh (by norm_num : 2 ≠ 0))
    (show 0 < 16 by norm_num)
  apply he.not_ge
  refine le_trans ?_ (hl.trans hH)
  rw [show (16:ℕ) = 2^4 by norm_num,← pow_mul (2:ℕ) (t-3*j+(6*j+1)) 2,
    ← pow_mul (2:ℕ) (120*j) 4,← pow_add,← pow_add,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by
    have hb := Nat.sub_add_cancel (show 3*j ≤ t by linarith)
    linarith)



def collarMultiplier (N : ℕ) : ℕ := 300 * (Nat.log 2 N + 1)

theorem collar_effective_scale {N U : ℕ} (hn : 1 ≤ N) (hl : N*N ≤ U)
    (hb : 30000 ≤ Nat.log 2 N) :
    10 ≤ collarStep U ∧ Nat.log 2 N + 1 ≤ 3000*(collarStep U + 1) := by
  obtain ⟨_,hhi,hg,hh⟩ := collar_scale_bounds (lt_of_lt_of_le (Nat.mul_pos hn hn) hl)
  have h : (2:ℕ)^(Nat.log 2 N + Nat.log 2 N) < 2^(5*(collarBlock U+1)) := by
    rw [pow_add]
    exact ((Nat.mul_le_mul (Nat.pow_log_le_self _ (Nat.ne_of_gt hn))
      (Nat.pow_log_le_self _ (Nat.ne_of_gt hn))).trans hl).trans_lt hhi
  have he : Nat.log 2 N + Nat.log 2 N < 5*(collarBlock U+1) :=
    lt_of_not_ge fun hc => h.not_ge (Nat.pow_le_pow_right (by norm_num) hc)
  rw [Nat.lt_iff_add_one_le] at hh
  constructor <;> linarith only [hh,he,hb]

/-- Effective debit on every subset of every physical clip of width at
least half the shell index. No assumption on the distribution of primes. -/
theorem collar_uniform_charge {N U L H : ℕ} (hn : 1 ≤ N)
    (hl : N*N ≤ U) (hu : U < (N+1)*(N+1)) (hH : N ≤ 2*H)
    (hb : 30000 ≤ Nat.log 2 N) (X : Finset ℕ)
    (hx : ∀ x ∈ X, N*N < x ∧ x ≤ U ∧ L < x ∧ x ≤ L+H) :
    (collarMultiplier N:ℚ)*(∑ x ∈ X, singleCost N x (collarCut U)) ≤ H := by
  let j := collarStep U
  let t := collarBlock U
  have hu0 := lt_of_lt_of_le (Nat.mul_pos hn hn) hl
  obtain ⟨hh,_,ht,_⟩ := collar_scale_bounds hu0
  obtain ⟨ha,_,_,hy,hz⟩ := collar_scale_geometry hn hl
  obtain ⟨hj,hlog⟩ := collar_effective_scale hn hl hb
  have he := collar_scale_rounding hj ht hh (show U ≤ 16*H^2 by
    have he : N+1 ≤ 4*H := by linarith
    exact hu.le.trans ((Nat.mul_le_mul he he).trans_eq (by ring)))
  have hB : 1197*j ≤ t-3*j := by
    change 1200*j ≤ t at ht
    exact Nat.le_sub_of_add_le (by linarith)
  have hp : 0 < t-3*j := lt_of_lt_of_le (by change 10 ≤ j at hj; linarith) hB
  have hD : 120*j ≤ t-3*j := (Nat.mul_le_mul_right j (by norm_num : 120 ≤ 1197)).trans hB
  have hnum := collar_numeric_margin hj hB (le_refl (6*j+1)) he
  have hcost := collar_dyadic_budget ha hy hz hp hD X hx
  let S := ∑ x ∈ X,singleCost N x (collarCut U)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hK : (collarMultiplier N:ℚ) ≤ 300*(3000*((j:ℚ)+1)) := by
    unfold collarMultiplier
    exact_mod_cast Nat.mul_le_mul_left 300 hlog
  have h1 := (mul_le_mul_of_nonneg_left hcost (show (0:ℚ) ≤ 300*(3000*((j:ℚ)+1)) by positivity)).trans hnum
  apply (mul_le_mul_of_nonneg_right hK hS).trans
  change 300*(3000*((j:ℚ)+1)) * (2 * S) ≤ 2*(H:ℚ) at h1
  linarith only [h1]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
