module

public import RiemannHypothesis.Research.GRH19bAsym4WeylAndFejerB1.StieltjesWeylUniformCubicBound
public import RiemannHypothesis.Research.DirectRHHratioAutoSqueezeFejer.Gem04HorizonSawtoothAndFejerB1OptimalDipole

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
@[expose] public section
open V331 V338 Polynomial GRH19bAsym4WeylAndFejerB1 DirectRHHratioAutoSqueezeFejer
open RiemannHypothesis.Research.GRH19bCanonicalLinearLaplaceAndIVTBoxEngine
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge
open RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
noncomputable section

/-- Interior coefficients. The last two entries in each respective array are set to zero. -/
def appellD3 (d j t u v : ℚ) : ℚ :=
  (j+1)/4*(2*d-3*j-6)*t^3 - (d^2-10*d*j+12*j^2-11*d+36*j+24)/12*t*u -
  (d^2-6*d*j+6*j^2-7*d+18*j+12)/24*v

def appellE4 (d k t u v w : ℚ) : ℚ :=
  (-6-11*k-6*k^2-k^3+11*d/8+33*d*k/16+11*d*k^2/16)*t^4 +
  (-21/2-77*k/4-21*k^2/2-7*k^3/4+73*d/24+9*d*k/2+35*d*k^2/24-d^2/8-d^2*k/8)*t^2*u +
  (-2-11*k/3-2*k^2-k^3/3+13*d/18+19*d*k/18+d*k^2/3-d^2/18-d^2*k/18)*u^2 +
  (-3-11*k/2-3*k^2-k^3/2+13*d/12+19*d*k/12+d*k^2/2-d^2/12-d^2*k/12)*t*v +
  (-1/2-11*k/12-k^2/2-k^3/12+9*d/40+13*d*k/40+d*k^2/10-d^2/40-d^2*k/40)*w

theorem laguerre_annihilation (d j k t : ℚ) :
    appellD3 d j t (-3/2*t^2) (3*t^3) = 0 ∧
    appellE4 d k t (-3/2*t^2) (3*t^3) (-15/2*t^4) = 0 := by
  constructor
  · unfold appellD3
    ring
  · unfold appellE4
    ring

/-- End rows of the finite Jacobi arrays have separate zero coefficients. -/
def diagonalThird (d j : ℕ) (t u v : ℚ) :=
  if j+3 ≤ d then appellD3 d j t u v else 0

def squaredEdgeFourth (d k : ℕ) (t u v w : ℚ) :=
  if k+4 ≤ d then appellE4 d k t u v w else 0

theorem laguerre_arrays (d j k : ℕ) (t : ℚ) :
    diagonalThird d j t (-3/2*t^2) (3*t^3) = 0 ∧
    squaredEdgeFourth d k t (-3/2*t^2) (3*t^3) (-15/2*t^4) = 0 := by
  obtain ⟨hD,hE⟩ := laguerre_annihilation d j k t
  simp [diagonalThird,squaredEdgeFourth,hD,hE]

theorem appell_zero_defect (d t a b : ℚ) :
    appellD3 d 0 t ((a-3/2)*t^2) ((b+3)*t^3) =
      -t^3*(d-3)/24*(2*(d-8)*a+(d-4)*b) := by
  unfold appellD3
  ring

theorem cubic_remainder_room {d : ℕ} (hd : 2 ≤ d) :
    1/(3*Real.sqrt 3) + 1/(64*(d:ℝ)^2) < 1/4 := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have s : 5 ≤ 3*Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5) s
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 256)
    (show (256:ℝ) ≤ 64*(d:ℝ)^2 by nlinarith)
  linarith

/-- x = k+1. E² = x (1 - loss). -/
def loss (d x t u : ℝ) : ℝ := -(t^2/4*(d-2-2*x) + u/6*(2*d-3-3*x))

theorem loss_range {d x t u : ℝ} (hx : 0 ≤ x) (hu : x+1 ≤ d)
    (hl : -3/2*t^2 ≤ u) (hr : u ≤ -t^2) :
    0 ≤ loss d x t u ∧ loss d x t u ≤ t^2/4*max (d-x) (d/3) := by
  unfold loss
  have h₁ := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (show x ≤ d by linarith))
  have h₂ := mul_nonneg (sq_nonneg t) (show 0 ≤ d by linarith)
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left (d-x) (d/3)) (sq_nonneg t)
  have h₄ := mul_le_mul_of_nonneg_left (le_max_right (d-x) (d/3)) (sq_nonneg t)
  have h₅ := mul_nonneg (sq_nonneg t) (show 0 ≤ d-x-1 by linarith)
  rcases le_total 0 (2*d-3-3*x) with h|h
  · constructor <;> nlinarith only [h₁,h₂,h₃,h₄,h₅, mul_le_mul_of_nonneg_right hl h,
      mul_le_mul_of_nonneg_right hr h]
  · constructor <;> nlinarith only [h₁,h₂,h₃,h₄,h₅, mul_le_mul_of_nonpos_right hl h,
      mul_le_mul_of_nonpos_right hr h]

theorem loss_scale {d n t : ℝ} (hd : 2 ≤ d) (hn : d^3 ≤ n)
    (ht : |t| * Real.sqrt n ≤ 2 - 1/(4*d)) :
    t^2*n ≤ 4 - d/n := by
  have dp : 0 < d := by linarith
  have np : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hb : d/n ≤ 1/(2*d) := by
    rw [div_le_div_iff₀ np (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg d)]
  have s := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, sq_abs, Real.sq_sqrt np.le] at s
  refine s.trans (le_trans ?_ (sub_le_sub_left hb 4))
  field_simp
  nlinarith

theorem cubic_leverage {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (h : x ≤ d) :
    Real.sqrt x * max (d-x) (d/3) / 2 ≤ d * Real.sqrt d / (3*Real.sqrt 3) := by
  have hh : x * (max (d-x) (d/3))^2 ≤ 4/27*d^3 := by
    rcases max_choice (d-x) (d/3) with h'|h' <;> rw [h']
    · exact (fejer_b1_dipole_cubic_leverage_optimum hd hx h).1
    · nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr h), pow_pos hd 3]
  have hm : 0 ≤ max (d-x) (d/3) := le_max_of_le_left (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sq_le_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hd.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith

theorem sqrt_shift {d x n b : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hx : 0 ≤ x) (hu : x ≤ d) (hb : 0 ≤ b)
    (ht : b*n ≤ (4-d/n)*max (d-x) (d/3)/4) :
    |Real.sqrt (x*(1-b)) - Real.sqrt x| ≤ d * Real.sqrt d / (3*Real.sqrt 3)/n := by
  let a := max (d-x) (d/3)
  have ha : 0 ≤ a := le_max_of_le_left (by linarith)
  have ha' : a ≤ d := max_le (by linarith) (by linarith)
  have H : (1 - a/(2*n))^2 ≤ 1-b := by
    change b*n ≤ (4-d/n)*a/4 at ht
    field_simp at ht ⊢
    nlinarith [mul_le_mul_of_nonneg_left ha' ha]
  have H' := Real.sqrt_le_sqrt H
  rw [Real.sqrt_sq_eq_abs] at H'
  rw [Real.sqrt_mul hx, abs_of_nonpos (by
    have h := Real.sqrt_le_sqrt (show 1-b ≤ 1 by linarith)
    rw [Real.sqrt_one] at h
    nlinarith [Real.sqrt_nonneg x])]
  refine le_trans ?_ (div_le_div_of_nonneg_right (cubic_leverage hd hx hu) hn.le)
  have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans H') (Real.sqrt_nonneg x)
  change _ ≤ Real.sqrt x * a / 2 / n
  linarith [show Real.sqrt x * (1-a/(2*n)) = Real.sqrt x - Real.sqrt x*a/2/n by ring]


def diagonalModel (d i : ℕ) (t : ℝ) : ℝ :=
  if i+1 < d then t/2*((d:ℝ)-2-2*i) else 0

def edgeModel (d i : ℕ) (t u : ℝ) : ℝ :=
  if i+2 < d then Real.sqrt ((i+1)*(1-loss d (i+1) t u)) else offH i

theorem diag_bound {d n i : ℕ} {t v : ℝ} (hd : 2 ≤ d) (hn : d^3 ≤ n)
    (ht : |t| *Real.sqrt n ≤ 2-1/(4*(d:ℝ)))
    (hr : |v-diagonalModel d i t| ≤ if d = 2 then 0 else
      (d:ℝ)^2/(16*(n:ℝ)*Real.sqrt n)) :
    |v-diagH i| ≤ ((d:ℝ)-2)/Real.sqrt n := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have g : (d:ℝ)^3 ≤ n := by exact_mod_cast hn
  have dp : (0:ℝ) < d := by linarith
  have np : (0:ℝ) < n := lt_of_lt_of_le (by positivity) g
  have hm : |diagonalModel d i t| ≤ |t|/2*((d:ℝ)-2) := by
    unfold diagonalModel
    split
    · rename_i hi
      have h' : (i:ℝ)+2 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hi
      rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) i]⟩)
        (by positivity)
    · rw [abs_zero]
      exact mul_nonneg (by positivity) (by linarith)
  unfold diagH
  rw [sub_zero]
  have aux := abs_sub_le v (diagonalModel d i t) 0
  rw [sub_zero,sub_zero] at aux
  refine aux.trans ?_
  refine (add_le_add hr hm).trans ?_
  split
  · rename_i eq
    subst d
    norm_num
  · rename_i ne
    have hh : (3:ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hd (Ne.symm ne))
    have hb : (d:ℝ)^2/(16*(n:ℝ)) ≤ ((d:ℝ)-2)/(8*d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg np.le (show 0 ≤ (d:ℝ)-3 by linarith)]
    rw [le_div_iff₀ (by positivity),add_mul, ← div_div, div_mul_cancel₀ _ (by positivity)]
    linarith only [hb, show |t|/2*((d:ℝ)-2)*Real.sqrt n ≤
        ((d:ℝ)-2) - ((d:ℝ)-2)/(8*d) from by
      convert mul_le_mul_of_nonneg_right ht (show 0 ≤ ((d:ℝ)-2)/2 by linarith) using 1 <;> ring]

theorem edge_bound {d n i : ℕ} {t u v : ℝ} (hd : 2 ≤ d) (hn : d^3 ≤ n)
    (ht : |t| *Real.sqrt n ≤ 2-1/(4*(d:ℝ))) (hl : -3/2*t^2 ≤ u) (hu : u ≤ -t^2)
    (hr : |v-edgeModel d i t u| ≤ (d:ℝ)^2*Real.sqrt d/(64*(n:ℝ)^2)) :
    |v-offH i| ≤ d * Real.sqrt d / (4 * (n : ℝ)) := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  have g : (d:ℝ)^3 ≤ n := by exact_mod_cast hn
  have dp : (0:ℝ) < d := by linarith
  have np : (0:ℝ) < n := lt_of_lt_of_le (by positivity) g
  have hm : |edgeModel d i t u-offH i| ≤ d * Real.sqrt d / (3*Real.sqrt 3)/n := by
    unfold edgeModel
    split
    · rename_i hi
      have h' : (i:ℝ)+1+1 ≤ d := by exact_mod_cast hi.le
      obtain ⟨ha,hb⟩ := loss_range (by positivity : (0:ℝ) ≤ i+1) h' hl hu
      refine sqrt_shift dp np (by positivity) (by linarith) ha ?_
      refine (mul_le_mul_of_nonneg_right hb np.le).trans ?_
      have hw := mul_le_mul_of_nonneg_right (loss_scale h g ht)
        (show 0 ≤ max ((d:ℝ)-(i+1)) (d/3) from le_max_of_le_right (by positivity))
      linarith
    · rw [sub_self,abs_zero]
      positivity
  refine (abs_sub_le v (edgeModel d i t u) (offH i)).trans ((add_le_add hr hm).trans ?_)
  have hr' : (d:ℝ)^2*Real.sqrt d/(64*(n:ℝ)^2) ≤
      (1/(64*(d:ℝ)^2)) * (d*Real.sqrt d/n) := by
    field_simp
    exact g
  refine (add_le_add_left hr' _).trans ?_
  convert mul_le_mul_of_nonneg_right (cubic_remainder_room hd).le
    (show 0 ≤ d*Real.sqrt d/(n:ℝ) by positivity) using 1 <;> ring

theorem jensen_of_appell_laguerre_defect_envelope {γ : ℕ → ℝ} {d n : ℕ} {c α β t u : ℝ}
    (hc : c ≠ 0) (hα : α ≠ 0) (hd : 2 ≤ d) (hn : d^3 ≤ n) (D E : ℕ → ℝ)
    (heq : tschirnhausNormalize (C c * jensenPoly γ d n) d α β = (jacobiMat D E d).charpoly)
    (ht : |t| *Real.sqrt n ≤ 2-1/(4*(d:ℝ))) (hl : -3/2*t^2 ≤ u) (hu : u ≤ -t^2)
    (hD : ∀ i < d, |D i-diagonalModel d i t| ≤ (d:ℝ)^2/(16*(n:ℝ)*Real.sqrt n))
    (hE : ∀ i, i+1 < d → |E i-edgeModel d i t u| ≤ (d:ℝ)^2*Real.sqrt d/(64*(n:ℝ)^2)) :
    IsHyperbolicRealPoly (jensenPoly γ d n) := by
  have hS := fun i hi => edge_bound hd hn ht hl hu (hE i hi)
  by_cases eq : d = 2
  · subst d
    have np : (8:ℝ) ≤ n := by exact_mod_cast hn
    have hR : ∀ i < 2, |D i-diagH i| ≤ 1/16 := by
      intro i hi
      have hz : diagonalModel 2 i t = 0 := by
        unfold diagonalModel
        split
        · rename_i h
          have e : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h))
          simp [e]
        · rfl
      have h := hD i hi
      rw [hz] at h
      refine h.trans ?_
      have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by linarith)
      norm_num
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine jensen_of_weyl hc hα hd D E heq (by positivity) hR hS ?_
    norm_num
    have hr : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have h : 2 * Real.sqrt 2 / (4*n) ≤ 1/8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hh := one_div_le_one_div_of_le (by positivity) hr
    rw [one_div (Real.sqrt 2)] at hh
    linarith
  exact jensen_of_uniform_cubic_weyl hc hα hd hn D E heq
    (fun i hi => diag_bound hd hn ht (by rw [ite_eq_right eq]; exact hD i hi)) hS

end
end
end ExactFlickerTheorem.Research.V357AnalyticSeamConsolidation
