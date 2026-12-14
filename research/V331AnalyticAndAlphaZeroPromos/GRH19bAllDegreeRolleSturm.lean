module

public import Mathlib.Analysis.Real.Sqrt
public import Topologies.EuclideanFractionSignatures
public import RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
public import RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.V331
@[expose] public noncomputable section
open Topologies.EuclideanFractionSignatures
open RiemannHypothesis.Research.AllDegreeHermiteAndFactRatioEngine
open RiemannHypothesis.Research.GRH19bUniversalAllDegreeLaguerreHermiteODEBridge

def heval (n : ℕ) (x : ℝ) := (hermiteProbPoly n).eval x

theorem heval_step (n : ℕ) (x : ℝ) :
    heval (n+1) x = x * heval n x - n * heval (n-1) x := by
  cases n <;> simp [heval,hermiteProbPoly]

/-- Outside the turning points the absolute values grow by a factor above |x|/2. -/
theorem rolle_ceiling {n : ℕ} {x : ℝ} (hx : heval n x = 0) :
    x^2 < 4*((n:ℝ)+1)-2 := by
  by_contra! h
  have hp : 0 < |x| := by nlinarith [sq_abs x,abs_nonneg x,Nat.cast_nonneg (α := ℝ) n]
  have grow : ∀ i ≤ n, |x| / 2 * |heval i x| < |heval (i+1) x| := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [heval,hermiteProbPoly,Polynomial.eval_X,Polynomial.eval_one,abs_one,mul_one]
      linarith
    | succ j ih =>
      intro hj
      have ht := ih (Nat.le_of_succ_le hj)
      have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      have aux := mul_le_mul_of_nonneg_right
        (show (j:ℝ)+1 ≤ |x|^2/4 by nlinarith [sq_abs x]) (abs_nonneg (heval j x))
      have hb := abs_add_le (heval (j+1+1) x) (((j+1:ℕ):ℝ)*heval j x)
      rw [show heval (j+1+1) x + ((j+1:ℕ):ℝ)*heval j x = x*heval (j+1) x by
        rw [heval_step (j+1),Nat.add_sub_cancel,sub_add_cancel],
        abs_mul,abs_mul,Nat.abs_cast] at hb
      push_cast at hb
      linarith only [hb,aux,mul_lt_mul_of_pos_left ht hp]
  cases n with
  | zero => simp [heval,hermiteProbPoly] at hx
  | succ j =>
    have ht := grow j (Nat.le_succ _)
    rw [hx,abs_zero] at ht
    exact (not_lt_of_ge (by positivity)) ht

/-- Factorial-scaled Christoffel-Darboux kernel. -/
def wronskianSum : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, x, y => heval n x * heval n y + n * wronskianSum n x y

theorem wronskian_step (n : ℕ) (x y : ℝ) :
    (x-y)*wronskianSum (n+1) x y =
      heval (n+1) x * heval n y - heval n x * heval (n+1) y := by
  induction n with
  | zero => simp [wronskianSum,heval,hermiteProbPoly]
  | succ n ih =>
    rw [wronskianSum,heval_step (n+1),heval_step (n+1),Nat.add_sub_cancel]
    linear_combination ((n+1:ℕ):ℝ)*ih

theorem wronskian_diag (n : ℕ) (x : ℝ) :
    wronskianSum (n+1) x x =
    ((n:ℝ)+1)*heval n x ^ 2 - n*heval (n-1) x * heval (n+1) x := by
  induction n with
  | zero => simp [wronskianSum,sq]
  | succ n ih =>
    rw [wronskianSum,ih,heval_step (n+1),Nat.add_sub_cancel]
    push_cast
    linear_combination -((n:ℝ)+1)*heval (n+1) x * heval_step n x

theorem wronskian_pos (n : ℕ) (x : ℝ) : 0 < wronskianSum (n+1) x x := by
  induction n with
  | zero => simp [wronskianSum,heval,hermiteProbPoly]
  | succ n ih =>
    rw [wronskianSum,← sq]
    positivity

theorem wronskian_gram (n : ℕ) (x y a b : ℝ) :
    0 ≤ a^2*wronskianSum n x x - 2*a*b*wronskianSum n x y + b^2*wronskianSum n y y := by
  induction n with
  | zero => simp [wronskianSum]
  | succ n ih =>
    simp only [wronskianSum]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ih,
      sq_nonneg (a*heval n x - b*heval n y)]

theorem adjacent_gap {n : ℕ} {x r : ℝ} (hx : heval n x = 0) (hr : heval (n+1) r = 0) :
    1 / Real.sqrt ((n:ℝ)+1) ≤ |r-x| := by
  have hxx := wronskian_diag n x
  have hrr := wronskian_diag n r
  have hxr := wronskian_step n x r
  rw [hx] at hxx
  rw [hr] at hrr
  rw [hx,hr] at hxr
  have ht := heval_step n x
  rw [hx, mul_zero,zero_sub] at ht
  have h₁ : wronskianSum (n+1) x x = heval (n+1) x ^ 2 := by
    linear_combination hxx - heval (n+1) x * ht
  have h₂ : wronskianSum (n+1) r r = ((n:ℝ)+1)*heval n r ^ 2 := by
    simpa using hrr
  have hz : 0 < heval (n+1) x ^ 2 := h₁ ▸ wronskian_pos n x
  have hw := wronskian_pos n r
  rw [h₂] at hw
  have hv : 0 < heval n r ^ 2 := pos_of_mul_pos_right hw (by positivity)
  have h := wronskian_gram (n+1) x r (heval n r) ((x-r)*heval (n+1) x)
  rw [h₁,h₂] at h
  have hs : 1 ≤ ((n:ℝ)+1)*(r-x)^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos hz hv)
    linarith only [h,congrArg (fun v => 2*heval n r*heval (n+1) x*v) hxr]
  rw [div_le_iff₀ (by positivity)]
  have hmul : 1 ≤ (|r-x| * Real.sqrt ((n:ℝ)+1))^2 := by
    rw [mul_pow,sq_abs,Real.sq_sqrt (by positivity),mul_comm]
    exact hs
  nlinarith [show 0 ≤ |r-x| * Real.sqrt ((n:ℝ)+1) by positivity]

theorem sturm_floor {d : ℕ} (hd : 2 ≤ d) {x r : ℝ}
    (hx : heval (d-1) x = 0) (hr : heval d r = 0) :
    1 / Real.sqrt (d+1/2:ℝ) < |r-x| := by
  have h := adjacent_gap hx (r := r) (by rw [Nat.sub_add_cancel (by linarith)]; exact hr)
  rw [← Nat.cast_add_one,Nat.sub_add_cancel (by linarith)] at h
  exact lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity)
    (Real.sqrt_lt_sqrt (by positivity) (by linarith))) h

def jacobiRadius (center : Bool) (d a : ℝ) : ℝ :=
  let u := Real.sqrt a
  let v := Real.sqrt (a+d-1)
  let t := Real.sqrt (a+1)
  if center then (2*(d-1) + 2*Real.sqrt (d-1)*(v-u))/(v+u)
  else (2*(d-1)*t + 2*Real.sqrt (d-1)*(t*v-a))/a

theorem weyl_envelope {d a : ℝ} (hd : 2 ≤ d) (mode : Bool)
    (ha : (if mode then d^3 else 4*d^3) ≤ a) :
    jacobiRadius mode d a < 1 / Real.sqrt d := by
  have dp : 0 < d := by linarith
  have ap : 0 < a := lt_of_lt_of_le (by split <;> positivity) ha
  let u := Real.sqrt a
  let v := Real.sqrt (a+d-1)
  let t := Real.sqrt (a+1)
  let w := Real.sqrt d
  let z := Real.sqrt (d-1)
  have up : 0 < u := Real.sqrt_pos.mpr ap
  have tp : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have wp : 0 < w := Real.sqrt_pos.mpr dp
  have vp : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have uu : u^2 = a := Real.sq_sqrt ap.le
  have ww : w^2 = d := Real.sq_sqrt dp.le
  have tt : t^2 = a+1 := Real.sq_sqrt (by linarith)
  have vv : v^2 = a+d-1 := Real.sq_sqrt (by linarith)
  have wz : w*z ≤ d := by
    rw [← ww] -- retain the unchanged local parameters
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show d-1 ≤ d by linarith)) wp.le).trans
      (le_of_eq (sq w).symm)
  have vu : u ≤ v := Real.sqrt_le_sqrt (by linarith)
  have ut : u ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hdp : 0 ≤ d-1 := by linarith
  cases mode
  · change 4*d^3 ≤ a at ha
    change (2*(d-1)*t + 2*z*(t*v-a))/a < 1/w
    rw [div_lt_div_iff₀ ap wp,one_mul]
    have hw : 2*d*w ≤ u := by
      apply (Real.le_sqrt (by positivity) ap.le).mpr
      rw [mul_pow,ww]
      linarith
    have ht : 2*d*w*t ≤ a+1/2 := by
      linarith only [mul_le_mul_of_nonneg_right hw tp.le,sq_nonneg (t-u),uu,tt]
    have htv : 0 ≤ t*v-a := by
      nlinarith only [uu, mul_le_mul ut vu up.le tp.le]
    have hm : 2*(t*v-a) ≤ d := by linarith only [tt,vv,sq_nonneg (t-v)]
    have hh : 2*w*z*(t*v-a) ≤ d*d :=
      by linarith only [mul_le_mul_of_nonneg_right wz htv,mul_le_mul_of_nonneg_left hm dp.le]
    apply lt_of_mul_lt_mul_left _ dp.le
    linarith only [mul_le_mul_of_nonneg_left ht hdp,mul_le_mul_of_nonneg_left hh dp.le,
      ha,hd,mul_le_mul_of_nonneg_left (show 1 ≤ d^2 by nlinarith) dp.le]
  · change d^3 ≤ a at ha
    change (2*(d-1)+2*z*(v-u))/(v+u) < 1/w
    rw [div_lt_div_iff₀ (by positivity) wp,one_mul]
    have hw : d*w ≤ u := by
      apply (Real.le_sqrt (by positivity) ap.le).mpr
      rw [mul_pow,ww]
      linarith
    have hg : 2*u*(v-u) ≤ d-1 := by linarith only [uu,vv,sq_nonneg (v-u)]
    have hb : 2*u*w*z*(v-u) ≤ d*(d-1) := by
      linarith only [mul_le_mul_of_nonneg_right wz (mul_nonneg up.le (sub_nonneg.mpr vu)),
        mul_le_mul_of_nonneg_left hg dp.le]
    apply lt_of_mul_lt_mul_left _ (mul_pos dp up).le
    linarith only [mul_le_mul_of_nonneg_right hw (mul_nonneg hdp up.le),
      mul_le_mul_of_nonneg_left hb dp.le, mul_le_mul_of_nonneg_left vu (mul_pos dp up).le,
      uu,ha,show 0 < d^2 by positivity,show 0 < d^3 by positivity]

/-- Monic Laguerre continuant in the coordinate z = a+b-t*x. -/
def lagRead (a b t : ℝ) (k : ℕ) (x : ℝ) :=
  (factorialAnchor.prod k:ℝ) / t^k * (genLaguerrePoly (a-1) k).eval (a+b-t*x)

theorem lag_seed (a b x : ℝ) {t : ℝ} (ht : 0 < t) :
    lagRead a b t 0 x = 1 ∧ lagRead a b t 1 x = x-b/t := by
  norm_num [lagRead,factorialAnchor_prod,genLaguerrePoly_eval_eq,Finset.sum_range_succ,ascPoch]
  field_simp
  ring

theorem lag_step (a b x : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    lagRead a b t (k+2) x = (x+(2*(k+1)-b)/t) * lagRead a b t (k+1) x -
      (k+1)*(a+k)/t^2 * lagRead a b t k x := by
  simp only [lagRead, factorialAnchor_prod, genLaguerrePoly_recurrence (a-1) k,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  push_cast
  field_simp
  ring

def scaleJ (mode : Bool) (d a : ℝ) :=
  if mode then (Real.sqrt a + Real.sqrt (a+d-1))/2 else a / Real.sqrt (a+1)

def factRead (mode : Bool) (d n : ℕ) :=
  let a := (n:ℝ)+1/2
  lagRead a (if mode then d-1 else 0) (scaleJ mode d a) d

/-- Finite Weyl input only. One diagonal maximum and twice an off-diagonal
maximum for the two monic continuants. No threshold or margin assumed. -/
def JacobiMatching (mode : Bool) (d n : ℕ) : Prop :=
  let a := (n:ℝ)+1/2
  let t := scaleJ mode d a
  ∃ r u : Fin d → ℝ,
    (∀ x, heval d x = ∏ i, (x-r i)) ∧ (∀ x, factRead mode d n x = ∏ i, (x-u i)) ∧
    ∀ i, ∃ j k : ℕ, j < d ∧ k+1 < d ∧
      t * |u i-r i| ≤ |2*(j:ℝ)-(if mode then (d:ℝ)-1 else 0)| +
        2*Real.sqrt (k+1) * |Real.sqrt (a+k)-t|

theorem row_radius {d a j k w : ℝ} (mode : Bool) (ha : 0 < a) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hjd : j+1 ≤ d) (hkd : k+2 ≤ d)
    (h : scaleJ mode d a * w ≤ |2*j-(if mode then d-1 else 0)| +
      2*Real.sqrt (k+1) * |Real.sqrt (a+k)-scaleJ mode d a|) :
    w ≤ jacobiRadius mode d a := by
  have hu : Real.sqrt a ≤ Real.sqrt (a+k) := Real.sqrt_le_sqrt (by linarith)
  have hv : Real.sqrt (a+k) ≤ Real.sqrt (a+d-1) := Real.sqrt_le_sqrt (by linarith)
  have hz : 2*Real.sqrt (k+1) ≤ 2*Real.sqrt (d-1) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
  cases mode <;> simp only [scaleJ,jacobiRadius,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · have ht : a / Real.sqrt (a+1) ≤ Real.sqrt a := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [Real.sq_sqrt ha.le, mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (show a ≤ a+1 by linarith)) (Real.sqrt_nonneg a)]
    rw [sub_zero,abs_of_nonneg (by positivity),abs_of_nonneg (sub_nonneg.mpr (ht.trans hu))] at h
    have he := h.trans (add_le_add (show 2*j ≤ 2*(d-1) by linarith)
      (mul_le_mul hz (sub_le_sub_right hv _) (sub_nonneg.mpr (ht.trans hu)) (by positivity)))
    rw [le_div_iff₀ ha]
    field_simp at he
    linarith
  · have hb : |2*j-(d-1)| ≤ d-1 := abs_le.mpr (by constructor <;> linarith)
    have he : |Real.sqrt (a+k)-(Real.sqrt a+Real.sqrt (a+d-1))/2| ≤
        (Real.sqrt (a+d-1)-Real.sqrt a)/2 := abs_le.mpr (by constructor <;> linarith)
    rw [le_div_iff₀ (by positivity)]
    linarith only [h.trans (add_le_add hb (mul_le_mul hz he (abs_nonneg _) (by positivity)))]

def factStart (mode : Bool) (d : ℕ) := if mode then d^3 else 4*d^3

theorem jacobi_all_degree_ceiling {d n : ℕ} (hd : 2 ≤ d) (mode : Bool)
    (hn : factStart mode d ≤ n) :
    jacobiRadius mode d (n+1/2:ℝ) < 1 / Real.sqrt d := by
  apply weyl_envelope (by exact_mod_cast hd)
  apply le_trans _ (show (n:ℝ) ≤ n+1/2 by linarith)
  cases mode <;> simp only [factStart, Bool.false_eq_true, ite_false,ite_true] at hn ⊢ <;>
    exact_mod_cast hn

/-- Each matched factor keeps its sign simultaneously at every extremum. -/
theorem v331_grh19b_all_degree_rolle_closure {d : ℕ} (hd : 2 ≤ d)
    (hspec : ∀ mode n, factStart mode d ≤ n → JacobiMatching mode d n) :
    ∀ mode n, factStart mode d ≤ n → ∀ x, heval (d-1) x = 0 →
      x^2 < 4*(d:ℝ)-2 ∧ 0 < heval d x * factRead mode d n x := by
  intro mode n hn x hx
  obtain ⟨r,u,hr,hu,he⟩ := hspec mode n hn
  have hk : d-1+1 = d := Nat.sub_add_cancel (by linarith)
  have hkr : ((d-1:ℕ):ℝ)+1 = d := by exact_mod_cast hk
  refine ⟨by linarith only [rolle_ceiling hx,hkr],?_⟩
  rw [hr,hu,← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro i _
  have hz : heval d (r i) = 0 := by
    rw [hr]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hg := adjacent_gap hx (r := r i) (by rw [hk]; exact hz)
  rw [hkr] at hg
  obtain ⟨j,k,hj,hl,hw⟩ := he i
  have step := row_radius mode (by positivity) (Nat.cast_nonneg j) (Nat.cast_nonneg k)
    (d := d) (by exact_mod_cast hj) (by exact_mod_cast hl) hw
  have h := abs_lt.mp ((lt_of_le_of_lt step
    (jacobi_all_degree_ceiling hd mode hn)).trans_le hg)
  rcases le_total x (r i) with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
  exact mul_pos (by linarith) (by linarith)

end
end ExactFlickerTheorem.Research.V331
