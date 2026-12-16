import AnalyticFactorSlope
import AnalyticStrikeFold
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

open CubicRSCTrapezoidGrammar
variable {b n p k : ℕ} {X t L : ℝ}

theorem power_step_cost {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) (k : ℕ) :
    (x-y)*y^k ≤ (x^(k+1)-y^(k+1))/((k:ℝ)+1) ∧
    (x^(k+1)-y^(k+1))/((k:ℝ)+1) ≤ (x-y)*x^k := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih.1 hy
    have h2 := mul_le_mul_of_nonneg_left ih.2 (hy.trans hx)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hx (k+1)) (sub_nonneg.mpr hx)
    push_cast
    simp only [pow_succ] at h1 h2 h3 ⊢
    constructor <;> linarith only [h1,h2,h3]

def rampTail (t : ℝ) (n : ℕ) := max (t-Real.log n) 0

def rampArea (k : ℕ) (t x : ℝ) :=
  (t^(k+1)-x^(k+1))/((k:ℝ)+1) - (t-x)*x^k

def rampRead (a : ℕ → ℝ) (k : ℕ) (t : ℝ) (n : ℕ) :=
  ∑ p ∈ pulseBank n, a p * (rampTail t p ^ k - rampTail t n ^ k)

theorem ramp_tick (a : ℕ → ℝ) (k : ℕ) (t : ℝ) (n : ℕ) :
    rampRead a k t (n+1) = rampRead a k t n +
      (∑ p ∈ pulseBank n, a p) * (rampTail t n ^ k - rampTail t (n+1) ^ k) := by
  let f (p : ℕ) := a p*(rampTail t p ^ k - rampTail t (n+1) ^ k)
  have hh : (pulseBank (n+1)).erase (n+1) = pulseBank n := by
    ext p
    simp only [pulseBank,mem_erase,mem_filter,mem_Icc]
    constructor
    · rintro ⟨hh,⟨h1,h2⟩,hp⟩
      exact ⟨⟨h1,Nat.le_of_lt_succ (lt_of_le_of_ne h2 hh)⟩,hp⟩
    rintro ⟨⟨h1,h2⟩,hp⟩
    exact ⟨(Nat.lt_succ_of_le h2).ne,⟨h1,h2.trans (Nat.le_succ _)⟩,hp⟩
  have hr : rampRead a k t (n+1) = ∑ p ∈ pulseBank n, f p := by
    unfold rampRead
    rw [←hh]
    by_cases h : n+1 ∈ pulseBank (n+1)
    · simpa only [show f (n+1)=0 by simp [f],add_zero] using
        (sum_erase_add _ f h).symm
    rw [erase_eq_of_notMem h]
  rw [hr,rampRead,sum_mul,←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by unfold f; ring)

theorem ramp_area_tick {A C : ℝ} (hn : 1 ≤ n)
    (ha : Real.log n-C+1 ≤ A) (hu : A ≤ Real.log n+C) (k : ℕ) :
    let x := rampTail t n
    let y := rampTail t (n+1)
    |A*(x^k-y^k) - (rampArea k t y-rampArea k t x)| ≤ C*(x^k-y^k) := by
  have h0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hl : Real.log (n+1:ℕ) ≤ Real.log n+1 := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h := Real.log_le_log (by positivity : (0:ℝ)<(n+1:ℕ))
      (show ((n+1:ℕ):ℝ) ≤ (n:ℝ)*2 by push_cast; linarith)
    rw [Real.log_mul h0.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hi := Real.log_le_log h0 (show (n:ℝ) ≤ ((n+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ n)
  let x := rampTail t n
  let y := rampTail t (n+1)
  have hy : 0 ≤ y := le_max_right ..
  have hx : y ≤ x := max_le_max (sub_le_sub_left hi _) le_rfl
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ hy hx k)
  dsimp only
  by_cases hh : t ≤ Real.log n
  · simp only [rampTail,max_eq_right (sub_nonpos.mpr hh),max_eq_right (sub_nonpos.mpr
      (hh.trans hi)),sub_self,mul_zero,abs_zero,le_refl]
  have ha' : t-y ≤ A+C := by
    have hy' : t-Real.log (n+1:ℕ) ≤ y := le_max_left ..
    linarith
  have hu' : A-C ≤ t-x := by
    have he : x=t-Real.log n := max_eq_left (by linarith)
    linarith
  obtain ⟨hc,hc'⟩ := power_step_cost hy hx k
  change |A*(x^k-y^k) - (rampArea k t y-rampArea k t x)| ≤ C*(x^k-y^k)
  unfold rampArea
  rw [abs_le]
  simp only [sub_div] at hc hc' ⊢
  constructor <;>
    linarith only [hc,hc',mul_le_mul_of_nonneg_right ha' hd,mul_le_mul_of_nonneg_right hu' hd]

theorem ramp_estimate (a : ℕ → ℝ) (k : ℕ) (ht : 0 ≤ t) {C : ℝ}
    (ha : ∀ m, 1 ≤ m → m ≤ b → Real.log m-C+1 ≤ ∑ p ∈ pulseBank m, a p)
    (hu : ∀ m, 1 ≤ m → m ≤ b → ∑ p ∈ pulseBank m, a p ≤ Real.log m+C)
    (hn : 1 ≤ n) (hn' : n ≤ b) :
    |rampRead a k t n - rampArea k t (rampTail t n)| ≤ C*(t^k - rampTail t n ^ k) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have he : pulseBank 1=∅ := by ext p; simp [pulseBank]
    simp [rampRead,rampArea,rampTail,he,max_eq_left ht]
  | succ n hn ih =>
    have hi := (Nat.le_succ n).trans hn'
    have ht' := ramp_area_tick (t:=t) hn (ha n hn hi) (hu n hn hi) k
    dsimp only at ht'
    rw [ramp_tick]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp (ih hi)).1,(abs_le.mp ht').1],
      by linarith only [(abs_le.mp (ih hi)).2,(abs_le.mp ht').2]⟩

theorem ramp_total (a : ℕ → ℝ) (hk : 1 ≤ k) (ht : 0 ≤ t) (hu : t ≤ Real.log b)
    (hb : 1 ≤ b) {C : ℝ}
    (hs : ∀ m, 1 ≤ m → m ≤ b →
      Real.log m-C+1 ≤ (∑ p ∈ pulseBank m, a p) ∧
        (∑ p ∈ pulseBank m, a p) ≤ Real.log m+C) :
    |(∑ p ∈ pulseBank b, a p * rampTail t p ^ k) - t^(k+1)/((k:ℝ)+1)| ≤ C*t^k := by
  have he := ramp_estimate a k ht (fun m h hh => (hs m h hh).1)
    (fun m h hh => (hs m h hh).2) hb le_rfl
  have hz : rampTail t b = 0 := max_eq_right (by linarith)
  simpa only [rampRead,rampArea,hz,zero_pow (Nat.ne_of_gt hk),zero_pow (Nat.succ_ne_zero k),
    sub_zero,mul_zero] using he

theorem slope_inputs (hx : 10^12 ≤ X) (hb : Real.log b ≤ X)
    (hn : 1 ≤ n) (hu : n ≤ b) :
    Real.log n-X/500000+1 ≤ railSlope (pulseBank n) ∧
    railSlope (pulseBank n) ≤ towerSlope n ∧ towerSlope n ≤ Real.log n+X/500000 := by
  have hn' := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hu)
  obtain ⟨h1,h2⟩ := factorial_slope_band hn (hn'.trans hb) hx
  refine ⟨by linarith,?_,by linarith⟩
  refine sum_le_sum fun p hp => div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) ?_
    (by linarith)
  exact sub_pos.mpr (by exact_mod_cast (mem_filter.mp hp).2.one_lt)

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
