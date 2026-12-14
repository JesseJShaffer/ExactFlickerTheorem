import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import TwinPrimes.Research.InductiveFq.ThreeZoneAbelSplit
import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreStage4ZeroEnumAndTwinTilts
open TwinInductiveFqFloor TwinWakeAndBitmapRuns

/-- Ascending paired coefficients make a padded length mismatch impossible. -/
structure TiltPolyCert where
  coeffs : List (ℤ × ℤ)
  flNum : ℤ
  flDen : ℤ
  errNum : ℤ
  errDen : ℤ

def positiveZ (z : ℤ) : Bool := Nat.ble 1 z.toNat

theorem positiveZ_iff (z : ℤ) : positiveZ z = true ↔ 0 < z := by
  rw [positiveZ,Nat.ble_eq]
  cases z with
  | ofNat n => exact ⟨fun h => Int.ofNat_lt.mpr h,fun h => Int.ofNat_lt.mp h⟩
  | negSucc n => simp

def checkCoeff (c : TiltPolyCert) (a : ℤ × ℤ) : Bool :=
  positiveZ a.2 && positiveZ (c.flDen * c.errDen * a.1 -
    (c.flNum * c.errDen + c.flDen * c.errNum) * a.2)

/-- Group four comparisons per recursion step, without changing any test. -/
def pairAll (f : ℤ × ℤ → Bool) : List (ℤ × ℤ) → Bool
  | a::b::d::e::xs => (f a && f b && f d && f e) && pairAll f xs
  | l => l.all f

theorem pairAll_eq (f : ℤ × ℤ → Bool) (l : List (ℤ × ℤ)) : pairAll f l = l.all f := by
  fun_induction pairAll f l <;> simp_all [Bool.and_assoc]

def checkTiltCert (c : TiltPolyCert) : Bool :=
  positiveZ c.flDen && positiveZ c.errDen && !c.coeffs.isEmpty && pairAll (checkCoeff c) c.coeffs

def tiltFloor (c : TiltPolyCert) : ℚ := (c.flNum : ℚ) / c.flDen
def tiltError (c : TiltPolyCert) : ℚ := (c.errNum : ℚ) / c.errDen

theorem checkTiltCert_rows {c : TiltPolyCert} (h : checkTiltCert c = true) :
    c.coeffs ≠ [] ∧ ∀ a ∈ c.coeffs,
      (0:ℚ) < a.2 ∧ (tiltFloor c + tiltError c) * a.2 < (a.1:ℚ) := by
  simp only [checkTiltCert,pairAll_eq,Bool.and_eq_true,positiveZ_iff,Bool.not_eq_true',
    List.all_eq_true] at h
  obtain ⟨⟨⟨hf,he⟩,hne⟩,hr⟩ := h
  refine ⟨fun hz => by simp [hz] at hne,fun a ha => ?_⟩
  have hk := hr a ha
  rw [checkCoeff,Bool.and_eq_true,positiveZ_iff,positiveZ_iff,sub_pos] at hk
  have h1 : (0:ℚ) < c.flDen := by exact_mod_cast hf
  have h2 : (0:ℚ) < c.errDen := by exact_mod_cast he
  refine ⟨by exact_mod_cast hk.1,?_⟩
  rw [tiltFloor,tiltError,div_add_div _ _ h1.ne' h2.ne',div_mul_eq_mul_div,
    div_lt_iff₀ (mul_pos h1 h2),mul_comm (a.1:ℚ)]
  exact_mod_cast hk.2

/-- Homogeneous Horner recursion. At the right endpoint only the leading pair remains. -/
def homogeneous (f : ℤ × ℤ → ℤ) (x y : ℚ) : List (ℤ × ℤ) → ℚ
  | [] => 0
  | a :: t => (f a : ℚ) * y^t.length + x * homogeneous f x y t

def horner (f : ℤ × ℤ → ℤ) (l : List (ℤ × ℤ)) (s : ℚ) := homogeneous f s 1 l

def tiltRatio (c : TiltPolyCert) (x y : ℚ) :=
  homogeneous Prod.fst x y c.coeffs / homogeneous Prod.snd x y c.coeffs

theorem positive_form {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y)
    (f : ℤ × ℤ → ℤ) (l : List (ℤ × ℤ)) (hne : l ≠ [])
    (h : ∀ a ∈ l, (0:ℚ) < f a) : 0 < homogeneous f x y l := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    rw [List.forall_mem_cons] at h
    rw [homogeneous]
    by_cases ht : t = []
    · simp [ht,homogeneous,h.1]
    have hh := ih ht h.2
    rcases hx.eq_or_lt with hz|hp
    · have hpos : 0 < y := by linarith
      exact add_pos_of_pos_of_nonneg (mul_pos h.1 (pow_pos hpos _)) (mul_nonneg hx hh.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h.1.le (pow_nonneg hy _)) (mul_pos hp hh)

def pairResidual (c : TiltPolyCert) (a : ℤ × ℤ) :=
  c.flDen * c.errDen * a.1 - (c.flNum * c.errDen + c.flDen * c.errNum) * a.2

theorem linear_form (c : TiltPolyCert) (x y : ℚ) (l : List (ℤ × ℤ)) :
    homogeneous (pairResidual c) x y l =
      (c.flDen : ℚ) * c.errDen * homogeneous Prod.fst x y l -
        (c.flNum * (c.errDen:ℚ) + c.flDen * (c.errNum:ℚ)) * homogeneous Prod.snd x y l := by
  induction l with
  | nil => simp [homogeneous]
  | cons a l ih =>
    simp only [homogeneous,ih,pairResidual,Int.cast_sub,Int.cast_mul,Int.cast_add]
    ring

theorem tilt_positive_cone {c : TiltPolyCert} (h : checkTiltCert c = true)
    {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x+y) :
    0 < homogeneous Prod.snd x y c.coeffs ∧
    tiltFloor c < tiltRatio c x y - tiltError c := by
  obtain ⟨hne,rows⟩ := checkTiltCert_rows h
  have hd := positive_form hx hy hxy Prod.snd c.coeffs hne (fun a ha => (rows a ha).1)
  refine ⟨hd,?_⟩
  simp only [checkTiltCert,pairAll_eq,Bool.and_eq_true,positiveZ_iff,List.all_eq_true] at h
  have hr : ∀ a ∈ c.coeffs, (0 : ℚ) < pairResidual c a := by
    intro a ha
    have hh := h.2 a ha
    rw [checkCoeff,Bool.and_eq_true,positiveZ_iff,positiveZ_iff] at hh
    unfold pairResidual
    exact_mod_cast hh.2
  have hm := positive_form hx hy hxy (pairResidual c) c.coeffs hne hr
  rw [linear_form,sub_pos] at hm
  have h1 : (0:ℚ) < c.flDen := by exact_mod_cast h.1.1.1
  have h2 : (0:ℚ) < c.errDen := by exact_mod_cast h.1.1.2
  rw [lt_sub_iff_add_lt,tiltRatio,tiltFloor,tiltError,div_add_div _ _ h1.ne' h2.ne',
    div_lt_div_iff₀ (mul_pos h1 h2) hd,mul_comm (homogeneous Prod.fst _ _ _)]
  exact hm

theorem tiltCert_sound {c : TiltPolyCert} (h : checkTiltCert c = true)
    (s : ℚ) (hs : 0 ≤ s) :
    tiltFloor c < horner Prod.fst c.coeffs s / horner Prod.snd c.coeffs s - tiltError c :=
  (tilt_positive_cone h hs (show (0:ℚ) ≤ 1 by norm_num) (by linarith)).2

theorem tiltCert_closed {c : TiltPolyCert} (h : checkTiltCert c = true)
    {t b : ℚ} (hb : 0 < b) (ht : 0 ≤ t) (he : t ≤ b) :
    tiltFloor c < tiltRatio c t (b-t) - tiltError c :=
  (tilt_positive_cone h ht (sub_nonneg.mpr he) (by linarith)).2

theorem homogeneous_scale (f : ℤ × ℤ → ℤ) (s y : ℚ) (l : List (ℤ × ℤ)) :
    homogeneous f (s*y) y l = y^(l.length-1) * horner f l s := by
  induction l with
  | nil => simp [homogeneous,horner]
  | cons a l ih =>
    rw [horner] at ih ⊢
    rw [homogeneous,ih,homogeneous,one_pow,List.length_cons,Nat.add_sub_cancel]
    cases l with
    | nil => simp [homogeneous]
    | cons b t => rw [List.length_cons,Nat.add_sub_cancel,pow_succ]; ring

theorem tilt_mobius (c : TiltPolyCert) (s b : ℚ) (hs : 0 ≤ s) (hb : 0 < b) :
    let t := b*s/(1+s)
    tiltRatio c t (b-t) = horner Prod.fst c.coeffs s / horner Prod.snd c.coeffs s := by
  intro t
  have h : 0 < 1+s := by linarith
  have hy : b-t = b/(1+s) := by unfold t; field_simp; ring
  have ht : t = s*(b/(1+s)) := by unfold t; ring
  rw [tiltRatio,hy,ht,homogeneous_scale,homogeneous_scale,
    mul_div_mul_left _ _ (pow_pos (div_pos hb h) _).ne']

def gridCost (width : ℕ) (cap : ℚ) := 20 * ((width:ℚ) / 10^20) * cap^2

theorem grid_transfer {Y : GapCycle} {l t E d g cap f a : ℚ} {width : ℕ}
    (hf : 0 ≤ f) (he : 0 < energy Y l) (hE : energy Y l ≤ E)
    (ht : t^2 ≤ energy Y l) (hc : gridCost width cap ≤ a)
    (hd : f < d / E - a) (hg : d - g ≤ gridCost width cap * t^2) :
    f * energy Y l < g := by
  have hn : 0 ≤ gridCost width cap := by unfold gridCost; positivity
  have hp := he.trans_le hE
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hp] at hd
  have h1 := mul_le_mul_of_nonneg_left hE hf
  have h2 := mul_le_mul hc (ht.trans hE) (sq_nonneg _) (hn.trans hc)
  linarith only [hd,hg,h1,h2]

/-- The endpoint uses the original child count and period. Only the
polynomial basis moves to a larger interval. -/
structure TiltLift where
  parent : ℕ
  prime : ℕ
  count : ℕ
  period : ℕ
  width : ℕ
  noDen : ℕ
  noTail : List (ℤ × ℤ)
  sink : List (ℤ × ℤ)
  negCov : List (ℤ × ℤ)

def tNum (r : TiltLift) := 13*r.count
def tDen (r : TiltLift) := 20*r.period - tNum r
def maxTilt (r : TiltLift) : ℚ := (tNum r:ℚ) / tDen r
def gainCap (r : TiltLift) : ℚ := ∑ i ∈ Finset.range r.width, (1+maxTilt r)^i
def tiltCost (r : TiltLift) := gridCost r.width (gainCap r)

def cert (l : List (ℤ × ℤ)) (d : ℤ) : TiltPolyCert := ⟨l,1,d,1,400000⟩

def checkRange (r : TiltLift) : Bool :=
  let u := tNum r
  let v := tDen r
  Nat.ble 1 u && Nat.ble 1 v && Nat.ble 2 r.noDen && Nat.ble (u*r.noDen) v &&
    Nat.ble r.width 88 && Nat.ble ((v+u)^r.width*v) ((v+350000*u)*v^r.width)

def checkLift (r : TiltLift) : Bool :=
  checkRange r && checkTiltCert (cert r.noTail 625) &&
  checkTiltCert (cert r.sink 800) && checkTiltCert (cert r.negCov 100)

theorem geometric_cap (u v : ℚ) (n : ℕ) (hu : 0 < u) (hv : 0 < v)
    (h : (v+u)^n*v ≤ (v+350000*u)*v^n) :
    (∑ i ∈ Finset.range n, (1+u/v)^i) ≤ 350000 := by
  have ht : 0 < u/v := div_pos hu hv
  have h1 : 1+u/v = (v+u)/v := by field_simp
  have h2 : (1+u/v)^n ≤ 1 + 350000*(u/v) := by
    rw [h1,div_pow,show 1 + 350000*(u/v) = (v+350000*u)/v by field_simp,
      div_le_div_iff₀ (pow_pos hv _) hv]
    exact h
  rw [← mul_le_mul_iff_left₀ (show 0 < 1+u/v-1 by linarith),geom_sum_mul]
  linarith only [h2]

theorem checkRange_bounds {r : TiltLift} (h : checkRange r = true) :
    0 < maxTilt r ∧ maxTilt r ≤ 1/(r.noDen:ℚ) ∧ 1/(r.noDen:ℚ) ≤ 1/2 ∧
    tiltCost r ≤ 1/400000 := by
  simp only [checkRange,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hu,hv⟩,hd⟩,he⟩,hw⟩,hg⟩ := h
  have hu' : 0 < (tNum r:ℚ) := by exact_mod_cast (show 0 < tNum r from hu)
  have hv' : 0 < (tDen r:ℚ) := by exact_mod_cast (show 0 < tDen r from hv)
  have hd' : 2 ≤ (r.noDen:ℚ) := by exact_mod_cast hd
  have hm : 0 < maxTilt r := div_pos hu' hv'
  refine ⟨hm,?_,one_div_le_one_div_of_le (by norm_num) hd',?_⟩
  · rw [maxTilt,div_le_div_iff₀ hv' (by linarith : 0 < (r.noDen:ℚ)),one_mul]
    exact_mod_cast he
  have hl : 0 ≤ gainCap r := Finset.sum_nonneg fun _ _ =>
    pow_nonneg (by linarith : 0 ≤ 1 + maxTilt r) _
  have hb : gainCap r ≤ 350000 :=
    geometric_cap _ _ _ hu' hv' (by exact_mod_cast hg)
  have hw' : (r.width:ℚ) ≤ 88 := by exact_mod_cast hw
  calc
    _ ≤ 20 * ((88:ℚ) / 10^20) * 350000^2 := by
      unfold tiltCost gridCost
      gcongr
    _ ≤ _ := by norm_num

def normalized (l : List (ℤ × ℤ)) (d : ℤ) (b t : ℚ) :=
  tiltRatio (cert l d) t (b-t)

def noRatio (r : TiltLift) := normalized r.noTail 625 (1/(r.noDen:ℚ))
def sinkRatio (r : TiltLift) := normalized r.sink 800 (1/2)
def negRatio (r : TiltLift) := normalized r.negCov 100 (1/2)

theorem lift_bounds {r : TiltLift} (h : checkLift r = true)
    (t : ℚ) (ht : 0 ≤ t) (hi : t ≤ maxTilt r) :
    1/625 < noRatio r t - tiltCost r ∧ 1/800 < sinkRatio r t - tiltCost r ∧
    1/100 < negRatio r t - tiltCost r := by
  simp only [checkLift,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr,h₁⟩,h₂⟩,h₃⟩ := h
  obtain ⟨hp,he,hhalf,hc⟩ := checkRange_bounds hr
  have hno := tiltCert_closed h₁ (hp.trans_le he) ht (hi.trans he)
  have hs := tiltCert_closed h₂ (hp.trans_le (he.trans hhalf)) ht (hi.trans (he.trans hhalf))
  have hn := tiltCert_closed h₃ (hp.trans_le (he.trans hhalf)) ht (hi.trans (he.trans hhalf))
  refine ⟨lt_of_lt_of_le ?_ (sub_le_sub_left hc _),lt_of_lt_of_le ?_ (sub_le_sub_left hc _),
    lt_of_lt_of_le ?_ (sub_le_sub_left hc _)⟩
  · simpa only [noRatio,normalized,tiltFloor,tiltError,cert,Int.cast_one,Int.cast_ofNat] using hno
  · simpa only [sinkRatio,normalized,tiltFloor,tiltError,cert,Int.cast_one,Int.cast_ofNat] using hs
  · simpa only [negRatio,normalized,tiltFloor,tiltError,cert,Int.cast_one,Int.cast_ofNat] using hn

/-- Order 50 is one instance of the same rational tilt bound. -/
def taylorTilt (a : ℚ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, a^(i+1) / (i+1).factorial

def gridTilt (a : ℚ) := (↑⌊10^40 * taylorTilt a 50⌋₊ : ℚ) / 10^40

theorem gridTilt_mem {r : TiltLift} (hr : checkRange r = true)
    (a : ℚ) (ha : 0 ≤ a) (he : a * (20*r.period:ℚ) ≤ 13*r.count) :
    0 ≤ gridTilt a ∧ gridTilt a ≤ maxTilt r := by
  have h := hr
  simp only [checkRange,Bool.and_eq_true,Nat.ble_eq] at h
  have hv : 0 < tDen r := h.1.1.1.1.2
  have hu : tNum r ≤ 20*r.period :=
    (Nat.le_of_lt (Nat.lt_of_sub_pos hv))
  have hv' : 0 < (tDen r:ℚ) := by exact_mod_cast hv
  have ht := (checkRange_bounds hr).1
  have hb : a*(1+maxTilt r) ≤ maxTilt r := by
    rw [maxTilt,← mul_le_mul_iff_left₀ hv',mul_assoc,add_mul,one_mul,
      div_mul_cancel₀ _ hv'.ne',tDen,Nat.cast_sub hu]
    rw [sub_add_cancel,tNum,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    exact he
  have hs (k : ℕ) : (∑ i ∈ Finset.range k, a^(i+1)) ≤ maxTilt r := by
    induction k with
    | zero => simpa using ht.le
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ a (_+1),← Finset.sum_mul,zero_add,pow_one]
      linarith only [hb,mul_le_mul_of_nonneg_right ih ha]
  have hn : 0 ≤ taylorTilt a 50 := Finset.sum_nonneg fun _ _ => by positivity
  have hh : taylorTilt a 50 ≤ maxTilt r := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hs 50)
    exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (i+1))
  refine ⟨by unfold gridTilt; positivity,le_trans ?_ hh⟩
  rw [gridTilt,div_le_iff₀ (by norm_num : (0:ℚ) < 10^40),mul_comm (taylorTilt _ _)]
  exact Nat.floor_le (by positivity)

def idealGain (t : ℚ) (d : ℕ) := (1+t)^d - 1

/-- With integral ticks the floor acts only on the cross term. -/
def gridGain (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | d+1 => gridGain t d + t + (↑⌊10^40 * t * gridGain t d⌋₊ : ℚ) / 10^40

theorem ideal_step (t : ℚ) (d : ℕ) :
    idealGain t (d+1) = idealGain t d * (1+t) + t := by
  unfold idealGain
  rw [pow_succ]
  ring

theorem grid_gain_control (t : ℚ) (ht : 0 ≤ t) (d : ℕ) :
    0 ≤ gridGain t d ∧ gridGain t d ≤ idealGain t d ∧
    idealGain t d - gridGain t d ≤ ((d:ℚ)/10^20)*idealGain t d := by
  induction d with
  | zero => simp [idealGain,gridGain]
  | succ d ih =>
    let u := idealGain t d
    let v := gridGain t d
    let z := (↑⌊10^40*t*v⌋₊:ℚ)/10^40
    obtain ⟨hv,hu,hgap⟩ := ih
    change 0 ≤ v at hv
    change v ≤ u at hu
    change u-v ≤ ((d:ℚ)/10^20)*u at hgap
    have hz : 0 ≤ z := by unfold z; positivity
    have he : z ≤ t*v := by
      unfold z
      rw [div_le_iff₀ (by norm_num : (0:ℚ) < 10^40)]
      linarith only [Nat.floor_le (show 0 ≤ 10^40*t*v by positivity)]
    have htu := mul_le_mul_of_nonneg_left hu ht
    have herr : t*v-z ≤ (u*(1+t)+t)/10^20 := by
      rcases le_total t (1/10^20) with h|h
      · linarith only [mul_le_mul_of_nonneg_right h hv,hu,hz,ht,htu,mul_nonneg ht hv]
      · unfold z
        have hz1 : t*v-↑⌊10^40*t*v⌋₊/10^40 ≤ 1/10^40 := by
          rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by norm_num : (0:ℚ) < 10^40),
            mul_comm _ (10^40),← mul_assoc,add_comm]
          exact (Nat.lt_floor_add_one _).le
        refine hz1.trans ((show (1:ℚ)/10^40 = (1/10^20)/10^20 by norm_num).le.trans ?_)
        exact div_le_div_of_nonneg_right (h.trans (le_add_of_nonneg_left
          (mul_nonneg (hv.trans hu) (by positivity)))) (by positivity)
    rw [gridGain,ideal_step,Nat.cast_succ]
    change 0 ≤ v+t+z ∧ v+t+z ≤ u*(1+t)+t ∧
      u*(1+t)+t-(v+t+z) ≤ ((d:ℚ)+1)/10^20*(u*(1+t)+t)
    refine ⟨by positivity,by linarith only [hu,htu,he],?_⟩
    linarith only [herr,mul_le_mul_of_nonneg_right hgap (show 0 ≤ 1+t by linarith),
      mul_nonneg (Nat.cast_nonneg (α := ℚ) d) ht]

theorem width_error {r : TiltLift} {t : ℚ} (ht : 0 ≤ t) (he : t ≤ maxTilt r)
    {d : ℕ} (hd : d ≤ r.width) :
    gridGain t d ≤ idealGain t d ∧ idealGain t d ≤ gainCap r * t ∧
    idealGain t d - gridGain t d ≤ ((r.width:ℚ)/10^20)*(gainCap r * t) := by
  obtain ⟨hg,hi,hc⟩ := grid_gain_control _ ht d
  have hu : idealGain t d ≤ gainCap r * t := by
    have eq := geom_sum_mul (1+t) d
    rw [add_sub_cancel_left] at eq
    rw [idealGain,← eq]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hd) (f := fun i => (1+maxTilt r)^i) ?_)) ht
    · exact Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl he) _
    · intro i _ _
      exact pow_nonneg (by linarith) _
  exact ⟨hi,hu,hc.trans (mul_le_mul (by gcongr) hu (hg.trans hi) (by positivity))⟩

def GainBounds (A e x y : ℚ) : Prop := 0 ≤ y ∧ y ≤ x ∧ x ≤ A ∧ x-y ≤ e

theorem centered_bound {A e x y b c : ℚ} (h : GainBounds A e x y)
    (k : GainBounds A e b c) :
    |x-b| ≤ A ∧ |y-c| ≤ A ∧ |(x-b)-(y-c)| ≤ e := by
  unfold GainBounds at h k
  simp only [abs_sub_le_iff]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

theorem product_error {A e x y u v : ℚ} (h1 : |x| ≤ A) (h2 : |v| ≤ A)
    (h3 : |x-y| ≤ e) (h4 : |u-v| ≤ e) : |x*u-y*v| ≤ 2*e*A := by
  rw [show x*u-y*v = x*(u-v)+(x-y)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,show 2*e*A = A*e + e*A by ring]
  exact add_le_add (mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1))
    (mul_le_mul h3 h2 (abs_nonneg _) ((abs_nonneg _).trans h3))

theorem gridGain_floor (t : ℚ) (ht : 0 ≤ t) (d : ℕ) (hd : 1 ≤ d) :
    t ≤ gridGain t d := by
  cases d with
  | zero => exact (Nat.not_succ_le_zero _ hd).elim
  | succ d =>
    rw [gridGain]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (grid_gain_control t ht d).1)
      (by positivity)

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- Each new prime deletes exactly two copies per parent center. -/
def generatedCount (n : ℕ) : ℕ := Nat.rec 1 (fun j v => (genPrimeAt (j+1)-2)*v) n

end ExactFlickerTheorem.Research.LegendreStage4ZeroEnumAndTwinTilts
