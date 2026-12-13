module

public import TransverseHeadPrice
public import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (b_pulse_z b_pulse_z_eq_one_iff_dvd b_pulse_z_eq_zero_iff_not_dvd)

@[expose] public section

/-- Undo one Euler factor before charging a selected source. -/
def stepRoom (s : ℚ) (p : ℕ) : ℚ := s * p / ((p : ℚ)-1)

def eulerBank (f : ℕ → ℚ) : List ℕ → ℚ
  | [] => 1
  | p :: ps => (1-f p) * eulerBank f ps

def eulerDensity (ps : List ℕ) : ℚ := eulerBank (fun p => 1/(p : ℚ)) ps

/-- The flag starts true for the upper mask. Inclusion alone toggles it. -/
def eulerFold (f : ℕ → ℚ) : List ℕ → ℚ → Bool → ℚ
  | [], _, _ => 1
  | p :: ps, s, b =>
    let t := stepRoom s p
    eulerFold f ps t b - if b = true ∧ t ≤ 3 then 0
      else f p * eulerFold f ps (t-1) (!b)

def eulerWords : List ℕ → ℚ → Bool → List (List ℕ)
  | [], _, _ => [[]]
  | p :: ps, s, b =>
    let t := stepRoom s p
    eulerWords ps t b ++ if b = true ∧ t ≤ 3 then []
      else (eulerWords ps (t-1) (!b)).map (List.cons p)

def wordValue (f : ℕ → ℚ) (w : List ℕ) : ℚ := (w.map (fun p => -f p)).prod

private theorem euler_prepend_sum (f : ℕ → ℚ) (p : ℕ) (ws : List (List ℕ)) :
    ((ws.map (List.cons p)).map (wordValue f)).sum =
      -(f p * (ws.map (wordValue f)).sum) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [wordValue,List.map_cons,List.prod_cons]
    ring

theorem euler_word_expansion (f : ℕ → ℚ) (ps : List ℕ) (s : ℚ) (b : Bool) :
    ((eulerWords ps s b).map (wordValue f)).sum = eulerFold f ps s b := by
  induction ps generalizing s b with
  | nil => simp [wordValue,eulerWords,eulerFold]
  | cons p ps ih =>
    rw [eulerWords,eulerFold]
    simp only [List.map_append,List.sum_append,ih]
    split
    · simp
    · rw [euler_prepend_sum,ih]; ring

theorem euler_fold_brackets {f : ℕ → ℚ} {ps : List ℕ}
    (hf : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ 1) (s : ℚ) :
    eulerFold f ps s false ≤ eulerBank f ps ∧ 0 ≤ eulerBank f ps ∧
    eulerBank f ps ≤ eulerFold f ps s true := by
  induction ps generalizing s with
  | nil => simp [eulerFold,eulerBank]
  | cons p ps ih =>
    obtain ⟨h₁,h₂⟩ := hf p List.mem_cons_self
    have ht : ∀ a ∈ ps, 0 ≤ f a ∧ f a ≤ 1 :=
      fun a ha => hf a (List.mem_cons_of_mem p ha)
    obtain ⟨hl,h0,hu⟩ := ih ht (stepRoom s p)
    obtain ⟨hl',_,hu'⟩ := ih ht (stepRoom s p-1)
    simp only [eulerFold,eulerBank,Bool.false_eq_true,false_and,Bool.not_false,
      Bool.not_true,ite_false,true_and]
    refine ⟨?_,mul_nonneg (sub_nonneg.mpr h₂) h0,?_⟩
    · linarith only [hl, mul_le_mul_of_nonneg_left hu' h₁]
    · split
      · linarith only [hu,mul_nonneg h₁ h0]
      · linarith only [hu,mul_le_mul_of_nonneg_left hl' h₁]

/-- The same expansion brackets the actual inverse pulse product on
a cofactor. Any carrier or head ordering can be used here. -/
theorem euler_physical_flicker {v : ℕ} (hv : 1 ≤ v) {ps : List ℕ}
    (hp : ∀ p ∈ ps, 2 ≤ p) (s : ℚ) :
    let f := fun p => (b_pulse_z v p : ℚ)
    eulerFold f ps s false ≤ (if ∀ p ∈ ps, ¬p ∣ v then (1:ℚ) else 0) ∧
    (if ∀ p ∈ ps, ¬p ∣ v then (1:ℚ) else 0) ≤ eulerFold f ps s true := by
  intro f
  have hf : ∀ p ∈ ps, 0 ≤ f p ∧ f p ≤ 1 := by
    intro p h
    have hp1 : 1 ≤ p := le_trans (by norm_num : 1 ≤ 2) (hp p h)
    by_cases hdiv : p ∣ v
    · simp [f,(b_pulse_z_eq_one_iff_dvd hv hp1).mpr hdiv]
    · simp [f,(b_pulse_z_eq_zero_iff_not_dvd hv hp1).mpr hdiv]
  have he : eulerBank f ps = if ∀ p ∈ ps, ¬p ∣ v then 1 else 0 := by
    clear hf
    induction ps with
    | nil => simp [eulerBank]
    | cons p ps ih =>
      have h1 : 1 ≤ p := le_trans (by norm_num : 1 ≤ 2) (hp p List.mem_cons_self)
      have ht := ih (fun a h => hp a (List.mem_cons_of_mem p h))
      by_cases hd : p ∣ v
      · simp [eulerBank, f,(b_pulse_z_eq_one_iff_dvd hv h1).mpr hd,hd]
      · rw [eulerBank,ht]
        simp [f,(b_pulse_z_eq_zero_iff_not_dvd hv h1).mpr hd,hd]
  rw [← he]
  exact ⟨(euler_fold_brackets hf s).1,(euler_fold_brackets hf s).2.2⟩

theorem euler_density_step (p : ℕ) (ps : List ℕ) :
    eulerDensity (p::ps) = (1-1/(p : ℚ))*eulerDensity ps := rfl

theorem euler_density_pos {ps : List ℕ} (hp : ∀ p ∈ ps, 2 ≤ p) :
    0 < eulerDensity ps := by
  induction ps with
  | nil => exact zero_lt_one
  | cons p ps ih =>
    have hp' : (1:ℚ) < p := by exact_mod_cast (hp p List.mem_cons_self : 1 < p)
    rw [euler_density_step]
    exact mul_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp')).mpr hp'))
      (ih (fun a h => hp a (List.mem_cons_of_mem p h)))

theorem euler_step_scale {p : ℕ} (hp : 2 ≤ p) (s : ℚ) :
    stepRoom s p * (1-1/(p : ℚ)) = s := by
  have hp' : (1:ℚ) < p := by exact_mod_cast (hp : 1 < p)
  have hp0 : (0:ℚ) < p := zero_lt_one.trans hp'
  have hm := sub_pos.mpr hp'
  unfold stepRoom
  field_simp

theorem euler_step_mono {p : ℕ} (hp : 2 ≤ p) {s : ℚ} (hs : 0 ≤ s) :
    s ≤ stepRoom s p := by
  have hp' : (1:ℚ) < p := by exact_mod_cast (hp : 1 < p)
  have ht : 0 ≤ stepRoom s p :=
    div_nonneg (mul_nonneg hs (zero_lt_one.trans hp').le) (sub_pos.mpr hp').le
  linarith only [euler_step_scale hp s,
    mul_nonneg ht (one_div_nonneg.mpr (zero_lt_one.trans hp').le)]

/-- Charge the actual letters of every retained mask. No absolute
value over the full divisor lattice or bound on list length is needed. -/
theorem euler_word_cost {ps : List ℕ} (hp : ∀ p ∈ ps, 2 ≤ p)
    (fee : ℕ → ℚ)
    (hfee : ∀ (ls : List ℕ) (p : ℕ) (rs : List ℕ),
      ps = ls ++ p::rs → fee p * eulerDensity rs ≤ 1)
    {s : ℚ} {b : Bool} (hs : (if b then (1:ℚ) else 2) ≤ s)
    {w : List ℕ} (hw : w ∈ eulerWords ps s b) :
    (w.map fee).sum * eulerDensity ps ≤ s := by
  induction ps generalizing s b w with
  | nil =>
    have h : w = [] := by simpa [eulerWords] using hw
    rw [h,List.map_nil,List.sum_nil,zero_mul]
    split at hs <;> linarith
  | cons p ps ih =>
    have h₁ := hp p List.mem_cons_self
    have h₂ : ∀ a ∈ ps, 2 ≤ a := fun a ha => hp a (List.mem_cons_of_mem p ha)
    have h₃ : ∀ (ls : List ℕ) (p : ℕ) (rs : List ℕ),
        ps = ls ++ p::rs → fee p * eulerDensity rs ≤ 1 :=
      fun ls a rs he => hfee (p::ls) a rs (by rw [List.cons_append,he])
    have h₄ := euler_step_mono h₁ (show 0 ≤ s by split at hs <;> linarith)
    have h₅ : 0 ≤ 1-1/(p : ℚ) := by
      have h : (1:ℚ) < p := by exact_mod_cast (h₁ : 1 < p)
      exact (sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)).le
    have h₆ : (w.map fee).sum * eulerDensity ps ≤ stepRoom s p := by
      rw [eulerWords] at hw
      rcases List.mem_append.mp hw with h|h
      · exact ih h₂ h₃ (hs.trans h₄) h
      · split at h
        next => exact (List.not_mem_nil h).elim
        next hn =>
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
          have hchild : (if !b then (1:ℚ) else 2) ≤ stepRoom s p-1 := by
            cases b <;> simp at hs hn ⊢ <;> linarith
          rw [List.map_cons,List.sum_cons,add_mul]
          linarith only [hfee [] p ps rfl,ih h₂ h₃ hchild hv]
    rw [euler_density_step,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h₆ h₅).trans_eq
      ((mul_comm _ _).trans (euler_step_scale h₁ s))


/-- Relative upper surplus or lower shortfall, scaled by the remaining
room. The sign is chosen according to the current face. -/
def eulerError (ps : List ℕ) (s : ℚ) (b : Bool) : ℚ :=
  let a := eulerFold (fun p => 1/(p : ℚ)) ps s b
  let r := eulerDensity ps
  if b then s*(a-r)/r else s*(r-a)/r

theorem euler_error_nonneg {ps : List ℕ} (hp : ∀ p ∈ ps, 2 ≤ p)
    {s : ℚ} (hs : 0 ≤ s) (b : Bool) : 0 ≤ eulerError ps s b := by
  have hi : ∀ p ∈ ps, 0 ≤ 1/(p : ℚ) ∧ 1/(p : ℚ) ≤ 1 := by
    intro p h
    have h1 : (1:ℚ) < p := by exact_mod_cast (hp p h : 1 < p)
    exact ⟨one_div_nonneg.mpr (zero_lt_one.trans h1).le,
      ((div_lt_one (zero_lt_one.trans h1)).mpr h1).le⟩
  obtain ⟨hl,_,hu⟩ := euler_fold_brackets hi s
  unfold eulerError
  cases b
  · exact div_nonneg (mul_nonneg hs (sub_nonneg.mpr hl)) (euler_density_pos hp).le
  · exact div_nonneg (mul_nonneg hs (sub_nonneg.mpr hu)) (euler_density_pos hp).le

private theorem error_move_upper {p s r : ℚ} (hp : 1 < p) (hr : 0 < r)
    (ht : 1 < s*p/(p-1)) (a c : ℚ) :
    let t := s*p/(p-1)
    s*(a-1/p*c-(1-1/p)*r)/((1-1/p)*r) =
      t*(a-r)/r + (t-s)*((t-1)*(r-c)/r)/(t-1) := by
  have h1 := sub_pos.mpr hp
  have h2 := sub_pos.mpr ht
  have hp0 := zero_lt_one.trans hp
  have h3 := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  dsimp only
  have red (u v w z : ℚ) (hh : 0 < v) : u*(v*w/z)/v = u*w/z := by field_simp
  rw [red _ _ _ _ h2]
  field_simp
  ring

private theorem error_move_lower {p s r : ℚ} (hp : 1 < p) (hr : 0 < r)
    (ht : 1 < s*p/(p-1)) (a c : ℚ) :
    let t := s*p/(p-1)
    s*((1-1/p)*r-(a-1/p*c))/((1-1/p)*r) =
      t*(r-a)/r + (t-s)*((t-1)*(c-r)/r)/(t-1) := by
  have h := error_move_upper hp hr ht a c
  dsimp only at h ⊢
  linear_combination -h

private theorem error_move_stop {p r : ℚ} (hp : 1 < p) (hr : 0 < r)
    (s a : ℚ) :
    let t := s*p/(p-1)
    s*(a-(1-1/p)*r)/((1-1/p)*r) = t*(a-r)/r + (t-s) := by
  have h1 := sub_pos.mpr hp
  have hp0 := zero_lt_one.trans hp
  have h3 := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  dsimp only
  field_simp
  ring

/-- At a stop only the exact difference of ruler positions is lost.
On continuation the other face is read at the translated position. -/
theorem euler_error_transport {p : ℕ} {ps : List ℕ}
    (hp : ∀ a ∈ p::ps, 2 ≤ a) {s : ℚ} {b : Bool}
    (hs : (if b then (1:ℚ) else 2) ≤ s) :
    let t := stepRoom s p
    eulerError (p::ps) s b = eulerError ps t b +
      if b = true ∧ t ≤ 3 then t-s
      else (t-s)*eulerError ps (t-1) (!b)/(t-1) := by
  have h1 := hp p List.mem_cons_self
  have h2 : (1:ℚ) < p := by exact_mod_cast (h1 : 1 < p)
  have h3 := euler_density_pos (ps := ps) (fun a ha => hp a (List.mem_cons_of_mem p ha))
  have h4 := euler_step_mono h1 (show 0 ≤ s by split at hs <;> linarith)
  cases b
  · have ht : 1 < stepRoom s p := by simp at hs; linarith
    simp only [eulerError,eulerFold,euler_density_step,Bool.false_eq_true,
      false_and,ite_false,Bool.not_false,ite_true]
    exact error_move_lower h2 h3 ht _ _
  · by_cases h : stepRoom s p ≤ 3
    · simp only [eulerError,eulerFold,euler_density_step,true_and,h,ite_true,sub_zero]
      exact error_move_stop h2 h3 _ _
    · have ht : 1 < stepRoom s p := by linarith
      simp only [eulerError,eulerFold,euler_density_step,true_and,h,ite_false,
        Bool.not_true,Bool.false_eq_true,ite_true]
      exact error_move_upper h2 h3 ht _ _


/-- A local two-face inequality propagates through every finite
bank. There is no loss proportional to the number of sources. -/
theorem euler_error_induction (G : Bool → ℚ → ℚ) (p₀ : ℕ) (hp₀ : 2 ≤ p₀)
    (gn : ∀ b s, (if b then (1:ℚ) else 2) ≤ s → 0 ≤ G b s)
    (gs : ∀ (p : ℕ) (b : Bool) (s : ℚ), p₀ ≤ p → (if b then (1:ℚ) else 2) ≤ s →
      let t := stepRoom s p
      G b t + (if b = true ∧ t ≤ 3 then t-s
        else (t-s)*G (!b) (t-1)/(t-1)) ≤ G b s)
    {ps : List ℕ} (hp : ∀ p ∈ ps, p₀ ≤ p)
    {s : ℚ} {b : Bool} (hs : (if b then (1:ℚ) else 2) ≤ s) :
    eulerError ps s b ≤ G b s := by
  induction ps generalizing s b with
  | nil =>
    have h := gn b s hs
    cases b <;> simpa [eulerError,eulerFold,eulerDensity,eulerBank] using h
  | cons p ps ih =>
    have ht := hp p List.mem_cons_self
    have hp' : ∀ a ∈ ps, p₀ ≤ a := fun a h => hp a (List.mem_cons_of_mem p h)
    have hstep := euler_step_mono (hp₀.trans ht) (show 0 ≤ s by split at hs <;> linarith)
    rw [euler_error_transport (fun a ha => hp₀.trans (hp a ha)) hs]
    refine le_trans ?_ (gs p b s ht hs)
    refine add_le_add (ih hp' (hs.trans hstep)) ?_
    split
    next => exact le_rfl
    next hn =>
      have hh : (if !b then (1:ℚ) else 2) ≤ stepRoom s p-1 := by
        cases b <;> simp at hs hn ⊢ <;> linarith
      have hn0 : 0 ≤ stepRoom s p-1 := by split at hh <;> linarith
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ih hp' hh) (sub_nonneg.mpr hstep)) hn0

/-- The input pair of rays (h,d) and (k,b) has phase difference
controlled by the cross products h*b and k*d. Exchange the two
divisor indices before bounding their coincidences. -/
theorem euler_cross_product_exchange (H D : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ h ∈ H, ∑ d ∈ D, ∑ k ∈ H, ∑ b ∈ D, f (h*b) (k*d)) =
      ∑ h ∈ H, ∑ b ∈ D, ∑ k ∈ H, ∑ d ∈ D, f (h*b) (k*d) := by
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Each oriented product displacement fits inside the coincidence
energy. The address interval uses zero outside its actual support. -/
theorem euler_shift_correlation (c : ℕ → ℚ) (T j : ℕ)
    (hc : ∀ n, T ≤ n → c n = 0) :
    (∑ n ∈ Finset.range T, c n*c (n+j)) ≤
      ∑ n ∈ Finset.range T, c n*c n := by
  have h0 : ∀ n, 0 ≤ c n*c n := fun n => mul_self_nonneg _
  have hsub : (∑ n ∈ Finset.range T, c (n+j)*c (n+j)) ≤
      ∑ n ∈ Finset.range T, c n*c n := by
    have hs : (Finset.range T).image (fun n => n+j) ⊆ Finset.range (T+j) := by
      intro n hn
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hb) j)
    have he : (∑ n ∈ Finset.range T, c n*c n) =
        ∑ n ∈ Finset.range (T+j), c n*c n := by
      apply Finset.sum_subset (Finset.range_mono (by linarith))
      intro n _ hn
      rw [hc n (by simpa using hn),zero_mul]
    rw [he]
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hs (f := fun n => c n*c n)
      (fun n _ _ => h0 n)
    rw [Finset.sum_image (by intro a _ b _; exact Nat.add_right_cancel)] at hb
    exact hb
  have hh : (∑ n ∈ Finset.range T, 2*(c n*c (n+j))) ≤
      ∑ n ∈ Finset.range T, (c n*c n+c (n+j)*c (n+j)) := by
    refine Finset.sum_le_sum fun n _ => ?_
    nlinarith [sq_nonneg (c n-c (n+j))]
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  linarith only [hh,hsub]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
