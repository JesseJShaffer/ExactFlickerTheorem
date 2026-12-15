import RationalRulerReturn
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def squareSlope (N j : ℕ) := (N:ℚ)^2 / (j:ℚ)^2

theorem slope_interval {N J T : ℕ} (hj : 0 < J) (hl : J ≤ N) (hu : N ≤ T*J) :
    1 ≤ squareSlope N J ∧ squareSlope N J ≤ (T:ℚ)^2 := by
  unfold squareSlope
  refine ⟨(one_le_div (by positivity)).mpr ?_,(div_le_iff₀ (by positivity)).mpr ?_⟩
  · exact_mod_cast Nat.pow_le_pow_left hl 2
  rw [←mul_pow]
  exact_mod_cast Nat.pow_le_pow_left hu 2

theorem slope_separation {N J K : ℕ} (hj : 0 < J) (hl : J ≤ K) (hk : K ≤ N) :
    (K:ℚ)-J ≤ N*(squareSlope N J - squareSlope N K) := by
  have hj' : 0 < (J:ℚ) := by positivity
  have hl' : (J:ℚ) ≤ K := by exact_mod_cast hl
  have hk' : (K:ℚ) ≤ N := by exact_mod_cast hk
  have hk0 := hj'.trans_le hl'
  have h2 : (J:ℚ)^2*K^2 ≤ N^3*((K:ℚ)+J) := by
    have h := mul_le_mul (pow_le_pow_left₀ hj'.le (hl'.trans hk') 2)
      (mul_le_mul_of_nonneg_right hk' hk0.le) (mul_nonneg hk0.le hk0.le)
      (sq_nonneg (N:ℚ))
    linarith only [h,show 0 ≤ (N:ℚ)^3*J by positivity]
  unfold squareSlope
  rw [div_sub_div _ _ (by positivity) (by positivity),←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hl')]

def rayCell (N W R J b h : ℕ) : Prop :=
  (R:ℚ)*|(b:ℚ)*(W*squareSlope N J)-h| < 1

instance rayCellPred (N W R J b h : ℕ) : Decidable (rayCell N W R J b h) := by
  unfold rayCell
  infer_instance

theorem one_ray_width {N W R J K b h : ℕ} (hw : 0 < W) (hb : 0 < b)
    (hj : 0 < J) (hl : J ≤ K) (hk : K ≤ N)
    (ha : rayCell N W R J b h) (hc : rayCell N W R K b h) :
    R*K ≤ R*J + 2*N := by
  have hh : (K:ℚ)-J ≤ N*((b:ℚ)*W)*(squareSlope N J-squareSlope N K) := by
    have hs := slope_separation hj hl hk
    have ht : 1 ≤ (b:ℚ)*W := by exact_mod_cast Nat.mul_pos hb hw
    linarith only [hs,mul_le_mul_of_nonneg_left ht
      ((sub_nonneg.mpr (show (J:ℚ) ≤ K by exact_mod_cast hl)).trans hs)]
  unfold rayCell at ha hc
  have hu := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)) ha
  have hv := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)) hc
  have hq : (R:ℚ)*K ≤ (R:ℚ)*J + 2*N := by
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg R),
      mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg N),
      mul_le_mul_of_nonneg_left hv.le (Nat.cast_nonneg N)]
  exact_mod_cast hq

theorem ray_index_card {A D : ℕ} (S : Finset ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → D*j ≤ D*i + A) :
    D*S.card ≤ A+D := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp
  have ht : S ⊆ Icc (S.min' hs) (S.max' hs) :=
    fun x hx => mem_Icc.mpr ⟨min'_le S x hx,le_max' S x hx⟩
  have hg := S.min'_le (S.max' hs) (S.max'_mem hs)
  have hu := card_le_card ht
  rw [Nat.card_Icc] at hu
  linarith only [Nat.mul_le_mul_left D hu,
    Nat.sub_add_cancel (show S.min' hs ≤ S.max' hs+1 by linarith),
    congrArg (fun x => D*x) (Nat.sub_add_cancel (show S.min' hs ≤ S.max' hs+1 by linarith)),
    h _ (S.min'_mem hs) _ (S.max'_mem hs) hg]

theorem lane_return (s : ℚ) (W R : ℕ) {L D : ℕ} (hl : 0 < L) (hd : 0 < D) :
    (∃ b : ℕ, 1 ≤ b ∧ b ≤ D*L ∧ ∃ h : ℤ, (R:ℚ)*|(b:ℚ)*(W*s)-h| < 1) ∨
    (∃ m : ℕ, m ≤ D^2*(R*L) ∧ ∃ v : ℤ, (L:ℚ)*|((W:ℚ)*m+1)*s-D*v| < 1) := by
  have hq : 0 < (D:ℚ) := by positivity
  have scale (g : ℚ) (h : ℤ) : |g*s-D*h| = D*|g*(s/D)-h| := by
    have he : g*s-(D:ℚ)*h = D*(g*(s/D)-h) := by
      rw [mul_sub,mul_left_comm, mul_div_cancel₀ _ hq.ne']
    rw [he,abs_mul,abs_of_pos hq]
  rcases ruler_return (s/D) W (D*R) (Nat.mul_pos hd hl) with ⟨b,hb,hu,h,hh⟩|⟨m,hm,h,hh⟩
  · refine Or.inl ⟨b,hb,hu,D*h,?_⟩
    push_cast at hh ⊢
    rw [←mul_assoc,scale,←mul_assoc,mul_comm (R:ℚ),mul_assoc (b:ℚ)] 
    exact hh
  refine Or.inr ⟨m,hm.trans (le_of_eq (by ring)),h,?_⟩
  rw [scale,←mul_assoc,mul_comm (L:ℚ)]
  push_cast at hh
  exact hh

theorem ray_choices {N W R J L T D : ℕ} (hj : 0 < J) (hl : J ≤ N) (hu : N ≤ T*J)
    (hw : 0 < W) (hr : 0 < R) (hL : 0 < L) (hd : 0 < D) :
    (∃ b ∈ Icc 1 (D*L), ∃ h ∈ Icc 0 (D*L*W*T^2), rayCell N W R J b h) ∨
    (∃ m : ℕ, m ≤ D^2*(R*L) ∧ ∃ d : ℤ, (L:ℚ)*|((W:ℚ)*m+1)*squareSlope N J-D*d| < 1) := by
  rcases lane_return (squareSlope N J) W R hL hd with ⟨b,hb,hb',h,hh⟩|e
  · obtain ⟨hs,ht⟩ := slope_interval hj hl hu
    have h1 : 1 ≤ ((b:ℚ)*W)*squareSlope N J := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Nat.mul_pos hb hw) hs
    have h2 := mul_le_mul (show (b:ℚ)*W ≤ (D:ℚ)*L*W by
      exact_mod_cast Nat.mul_le_mul_right W hb') ht (by linarith) (by positivity)
    have hf : |(b:ℚ)*(W*squareSlope N J)-h| < 1 :=
      (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ (R:ℚ) by exact_mod_cast hr)).trans_lt hh
    have hp : (0:ℤ) < h := by
      exact_mod_cast (show 0 < (h:ℚ) by linarith [(abs_lt.mp hf).2])
    have he : h < (D:ℤ)*L*W*T^2+1 := by
      exact_mod_cast (show (h:ℚ) < (D:ℚ)*L*W*T^2+1 by linarith [(abs_lt.mp hf).1])
    refine Or.inl ⟨b,mem_Icc.mpr ⟨hb,hb'⟩,h.toNat,mem_Icc.mpr ⟨Nat.zero_le _,?_⟩,?_⟩
    · exact Int.toNat_le.mpr (by push_cast;linarith)
    unfold rayCell
    have eh : (h.toNat:ℚ) = h := by exact_mod_cast Int.toNat_of_nonneg hp.le
    rwa [eh]
  exact Or.inr e

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
