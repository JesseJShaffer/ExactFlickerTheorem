import AnalyticPhaseMotion
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

theorem thin_height {V : ℝ} (hv : 0 ≤ V) (S : Finset ℕ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → (j:ℝ)-i ≤ V) : (S.card:ℝ) ≤ V+1 := by
  by_cases he : S.Nonempty
  · let u := S.min' he
    let v := S.max' he
    have h0 := S.min'_mem he
    have h1 := S.max'_mem he
    have h2 : u ≤ v := min'_le S _ h1
    have hc := card_le_card (show S ⊆ Icc u v from fun i hi =>
      mem_Icc.mpr ⟨min'_le S i hi,le_max' S i hi⟩)
    rw [Nat.card_Icc] at hc
    have h3 : (S.card:ℝ)+(u:ℝ) ≤ v+1 := by
      exact_mod_cast (Nat.add_le_add_right hc u).trans (Nat.sub_add_cancel (h2.trans
        (Nat.le_succ _))).le
    linarith only [h3,h u h0 v h1 h2]
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  linarith

theorem near_count {t : ℕ → ℝ} {L : ℕ} {R K g : ℝ} (hr : 0 ≤ R) (hk : 0 ≤ K)
    (hg : 0 ≤ g) (ht : ∀ i<L, 0 ≤ t i ∧ t i ≤ R)
    (hs : ∀ i j : ℕ, i ≤ j → j < L → (j:ℝ)-i ≤ K*(t i-t j)) :
    ((nearSlopes t L g).card:ℝ) ≤ (R+2)*(2*K*g+1) := by
  let S := nearSlopes t L g
  let c := fun i => round (t i)
  let T := S.image c
  have hcard : ∑ k ∈ T, (S.filter (fun i => c i=k)).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    exact fun i hi => mem_image_of_mem c hi
  have hf (k : ℤ) (_ : k ∈ T) : ((S.filter (fun i => c i=k)).card:ℝ) ≤ 2*K*g+1 := by
    apply thin_height (by positivity)
    intro i hi j hj h
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    obtain ⟨hj',hf⟩ := mem_filter.mp hj
    obtain ⟨_,hi0⟩ := mem_filter.mp hi'
    obtain ⟨hj1,hj0⟩ := mem_filter.mp hj'
    change round (t i)=k at he
    change round (t j)=k at hf
    rw [he] at hi0
    rw [hf] at hj0
    have h1 : t i-t j ≤ 2*g := by linarith only [(abs_lt.mp hi0).2,(abs_lt.mp hj0).1]
    apply (hs i j h (mem_range.mp hj1)).trans
    linarith only [mul_le_mul_of_nonneg_left h1 hk]
  have hw : (T.card:ℝ) ≤ R+2 := by
    have h0 : T ⊆ Icc (0:ℤ) (⌊R+1⌋₊:ℤ) := by
      intro k hk'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk'
      obtain ⟨hl,hu⟩ := ht i (mem_range.mp (mem_filter.mp hi).1)
      obtain ⟨ha,hb⟩ := abs_le.mp (abs_sub_round (t i))
      have hc : -1 < (c i:ℝ) := by unfold c; linarith
      have he : (c i:ℝ) ≤ R+1 := by unfold c; linarith
      have hh : (-1:ℤ) < c i := by exact_mod_cast hc
      have hp : 0 ≤ c i := by linarith
      refine mem_Icc.mpr ⟨hp,?_⟩
      have ho : (c i).toNat ≤ ⌊R+1⌋₊ := Nat.le_floor (by rw [←Int.cast_natCast,Int.toNat_of_nonneg hp];exact he)
      exact Int.toNat_le.mp ho
    have hh := card_le_card h0
    rw [Int.card_Icc,sub_zero] at hh
    have he : T.card ≤ ⌊R+1⌋₊+1 := by simpa using hh
    have hs' : (T.card:ℝ) ≤ (⌊R+1⌋₊:ℝ)+1 := by exact_mod_cast he
    linarith only [hs',Nat.floor_le (by positivity : 0 ≤ R+1)]
  change (S.card:ℝ) ≤ _
  rw [←hcard,Nat.cast_sum]
  apply (sum_le_sum hf).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
