import DilatedSheet

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N p i j : ℕ} {v w : ℕ × ℕ}

def hasArcLag (N p i j : ℕ) (v : ℕ × ℕ) : Prop :=
  0 < i ∧ ∃ w ∈ dilatedSheet N p, v.1+p*i=w.1 ∧ w.2+p*j=v.2

instance arcLagRead (N p i j : ℕ) (v : ℕ × ℕ) : Decidable (hasArcLag N p i j v) := by
  unfold hasArcLag
  infer_instance

def lagOrigins (N p i j : ℕ) := (dilatedSheet N p).filter (hasArcLag N p i j)

/-- Subtract the two differences of squares. Equal lags cancel both quadratic terms. -/
theorem lag_repeat_cut (hp : 4 ≤ p)
    (hv : v ∈ lagOrigins N p i j) (hw : w ∈ lagOrigins N p i j) (ha : v.1 ≤ w.1) :
    p*(w.1-v.1) ≤ 2*N := by
  obtain ⟨v₀,hi,V,hV,eV,gV⟩ := mem_filter.mp hv
  obtain ⟨w₀,_,W,hW,eW,gW⟩ := mem_filter.mp hw
  have hb := dilated_turn v₀ w₀ hp ha
  have hq : p*(w.1-v.1) ≤ p*i*(w.1-v.1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right p hi)
  obtain ⟨_,_,_,v₁,_⟩ := dilated_read v₀
  obtain ⟨_,_,v₂,_,_⟩ := dilated_read hV
  obtain ⟨_,_,w₁,_,_⟩ := dilated_read w₀
  obtain ⟨_,_,_,w₂,_⟩ := dilated_read hW
  have H : p*i*(w.1-v.1) ≤ 2*N := by
    rw [←eV] at v₂
    rw [←eW] at w₂
    have hV' : V.2+p*j=v.2 := gV
    have hW' : W.2+p*j=w.2 := gW
    rw [←hV'] at v₁
    rw [←hW'] at w₁
    have h2 : W.2 ≤ V.2 := by linarith only [hb,gV,gW]
    linarith only [v₁,v₂,w₁,w₂,Nat.mul_le_mul_left (p*j) h2,
      congrArg (fun a => p*i*a) (Nat.sub_add_cancel ha)]
  exact hq.trans H

theorem lag_repeat_card (hp : 4 ≤ p) (N i j : ℕ) :
    (lagOrigins N p i j).card ≤ 2*N/(p*p)+1 := by
  by_cases h : (lagOrigins N p i j).Nonempty
  · obtain ⟨v,hv,hm⟩ := exists_min_image _ Prod.fst h
    have h0 : 0 < p := by linarith
    have he (w) (hw : w ∈ lagOrigins N p i j) : (w.1-v.1)/p*p = w.1-v.1 :=
      Nat.div_mul_cancel (Nat.dvd_sub (dilated_read (mem_filter.mp hw).1).2.2.2.2.1
        (dilated_read (mem_filter.mp hv).1).2.2.2.2.1)
    refine le_trans (card_le_card_of_injOn (fun w : ℕ × ℕ => (w.1-v.1)/p)
      (t:=range (2*N/(p*p)+1)) ?_ ?_) (card_range _).le
    · intro w hw
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos h0 h0),←mul_assoc,he w hw,mul_comm]
      exact lag_repeat_cut hp hv hw (hm w hw)
    intro w hw u hu e
    change (w.1-v.1)/p=(u.1-v.1)/p at e
    refine dilated_injective hp (mem_filter.mp hw).1 (mem_filter.mp hu).1 ?_
    have hh := he w hw
    rw [e,he u hu] at hh
    change w.1=u.1
    linarith only [hh,Nat.sub_add_cancel (hm w hw),Nat.sub_add_cancel (hm u hu)]
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
