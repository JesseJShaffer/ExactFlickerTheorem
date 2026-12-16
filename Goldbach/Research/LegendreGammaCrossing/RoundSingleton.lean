import Goldbach.Research.LegendreGammaCrossing.RoundCells

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x k a b c d : ℕ}

def roundSingleton (k x : ℕ) : Prop :=
  ∃ a b, roundCell k x a b ∧ x.Coprime (2*a*b) ∧
    ∀ c d, roundCell k x c d → c = a ∧ d = b

theorem round_cell_span (hk : 0 < k) (h : roundCell k x a b) :
    a^2 < x ∧ b^2 < x := by
  obtain ⟨hu,hv,he,_⟩ := h
  constructor <;> nlinarith [Nat.mul_pos hk (pow_pos hv 2),Nat.mul_le_mul_right (b^2) hk]

theorem round_sum_strict (hk : 0 < k) (h : roundCell k x a b) (j : roundCell k x c d) :
    a*d+b*c < x := by
  obtain ⟨ha,hb,he,ho⟩ := h
  obtain ⟨hc,hd,hf,hr⟩ := j
  have h1 := congrArg (· * (c^2+k*d^2)) he
  have h2 := congrArg (x * ·) hf
  have hj := h1.trans h2
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with h3|h3
  · subst k
    have h4 := Nat.mul_lt_mul_of_pos_right (ho rfl) hc
    have h5 := Nat.mul_lt_mul_of_pos_left (hr rfl) hb
    have h6 : a*c < b*d := h4.trans h5
    have hm : (a*d+b*c)^2 < x^2 := by
      zify at h6 hj ⊢
      nlinarith only [hj,sq_pos_of_ne_zero (sub_ne_zero.mpr h6.ne)]
    exact lt_of_not_ge fun hg => hm.not_ge (Nat.pow_le_pow_left hg _)
  have hm : k*(a*d+b*c)^2 ≤ x^2 := by
    zify at hj ⊢
    nlinarith only [hj,sq_nonneg ((a:ℤ)*c-k*b*d)]
  have hp := Nat.mul_lt_mul_of_pos_right h3 (show 0 < (a*d+b*c)^2 by positivity)
  exact lt_of_not_ge fun hg => hp.not_ge (by
      rw [one_mul]
      exact hm.trans (Nat.pow_le_pow_left hg _))

theorem round_prime_unique (hp : x.Prime) (hk : 0 < k)
    (h : roundCell k x a b) (j : roundCell k x c d) :
    c = a ∧ d = b := by
  have ht := round_sum_strict hk h j
  have he : (x:ℤ) ∣ (a*d+(b:ℤ)*c)*((b:ℤ)*c-a*d) := by
    have h1 : (a:ℤ)^2+k*b^2 = x := by exact_mod_cast h.2.2.1
    have h2 : (c:ℤ)^2+k*d^2 = x := by exact_mod_cast j.2.2.1
    refine ⟨(b:ℤ)^2-d^2,?_⟩
    linear_combination b^2*h2 - d^2*h1
  rw [Int.natCast_dvd,Int.natAbs_mul,←Nat.cast_mul,←Nat.cast_mul,
    ←Nat.cast_add,Int.natAbs_natCast] at he
  have hg : 0 < a*d+b*c := Nat.add_pos_left (Nat.mul_pos h.1 j.2.1) _
  have ha := (hp.dvd_mul.mp he).resolve_left (Nat.not_dvd_of_pos_of_lt hg ht)
  have hm : Nat.ModEq x (a*d) (b*c) := Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr ha)
  have hr := hm.eq_of_lt_of_lt ((Nat.le_add_right _ _).trans_lt ht) ((Nat.le_add_left _ _).trans_lt ht)
  have h3 := congrArg (· ^ 2) hr
  have h4 := congrArg (· * d^2) h.2.2.1
  have h5 := congrArg (· * b^2) j.2.2.1
  have hu : x*d^2 = x*b^2 := by nlinarith only [h3,h4,h5]
  have hx := Nat.eq_of_mul_eq_mul_left hp.pos hu
  have heq : d = b := Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0) hx
  rw [heq,mul_comm a] at hr
  exact ⟨(Nat.eq_of_mul_eq_mul_left h.2.1 hr).symm,heq⟩

theorem round_prime_singleton (hp : x.Prime) (h3 : 3 < x) (hr : roundRoute k x)
    (hn : ∀ t, t*t ≠ x) : roundSingleton k x := by
  obtain ⟨j,hj⟩ := round_affine_root hp h3 hr
  obtain ⟨u,v,h0,ha,hb,hd⟩ := round_compress hp hj
  have hk : 0 < k := by rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have make {a b : ℕ} (he : roundCell k x a b) : roundSingleton k x := by
    have ht : 2*a*b < x := by nlinarith only [round_sum_strict hk he he]
    have hpos : 0 < 2*a*b := Nat.mul_pos (Nat.mul_pos (by norm_num) he.1) he.2.1
    exact ⟨a,b,he,hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos ht),
      fun _ _ => round_prime_unique hp hk he⟩
  rcases round_reduce hr hn h0 ha hb hd with h | ⟨_,h⟩ | ⟨_,_,_,h⟩ <;> exact make h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
