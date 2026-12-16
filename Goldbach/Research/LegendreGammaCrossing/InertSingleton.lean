import Goldbach.Research.LegendreGammaCrossing.InertForm

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {a b c d x : ℕ}

/-- A singleton includes the unit check on its own address.
The uniqueness comparison includes cells with a common scale. -/
def inertSingleton (x : ℕ) : Prop :=
  ∃ a b, inertCell x a b ∧ x.Coprime (2*a*b) ∧
    ∀ c d, inertCell x c d → c = a ∧ d = b

theorem inert_square_span (h : inertCell x a b) : 2*b^2 < x ∧ x < 3*b^2 := by
  obtain ⟨hp,ho,he⟩ := h
  constructor <;> nlinarith

theorem inert_cross_product {u v : ℕ} (h : inertCell x a b) (k : inertCell x u v) :
    (x:ℤ) ∣ ((b:ℤ)*u+a*v)*(b*u-a*v) := by
  have h1 : (a:ℤ)^2+x = 3*b^2 := by exact_mod_cast h.2.2
  have h2 : (u:ℤ)^2+x = 3*v^2 := by exact_mod_cast k.2.2
  refine ⟨(v:ℤ)^2-b^2,?_⟩
  linear_combination b^2*h2 - v^2*h1

theorem inert_prime_unique (hp : x.Prime) (h : inertCell x a b) (k : inertCell x c d) :
    c = a ∧ d = b := by
  have he := inert_cross_product h k
  rw [Int.natCast_dvd,Int.natAbs_mul] at he
  have hs : ((b:ℤ)*c+a*d).natAbs = b*c+a*d := by
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,Int.natAbs_natCast]
  rw [hs] at he
  have hb := h.1.trans h.2.1
  have hd := k.1.trans k.2.1
  have ht : b*c+a*d < x := by
    have h1 := Nat.mul_lt_mul_of_pos_left k.2.1 hb
    have h2 := Nat.mul_lt_mul_of_pos_right h.2.1 hd
    have m : 2*b*d ≤ b^2+d^2 := by
      zify
      nlinarith [sq_nonneg ((b:ℤ)-d)]
    nlinarith only [h1,h2,m,(inert_square_span h).1,(inert_square_span k).1]
  have hg : 0 < b*c+a*d := Nat.add_pos_left (Nat.mul_pos hb k.1) _
  have ha := (hp.dvd_mul.mp he).resolve_left (Nat.not_dvd_of_pos_of_lt hg ht)
  have hm : Nat.ModEq x (a*d) (b*c) := Nat.modEq_iff_dvd.mpr (by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact Int.natCast_dvd.mpr ha)
  have hr := hm.eq_of_lt_of_lt ((Nat.le_add_left _ _).trans_lt ht) ((Nat.le_add_right _ _).trans_lt ht)
  have h3 := congrArg (· ^ 2) hr
  have h4 := congrArg (· * d^2) h.2.2
  have h5 := congrArg (· * b^2) k.2.2
  have hu : x*d^2 = x*b^2 := by nlinarith only [h3,h4,h5]
  have hx := Nat.eq_of_mul_eq_mul_left hp.pos hu
  have heq : d = b := Nat.pow_left_injective (by norm_num : (2:ℕ) ≠ 0) hx
  rw [heq,mul_comm a] at hr
  exact ⟨(Nat.eq_of_mul_eq_mul_left hb hr).symm,heq⟩

theorem inert_prime_singleton (hp : x.Prime) (hr : x%12 = 11) : inertSingleton x := by
  obtain ⟨a,b,h⟩ := inert_prime_cell hp hr
  have hb := h.1.trans h.2.1
  have hl : 2*a*b < x := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right h.2.1 hb,(inert_square_span h).1]
  exact ⟨a,b,h,hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by have := h.1; positivity) hl),fun _ _ => inert_prime_unique hp h⟩

theorem reduce_same_cell (hr : x%12 = 11)
    (he : ∀ c d, inertCell x c d → c = a ∧ d = b)
    (hc : c^2 < x) (hf : c^2+x = 3*d^2) :
    (b*c = a*d ∨ b*c+a*d = x) ∧ ∀ t : ℕ, t ∣ c → t ∣ d → t ∣ b := by
  rcases reduce_inert_form hr hc hf with h | ⟨h,h1,h2⟩
  · obtain ⟨rfl,rfl⟩ := he c d h
    exact ⟨Or.inl (mul_comm _ _),fun _ _ ht => ht⟩
  obtain ⟨rfl,rfl⟩ := he _ _ h
  refine ⟨Or.inr ?_,fun t ht hu => Nat.dvd_sub (dvd_mul_of_dvd_right hu _) ht⟩
  zify [h1.le,h2.le] at hf ⊢
  nlinarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
