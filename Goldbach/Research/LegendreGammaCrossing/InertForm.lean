import Goldbach.Research.LegendreGammaCrossing.NormWindow
import Goldbach.Research.LegendreGammaCrossing.ReflectedSquares

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {a b p : ℕ}

theorem third_height_obstruction (h : a^2 = 3*b^2) : b = 0 := by
  by_contra hb
  have hs := congrArg (fun n : ℕ => n.factorization 3) h
  change (a^2).factorization 3 = (3*b^2).factorization 3 at hs
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero _ hb),Nat.factorization_pow,
    Nat.factorization_pow,Finsupp.add_apply,Nat.prime_three.factorization_self,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at hs
  rcases le_or_gt (a.factorization 3) (b.factorization 3) with h1 | h1 <;> linarith

theorem prime_root_strict (hp : p.Prime) : p.sqrt^2 < p := by
  apply lt_of_le_of_ne (Nat.sqrt_le' p)
  intro h
  have hd := hp.dvd_of_dvd_pow (show p ∣ p.sqrt^2 from h.symm ▸ dvd_refl _)
  have hl := Nat.le_of_dvd (Nat.sqrt_pos.mpr hp.pos) hd
  nlinarith [hp.two_le]

theorem inert_norm_exact {u v : ℤ} (hr : p%12 = 11)
    (hne : (u,v) ≠ (0,0)) (ha : u.natAbs^2 < p) (hb : v.natAbs^2 < p)
    (hf : (p:ℤ) ∣ 3*v^2-u^2) : u.natAbs^2+p = 3*v.natAbs^2 := by
  have hm : 0 < p := Nat.zero_lt_of_lt ha
  let a := u.natAbs
  let b := v.natAbs
  change a^2 < p at ha
  change b^2 < p at hb
  change a^2+p = 3*b^2
  have hh : Nat.ModEq p (a^2) (3*b^2) := by
    rw [Nat.modEq_iff_dvd]
    simpa only [a,b,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natAbs_sq] using hf
  have h0 : a^2 ≠ 3*b^2 := by
    intro h
    have h2 := third_height_obstruction h
    have h1 : a = 0 := by rw [h2] at h; nlinarith
    exact hne (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
  have hdiv := Nat.mod_add_div (3*b^2) p
  rw [←(show a^2%p = (3*b^2)%p from hh),Nat.mod_eq_of_lt ha] at hdiv
  have hk : 3*b^2/p < 3 := (Nat.div_lt_iff_lt_mul hm).mpr (by linarith)
  interval_cases k : 3*b^2/p
  · exact False.elim (h0 (by linarith))
  · linarith
  · have hp3 : p%3 = 2 := by rw [←Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12),hr]
    have he := congrArg (· % 3) hdiv
    rw [Nat.add_mod,Nat.mul_mod p,hp3,Nat.mul_mod_right,Nat.pow_mod] at he
    have ht := Nat.mod_lt a (by norm_num : 0 < 3)
    interval_cases a%3 <;> norm_num at he

/-- Opposite signs of the two discriminants give a real quadratic form.
The nonzero multiple in the compressed cell must be exactly p. -/
theorem inert_first_form (hp : p.Prime) (hr : p%12 = 11) :
    ∃ a b : ℕ, a^2 < p ∧ b^2 < p ∧ a^2+p = 3*b^2 := by
  obtain ⟨j,hj⟩ := inert_three_root hp hr
  obtain ⟨⟨u,v⟩,hv,hd⟩ := grid_compress hp (Nat.lt_succ_sqrt' p) j
  change (p:ℤ) ∣ u-j*v at hd
  have h11 : 11 ≤ p := hr ▸ Nat.mod_le p 12
  have hj' : (p:ℤ) ∣ (j:ℤ)^2-3 := by
    have e : Nat.ModEq p 3 (j^2) :=
      (Nat.mod_eq_of_lt (by linarith : 3 < p)).trans hj.symm
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using e.dvd
  have hf : (p:ℤ) ∣ (3:ℤ)*v^2-u^2 := by
    rw [show (3:ℤ)*v^2-u^2 = -((u-j*v)*(u+j*v)+(j^2-3)*v^2) by ring]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hj' _))
  let a := u.natAbs
  let b := v.natAbs
  obtain ⟨hne,hm⟩ := mem_erase.mp hv
  have ha : a^2 < p := (Nat.pow_le_pow_left (norm_line_bound (mem_product.mp hm).1) 2).trans_lt
    (prime_root_strict hp)
  have hb : b^2 < p := (Nat.pow_le_pow_left (norm_line_bound (mem_product.mp hm).2) 2).trans_lt
    (prime_root_strict hp)
  exact ⟨a,b,ha,hb,inert_norm_exact hr hne ha hb hf⟩

def inertCell (m a b : ℕ) : Prop := 0 < a ∧ a < b ∧ a^2+m = 3*b^2

theorem reduce_inert_form (hr : p%12 = 11) (ha : a^2 < p) (he : a^2+p = 3*b^2) :
    inertCell p a b ∨ (inertCell p (3*b-2*a) (2*b-a) ∧ 2*a < 3*b ∧ a < 2*b) := by
  have hp3 : p%3 = 2 := by rw [←Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12),hr]
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun hz => by
    rw [hz,zero_pow (by norm_num : 2 ≠ 0),zero_add] at he
    rw [he,Nat.mul_mod_right] at hp3
    contradiction
  rcases lt_trichotomy a b with ht|ht|ht
  · exact Or.inl ⟨ha0,ht,he⟩
  · have h2 : 2 ∣ p := ⟨b^2,by rw [ht] at he; nlinarith⟩
    have ho : p%2 = 1 := by rw [←Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 12),hr]
    rw [Nat.mod_eq_zero_of_dvd h2] at ho
    contradiction
  have hl : 2*a < 3*b := by
    by_contra! h
    nlinarith [Nat.mul_le_mul h h]
  have hu : a < 2*b := by linarith
  refine Or.inr ⟨⟨Nat.sub_pos_of_lt hl,?_,?_⟩,hl,hu⟩
  · linarith [Nat.sub_add_cancel hl.le,Nat.sub_add_cancel hu.le]
  · zify [hl.le,hu.le] at he ⊢
    nlinarith

theorem inert_prime_cell (hp : p.Prime) (hr : p%12 = 11) : ∃ a b, inertCell p a b := by
  obtain ⟨a,b,ha,_,he⟩ := inert_first_form hp hr
  rcases reduce_inert_form hr ha he with h | ⟨h,_,_⟩
  · exact ⟨_,_,h⟩
  · exact ⟨_,_,h⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
