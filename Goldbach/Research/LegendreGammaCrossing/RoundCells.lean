import Goldbach.Research.LegendreGammaCrossing.NormWindow
import Goldbach.Research.LegendreGammaCrossing.InertForm
import Goldbach.Research.ShiftedGammaPrimeRails.ShiftedGammaPrimeRails

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ShiftedGammaPrimeRailsAndGoldbachBridge
variable {x k a b j : ℕ}

def roundCell (k x a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ a^2+k*b^2=x ∧ (k=1 → a < b)

def roundRoute (k x : ℕ) : Prop := (k=1 ∧ x%4 = 1) ∨ (k=3 ∧ x%12 = 7)

theorem round_affine_root (hp : x.Prime) (h3 : 3 < x) (hr : roundRoute k x) :
    ∃ j : ℕ, x ∣ j^2+k := by
  rcases hr with ⟨rfl,h⟩|⟨rfl,h⟩
  · have hd := (prime_dvd_gaussianGammaProd_iff hp h3 (le_refl _)).mpr h
    obtain ⟨j,_,hj⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hd
    exact ⟨j,hj⟩
  · have ht : x%3 = 1 := by rw [←Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 12),h]
    have hd := (prime_dvd_eisensteinGammaProd_iff hp h3 (le_refl _)).mpr ht
    obtain ⟨j,_,hj⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hd
    exact ⟨2*j+1,by rw [show (2*j+1)^2+3 = 4*(j^2+j+1) by ring]; exact dvd_mul_of_dvd_right hj _⟩

theorem round_compress (hp : x.Prime) (hj : x ∣ j^2+k) :
    ∃ u v : ℕ, 0 < u+v ∧ u^2 < x ∧ v^2 < x ∧ x ∣ u^2+k*v^2 := by
  obtain ⟨⟨u,v⟩,hv,hd⟩ := grid_compress hp (Nat.lt_succ_sqrt' x) j
  obtain ⟨hn,hm⟩ := mem_erase.mp hv
  have ht : (x:ℤ) ∣ (j:ℤ)^2+k := by exact_mod_cast hj
  have hh : (x:ℤ) ∣ u^2+k*v^2 := by
    rw [show u^2+(k:ℤ)*v^2 = (u-j*v)*(u+j*v)+(j^2+k)*v^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left ht _)
  refine ⟨u.natAbs,v.natAbs,?_,
    (Nat.pow_le_pow_left (norm_line_bound (mem_product.mp hm).1) 2).trans_lt (prime_root_strict hp),
    (Nat.pow_le_pow_left (norm_line_bound (mem_product.mp hm).2) 2).trans_lt (prime_root_strict hp),?_⟩
  · by_contra! h
    have ⟨h1,h2⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact hn (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
  · rw [←Int.natCast_dvd_natCast]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq] using hh

/-- The factor of three in the second case swaps the axes and returns
the same physical address. -/
theorem round_reduce (hr : roundRoute k x) (hn : ∀ t, t*t ≠ x)
    (hz : 0 < a+b) (ha : a^2 < x) (hb : b^2 < x) (hd : x ∣ a^2+k*b^2) :
    (roundCell k x a b ∨ (k=1 ∧ roundCell k x b a) ∨
      (k=3 ∧ ∃ c, a=3*c ∧ roundCell k x b c)) := by
  obtain ⟨m,hm⟩ := hd
  have hk : 1 ≤ k := by rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have h0 : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at hm
    rcases Nat.eq_zero_or_pos a with ha' | ha'
    · have hb' : 0 < b := by linarith
      exact (Nat.ne_of_gt (Nat.add_pos_right _ (Nat.mul_pos hk (pow_pos hb' 2)))) hm
    exact (Nat.ne_of_gt (Nat.add_pos_left (pow_pos ha' 2) _)) hm
  have ht := hn b
  have hq := hn a
  rw [←sq] at ht hq
  rcases hr with ⟨rfl,h⟩|⟨rfl,h⟩
  · have h1 : m = 1 := le_antisymm (le_of_not_gt fun h2 => by
      nlinarith [Nat.mul_le_mul_left x (show 2 ≤ m from h2)]) h0
    rw [h1,mul_one] at hm
    have hu : 0 < a := Nat.pos_of_ne_zero fun h => ht (by rw [h] at hm; nlinarith)
    have hv : 0 < b := Nat.pos_of_ne_zero fun h => hq (by rw [h] at hm; nlinarith)
    rcases lt_trichotomy a b with hl|hl|hl
    · exact Or.inl ⟨hu,hv,hm,fun _ => hl⟩
    · have he : 2 ∣ x := ⟨a^2,by rw [←hl] at hm; nlinarith⟩
      have ho : x%2 = 1 := by rw [← Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 4),h]
      rw [Nat.mod_eq_zero_of_dvd he] at ho
      contradiction
    exact Or.inr (Or.inl ⟨rfl,hv,hu,by nlinarith,fun _ => hl⟩)
  · have he : x%3 = 1 := by rw [←Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 12),h]
    have h4 : m < 4 := lt_of_not_ge fun h4 => by nlinarith [Nat.mul_le_mul_left x h4]
    have hx := congrArg (· % 3) hm
    rw [Nat.add_mod,Nat.mul_mod_right,Nat.mul_mod x,he,Nat.pow_mod] at hx
    have hv : 0 < b := Nat.pos_of_ne_zero fun h => by
      rw [h] at hm
      nlinarith [Nat.mul_le_mul_left x h0]
    interval_cases m
    · have hu : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h] at hx; norm_num at hx
      exact Or.inl ⟨hu,hv,by nlinarith,by norm_num⟩
    · have ht3 := Nat.mod_lt a (by norm_num : 0 < 3)
      interval_cases a%3 <;> norm_num at hx
    · have hd3 : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow
        (show 3 ∣ a^2 from (Nat.dvd_add_iff_left (dvd_mul_right 3 (b^2))).mpr
          (hm.symm ▸ dvd_mul_left _ _))
      obtain ⟨c,rfl⟩ := hd3
      have hq' : 0 < c := Nat.pos_of_ne_zero fun h => ht (by rw [h] at hm; nlinarith)
      exact Or.inr (Or.inr ⟨rfl,c,rfl,hv,hq',by nlinarith,by norm_num⟩)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
