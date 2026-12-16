import Goldbach.Research.LegendreConicPairs.OppositeShears

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
variable {x a b m n : ℕ} {u v k w : ℤ}

def shearChoice (a b m n : ℕ) (u v : ℤ) : Prop :=
  acrossShears a b m n u v ∨ acrossShears a b n m u v

theorem across_flip (h : acrossShears a b m n u v) :
    acrossShears a b n m u (-v) := by
  simpa only [acrossShears,mul_neg,sub_neg_eq_add,←sub_eq_add_neg] using And.symm h

theorem shear_magnitudes (h : acrossShears a b m n u v) :
    shearChoice a b m n u.natAbs v.natAbs := by
  have f : acrossShears a b m n (-u) (-v) := by
    constructor
    · convert dvd_neg.mpr h.1 using 1; ring
    convert dvd_neg.mpr h.2 using 1; ring
  rw [Int.natCast_natAbs,Int.natCast_natAbs]
  rcases abs_choice u with h1|h1 <;> rcases abs_choice v with h2|h2 <;> rw [h1,h2]
  · exact Or.inl h
  · exact Or.inr (across_flip h)
  · exact Or.inr (by simpa only [neg_neg] using across_flip f)
  exact Or.inl f

theorem across_cancel (hm : m ∣ x) (hc : x.Coprime a)
    (hd : (m:ℤ) ∣ a*w) : (m:ℤ) ∣ w := by
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
  exact Int.natCast_dvd.mpr ((hc.of_dvd_left hm).dvd_of_dvd_mul_left hd)

/-- Interchange the axes after stripping the signed coefficient. -/
theorem across_interchange (ha : (x:ℤ) ∣ (a:ℤ)^2+k*b^2)
    (hf : x=m*n) (hc : x.Coprime a) (h : acrossShears a b m n (k*u) v) :
    acrossShears a b n m v u := by
  have hl : m ∣ x := ⟨n,hf⟩
  have hr : n ∣ x := ⟨m,hf.trans (mul_comm ..)⟩
  constructor
  · apply across_cancel hr hc
    have ht := (Int.ofNat_dvd.mpr hr).trans ha
    convert dvd_sub (dvd_mul_of_dvd_left h.2 (b:ℤ)) (dvd_mul_of_dvd_left ht u) using 1
    ring
  apply across_cancel hl hc
  have ht := (Int.ofNat_dvd.mpr hl).trans ha
  convert dvd_sub (dvd_mul_of_dvd_left ht u) (dvd_mul_of_dvd_left h.1 (b:ℤ)) using 1
  ring

theorem choice_interchange (ha : (x:ℤ) ∣ (a:ℤ)^2+k*b^2)
    (hf : x=m*n) (hc : x.Coprime a) (h : shearChoice a b m n (k*u) v) :
    shearChoice a b m n v u :=
  h.elim (fun h1 => Or.inr (across_interchange ha hf hc h1))
    (fun h1 => Or.inl (across_interchange ha (hf.trans (mul_comm ..)) hc h1))

theorem across_reflect (ha : (x:ℤ) ∣ (a:ℤ)^2-3*b^2)
    (hf : x=m*n) (hc : x.Coprime b) (h : acrossShears a b m n u v) :
    acrossShears a b n m (3*v-2*u) (2*v-u) := by
  have hl : m ∣ x := ⟨n,hf⟩
  have hr : n ∣ x := ⟨m,hf.trans (mul_comm ..)⟩
  constructor
  · apply across_cancel hr hc
    have ht := (Int.ofNat_dvd.mpr hr).trans ha
    convert dvd_sub (dvd_mul_of_dvd_left h.2 ((a:ℤ)-2*b)) (dvd_mul_of_dvd_left ht v) using 1
    ring
  apply across_cancel hl hc
  have ht := (Int.ofNat_dvd.mpr hl).trans ha
  convert dvd_sub (dvd_mul_of_dvd_left h.1 (-(a:ℤ)-2*b)) (dvd_mul_of_dvd_left ht v) using 1
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
