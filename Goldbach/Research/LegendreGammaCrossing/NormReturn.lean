import Goldbach.Research.LegendreGammaCrossing.NormWindow
import Goldbach.Research.ShiftedGammaPrimeRails.ShiftedGammaPrimeRails

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset ShiftedGammaPrimeRailsAndGoldbachBridge
variable {p s c : ℕ} {a b : ℤ}

theorem norm_affine_index (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ b) (a : ℤ) :
    ∃ j : ℕ, j < p ∧ Int.ModEq p a (j*b) := by
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  let t := (b%p).toNat
  have hb : Int.ModEq p (t:ℤ) b := by
    rw [show (t:ℤ) = b%p from Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')]
    exact Int.emod_emod ..
  have hc : t.Coprime p := (hp.coprime_iff_not_dvd.mpr fun h =>
    hd (hb.dvd_iff.mp (Int.ofNat_dvd.mpr h))).symm
  obtain ⟨k,_,hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hp.one_lt
  have he : Int.ModEq p (b*k) 1 := by
    have hf : Nat.ModEq p (t*k) 1 := hi.trans (Nat.mod_eq_of_lt hp.one_lt).symm
    refine (hb.symm.mul_right _).trans ?_
    simpa only [Nat.cast_mul,Nat.cast_one] using Int.natCast_modEq_iff.mpr hf
  let j := (a*k%p).toNat
  have hj : Int.ModEq p (j:ℤ) (a*k) := by
    rw [show (j:ℤ) = a*k%p from Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')]
    exact Int.emod_emod ..
  refine ⟨j,(Int.toNat_lt (Int.emod_nonneg _ hp'.ne')).mpr (Int.emod_lt_of_pos _ hp'),?_⟩
  symm
  apply (hj.mul_right b).trans
  rw [show a*k*b = a*(b*k) by ring]
  simpa only [mul_one] using he.mul_left a

theorem norm_affine_return (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ b)
    (hh : (p:ℤ) ∣ normEntry c a b) : p ∣ affineRuler c (p-1) := by
  obtain ⟨j,hj,he⟩ := norm_affine_index hp hd a
  have hm := (he.pow 2).add (((he.mul_left c).mul_right b))
  have h := (hm.add_right (b^2)).dvd_iff.mp hh
  rw [show ((j:ℤ)*b)^2+c*(j*b)*b+b^2 = b^2*(j^2+c*j+1) by ring] at h
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at h
  have hb : ¬p ∣ b.natAbs^2 := fun hw => hd (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hw))
  have hu : p ∣ j^2+c*j+1 := by
    have hh' := (hp.dvd_mul.mp h).resolve_left hb
    rwa [show (j:ℤ)^2+c*j+1 = ((j^2+c*j+1:ℕ):ℤ) by push_cast; rfl,
      Int.natAbs_natCast] at hh'
  have h0 : 0 < j := Nat.pos_of_ne_zero fun hz => by
    subst j
    simp only [zero_pow (by norm_num : 2 ≠ 0),mul_zero,add_zero,zero_add] at hu
    exact hp.not_dvd_one hu
  exact hu.trans (dvd_prod_of_mem (fun i : ℕ => i^2+c*i+1)
    (mem_Icc.mpr ⟨h0,Nat.le_sub_one_of_lt hj⟩))

/-- Above the coordinate cutoff no common radial factor can explain a hit. -/
theorem norm_to_affine (hp : p.Prime) (hs : s < p) (h : p ∣ normRuler c s) :
    p ∣ affineRuler c (p-1) := by
  obtain ⟨⟨a,b⟩,hv,hd⟩ := (norm_hit hp).mp h
  obtain ⟨hn,hm⟩ := mem_erase.mp hv
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have hz (t : ℤ) (ht : t ∈ normLine s) (hdv : (p:ℤ) ∣ t) : t = 0 := by
    by_contra hh
    exact hs.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hh)
      (Int.natCast_dvd.mp hdv)).trans (norm_line_bound ht))
  refine norm_affine_return hp (a:=a) (b:=b) ?_ hd
  intro hdv
  have he := hz b hb hdv
  change (p:ℤ) ∣ normEntry c a b at hd
  simp only [normEntry,he,mul_zero,add_zero,zero_pow (by norm_num : 2 ≠ 0),
    Int.natCast_dvd,Int.natAbs_pow] at hd
  exact hn (Prod.ext (hz a ha (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hd))) he)

theorem norm_gaussian_iff (hp : p.Prime) (hp3 : 3 < p) (hs : s < p)
    (ht : p < (s+1)^2) : p ∣ normRuler 0 s ↔ p%4 = 1 := by
  rw [←prime_dvd_gaussianGammaProd_iff hp hp3 (show p/2 ≤ p-1 by
      apply Nat.le_sub_one_of_lt
      exact Nat.div_lt_self hp.pos (by norm_num)),←affine_gaussian]
  exact ⟨norm_to_affine hp hs,affine_to_norm hp ht⟩

theorem norm_eisenstein_iff (hp : p.Prime) (hp3 : 3 < p) (hs : s < p)
    (ht : p < (s+1)^2) : p ∣ normRuler 1 s ↔ p%3 = 1 := by
  rw [←prime_dvd_eisensteinGammaProd_iff hp hp3 (show p/2 ≤ p-1 by
      apply Nat.le_sub_one_of_lt
      exact Nat.div_lt_self hp.pos (by norm_num)),←affine_eisenstein]
  exact ⟨norm_to_affine hp hs,affine_to_norm hp ht⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
