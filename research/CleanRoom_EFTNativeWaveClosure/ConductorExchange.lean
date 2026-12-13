module

public import ConductorScaleBudget

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def sourceRayPairs (N : ℕ) :=
  (Finset.Icc 1 N).sigma (fun r => r.primeFactors.powerset)

def sourceRayImage (a : Sigma (fun _ : ℕ => Finset ℕ)) : Sigma (fun _ : ℕ => ℕ) := ⟨a.1/rayProduct a.2,rayProduct a.2⟩

theorem source_ray_injective (N : ℕ) :
    Set.InjOn sourceRayImage (sourceRayPairs N : Set (Sigma (fun _ : ℕ => Finset ℕ))) := by
  rintro ⟨r,s⟩ hs ⟨k,t⟩ ht h
  obtain ⟨hr,hs⟩ := Finset.mem_sigma.mp hs
  obtain ⟨hk,ht⟩ := Finset.mem_sigma.mp ht
  have ha := (Finset.mem_Icc.mp hr).1
  have hb := (Finset.mem_Icc.mp hk).1
  have hc : r/rayProduct s=k/rayProduct t := congrArg Sigma.fst h
  have hd : rayProduct s=rayProduct t := congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => x.2) h
  have he : r=k := by
    have hx := Nat.div_mul_cancel (ray_product_label ha hs).1
    have hy := Nat.div_mul_cancel (ray_product_label hb ht).1
    change r/rayProduct s*rayProduct s=r at hx
    rw [hc,hd] at hx
    exact hx.symm.trans hy
  subst k
  have hi : s=t := ray_quotient_inj ha hs ht hc
  rw [hi]

theorem source_ray_lands (N : ℕ) :
    (sourceRayPairs N).image sourceRayImage ⊆ (Finset.Icc 1 N).sigma (conductorGrid N) := by
  intro b hb
  obtain ⟨⟨r,s⟩,ha,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hr,hs⟩ := Finset.mem_sigma.mp ha
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hr
  obtain ⟨hd,hp,_,hi⟩ := ray_product_label h1 hs
  obtain ⟨hk,hu⟩ := Finset.mem_Icc.mp hi
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hk,hu.trans h2⟩,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp,(Nat.le_div_iff_mul_le hk).mpr ?_⟩,conductor_free_label hs⟩⟩
  exact (Nat.mul_div_cancel' hd).le.trans h2

theorem source_ray_price {N r : ℕ} (B : ℕ) (hr : r ∈ Finset.Icc 1 N) {s : Finset ℕ}
    (hs : s ∈ r.primeFactors.powerset) :
    taperedWeight N B r * (rayProduct s:ℚ)^2 ≤
      B*(1/(↑(r/rayProduct s):ℚ)*conductorCell N (r/rayProduct s) (rayProduct s)) := by
  obtain ⟨hd,hp,_,hi⟩ := ray_product_label (Finset.mem_Icc.mp hr).1 hs
  have hk : 0 < (↑(r/rayProduct s):ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  have hm : (↑(r/rayProduct s):ℚ)*rayProduct s=r := by exact_mod_cast Nat.div_mul_cancel hd
  have hh := (tapered_weight_bounds B hr).2
  unfold conductorCell
  rw [hm]
  field_simp
  rw [mul_assoc,mul_comm (rayProduct s:ℚ),hm]
  exact hh


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
