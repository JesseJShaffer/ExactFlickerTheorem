module

public import QuadTranspose

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_newton_upper {h m : ℕ} (hm : 0 < m) (hu : m ≤ h) :
    cubeNewton h h m ≤ slotCenter h m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 1 with h1|h1
    · simp [h1,slotCenter,cubeNewton]
    let p := m.minFac
    let v := m/p
    have hp : p.Prime := Nat.minFac_prime h1
    have hv : p*v=m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hv0 : 0 < v := Nat.pos_of_mul_pos_left (hv.symm ▸ hm : 0<p*v)
    have hv1 : v < m := (show v<p*v by nlinarith [hp.one_lt]).trans_eq hv
    have hph : p ≤ h := (Nat.le_of_dvd hm (Nat.minFac_dvd m)).trans hu
    rw [← hv,cube_newton_mul hp.pos hv0,cube_newton_prime hp hph]
    exact (add_le_add le_rfl (ih v hv1 hv0 (hv1.le.trans hu))).trans
      (slot_center_product (hm.trans_le hu) hp.pos hv0)

theorem quad_newton_rows {h m : ℕ} (hm : 0 < m) (hu : m ≤ h) :
    ∑ d ∈ packedLabels h m,quadSingle h d ≤ slotH h := by
  let S := (packedLabels h m).filter (fun d => d.primeFactors.card=1)
  let T := (rungPrimes h).sigma (fun p => Finset.Icc 1 (m.factorization p))
  let e : ℕ → Σ _ : ℕ, ℕ := fun d => ⟨d.minFac,d.primeFactorsList.length⟩
  have hs (d : ℕ) (hd : d ∈ S) :
      d = d.minFac^d.primeFactorsList.length ∧ e d ∈ T := by
    obtain ⟨hd,hc⟩ := Finset.mem_filter.mp hd
    obtain ⟨hv,hm'⟩ := Finset.mem_filter.mp hd
    obtain ⟨hh,hb⟩ := Finset.mem_Icc.mp hv
    have hd' : d ≠ 1 := by intro he; simp [he] at hc
    have hp := Nat.minFac_prime hd'
    have hh' : 0 < d := hh
    have hf := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd d,hh'.ne'⟩
    have hz : d = d.minFac^d.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hh'.ne' (fun hpr hdv =>
        Finset.card_le_one.mp hc.le _ (Nat.mem_primeFactors.mpr ⟨hpr,hdv,hh'.ne'⟩) _ hf)
    have ht := List.toFinset_card_le d.primeFactorsList
    rw [Nat.toFinset_factors,hc] at ht
    exact ⟨hz,Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp.pos,(Nat.minFac_le hh).trans hb⟩,hp⟩,Finset.mem_Icc.mpr
      ⟨ht,(hp.pow_dvd_iff_le_factorization hm.ne').mp (hz.symm.dvd.trans hm')⟩⟩⟩
  have hj : Set.InjOn e (S:Set ℕ) := by
    intro d hd v hv he
    exact (hs d hd).1.trans ((congrArg (fun z : Σ _ : ℕ, ℕ => z.1^z.2) he).trans
      (hs v hv).1.symm)
  have ht : ∑ z ∈ T,slotCenter h z.1 = cubeNewton h h m := by
    rw [Finset.sum_sigma]
    simp [cubeNewton,Nat.card_Icc]
  unfold quadSingle
  rw [← Finset.sum_filter]
  refine le_trans ?_ ((quad_newton_upper hm hu).trans
    ((cube_center_H (hm.trans_le hu) hm).trans (slotH_mono hu)))
  rw [← ht]
  apply Finset.sum_le_sum_of_injOn e hj
  · intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    exact (hs d hd).2
  · exact fun _ _ => le_rfl
  exact fun _ hz _ => slot_center_nonneg _ (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).1).2.pos


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
