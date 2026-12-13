module

public import VaughanFactorAxes
public import Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge

/-- Only labels on the pronic itself can recur across both arms. -/
def pronicLateLabels (T Y : ℕ) : Finset ℕ :=
  T.primeFactors.filter (fun p => Y < p)

theorem pronic_late_label_count {T Y k : ℕ} (hT : 0 < T) (hk : T < (Y+1)^k) :
    (pronicLateLabels T Y).card < k := by
  let S := pronicLateLabels T Y
  have hsub : S ⊆ T.primeFactors := Finset.filter_subset _ _
  have hd : (∏ p ∈ S, p) ∣ T := (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans
    (Nat.prod_primeFactors_dvd T)
  have hl : (Y + 1) ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2
  by_contra! h
  exact hk.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos Y) h).trans
    (hl.trans (Nat.le_of_dvd hT hd)))

/-- Radii with a late odd common label. The two boundary addresses are
not in the reflected arms. -/
def sharedLateRadii (T R Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun r => ∃ p ∈ T.primeFactors,
    Y < p ∧ p.Coprime 2 ∧ p ∣ T-r ∧ p ∣ T+r)

/-- Turn a double strike at a radius into a physical index in its shorter
quotient chart. This is a finite bound on the exceptional mirrored union. -/
theorem pronic_shared_label_cut {T R Y k : ℕ} (hT : 0 < T) (hr : R ≤ T)
    (hk : T < (Y+1)^k) :
    (sharedLateRadii T R Y).card ≤ (k-1) * (R / (Y+1)) := by
  let S := pronicLateLabels T Y
  let J := Finset.Icc 1 (R / (Y + 1))
  have hsub : sharedLateRadii T R Y ⊆
      (S ×ˢ J).image (fun v => v.1 * v.2) := by
    intro r hm
    obtain ⟨hr', p, hp, hy, hcop, hl, hu⟩ := Finset.mem_filter.mp hm
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr'
    have hd : p ∣ r := by
      have hc := pronic_reflection_collision_odd_iff_int (T : ℤ) (r : ℤ) 1 hcop
      rw [pow_one, ← Nat.cast_sub (hr2.trans hr), ← Nat.cast_add] at hc
      exact Int.natCast_dvd_natCast.mp (hc.mp
        ⟨Int.natCast_dvd_natCast.mpr hl, Int.natCast_dvd_natCast.mpr hu⟩).2
    obtain ⟨j, hj⟩ := hd
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (by
      intro hz
      rw [hj, hz, mul_zero] at hr1
      exact Nat.not_succ_le_zero _ hr1)
    have hj2 : j ≤ R / (Y+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right j hy).trans (hj ▸ hr2))
    exact Finset.mem_image.mpr ⟨(p,j), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp, hy⟩, Finset.mem_Icc.mpr ⟨hj1, hj2⟩⟩, hj.symm⟩
  have hsize : S.card ≤ k-1 := by
    have h : S.card < k := pronic_late_label_count hT hk
    exact Nat.le_sub_one_of_lt h
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, show J.card = R / (Y+1) by simp [J]]
  exact Nat.mul_le_mul_right _ hsize

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
