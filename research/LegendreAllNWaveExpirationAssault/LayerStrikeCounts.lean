import LayeredBank
import RulerPulsePromotion
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

theorem clear_between {j y z : ℕ} :
    j.Coprime (bandProduct (bankBetween y z)) ↔ (layerHits y z j).card = 0 := by
  rw [bandProduct,Nat.coprime_prod_right_iff,card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro h p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    exact (mem_between.mp hs).2.2.coprime_iff_not_dvd.mp (h p hs).symm he
  exact fun h p hp => ((mem_between.mp hp).2.2.coprime_iff_not_dvd.mpr
    fun he => h p (mem_filter.mpr ⟨hp,he⟩)).symm

theorem layer_advance {j y z d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) (hy : y ≤ z) :
    waveGate z d j = if (layerHits y z j).card = 0 then waveGate y d j else 0 := by
  rw [waveGate,waveGate,prefix_pulse_eq hj hd,prefix_pulse_eq hj hd,
    primorial_split hy]
  simp only [Nat.coprime_mul_iff_right,clear_between]
  by_cases h : (layerHits y z j).card = 0 <;> simp [h]

theorem keep_product_read {j y z d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) (hy : y ≤ z)
    (hc : d.Coprime (primorialUpTo z)) {S : Finset ℕ} (hs : S ⊆ bankBetween y z) :
    waveGate y (d*bandProduct S) j =
      if S ⊆ layerHits y z j then waveGate y d j else 0 := by
  have hh : d*bandProduct S ∣ j ↔ d ∣ j ∧ bandProduct S ∣ j :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right ..) h,dvd_trans (dvd_mul_left ..) h⟩,
      fun h => (band_product_coprime hs hy hc).1.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [waveGate,waveGate,prefix_pulse_eq hj (Nat.mul_pos hd (band_product_bounds hs).1),
    prefix_pulse_eq hj hd]
  simp only [hh,band_dvd hj hs]
  by_cases ht : S ⊆ layerHits y z j <;> simp [ht]

theorem layer_incidence {j y z d : ℕ} (hj : 1 ≤ j) (hd : 1 ≤ d) (hy : y ≤ z)
    (hc : d.Coprime (primorialUpTo z)) (k : ℕ) :
    (∑ S ∈ powersetCard k (bankBetween y z), waveGate y (d*bandProduct S) j) =
      ((layerHits y z j).card.choose k : ℤ)*waveGate y d j := by
  have ht := filter_subset (fun p => p ∣ j) (bankBetween y z)
  have hh : (powersetCard k (bankBetween y z)).filter (fun S => S ⊆ layerHits y z j) =
      powersetCard k (layerHits y z j) := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ht,h.2⟩,h.1⟩⟩
  have hu := sum_congr (s₁:=powersetCard k (bankBetween y z)) rfl fun S hs =>
    keep_product_read hj hd hy hc (mem_powersetCard.mp hs).1
  rw [hu,←sum_filter,hh,sum_const,card_powersetCard,nsmul_eq_mul]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
