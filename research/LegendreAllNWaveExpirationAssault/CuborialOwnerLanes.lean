import RulerHeadFit
import EarlierPowerBitmap
import BitmapTurnPressure
import BandTransferScale
import ExteriorGrid
import ChargedColumns
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import FlickerWaveform.PrefixCoset_Definition
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open FlickerWaveform.PrefixCoset_Definition

theorem shift_slot_preserved {W d : ℕ} (hd : W ∣ d) (x : ℕ) :
    (x+d)%W = x%W ∧ (x+d).gcd W = x.gcd W := by
  obtain ⟨k,rfl⟩ := hd
  rw [mul_comm W k,gcd_add_mul_self,Nat.add_mul_mod_self_right]
  simp

theorem priced_slot_unit {N n p : ℕ} (hn : genPrimeAt n ≤ N) (hp : exteriorWeight N p ≠ 0) :
    p.Coprime (genPrimorial n) := by
  have hs : p ∈ oldExterior N := by
    by_contra h
    exact hp (by rw [exteriorWeight,ite_eq_right h])
  obtain ⟨he,_,h⟩ := exterior_source hs
  exact h.coprime_iff_not_dvd.mpr (mt ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 p h).mp
    (hn.trans_lt he).not_ge)

theorem owner_change_locked {N n d p : ℕ} (hn : genPrimeAt n ≤ N)
    (hd : (genPrimorial n)^3 ∣ d) (he : exteriorWeight N (p+d) ≠ exteriorWeight N p) :
    p.Coprime (genPrimorial n) ∧ (p+d).Coprime (genPrimorial n) ∧
    ∀ j, (p+d)*j%(genPrimorial n)^3 = p*j%(genPrimorial n)^3 ∧
      staticClean (genPrimorial n) ((p+d)*j) = staticClean (genPrimorial n) (p*j) := by
  have hd1 : genPrimorial n ∣ d := (dvd_pow_self _ (by norm_num : 3 ≠ 0)).trans hd
  have h1 : p.Coprime (genPrimorial n) := by
    by_cases hp : exteriorWeight N p = 0
    · rw [hp] at he
      have hu := priced_slot_unit hn he
      rwa [Nat.Coprime,(shift_slot_preserved hd1 p).2] at hu
    exact priced_slot_unit hn hp
  refine ⟨h1,by rwa [Nat.Coprime,(shift_slot_preserved hd1 p).2],?_⟩
  intro j
  have hd2 := (Nat.pow_dvd_pow (genPrimorial n) (by norm_num : 2 ≤ 3)).trans hd
  rw [add_mul,staticClean,staticClean,
    (shift_slot_preserved (dvd_mul_of_dvd_left hd j) _).1,
    (shift_slot_preserved (dvd_mul_of_dvd_left hd2 j) _).1]
  exact ⟨rfl,rfl⟩

theorem square_cube_same {n d : ℕ} (hd : (genPrimorial n)^3 ∣ d)
    (x j : ℕ) {q : ℕ} (hq : q ∣ genPrimorial n) :
    (q^2 ∣ (x+d)*j ↔ q^2 ∣ x*j) ∧ (q^3 ∣ (x+d)*j ↔ q^3 ∣ x*j) := by
  have hd2 := (Nat.pow_dvd_pow (genPrimorial n) (by norm_num : 2 ≤ 3)).trans hd
  rw [add_mul,(native_bitmap hq _).1,(native_bitmap hq _).2,
    (shift_slot_preserved (dvd_mul_of_dvd_left hd2 j) _).1,
    (shift_slot_preserved (dvd_mul_of_dvd_left hd j) _).1]
  exact ⟨(native_bitmap hq _).1.symm,(native_bitmap hq _).2.symm⟩

theorem return_on_cuborial {N n : ℕ} (hl : 3072 ≤ Nat.log 2 N) (hh : genPrimeAt n ≤ sharedHead N) :
    ∃ u d, isReturn N (turnScale N) ((genPrimorial n)^3) u d ∧
      ∀ i ∈ turnDomain N (turnScale N) ((genPrimorial n)^3),
        0 < d i ∧ (genPrimorial n)^3 ∣ d i ∧
        ∀ p, exteriorWeight N (p+d i) ≠ exteriorWeight N p →
          p.Coprime (genPrimorial n) ∧ (p+d i).Coprime (genPrimorial n) := by
  have hp : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le _)
  obtain ⟨u,d,hr⟩ := return_available (by linarith : 1020 ≤ Nat.log 2 N)
    (pow_pos hp _) (cuborial_fit hl hh)
  have hn := hh.trans ((Nat.div_le_self _ _).trans (Nat.log_le_self 2 N))
  refine ⟨u,d,hr,?_⟩
  intro i hi
  have hd := (hr i hi).2.2
  refine ⟨hd.2.1,hd.1,?_⟩
  intro p he
  have hc := owner_change_locked hn hd.1 he
  exact ⟨hc.1,hc.2.1⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
