import ShiftedCrestBudget
import VerticalAreaBound
import SquareRayCharges
import StrikeQuotientRows
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
import ExactSpecies.SignedRSC_CarrierBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
open ExactSpecies.SignedRSC_CarrierBridge

def referenceLine (N J d : ℕ) : ℤ :=
  ∑ i ∈ range J, b_pulse_z (i+1) d * rimArea N (i+1)

theorem reference_full {d : ℕ} (hd : 1 ≤ d) (N J : ℕ) :
    referenceLine N J d = ∑ i ∈ range (J/d), rimArea N (d*(i+1)) := by
  have he : (∑ i ∈ range J, b_pulse_z (i+1) d * rimArea N (i+1)) =
      ∑ j ∈ powerStrikeInterval 0 J d, rimArea N j := by
    rw [powerStrikeInterval,sum_filter]
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · exact fun i hi => mem_Ioc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
    · intro j hj
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (mem_Ioc.mp hj).1.ne'
      exact ⟨i,mem_range.mpr (mem_Ioc.mp hj).2,rfl⟩
    intro i _
    split_ifs with hi
    · rw [(b_pulse_z_eq_one_iff_dvd (Nat.succ_pos _) hd).mpr hi,one_mul]
    rw [(b_pulse_z_eq_zero_iff_not_dvd (Nat.succ_pos _) hd).mpr hi,zero_mul]
  rw [referenceLine,he,strike_quotient_rows hd,Nat.zero_div,Nat.sub_zero]
  exact sum_congr rfl fun i _ => by rw [zero_add,add_comm 1 i,mul_comm (i+1)]

theorem reference_pulse_step {d j : ℕ} (_hd : 1 ≤ d) (hj : 1 ≤ j) :
    b_pulse_z j 1 - d*b_pulse_z j d = (j%d:ℕ) - (((j-1)%d:ℕ):ℤ) := by
  rw [(b_pulse_z_eq_one_iff_dvd hj (le_refl 1)).mpr (one_dvd _)]
  have hv : b_pulse_z j d = ((j/d:ℕ):ℤ) - (( (j-1)/d:ℕ):ℤ) := by
    simp [b_pulse_z,Int.natCast_ediv,Nat.cast_sub hj]
  rw [hv]
  have ha : (d:ℤ)*(j/d:ℕ)+(j%d:ℕ) = j := by exact_mod_cast Nat.div_add_mod j d
  have hb : (d:ℤ)*((j-1)/d:ℕ)+((j-1)%d:ℕ)+1 = j := by
    exact_mod_cast (by rw [Nat.div_add_mod,Nat.sub_add_cancel hj] :
      d*((j-1)/d)+(j-1)%d+1=j)
  linarith only [ha,hb]

theorem reference_tail {N J d T : ℕ} (hd : 1 ≤ d) (ht : d ≤ T)
    (hn : 16*T^33 ≤ N) (hj : J ≤ N) (hh : N ≤ T*(J+1)) :
    (T:ℤ) * |(referenceLine N N 1-d*referenceLine N N d) -
      (referenceLine N J 1-d*referenceLine N J d)| ≤ 30*(d:ℤ)*N^2 := by
  let c := fun j : ℕ => (((j+d-1)%d:ℕ):ℤ)
  let g := fun j : ℕ => (b_pulse_z (j+1) 1 - d*b_pulse_z (j+1) d)*rimArea N (j+1)
  have hc : ∀ i, c (i+d) = c i := by
    intro i
    have hp : 1 ≤ i+d := hd.trans (Nat.le_add_left ..)
    have he : i+d+d-1=i+d-1+d := by
      rw [Nat.add_sub_assoc hd]
      linarith only [Nat.sub_add_cancel hp,Nat.sub_add_cancel hd]
    simp only [c,he,Nat.add_mod_right]
  have hw (x : ℕ) : referenceLine N x 1-d*referenceLine N x d = ∑ i ∈ range x, g i := by
    simp only [referenceLine,g,mul_sum,←sum_sub_distrib,mul_assoc,sub_mul]
  have he : (∑ i ∈ range N, g i)-(∑ i ∈ range J, g i) = crestChunk c N (J+1) (N-J) := by
    conv_lhs => arg 1;arg 1;rw [←Nat.add_sub_of_le hj]
    rw [sum_range_add,add_sub_cancel_left,crestChunk]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [g,c]
    rw [reference_pulse_step hd (Nat.succ_pos _),show J+1+i=J+i+1 by ring]
    have ha (j : ℕ) : (j+1+d-1)%d=j%d := by
      rw [add_right_comm,Nat.add_sub_cancel,Nat.add_mod_right]
    simp only [ha,Nat.succ_sub_one]
  rw [hw,hw,he]
  refine vertical_area_bound (c:=c) hc ?_ hd ht hn (Nat.succ_pos _) hh
    (by linarith only [Nat.sub_add_cancel hj])
  intro i
  simp only [c,abs_of_nonneg (Int.natCast_nonneg _)]
  exact Int.ofNat_le.mpr (Nat.mod_lt _ hd).le

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
