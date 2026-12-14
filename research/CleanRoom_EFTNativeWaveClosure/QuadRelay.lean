module

public import QuadReset

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def quadMissing (N p : ℕ) : ℚ :=
  let h := quadGate N p
  slotBond N p 1 * (1-quadSignal h {p}/(slotG h 1)^2)

def quadRelayCell (N Q p x : ℕ) : ℚ :=
  if p ≤ Q then quadPaidCell N p x +
      (if p ≤ quadGate N p then quadMissing N p * quadReset (p*p) 2 x else 0)
    else slotBond N p 1 * quadReset p 4 x

def quadRelayBank (N Q A x : ℕ) := ∑ p ∈ rungPrimes A,quadRelayCell N Q p x

def quadRelayRest (N Q A x : ℕ) :=
  taperedDebit N N.factorial x - (N.factorial:ℚ)*N*quadRelayBank N Q A x

theorem quad_missing_pos {N p : ℕ} (hn : 0<N) (hp : p.Prime) (he : p ≤ quadCover N) :
    0 ≤ quadMissing N p := by
  let h := quadGate N p
  have hv := quad_gate_pos hp.pos he
  have hh := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)^128) (quad_cover_gate hp.pos he)
  have hu := dual_bond_pos hh hp.pos (show 0<1 by norm_num)
  have ht : quadSignal h {p} ≤ (slotG h 1)^2 := by
    rw [quadSignal,quadRead,shadow_divisor_weight_single_hit,shadow_divisor_weight_single_hit,
      Finset.sum_singleton]
    rw [slotBond,mul_one] at hu ⊢
    change 0 ≤ slotG h 1-slotG h p at hu
    linarith only [hu,mul_nonneg (dual_G_pos (N:=h) hp.pos) hu,
      mul_nonneg (dual_G_pos (N:=h) hp.pos) (dual_G_pos (N:=h) (show 0<1 by norm_num))]
  exact mul_nonneg (dual_bond_pos hn hp.pos (show 0<1 by norm_num))
    (sub_nonneg.mpr ((div_le_one (pow_pos hv 2)).mpr ht))

theorem quad_relay_cost {N Q p : ℕ} (hn : 0<N) (hp : p.Prime) (he : Q ≤ quadCover N)
    (hb : 64*p ≤ N) (L : ℕ) : phaseTriangle L N (quadRelayCell N Q p) ≤ 0 := by
  by_cases h : p ≤ Q
  · have ha : phaseTriangle L N (quadPaidCell N p) ≤ 0 := by
      have ht := quad_cover_gate hp.pos (h.trans he)
      have hv := quad_mirror_bill ((show 16 ≤ (2:ℕ)^128 by norm_num).trans ht) hp.pos
        (quad_gate_size N p) (quad_mirror_height ht) L
      have hu : phaseTriangle L N (quadPaidCell N p) =
          slotBond N p 1/((p:ℚ)*(slotG (quadGate N p) 1)^2)*
          phaseTriangle L N (quadMirror (quadGate N p) p) := by
        simp only [phaseTriangle,quadPaidCell,Finset.mul_sum]
      rw [hu]
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (dual_bond_pos hn hp.pos (by norm_num)) (by positivity)) hv
    by_cases hh : p ≤ quadGate N p
    · have hs := (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left p hh)).trans (quad_gate_size N p)
      have hr := mul_nonpos_of_nonneg_of_nonpos (quad_missing_pos hn hp (h.trans he))
        (quad_reset_bill (Nat.mul_pos hp.pos hp.pos) (show 0<2 by norm_num)
          (by norm_num) hs L)
      simpa only [phaseTriangle,quadRelayCell,ite_eq_left h,ite_eq_left hh,
        Finset.sum_add_distrib,Finset.mul_sum] using add_nonpos ha hr
    simpa only [phaseTriangle,quadRelayCell,ite_eq_left h,ite_eq_right hh,add_zero] using ha
  have hr := mul_nonpos_of_nonneg_of_nonpos (dual_bond_pos hn hp.pos (show 0<1 by norm_num))
    (quad_reset_bill hp.pos (show 0<4 by norm_num) le_rfl hb L)
  simpa only [phaseTriangle,quadRelayCell,ite_eq_right h,Finset.mul_sum] using hr


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
