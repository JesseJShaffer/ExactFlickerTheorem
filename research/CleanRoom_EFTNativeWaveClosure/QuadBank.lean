module

public import QuadVisible

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def quadGate (N q : ℕ) : ℕ := N/(64*q)
def quadCover (N : ℕ) : ℕ := N/(64*2^128)

def quadPaidCell (N q x : ℕ) : ℚ :=
  let h := quadGate N q
  slotBond N q 1/((q:ℚ)*(slotG h 1)^2)*quadMirror h q x

def quadPaidBank (N Q x : ℕ) : ℚ := ∑ q ∈ rungPrimes Q,quadPaidCell N q x
def quadBalance (N Q x : ℕ) : ℚ :=
  taperedDebit N N.factorial x - (N.factorial:ℚ)*N*quadPaidBank N Q x

theorem quad_gate_size (N q : ℕ) : 64*(q*quadGate N q) ≤ N := by
  rw [← mul_assoc]
  exact Nat.mul_div_le _ _

theorem quad_cover_range (N : ℕ) : 2*quadCover N ≤ N :=
  (Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 64*(2:ℕ)^128)).trans (Nat.mul_div_le _ _)

theorem quad_cover_gate {N q : ℕ} (hq : 0 < q) (hh : q ≤ quadCover N) :
    2^128 ≤ quadGate N q := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (show 0<64 by norm_num) hq)).mpr
  rw [show 2^128*(64*q)=64*2^128*q by ac_rfl]
  exact (Nat.mul_le_mul_left _ hh).trans (Nat.mul_div_le _ _)

theorem quad_mirror_height {h : ℕ} (hh : 2^128 ≤ h) : 63 ≤ slotH h-1 := by
  have hh' : 0 < h := lt_of_lt_of_le (by norm_num) hh
  have he := (cube_center_octaves hh' 128).trans (slotH_mono hh)
  norm_num at he
  linarith only [he,(cube_octave_range hh').1]

theorem quad_paid_bill {N Q : ℕ} (hn : 0<N) (hh : Q ≤ quadCover N) (L : ℕ) :
    phaseTriangle L N (quadPaidBank N Q) ≤ 0 := by
  have he : phaseTriangle L N (quadPaidBank N Q) =
      ∑ q ∈ rungPrimes Q,phaseTriangle L N (quadPaidCell N q) := by
    unfold quadPaidBank
    simpa only [one_mul] using
      (triangle_exchange L N (rungPrimes Q) (fun _ => 1) (quadPaidCell N))
  rw [he]
  refine Finset.sum_nonpos fun q hq => ?_
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hq
  have ht := quad_cover_gate hb.pos ((Finset.mem_Icc.mp ha).2.trans hh)
  have hv := quad_mirror_bill ((show 16 ≤ (2:ℕ)^128 by norm_num).trans ht) hb.pos
    (quad_gate_size N q) (quad_mirror_height ht) L
  have hw : phaseTriangle L N (quadPaidCell N q) =
      slotBond N q 1/((q:ℚ)*(slotG (quadGate N q) 1)^2)*phaseTriangle L N
        (quadMirror (quadGate N q) q) := by simp only [phaseTriangle,quadPaidCell,Finset.mul_sum]
  rw [hw]
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (dual_bond_pos hn hb.pos (by norm_num)) (by positivity)) hv

theorem quad_paid_floor {N Q : ℕ} (hn : 4000 ≤ N) (hh : Q ≤ quadCover N) :
    966/1000 * (N.factorial:ℚ)*(N:ℚ)^3 - phaseTriangle (N*N) N (quadBalance N Q) <
      taperedMass N N.factorial * phaseTriangle (N*N) N (fun x => if x.Prime then 1 else 0) := by
  have he : phaseTriangle (N*N) N (quadBalance N Q) =
      phaseTriangle (N*N) N (taperedDebit N N.factorial) -
        (N.factorial:ℚ)*N*phaseTriangle (N*N) N (quadPaidBank N Q) := by
    simp only [phaseTriangle,quadBalance,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [he]
  have hp := mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ)≤ (N.factorial:ℚ)*N by positivity)
    (quad_paid_bill (by linarith) hh (N*N))
  linarith only [hp,conductor_shell_floor hn (Nat.factorial_pos N)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
