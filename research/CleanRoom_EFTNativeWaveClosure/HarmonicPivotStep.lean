module

public import HarmonicBowError

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def slotBond (N q d : ℕ) : ℚ := slotG N d - slotG N (q*d)

def slotCenter (N q : ℕ) : ℚ := slotH (q*N*N) - slotH (N*N)

theorem slot_bond_mono {a b q d : ℕ} (ha : 0 < a) (hq : 0 < q) (hd : 0 < d)
    (hle : a ≤ b) : slotBond a q d ≤ slotBond b q d := by
  induction b, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    have hp := ha.trans_le ht
    have hu : t/(q*d)*(q*d) ≤ t/d*d := by
      rw [mul_comm q d,← Nat.div_div_eq_div_mul, mul_comm d q, ← mul_assoc]
      exact Nat.mul_le_mul_right d (Nat.div_mul_le_self (t/d) q)
    have hv : (↑(t/(q*d)):ℚ)*↑(q*d) ≤ (↑(t/d):ℚ)*d := by exact_mod_cast hu
    apply ih.trans
    unfold slotBond
    have hh : slotG (t+1) (q*d)-slotG t (q*d) ≤ slotG (t+1) d-slotG t d := by
      rw [slotG_step hp (Nat.mul_pos hq hd),slotG_step hp hd]
      exact div_le_div_of_nonneg_right hv (by positivity)
    linarith only [hh]

/-- Both sides keep the same scale, even when the longer label misses. -/
theorem slot_bond_stride {N q d r : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hd : 0 < d) (hr : 0 < r) :
    slotBond N q (r*d) ≤ slotBond N q d := by
  have h := slot_bond_mono (d:=r*d) hn hq (Nat.mul_pos hr hd)
    (Nat.le_mul_of_pos_left N hr)
  unfold slotBond at *
  rw [slotG_scale N d hr,mul_left_comm q r,slotG_scale N (q*d) hr] at h
  rw [mul_left_comm q r]
  exact h

theorem slot_bond_off {N q d : ℕ} (hq : 0 < q) (h : N < d) :
    slotBond N q d = 0 := by
  rw [slotBond,slotG_off h,slotG_off (h.trans_le (Nat.le_mul_of_pos_left d hq)),sub_self]

theorem slot_center_error {N q d : ℕ} (hn : 0 < N) (hq : 0 < q) :
    slotCenter N q - slotBond N q d =
      gridRemainder (q*d*N) (q*N*N) - gridRemainder (q*d*N) (N*N) := by
  have h1 : slotG (q*N*N) (q*d*N) = slotG N d := by
    rw [show q*d*N=q*N*d by ac_rfl,slotG_scale N d (Nat.mul_pos hq hn)]
  have h2 : slotG (N*N) (q*d*N) = slotG N (q*d) := by
    rw [mul_comm (q*d),slotG_scale N (q*d) hn]
  unfold slotCenter slotBond gridRemainder
  rw [h1,h2]
  ring

theorem slot_center_range {N q d : ℕ} (hn : 0 < N) (hq : 0 < q) (hd : 0 < d)
    (h : q*d ≤ N) :
    0 ≤ slotCenter N q - slotBond N q d ∧
    slotCenter N q - slotBond N q d ≤ 1/2 ∧
    slotCenter N q - slotBond N q d ≤ ((q:ℚ)-1)*d/N := by
  rw [slot_center_error hn hq]
  have hm := Nat.mul_pos (Nat.mul_pos hq hd) hn
  have hu := Nat.mul_pos hn hn
  have h1 := Nat.mul_le_mul_right N h
  have h2 := Nat.mul_le_mul_right N (Nat.le_mul_of_pos_left N hq)
  have hs := (grid_remainder_range hm (h1.trans h2)).2
  have ht := (grid_remainder_range hm h1).1
  have hp : (↑(q*d*N):ℚ) / ↑(q*N*N) ≥ 0 := by positivity
  refine ⟨sub_nonneg.mpr (grid_remainder_mono hm hu h2),
    by linarith only [hs,ht,hp],(grid_remainder_span hm hu h2).trans ?_⟩
  simp only [Nat.cast_mul]
  field_simp
  linarith

theorem slot_shell_variation {N x : ℕ} (hn : 0 < N) (hl : N*N ≤ x)
    (hu : x < (N+1)*(N+1)) :
    0 ≤ slotH x - slotH (N*N) ∧ slotH x - slotH (N*N) ≤ 2/(N:ℚ) := by
  have hg {m : ℕ} (hm : N*N ≤ m) :
      0 ≤ slotH m - slotH (N*N) ∧
      slotH m - slotH (N*N) ≤ ((m:ℚ)-↑(N*N))/↑(N*N) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have hh : (↑(N*N):ℚ) ≤ (t:ℚ)+1 := by exact_mod_cast Nat.le_succ_of_le ht
      have hv : 1/((t:ℚ)+1) ≤ 1/(↑(N*N):ℚ) :=
        one_div_le_one_div_of_le (by positivity) hh
      rw [slotH_step,Nat.cast_add,Nat.cast_one,add_sub_right_comm (t:ℚ),
        add_div,add_sub_right_comm]
      exact ⟨add_nonneg ih.1 (by positivity),add_le_add ih.2 hv⟩
  refine ⟨(hg hl).1,(hg hl).2.trans ?_⟩
  have hh : x ≤ N*N+2*N := by linarith
  have he : (x:ℚ) ≤ N*(N:ℚ)+2*N := by exact_mod_cast hh
  rw [Nat.cast_mul]
  field_simp
  linarith


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
