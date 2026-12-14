module

public import QuadGate

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_signal_one {h r : ℕ} (hr : r.Prime) (hh : r ≤ h) :
    0 ≤ quadSignal h {r} ∧ (r:ℚ)*(slotG h 1)^2 ≤ 64*h*quadSignal h {r} := by
  have hh' := hr.pos.trans_le hh
  let a := slotBond h r 1
  let g := slotG h r
  have he : slotG h 1 = a+g := by simp [a,g,slotBond]
  have ha : 1/2 ≤ a := by
    refine le_trans ?_ (matched_origin hr.pos hh)
    have h2 : (2:ℚ) ≤ r := by exact_mod_cast hr.two_le
    have hp := hr.pos
    rw [le_div_iff₀ (by positivity : (0:ℚ)<r)]
    linarith only [h2]
  have hb : quadSignal h {r} = a^2-a/3 := by
    rw [quadSignal,quadRead,shadow_divisor_weight_single_hit,
      shadow_divisor_weight_single_hit,Finset.sum_singleton,he]
    change 2*(a+g)*(a+g-g) - ((a+g)^2-g^2)-1/3*a = _
    ring
  have h1 : a^2 ≤ 3*quadSignal h {r} := by
    rw [hb]
    linarith only [mul_nonneg (by linarith only [ha] : 0 ≤ a)
      (by linarith only [ha] : 0 ≤ 2*a-1)]
  have h2 : 1 ≤ 4*a^2 := by linarith only [pow_le_pow_left₀ (by norm_num) ha 2]
  have h3 : (r:ℚ)*g^2 ≤ 2*h := by
    have hu := (pow_le_pow_left₀ (dual_G_pos (N:=h) hr.pos)
      (show slotG h r ≤ slotH (h/r) from sub_le_self _ (by positivity)) 2).trans
        (quad_harmonic _).2
    have hv : (r:ℚ)*↑(h/r) ≤ h := by exact_mod_cast Nat.mul_div_le h r
    unfold g
    linarith only [hv,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℚ) r)]
  have h4 : (r:ℚ)*(slotG h 1)^2 ≤ 18*h*a^2 := by
    rw [he]
    linarith only [h3,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℚ) h),
      mul_le_mul_of_nonneg_right (show (r:ℚ) ≤ h by exact_mod_cast hh) (sq_nonneg a),
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) r) (sq_nonneg (a-g))]
  have hp : 0 ≤ quadSignal h {r} := by linarith only [sq_nonneg a,h1]
  refine ⟨hp,?_⟩
  linarith only [h4,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℚ) h),
    mul_nonneg (Nat.cast_nonneg (α:=ℚ) h) hp]

theorem quad_one_visible {N q x : ℕ} (hx : 0<x) (hq : q.Prime) (he : q ≤ quadCover N)
    (hd : q ∣ x) {r : ℕ} (h1 : quadVisible (quadGate N q) (x/q) = {r}) :
    0 ≤ quadPaidCell N q x ∧ ((q:ℚ)-1)*r/N ≤ quadPaidCell N q x := by
  let h := quadGate N q
  have hv := quad_gate_pos hq.pos he
  have hx' := quad_at_hit hq.pos hx he hd
  have hr : r ∈ quadVisible h (x/q) := by rw [show h = quadGate N q by rfl,h1];simp
  obtain ⟨hr',hh⟩ := Finset.mem_filter.mp hr
  have h2 := quad_signal_one (Nat.prime_of_mem_primeFactors hr') hh
  have hrq := (Nat.mul_le_mul_left 2 he).trans (quad_cover_range N)
  have hn : 0 < N := by linarith only [hrq,hq.pos]
  have hb := dual_bond_pos hn hq.pos (show 0 < 1 by norm_num)
  rw [h1] at hx'
  have hp := nonneg_of_mul_nonneg_left (hx'.trans_ge (mul_nonneg hb h2.1)) (pow_pos hv 2)
  refine ⟨hp,?_⟩
  have hd' : (q:ℚ)-1 ≤ slotBond N q 1*q :=
    (div_le_iff₀ (show 0 < (q:ℚ) by exact_mod_cast hq.pos)).mp
      (matched_origin hq.pos (by linarith))
  have h3 : (64:ℚ)*(q*h) ≤ N := by exact_mod_cast quad_gate_size N q
  rw [div_le_iff₀ (by positivity : (0:ℚ)<N)]
  apply le_of_mul_le_mul_right _ (pow_pos hv 2)
  rw [mul_right_comm (quadPaidCell N q x),hx']
  linarith only [mul_le_mul_of_nonneg_right hd' (show 0 ≤ (r:ℚ)*(slotG h 1)^2 by positivity),
    mul_le_mul_of_nonneg_left h2.2 (show 0 ≤ slotBond N q 1*q by positivity),
    mul_le_mul_of_nonneg_left h3 (mul_nonneg hb h2.1)]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
