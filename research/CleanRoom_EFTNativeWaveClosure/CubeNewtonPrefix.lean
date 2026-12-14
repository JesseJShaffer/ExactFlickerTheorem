module

public import CubeMaskCarry
public import ExteriorNewtonPrice

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- A single harmonic octave supplies the common scale of the prime and conductor sides. -/
theorem cube_octave_range {N : ℕ} (hn : 0 < N) :
    1/2 ≤ slotCenter N 2 ∧ slotCenter N 2 ≤ 1 := by
  have hv := slotH_window (Nat.mul_pos hn hn) (Nat.le_mul_of_pos_left _ (show 0<2 by norm_num))
  have hp : (0:ℚ) < N := by positivity
  unfold slotCenter
  rw [mul_assoc 2]
  push_cast at hv
  constructor
  · refine le_trans ?_ hv.1
    field_simp
    linarith
  · refine hv.2.trans ?_
    field_simp
    linarith

theorem cube_center_H {N q : ℕ} (hn : 0 < N) (hq : 0 < q) :
    slotCenter N q ≤ slotH q := by
  let m := N*N
  have hm : 0 < m := Nat.mul_pos hn hn
  have hh := (grid_remainder_range hm (Nat.le_mul_of_pos_left _ hq)).2
  have hg : slotG (q*m) m = slotH q-1 := by
    rw [slotG,Nat.mul_div_cancel _ hm,Nat.cast_mul q m,div_self (by positivity : (q:ℚ)*m ≠ 0)]
  rw [gridRemainder,hg] at hh
  unfold slotCenter
  rw [mul_assoc]
  change slotH (q*m)-slotH m ≤ _
  linarith only [hh,(by positivity : (0:ℚ)≤m/↑(q*m))]

theorem cube_center_octaves {N : ℕ} (hn : 0 < N) (a : ℕ) :
    (a:ℚ)*slotCenter N 2 ≤ slotH (2^a) := by
  refine le_trans ?_ (cube_center_H hn (by positivity))
  induction a with
  | zero => simp [slotCenter]
  | succ a ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (add_le_add ih le_rfl).trans (slot_center_product hn (by positivity) (by norm_num))

theorem cube_H_octaves {N : ℕ} (_hn : 0 < N) {a : ℕ} (ha : 2^a ≤ N*N) :
    slotH (2^a) ≤ 1+(a:ℚ)*slotCenter N 2 := by
  induction a with
  | zero => simp [slotH]
  | succ a ih =>
    rw [pow_succ'] at ha ⊢
    have hh : 2^a ≤ N*N := (Nat.le_mul_of_pos_left _ (show 0<2 by norm_num)).trans ha
    have h := slotH_dilate (show 0<2 by norm_num) (by positivity) hh
    rw [← mul_assoc 2 N] at h
    rw [Nat.cast_add,Nat.cast_one]
    unfold slotCenter at *
    linarith only [h,ih hh]

def cubeNewton (N Q x : ℕ) : ℚ :=
  ∑ p ∈ rungPrimes Q, (↑(x.factorization p):ℚ)*slotCenter N p

theorem cube_newton_mul {N Q x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    cubeNewton N Q (x*y) = cubeNewton N Q x + cubeNewton N Q y := by
  simp only [cubeNewton,Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply,Nat.cast_add,
    add_mul,Finset.sum_add_distrib]

theorem cube_newton_prime {N Q p : ℕ} (hp : p.Prime) (hq : p ≤ Q) :
    cubeNewton N Q p = slotCenter N p := by
  have hh : p ∈ rungPrimes Q := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hq⟩,hp⟩
  unfold cubeNewton
  rw [Finset.sum_eq_single_of_mem p hh (fun v _ hv => by
    simp [hp.factorization,hv.symm]),hp.factorization_self,Nat.cast_one,one_mul]

/-- A nonzero valuation contributes once at every struck Newtonian rung. -/
theorem cube_newton_slot {x N Q : ℕ} (hx : 0 < x) (hQ : x ≤ Q) (hn : Q ≤ N*N) :
    slotH x-1 ≤ cubeNewton N Q x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases eq_or_ne x 1 with h|h
    · simp [h,slotH,cubeNewton]
    let p := x.minFac
    let u := x/p
    have hp : p.Prime := Nat.minFac_prime h
    have hu : p*u = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu.symm ▸ hx : 0 < p*u)
    have hu1 : u < x := (show u < p*u by nlinarith [hp.one_lt]).trans_eq hu
    have hpq : p ≤ Q := (Nat.le_of_dvd hx (Nat.minFac_dvd x)).trans hQ
    have h1 := ih u hu1 hu0 (hu1.le.trans hQ)
    have h2 := slotH_dilate hp.pos hu0 ((hu1.le.trans hQ).trans hn)
    rw [← hu,cube_newton_mul hp.pos hu0,cube_newton_prime hp hpq]
    unfold slotCenter
    rw [mul_assoc p]
    linarith only [h1,h2]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
