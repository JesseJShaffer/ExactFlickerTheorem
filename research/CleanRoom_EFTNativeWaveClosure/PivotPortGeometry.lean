module

public import PivotClippedFrame

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)

/-- Lower and upper tests refer to the same quotient. -/
def portGate (N m u : ℕ) : Prop :=
  m ≤ N ∧ N < m*u.minFac ∧ u.minFac < m.minFac

instance portGateDecidable (N m u : ℕ) : Decidable (portGate N m u) := by
  unfold portGate
  infer_instance

theorem port_two_clears {m : ℕ} (N u : ℕ) (hm : 0 < m) :
    portGate N m u ↔ m ≤ N ∧ N/m < u.minFac ∧ u.minFac < m.minFac := by
  unfold portGate
  rw [← not_le (a := u.minFac),← not_le (a := m*u.minFac),Nat.le_div_iff_mul_le hm,
    mul_comm u.minFac]

theorem port_pulse_first {u : ℕ} (h : ℕ) (hu : 1 < u) :
    h < u.minFac ↔ ∀ p ∈ pooledBank h, bPulse p u 0 ≠ 1 := by
  constructor
  · intro hh p hp hb
    obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
    have hd := (bPulse_eq_one_iff_dvd hp'.pos (show 1 ≤ u+0 by linarith)).mp hb
    exact hh.not_ge ((Nat.minFac_le_of_dvd hp'.two_le (by simpa using hd)).trans
      (Finset.mem_Icc.mp hm).2)
  · intro hv
    by_contra! hb
    have hp := Nat.minFac_prime hu.ne'
    apply hv u.minFac (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hb⟩,hp⟩)
    exact (bPulse_eq_one_iff_dvd hp.pos (show 1 ≤ u+0 by linarith)).mpr
      (by simpa using Nat.minFac_dvd u)

/-- The physical first source is recovered from the cofactor test
exactly when it is absent from the short product. -/
theorem port_first_iff {x m u : ℕ} (h : x = m*u) (hx : 1 < x) (hm : 1 < m)
    (hu : 1 < u) :
    u.minFac < m.minFac ↔ ¬ x.minFac ∣ m := by
  have hp := Nat.minFac_prime hx.ne'
  have hq := Nat.minFac_prime hu.ne'
  have hle := Nat.minFac_le_of_dvd hq.two_le
    (show u.minFac ∣ x from (Nat.minFac_dvd _).trans ⟨m,by rw [h,mul_comm]⟩)
  constructor
  · intro hlt hd
    exact hlt.not_ge ((Nat.minFac_le_of_dvd hp.two_le hd).trans hle)
  · intro hn
    have hne := hm.ne'
    have hr : x.minFac ∣ m ∨ x.minFac ∣ u :=
      hp.dvd_or_dvd (show x.minFac ∣ m*u by rw [← h]; exact Nat.minFac_dvd _)
    have hd := hr.resolve_left hn
    have hl := Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le
      (show m.minFac ∣ x from (Nat.minFac_dvd _).trans ⟨u,h⟩)
    have ht : x.minFac < m.minFac := lt_of_le_of_ne hl
      (fun he => hn (by rw [he]; exact Nat.minFac_dvd _))
    exact lt_of_le_of_lt (Nat.minFac_le_of_dvd hp.two_le hd) ht

theorem port_first_eq {x m u : ℕ} (h : x = m*u) (hx : 1 < x) (hu : 1 < u)
    (hn : ¬ x.minFac ∣ m) : x.minFac = u.minFac := by
  have hp := Nat.minFac_prime hx.ne'
  have hq := Nat.minFac_prime hu.ne'
  have hr : x.minFac ∣ m ∨ x.minFac ∣ u :=
    hp.dvd_or_dvd (show x.minFac ∣ m*u by rw [← h]; exact Nat.minFac_dvd _)
  exact le_antisymm
    (Nat.minFac_le_of_dvd hq.two_le ((Nat.minFac_dvd u).trans ⟨m,by rw [h,mul_comm]⟩))
    (Nat.minFac_le_of_dvd hp.two_le (hr.resolve_left hn))

/-- Integer support of any surviving label of rank at least j. -/
theorem port_rank_wall {N m u j : ℕ} (hn : 1 ≤ N) (hm : 0 < m)
    (hl : N*N < m*u) (hg : portGate N m u) (hj : 0 < j)
    (hr : u.minFac^j < m) :
    N^j < m^(j+1) ∧ u.minFac^(j+2) < m*u := by
  have hu : N < u := lt_of_not_ge fun h => hl.not_ge (Nat.mul_le_mul hg.1 h)
  have hu1 := hn.trans_lt hu
  have hp := Nat.minFac_prime hu1.ne'
  have hu' : ¬ u.Prime := by
    intro h
    have ht : u.minFac ≤ N := hg.2.2.le.trans ((Nat.minFac_le hm).trans hg.1)
    exact hu.not_ge (h.minFac_eq ▸ ht)
  have hx := Nat.pow_lt_pow_left hg.2.1 hj.ne'
  rw [mul_pow] at hx
  constructor
  · rw [pow_succ]
    exact hx.trans (Nat.mul_lt_mul_of_pos_left hr (pow_pos hm j))
  · rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right hr (pow_pos hp.pos 2)).trans_le
      (Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hu1) hu'))

theorem port_cube_wall {N m u : ℕ} (hn : 1 ≤ N) (hm : 0 < m)
    (hl : N*N < m*u) (hg : portGate N m u) :
    N < m*m ∧ u.minFac^3 < m*u := by
  have ht : u.minFac^1 < m := by rw [pow_one]; exact hg.2.2.trans_le (Nat.minFac_le hm)
  rw [← sq]
  simpa only [pow_one] using port_rank_wall hn hm hl hg (by norm_num) ht

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
