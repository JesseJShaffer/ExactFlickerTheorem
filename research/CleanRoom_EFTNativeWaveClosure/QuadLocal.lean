module

public import QuadArity

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_relay_off {N p x : ℕ} (Q : ℕ) (he : Q ≤ quadCover N)
    (hp : p.Prime) (hx : 0<x) (hd : ¬p ∣ x) : quadRelayCell N Q p x = 0 := by
  rw [quadRelayCell]
  split
  · rename_i ha
    have hh : ¬ p*p ∣ x := fun hv => hd ((dvd_mul_right _ _).trans hv)
    rw [quad_cell_off hp.pos hx (ha.trans he) hd,quad_reset_off (Nat.mul_pos hp.pos hp.pos)
      hx hh 2 (by norm_num)]
    simp
  rw [quad_reset_off hp.pos hx hd 4 (by norm_num),mul_zero]

theorem quad_late_hit {N Q p x : ℕ} (hn : 0<N) (hl : N*N<x)
    (hk : x.primeFactorsList.length ≤ 3) (hp : p.Prime) (hd : p ∣ x)
    (ht : 64*p ≤ N) (he : Q < p) :
    quadRelayCell N Q p x = slotBond N p 1 := by
  have hv : ¬p*4 ∣ x := by
    rw [show p*4=p*2*2 by ring]
    exact quad_triple_stop hn hl hk hp Nat.prime_two Nat.prime_two (by linarith)
  rw [quadRelayCell,ite_eq_right he.not_ge,
    quad_reset_on hp.pos (by norm_num) (Nat.zero_lt_of_lt hl) hd hv,mul_one]

theorem quad_early_hit {N Q p x : ℕ} (hn : 0<N) (hl : N*N<x)
    (hk : x.primeFactorsList.length ≤ 3) (hp : p.Prime)
    (he : Q ≤ quadCover N) (ha : p ≤ Q) :
    quadPaidCell N p x ≤ quadRelayCell N Q p x := by
  rw [quadRelayCell,ite_eq_left ha]
  apply le_add_of_nonneg_right
  split
  · rename_i h
    have hm := (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left p h)).trans (quad_gate_size N p)
    have ht := quad_triple_stop hn hl hk hp hp Nat.prime_two (by linarith)
    have hv := Nat.mul_pos hp.pos hp.pos
    have hx := Nat.zero_lt_of_lt hl
    have hw := quad_missing_pos hn hp (ha.trans he)
    by_cases hu : p*p ∣ x
    · rw [quad_reset_on hv (by norm_num) hx hu ht,mul_one]
      exact hw
    rw [quad_reset_off hv hx hu 2 (by norm_num),mul_zero]
  exact le_rfl

theorem quad_paid_twice {N Q p x : ℕ} (hn : 0<N) (hl : N*N<x)
    (hk : x.primeFactorsList.length ≤ 3) (hp : p.Prime) (hd : p ∣ x)
    (he : Q ≤ quadCover N) (ha : p ≤ Q)
    (hv : quadVisible (quadGate N p) (x/p) = {p}) :
    quadRelayCell N Q p x = slotBond N p 1 := by
  have hr : p ∈ quadVisible (quadGate N p) (x/p) := by rw [hv];simp
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
  have hs : p*p ∣ x := by
    have h := mul_dvd_mul_left p (Nat.mem_primeFactors.mp h1).2.1
    rwa [Nat.mul_div_cancel' hd] at h
  have hm := (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left p h2)).trans (quad_gate_size N p)
  have ht := quad_triple_stop hn hl hk hp hp Nat.prime_two (by linarith)
  have hx := Nat.zero_lt_of_lt hl
  have hw := quad_at_hit hp.pos hx (ha.trans he) hd
  rw [hv] at hw
  have hg := quad_gate_pos hp.pos (ha.trans he)
  rw [quadRelayCell,ite_eq_left ha,ite_eq_left h2,
    quad_reset_on (Nat.mul_pos hp.pos hp.pos) (by norm_num) hx hs ht,mul_one]
  dsimp only [quadMissing]
  field_simp
  linarith only [hw]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
