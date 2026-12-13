module

public import QuadBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem quad_gate_pos {N q : ℕ} (hq : 0 < q) (he : q ≤ quadCover N) :
    0 < slotG (quadGate N q) 1 := by
  have hh := quad_cover_gate hq he
  rw [lifted_slot_one (lt_of_lt_of_le (by norm_num) hh)]
  exact lt_of_lt_of_le (by norm_num) (quad_mirror_height hh)

theorem quad_at_hit {N q x : ℕ} (hq : 0 < q) (hx : 0 < x) (he : q ≤ quadCover N)
    (hd : q ∣ x) :
    quadPaidCell N q x * slotG (quadGate N q) 1 ^ 2 =
      slotBond N q 1 * quadSignal (quadGate N q) (quadVisible (quadGate N q) (x/q)) := by
  have hh := quad_gate_pos hq he
  have hv := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)^128) (quad_cover_gate hq he)
  dsimp only [quadPaidCell]
  rw [quad_mirror_at hv hq hx,ite_eq_left hd]
  field_simp

theorem quad_cell_off {N q x : ℕ} (hq : 0 < q) (hx : 0 < x) (he : q ≤ quadCover N)
    (hd : ¬q ∣ x) : quadPaidCell N q x = 0 := by
  have hv := lt_of_lt_of_le (by norm_num : 0 < (2:ℕ)^128) (quad_cover_gate hq he)
  dsimp only [quadPaidCell]
  rw [quad_mirror_at hv hq hx,ite_eq_right hd,mul_zero]

theorem quad_zero_label {N q x : ℕ} (hq : 0 < q) (hx : 0 < x) (he : q ≤ quadCover N)
    (hd : q ∣ x) (h0 : quadVisible (quadGate N q) (x/q) = ∅) :
    quadPaidCell N q x = slotBond N q 1 := by
  have ht := quad_at_hit hq hx he hd
  have hv := quad_gate_pos hq he
  apply mul_right_cancel₀ (pow_ne_zero 2 hv.ne')
  rw [ht,h0]
  simp only [quadSignal,quadRead,shadowDivisorWeight,Finset.powerset_empty,
    Finset.sum_singleton,Finset.card_empty,Finset.prod_empty,Finset.sum_empty]
  ring

theorem quad_terminal {N Q x : ℕ} (hn : 0 < N) (he : Q ≤ quadCover N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (ht : slotTerminal N Q x) :
    quadBalance N Q x = 0 := by
  have hQ := (Nat.mul_le_mul_left _ he).trans (quad_cover_range N)
  have hv := lt_of_le_of_lt (Nat.zero_le _) hl
  let q := x.minFac
  have hp := (Finset.mem_filter.mp ht.1).2
  have hh : q ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht.1).1).2
  have hd := Nat.minFac_dvd x
  have ht' : quadPaidBank N Q x = slotBond N q 1 := by
    unfold quadPaidBank
    rw [Finset.sum_eq_single_of_mem q ht.1]
    · apply quad_zero_label hp.pos hv (hh.trans he) hd
      have hm : quadGate N q < x/q := (Nat.div_le_self _ _).trans_lt ht.2.1
      simp [quadVisible,ht.2.2]
      exact hm
    intro p hpm hne
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hpm
    have hb := (Finset.mem_Icc.mp h1).2
    refine quad_cell_off h2.pos hv (hb.trans he) fun h => ?_
    rcases h2.dvd_mul.mp (show p ∣ q*(x/q) by rw [Nat.mul_div_cancel' hd];exact h) with ha|ha
    · exact hne ((Nat.prime_dvd_prime_iff_eq h2 hp).mp ha)
    exact ((hb.trans (by linarith : Q ≤ N)).trans_lt ht.2.1).ne
      ((Nat.prime_dvd_prime_iff_eq h2 ht.2.2).mp ha)
  have h := lifted_terminal_zero hn hQ hl hu ht
  rw [liftedRest,lifted_first_owner hQ ht] at h
  rw [quadBalance,ht']
  exact h


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
