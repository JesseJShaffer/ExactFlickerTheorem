module

public import LiftedScale

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem lifted_bank_off {Q x : ℕ} (N : ℕ) (hp : x.Prime) (hx : Q < x) :
    liftedBank N Q x = 0 := by
  refine Finset.sum_eq_zero fun p hh => lifted_cell_clear N fun h => ?_
  have hv := Finset.mem_filter.mp hh
  have he := (Nat.prime_dvd_prime_iff_eq hv.2 hp).mp h
  exact ((Finset.mem_Icc.mp hv.1).2.trans_lt hx).ne he

theorem lifted_first_owner {N Q x : ℕ} (hQ : 2*Q ≤ N) (ht : slotTerminal N Q x) :
    liftedBank N Q x = slotBond N x.minFac 1 := by
  let q := x.minFac
  have hv := Finset.mem_filter.mp ht.1
  have hq : q.Prime := hv.2
  have hle : q ≤ Q := (Finset.mem_Icc.mp hv.1).2
  have hd : q ∣ x := Nat.minFac_dvd _
  have hr : 2 ≤ N/q := (Nat.le_div_iff_mul_le hq.pos).mpr
    ((Nat.mul_le_mul_left _ hle).trans hQ)
  rw [liftedBank,Finset.sum_eq_single_of_mem q ht.1]
  · exact lifted_cell_terminal hq.pos hr hd ht.2.2 ht.2.1
  intro p hp he
  refine lifted_cell_clear _ fun hx => ?_
  have hvp := Finset.mem_filter.mp hp
  have hm := hvp.2.dvd_mul.mp (show p ∣ q*(x/q) from (Nat.mul_div_cancel' hd).symm ▸ hx)
  rcases hm with ha|hb
  · exact he ((Nat.prime_dvd_prime_iff_eq hvp.2 hq).mp ha)
  have hu : Q ≤ N := by linarith
  exact (((Finset.mem_Icc.mp hvp.1).2.trans hu).trans_lt ht.2.1).ne
    ((Nat.prime_dvd_prime_iff_eq hvp.2 ht.2.2).mp hb)

def liftedRest (N Q x : ℕ) : ℚ :=
  taperedDebit N N.factorial x - (N.factorial:ℚ)*N*liftedBank N Q x

/-- Exact extinction on the terminal bank, with all other signs left in the balance. -/
theorem lifted_terminal_zero {N Q x : ℕ} (hn : 0 < N) (hQ : 2*Q ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (ht : slotTerminal N Q x) :
    liftedRest N Q x = 0 := by
  let q := x.minFac
  let r := x/q
  have hp := (Finset.mem_filter.mp ht.1).2
  have hq : q ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht.1).1).2.trans (by linarith)
  have hr : N < r := ht.2.1
  have hqr : q*r=x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hs : x.primeFactors = {q,r} := by
    rw [← hqr,Nat.primeFactors_mul hp.ne_zero ht.2.2.ne_zero,hp.primeFactors,ht.2.2.primeFactors]
    rfl
  have hnp : ¬ x.Prime := by
    intro h
    have hh : q = x := h.minFac_eq
    nlinarith
  have he := tapered_shadow_split hn hl hu N.factorial
  rw [ite_eq_right hnp,mul_zero,add_zero,slot_full_physical hn (Nat.zero_lt_of_lt hl)] at he
  rw [liftedRest,lifted_first_owner hQ ht,← he,hs,
    shadow_divisor_weight_double_hit (hq.trans_lt hr).ne.symm,
    slotG_off hr,slotG_off (hr.trans_le (Nat.le_mul_of_pos_left r hp.pos)),sub_zero,add_zero,
    slotBond,mul_one]
  exact sub_self _


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
