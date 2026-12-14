module

public import ExteriorSixthHorizon

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ArithmeticFunction
@[expose] public section

/-- Lift the signed mark only on the common product p*d.
The proper source supplies p. Its other powers can still occur in d. -/
def interiorMark (N C x p : ℕ) : ℤ :=
  ∑ d ∈ Finset.Icc 1 N, if C < p*d ∧ p*d ∣ x then moebius d else 0

def interiorRow (N C : ℕ) (a : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ p ∈ sharpFrontierSources N x, a p * interiorMark N C x p

theorem interior_row_grid {N x : ℕ} (C : ℕ) (a : ℕ → ℤ) (hl : N*N < x) :
    interiorRow N C a x =
      ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, a p * interiorMark N C x p := by
  have hs : sharpFrontierSources N x ⊆ (Finset.Icc 2 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨ht,h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨ht,h.1⟩
  apply Finset.sum_subset hs
  intro p hp h
  obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hp
  have hnd : ¬ p ∣ x := fun he => h (Finset.mem_filter.mpr
    ⟨ht,hp,he,(Nat.mul_le_mul (Finset.mem_Icc.mp ht).2 (Finset.mem_Icc.mp ht).2).trans hl.le⟩)
  unfold interiorMark
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro d _
  exact ite_eq_right fun hs => hnd (dvd_trans (dvd_mul_right _ _) hs.2)

theorem interior_active_geometry {x N C p d : ℕ} (hc : N ≤ C)
    (hp : p ≤ N) (hd : d ≤ N) (h : C < p*d) (hx : p*d ∣ x)
    (hl : N*N < x) (hu : x ≤ N*N+2*N) :
    1 < d ∧ C < p*N ∧ 1 < x/(p*d) ∧ C*(x/(p*d)) < N*N+2*N := by
  have hd1 : 1 < d := by
    by_contra! he
    have ha := Nat.mul_le_mul hp he
    nlinarith
  have hp1 := Nat.zero_lt_of_lt h
  have ht : 1 < x/(p*d) := by
    by_contra! he
    have hh := Nat.mul_le_mul (Nat.mul_le_mul hp hd) he
    rw [Nat.mul_div_cancel' hx,mul_one] at hh
    exact hl.not_ge hh
  have hh := Nat.mul_lt_mul_of_pos_right h (Nat.zero_lt_of_lt ht)
  rw [Nat.mul_div_cancel' hx] at hh
  exact ⟨hd1,h.trans_le (Nat.mul_le_mul_left _ hd),ht,hh.trans_le hu⟩

/-- Any composite with a factor above the square frontier contributes
zero at every proper source. There is no squarefree hypothesis. -/
theorem interior_zero_exterior {N C x b : ℕ} (a : ℕ → ℤ)
    (hc : N ≤ C) (hb : b.Prime) (hbig : N < b) (hx : b ∣ x)
    (hl : N*N < x) (hu : x ≤ N*N+2*N) :
    interiorRow N C a x = 0 := by
  rw [interior_row_grid C a hl]
  apply Finset.sum_eq_zero
  intro p hp
  have hpn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hpos := (Finset.mem_filter.mp hp).2.pos
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro d hd
  apply ite_eq_right
  rintro ⟨hg,hm⟩
  obtain ⟨hd0,hdn⟩ := Finset.mem_Icc.mp hd
  have hnd : ¬ b ∣ p*d := fun he => (hb.dvd_mul.mp he).elim
    (fun h => hbig.not_ge ((Nat.le_of_dvd hpos h).trans hpn))
    (fun h => hbig.not_ge ((Nat.le_of_dvd hd0 h).trans hdn))
  have hcop := hb.coprime_iff_not_dvd.mpr hnd
  have ht := Nat.le_of_dvd (Nat.zero_lt_of_lt hl) (hcop.mul_dvd_of_dvd_of_dvd hx hm)
  have hh := Nat.mul_le_mul (Nat.succ_le_of_lt hbig) (Nat.succ_le_of_lt (hc.trans_lt hg))
  nlinarith

/-- At total multiplicity three or less, every surviving divisor label
has exactly one factor. This covers repeated as well as distinct primes. -/
theorem interior_shallow_divisor {x N C p d : ℕ} (hc : N ≤ C) (hp : p.Prime)
    (hn : p ≤ N) (hd : d ≤ N) (h : C < p*d) (hx : p*d ∣ x)
    (hl : N*N < x) (hu : x ≤ N*N+2*N) (hk : cardFactors x ≤ 3) :
    d.Prime := by
  obtain ⟨hd1,_,ht,_⟩ := interior_active_geometry hc hn hd h hx hl hu
  have hp0 := Nat.zero_lt_of_lt h
  have hm := cardFactors_mul hp0.ne' (Nat.zero_lt_of_lt ht).ne'
  rw [Nat.mul_div_cancel' hx,cardFactors_mul hp.ne_zero (by linarith : d ≠ 0),
    cardFactors_apply_prime hp] at hm
  have h1 := cardFactors_pos_iff_one_lt.mpr ht
  have h2 := cardFactors_pos_iff_one_lt.mpr hd1
  exact cardFactors_eq_one_iff_prime.mp (by linarith)

theorem interior_shallow_nonpos {N C x : ℕ} (a : ℕ → ℤ) (ha : ∀ p, 0 ≤ a p)
    (hc : N ≤ C) (hl : N*N < x) (hu : x ≤ N*N+2*N) (hk : cardFactors x ≤ 3) :
    interiorRow N C a x ≤ 0 := by
  rw [interior_row_grid C a hl]
  apply Finset.sum_nonpos
  intro p hp
  obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hp
  apply mul_nonpos_of_nonneg_of_nonpos (ha p)
  apply Finset.sum_nonpos
  intro d hd
  split
  next h =>
    rw [moebius_apply_prime (interior_shallow_divisor hc hp (Finset.mem_Icc.mp ht).2
      (Finset.mem_Icc.mp hd).2 h.1 h.2 hl hu hk)]
    norm_num
  next => exact le_rfl

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
