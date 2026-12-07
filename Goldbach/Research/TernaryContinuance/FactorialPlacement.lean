import Goldbach.Research.TernaryContinuance.FactorialDigits

/-! Largest-factor phase, the rough composite ceiling, and the complete
off-diagonal Goldbach witness from the final factorial-decimal specification. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

def peel (n m : ℕ) : ℕ := (factRem 1 n m).gcd n

theorem peel_eq (n m : ℕ) : peel n m = m.factorial.gcd n := by
  rw [peel, factRem_eq, Nat.mul_one, ← Nat.gcd_rec, Nat.gcd_comm]

theorem gpf_final_phase {u p D : ℕ} (hp : p.Prime) (hD : 1 ≤ D) (ht : depth D < p)
    (hc : u.Coprime (p * D)) :
    depth (p * D) = p ∧ 0 < factDigit u (p * D) p ∧ factDigit u (p * D) p < p ∧
    (D * factDigit u (p * D) p + u) % p = 0 := by
  have hdf : D ∣ (p - 1).factorial := by
    rcases eq_or_lt_of_le hD with e | h
    · rw [← e]
      exact one_dvd _
    · exact (depth_spec h).2.2.1.trans (Nat.factorial_dvd_factorial (Nat.le_sub_one_of_lt ht))
  have hpD : p.Coprime D := hp.coprime_iff_not_dvd.mpr (fun hd =>
    (Nat.not_le_of_gt (Nat.sub_lt hp.pos Nat.zero_lt_one)) (hp.dvd_factorial.mp (hd.trans hdf)))
  have hdepth : depth (p * D) = p := by
    rcases eq_or_lt_of_le hD with e | h
    · simpa [← e] using depth_prime hp
    · rw [depth_coprime_mul hp.two_le h hpD, depth_prime hp, max_eq_left ht.le]
  obtain ⟨c, hfactor⟩ := hdf
  have hrem : factRem u (p * D) (p - 1) = D * (c * u % p) := by
    rw [factRem_eq, hfactor, Nat.mul_assoc, Nat.mul_comm p D, Nat.mul_mod_mul_left]
  have hdigit : factDigit u (p * D) p = c * u % p := by
    rw [factDigit, ite_eq_left hp.two_le, hrem, ← Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hD)]
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((D * factDigit u (p * D) p + u : ℕ) : ZMod p) = 0 := calc
    _ = ((D * c : ℕ) : ZMod p) * (u : ZMod p) + u := by
      rw [hdigit, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
      push_cast
      rw [mul_assoc]
    _ = 0 := by rw [← hfactor, ZMod.wilsons_lemma, neg_one_mul, neg_add_cancel]
  have hm := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp hz)
  have hpos : factDigit u (p * D) p ≠ 0 := by
    intro he
    rw [he, Nat.mul_zero, Nat.zero_add] at hm
    exact hp.coprime_iff_not_dvd.mp ((hc.coprime_dvd_right (dvd_mul_right p D)).symm)
      (Nat.dvd_of_mod_eq_zero hm)
  exact ⟨hdepth, Nat.pos_of_ne_zero hpos, digit_lt u (Nat.mul_pos hp.pos hD) hp.two_le, hm⟩

/-- Above the cube floor, every rough composite terminates by n/p. The
unequal factors occupy two separate factorial slots even when they share a divisor. -/
theorem rough_composite_depth {p n : ℕ} (hp : 5 ≤ p) (hn : 2 ≤ n) (hr : p ≤ n.minFac)
    (hc : ¬ n.Prime) (hhi : p ^ 3 ≤ n) : depth n ≤ n / p := by
  let q := n.minFac
  let r := n / q
  have hq : 2 ≤ q := (Nat.minFac_prime (by linarith : n ≠ 1)).two_le
  have hprod : q * r = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hqr : q ≤ r := Nat.minFac_le_div (by linarith) hc
  have hrdiv : r ≤ n / p := Nat.div_le_div_left hr (by linarith)
  apply ((depth_spec hn).2.2.2 _ ((by norm_num : 1 ≤ 2).trans (hq.trans (hqr.trans hrdiv)))).mpr
  rw [← hprod]
  rcases lt_or_eq_of_le hqr with h | h
  · have hqf := Nat.dvd_factorial (by linarith : 0 < q) (Nat.le_sub_one_of_lt h)
    have hr₁ : 1 ≤ r := (by norm_num : 1 ≤ 2).trans (hq.trans hqr)
    have hrf : r.factorial = r * (r - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hr₁, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hr₁]
    have hd : q * r ∣ r.factorial := by rw [hrf, Nat.mul_comm r]; exact Nat.mul_dvd_mul_right hqf r
    exact hd.trans (Nat.factorial_dvd_factorial (by simpa only [hprod] using hrdiv))
  · have bound : 2 * p ≤ q := by
      by_contra! hlt
      have hsq := Nat.mul_self_lt_mul_self hlt
      have h₄ := Nat.mul_le_mul_right (p * p) (by linarith : 4 ≤ p)
      rw [← hprod, ← h] at hhi
      nlinarith only [hsq, h₄, hhi]
    have period : q + q ≤ n / p := by
      apply (Nat.le_div_iff_mul_le (by linarith : 0 < p)).mpr
      rw [← hprod, ← h]
      nlinarith only [Nat.mul_le_mul_left q bound]
    have qf := Nat.dvd_factorial (by linarith : 0 < q) (le_refl q)
    have both := (Nat.mul_dvd_mul qf qf).trans (Nat.factorial_mul_factorial_dvd_factorial_add q q)
    rw [← h]
    have hqq : q * q = n := by simpa only [← h] using hprod
    exact both.trans (Nat.factorial_dvd_factorial (by rwa [hqq]))

/-- Each rough top band has a single factorial cutoff at its lower edge.
The cubic band uses the separate square calculation. Higher bands use n/p. -/
theorem k_band_prime_iff {p k n : ℕ} (hp : 5 ≤ p) (hk : 3 ≤ k) (hr : p ≤ n.minFac)
    (hlo : p ^ (k - 1) ≤ n) (hhi : n < p ^ k) :
    n.Prime ↔ factRem 1 n (p ^ (k - 1) - 1) ≠ 0 := by
  rcases eq_or_lt_of_le hk with rfl | h
  · simpa [pow_two] using cube_shell_factorial hp hr (by simpa [pow_two] using hlo) hhi
  have pos : 0 < p := by linarith
  have hk3 : 3 ≤ k - 1 := Nat.le_sub_one_of_lt h
  have hcube : p ^ 3 ≤ n := (Nat.pow_le_pow_right pos hk3).trans hlo
  have lower : 2 ≤ p ^ (k - 1) :=
    (show 2 ≤ p ^ 1 by simpa using (show 2 ≤ p by linarith)).trans
      (Nat.pow_le_pow_right pos (by linarith))
  have hu : n / p < p ^ (k - 1) := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rwa [← pow_succ, Nat.sub_add_cancel (by linarith : 1 ≤ k)]
  rw [ne_eq, remainder_zero_iff (Nat.coprime_one_left n)]
  constructor
  · intro pn hd
    linarith only [pn.dvd_factorial.mp hd, hlo, Nat.sub_add_cancel (by linarith : 1 ≤ p ^ (k - 1))]
  · intro hd
    by_contra hc
    have hn2 : 2 ≤ n := lower.trans hlo
    have ht := rough_composite_depth hp hn2 hr hc hcube
    exact hd ((depth_spec hn2).2.2.1.trans
      (Nat.factorial_dvd_factorial (Nat.le_sub_one_of_lt (lt_of_le_of_lt ht hu))))

/-- The identical arbitrary-order separator on the native physical FTDM address. -/
theorem k_band_receiver {A p k n : ℕ} (hp : 5 ≤ p) (hk : 3 ≤ k) (hr : p ≤ n.minFac)
    (hlo : p ^ (k - 1) ≤ n) (hhi : n < p ^ k) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple (PairedFTDMWave.pulseRSC A n) = .P_A ↔
      factRem 1 n (p ^ (k - 1) - 1) ≠ 0 := by
  have h₁ := Nat.pow_le_pow_right (by linarith : 0 < p) (Nat.le_sub_one_of_lt (by linarith : 1 < k))
  rw [pow_one] at h₁
  exact (PairedFTDMWave.pulse_species_prime_iff A n (by linarith)).trans (k_band_prime_iff hp hk hr hlo hhi)

/-- All FD-11 readings at E=p+q and W=pq. -/
theorem full_witness {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    (p + q).Coprime (p * q) ∧ depth (p * q) = q ∧ peel (p * q) (p - 1) = 1 ∧
    peel (p * q) p = p ∧ factRem (p + q) (p * q) q = 0 ∧
    factDigit (p + q) (p * q) q = q - 1 ∧
    ∀ k, p < k → k ≤ q → factDigit (p + q) (p * q) k = factDigit 1 q k := by
  have hc := (Nat.coprime_primes hp hq).mpr hlt.ne
  have hs : (p + q).Coprime (p * q) := by simpa [Nat.coprime_mul_iff_right] using And.intro hc.symm hc
  have hpm : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
  have hlp := hp.coprime_factorial_of_lt hpm
  have hlq := hq.coprime_factorial_of_lt (lt_trans hpm hlt)
  have hf : p.factorial = p * (p - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hp.pos, Nat.factorial_succ]
    rw [Nat.sub_add_cancel hp.pos]
  have hd : depth (p * q) = q := by rw [depth_coprime_mul hp.two_le hq.two_le hc, depth_prime hp,
    depth_prime hq, max_eq_right hlt.le]
  obtain ⟨hdig, hzero⟩ := witness_wilson_lock hp hq hlt
  refine ⟨hs, hd, ?_, ?_, hzero, hdig, fun k hk _ => reciprocal_digit hp.pos hk⟩
  · rw [peel_eq]
    exact (hlp.mul_left hlq).symm.gcd_eq_one
  · rw [peel_eq, hf, Nat.gcd_mul_left, hlq.symm.gcd_eq_one, Nat.mul_one]

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
