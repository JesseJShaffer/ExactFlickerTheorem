module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllConductorSplitPrimeWindowAndHarmonicFloorBridge

@[expose] public section

open scoped BigOperators

/-! # Run 18 `19-M4` — All-Conductor Split-Prime Window, Harmonic Floor & Quotient-Zone Ratio (`SGCounter`) -/

/-! ## Section 1: Pure-`ℝ` Constant, Factorial-Log & Harmonic Bounds -/

theorem two_lt_three_mul_log_two : (2 : ℝ) < 3 * Real.log 2 := by
  have h1 : (15 / 16 : ℝ) ≤ (Real.exp (1 / 16))⁻¹ := by
    have h := Real.add_one_le_exp (-1 / 16 : ℝ); rw [show (-1 / 16 : ℝ) = -(1 / 16) by ring, Real.exp_neg] at h; linarith
  have hexp := Real.exp_pos (1 / 16 : ℝ)
  have h2 : Real.exp (1 / 16) ≤ 16 / 15 := by have hm := mul_le_mul_of_nonneg_right h1 hexp.le; rw [inv_mul_cancel₀ hexp.ne'] at hm; linarith
  have h4 : Real.exp 2 < (2 : ℝ) ^ 3 := (show Real.exp 2 = Real.exp (1 / 16) ^ 32 by rw [← Real.exp_natCast_mul]; norm_num) ▸ lt_of_le_of_lt (pow_le_pow_left₀ hexp.le h2 32) (by norm_num)
  simpa [Real.log_pow] using (Real.lt_log_iff_exp_lt (by norm_num)).2 h4

theorem log_three_lt_two_mul_log_two : Real.log 3 < 2 * Real.log 2 := by
  simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (show (3 : ℝ) < (2 : ℝ) ^ 2 by norm_num)

theorem mul_log_sub_add_one_le_log_factorial (H : ℕ) (hH : 1 ≤ H) :
    (H : ℝ) * Real.log H - H + 1 ≤ Real.log (Nat.factorial H) := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hn_pos); rw [Real.log_div (by linarith) hn_pos.ne'] at hdiv
    have hm := mul_le_mul_of_nonneg_left hdiv hn_pos.le; have hr : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := (by field_simp [hn_pos.ne']; ring)
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne', Nat.cast_add, Nat.cast_one]; linarith

theorem log_factorial_le_mul_log (m : ℕ) (hm : 1 ≤ m) :
    Real.log (Nat.factorial m) ≤ (m : ℝ) * Real.log m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [Real.log_pow] using Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by exact_mod_cast Nat.factorial_le_pow (k + 1) : (Nat.factorial (k + 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1))

theorem harmonic_sum_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk; have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := (by linarith)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos); rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hdiff : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := (by field_simp [hk1_pos.ne']; ring)
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), Nat.cast_add, Nat.cast_one]; linarith

/-! ## Section 2: Physical Samples, Odd-`p^e` Root Bound & Product Valuation -/

def physSample (D i : ℕ) : ℕ := (if D % 2 = 1 then 2 * i else 2 * i - 1) ^ 2 + D
def physProdV (D H : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 H, physSample D i

theorem physSample_odd (D i : ℕ) (hi : 1 ≤ i) : physSample D i % 2 = 1 := by
  unfold physSample; rcases Nat.mod_two_eq_zero_or_one D with hD0 | hD1
  · have hne : D % 2 ≠ 1 := (by rw [hD0]; norm_num); obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hD2 : 2 * (D / 2) = D := by have h := Nat.div_add_mod D 2; rw [hD0, add_zero] at h; exact h
    simp only [hne, ↓reduceIte, Nat.sub_eq_of_eq_add (show 2 * (m + 1) = (2 * m + 1) + 1 by ring)]
    rw [show (2 * m + 1) ^ 2 + D = 2 * (2 * m ^ 2 + 2 * m + D / 2) + 1 by linarith, Nat.mul_add_mod]
  · simp only [hD1, ↓reduceIte]; rw [show (2 * i) ^ 2 + D = 2 * (2 * i ^ 2) + D by ring, Nat.mul_add_mod, hD1]

theorem sq_lt_physSample (D i : ℕ) (hD : 3 ≤ D) (hi : 1 ≤ i) : i ^ 2 < physSample D i := by
  unfold physSample; split_ifs; · nlinarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi; rw [Nat.sub_eq_of_eq_add (show 2 * (m + 1) = (2 * m + 1) + 1 by ring)]; nlinarith

theorem physSample_lt_pow_six (D i : ℕ) (hD : 3 ≤ D) (hi : i ≤ (D ^ 3 - 2) / 2) : physSample D i < D ^ 6 := by
  set B := D ^ 3 - 2; have h27 : 27 ≤ D ^ 3 := Nat.pow_le_pow_left hD 3; have hB : B + 2 = D ^ 3 := Nat.sub_add_cancel (by linarith)
  have h2i : 2 * i ≤ B := le_trans (Nat.mul_le_mul_left 2 hi) (Nat.mul_div_le B 2)
  have hsq : (if D % 2 = 1 then 2 * i else 2 * i - 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by split_ifs; exact h2i; exact le_trans (Nat.sub_le _ 1) h2i) 2
  have hpow : D ^ 6 = (B + 2) ^ 2 := (by rw [hB]; ring); have h9D : 9 * D ≤ D ^ 3 := (by rw [show D ^ 3 = D ^ 2 * D by ring]; exact Nat.mul_le_mul_right D (Nat.pow_le_pow_left hD 2))
  unfold physSample; nlinarith

theorem oddPrimePow_sq_add_dvd_or {p e D x y : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (he : 1 ≤ e) (hD : ¬ p ∣ D) (hx : p ^ e ∣ x ^ 2 + D) (hy : p ^ e ∣ y ^ 2 + D) :
    (p : ℤ) ^ e ∣ (x : ℤ) - y ∨ (p : ℤ) ^ e ∣ (x : ℤ) + y := by
  have hprod : (p : ℤ) ^ e ∣ ((x : ℤ) - y) * ((x : ℤ) + y) := by
    convert dvd_sub (by exact_mod_cast hx : (p : ℤ) ^ e ∣ (x : ℤ) ^ 2 + D) (by exact_mod_cast hy : (p : ℤ) ^ e ∣ (y : ℤ) ^ 2 + D) using 1; ring
  have hprodN : p ^ e ∣ ((x : ℤ) - y).natAbs * ((x : ℤ) + y).natAbs := by rw [← Int.natAbs_mul, ← Int.natCast_dvd]; exact_mod_cast hprod
  have hnot_both : ¬ (p ∣ ((x : ℤ) - y).natAbs ∧ p ∣ ((x : ℤ) + y).natAbs) := fun ⟨h1, h2⟩ => by
    have h2x : p ∣ 2 * x := Int.natCast_dvd_natCast.mp (by convert dvd_add (Int.natCast_dvd.mpr h1) (Int.natCast_dvd.mpr h2) using 1; push_cast; ring)
    have hpx : p ∣ x := (hp.dvd_mul.mp h2x).resolve_left fun hp2 => by
      have hp_eq := (Nat.prime_two.eq_one_or_self_of_dvd p hp2).resolve_left hp.ne_one; rw [hp_eq] at hp_odd; norm_num at hp_odd
    exact hD ((Nat.dvd_add_right (dvd_trans hpx (dvd_pow_self x (by norm_num)))).mp (dvd_trans (dvd_pow_self p (Nat.ne_of_gt he)) hx))
  by_cases ha : p ∣ ((x : ℤ) - y).natAbs
  · have hc := (hp.coprime_iff_not_dvd.mpr fun hb => hnot_both ⟨ha, hb⟩).pow_left e; exact Or.inl (by exact_mod_cast Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_right hprodN))
  · have hc := (hp.coprime_iff_not_dvd.mpr ha).pow_left e; exact Or.inr (by exact_mod_cast Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_left hprodN))

theorem oddPrimePow_sq_add_of_dvd_not_sq_dvd {p e D x : ℕ} (hp : Nat.Prime p)
    (hD1 : p ∣ D) (hD2 : ¬ p ^ 2 ∣ D) (he : 1 ≤ e) (hx : p ^ e ∣ x ^ 2 + D) : e = 1 ∧ p ∣ x := by
  have hpx : p ∣ x := hp.dvd_of_dvd_pow ((Nat.dvd_add_left hD1).mp (dvd_trans (dvd_pow_self p (Nat.ne_of_gt he)) hx))
  refine ⟨?_, hpx⟩; by_contra hne
  exact hD2 ((Nat.dvd_add_right (pow_dvd_pow_of_dvd hpx 2)).mp (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_le_of_ne he (Ne.symm hne)))) hx))

theorem physSample_fiber_card_le {p e D H : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hD_sqf : p ∣ D → ¬ p ^ 2 ∣ D) (he : 1 ≤ e) :
    ((Finset.Icc 1 H).filter (fun i => p ^ e ∣ physSample D i)).card ≤ 2 * (H / p ^ e + 1) := by
  set S := (Finset.Icc 1 H).filter (fun i => p ^ e ∣ physSample D i); set n : ℕ → ℕ := fun i => if D % 2 = 1 then 2 * i else 2 * i - 1
  by_cases hS : S.Nonempty
  · obtain ⟨i0, hi0⟩ := hS
    set S1 := S.filter (fun i => (p : ℤ) ^ e ∣ (n i : ℤ) - n i0); set S2 := S.filter (fun i => (p : ℤ) ^ e ∣ (n i : ℤ) + n i0)
    have hsub : S ⊆ S1 ∪ S2 := fun i hi => by
      have hxi : p ^ e ∣ (n i) ^ 2 + D := (Finset.mem_filter.mp hi).2; have hxi0 : p ^ e ∣ (n i0) ^ 2 + D := (Finset.mem_filter.mp hi0).2
      have hor : (p : ℤ) ^ e ∣ (n i : ℤ) - n i0 ∨ (p : ℤ) ^ e ∣ (n i : ℤ) + n i0 := by
        by_cases hD : p ∣ D
        · obtain ⟨he1, hpi⟩ := oddPrimePow_sq_add_of_dvd_not_sq_dvd hp hD (hD_sqf hD) he hxi
          obtain ⟨_, hpi0⟩ := oddPrimePow_sq_add_of_dvd_not_sq_dvd hp hD (hD_sqf hD) he hxi0
          subst he1; rw [pow_one]; exact Or.inl (dvd_sub (Int.natCast_dvd_natCast.mpr hpi) (Int.natCast_dvd_natCast.mpr hpi0))
        · exact oddPrimePow_sq_add_dvd_or hp hp_odd he hD hxi hxi0
      exact hor.elim (fun h => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)) (fun h => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩))
    have hcop2 : Nat.Coprime (p ^ e) 2 := (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
      fun h2p => by have h := Nat.mod_eq_zero_of_dvd h2p; rw [h] at hp_odd; norm_num at hp_odd)).pow_left e
    have hclass : ∀ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, (p : ℤ) ^ e ∣ (n i : ℤ) - n j) → T.card ≤ H / p ^ e + 1 := fun T hTS hdiff => by
      have hmaps : Set.MapsTo (· / p ^ e) (T : Set ℕ) (Finset.range (H / p ^ e + 1) : Set ℕ) := fun i hi => by
        simpa using Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTS hi)).1).2)
      have hinj : Set.InjOn (· / p ^ e) (T : Set ℕ) := fun i hi j hj hdiv => by
        dsimp only at hdiv; have hi1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTS hi)).1).1; have hj1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTS hj)).1).1
        have hd := hdiff i hi j hj
        have hndiff : (n i : ℤ) - n j = 2 * ((i : ℤ) - j) := by
          dsimp [n]; split_ifs
          · push_cast; ring
          · rw [Nat.cast_sub (by linarith), Nat.cast_sub (by linarith)]; push_cast; ring
        rw [hndiff] at hd
        have hdN : p ^ e ∣ 2 * ((i : ℤ) - j).natAbs := by have h1 : p ^ e ∣ ((2 : ℤ) * ((i : ℤ) - j)).natAbs := Int.natCast_dvd.mp (by exact_mod_cast hd); rwa [Int.natAbs_mul] at h1
        have hqZ : ((p ^ e : ℕ) : ℤ) ∣ (i : ℤ) - j := Int.natCast_dvd.mpr (hcop2.dvd_of_dvd_mul_left hdN)
        have hmod : i % p ^ e = j % p ^ e := Int.natCast_inj.mp (by simpa [Int.natCast_emod] using Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hqZ))
        have h1 := Nat.div_add_mod i (p ^ e); have h2 := Nat.div_add_mod j (p ^ e); rw [hdiv, hmod] at h1; linarith
      simpa using Finset.card_le_card_of_injOn (· / p ^ e) hmaps hinj
    have hS1 := hclass S1 (Finset.filter_subset _ _) fun i hi j hj => by convert dvd_sub (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 using 1; ring
    have hS2 := hclass S2 (Finset.filter_subset _ _) fun i hi j hj => by convert dvd_sub (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 using 1; ring
    linarith [le_trans (Finset.card_le_card hsub) (Finset.card_union_le S1 S2)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _

theorem physProdV_factorization_le {p D H : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hD : 3 ≤ D) (hD_sqf : p ∣ D → ¬ p ^ 2 ∣ D) (hH : H ≤ (D ^ 3 - 2) / 2) :
    ((physProdV D H).factorization p : ℝ) ≤ 2 * (H : ℝ) / ((p : ℝ) - 1) + 2 * (Nat.log p (D ^ 6) : ℝ) := by
  set b := Nat.log p (D ^ 6); have hpos : ∀ i ∈ Finset.Icc 1 H, physSample D i ≠ 0 := fun i _ => Nat.ne_of_gt (Nat.add_pos_right _ (by linarith))
  have hterm : ∀ i ∈ Finset.Icc 1 H, (physSample D i).factorization p = ∑ e ∈ Finset.Icc 1 b, if p ^ e ∣ physSample D i then 1 else 0 := fun i hi => by
    have hlt := physSample_lt_pow_six D i hD (le_trans (Finset.mem_Icc.mp hi).2 hH)
    have hle_b : (physSample D i).factorization p ≤ b := by
      by_contra hgt; linarith [Nat.le_of_dvd (Nat.pos_of_ne_zero (hpos i hi)) ((hp.pow_dvd_iff_le_factorization (hpos i hi)).2 (Nat.lt_of_not_ge hgt)), Nat.lt_pow_succ_log_self hp.one_lt (D ^ 6)]
    have hfilt : (Finset.Icc 1 b).filter (fun e => p ^ e ∣ physSample D i) = Finset.Icc 1 ((physSample D i).factorization p) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization (hpos i hi)]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans h.2 hle_b⟩, h.2⟩⟩
    rw [← Finset.card_filter, hfilt, Nat.card_Icc]; simp
  have hnat : (physProdV D H).factorization p ≤ 2 * (∑ e ∈ Finset.Icc 1 b, H / p ^ e) + 2 * b := by
    rw [physProdV, Nat.factorization_prod_apply hpos, Finset.sum_congr rfl hterm, Finset.sum_comm]
    calc ∑ e ∈ Finset.Icc 1 b, ∑ i ∈ Finset.Icc 1 H, (if p ^ e ∣ physSample D i then 1 else 0)
        ≤ ∑ e ∈ Finset.Icc 1 b, 2 * (H / p ^ e + 1) := Finset.sum_le_sum fun e he => by rw [← Finset.card_filter]; exact physSample_fiber_card_le hp hp_odd hD_sqf (Finset.mem_Icc.mp he).1
      _ = 2 * (∑ e ∈ Finset.Icc 1 b, H / p ^ e) + 2 * b := by simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]; ring
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos; have hp2 : (2 : ℝ) ≤ (p : ℝ) := (by exact_mod_cast hp.two_le)
  have hgeom : ∑ e ∈ Finset.Icc 1 b, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p : ℝ) - 1) := by
    have hmul : ((p : ℝ) - 1) * ∑ e ∈ Finset.Icc 1 b, (1 : ℝ) / ((p : ℝ) ^ e) = 1 - 1 / ((p : ℝ) ^ b) := by
      induction b with | zero => simp | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), mul_add, ih, pow_succ]; have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp0.ne'; field_simp [hpk, hp0.ne']; ring
    exact (le_div_iff₀' (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr (by linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ b) by positivity])
  have hdiv_sum : ∑ e ∈ Finset.Icc 1 b, ((H / p ^ e : ℕ) : ℝ) ≤ (H : ℝ) / ((p : ℝ) - 1) := by
    have h1 : ∑ e ∈ Finset.Icc 1 b, ((H / p ^ e : ℕ) : ℝ) ≤ (H : ℝ) * ∑ e ∈ Finset.Icc 1 b, (1 : ℝ) / ((p : ℝ) ^ e) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun e _ => by rw [mul_one_div, le_div_iff₀ (pow_pos hp0 e)]; exact_mod_cast Nat.div_mul_le_self H (p ^ e)
    linarith [mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg H), show (H : ℝ) * (1 / ((p : ℝ) - 1)) = (H : ℝ) / ((p : ℝ) - 1) by ring]
  have hcast : ((physProdV D H).factorization p : ℝ) ≤ 2 * (∑ e ∈ Finset.Icc 1 b, ((H / p ^ e : ℕ) : ℝ)) + 2 * (b : ℝ) := (by exact_mod_cast hnat)
  linarith [show 2 * ((H : ℝ) / ((p : ℝ) - 1)) = 2 * (H : ℝ) / ((p : ℝ) - 1) by ring]

/-! ## Section 3: Legendre Small-Prime Weighted Log-Sum Bound -/

private lemma list_sum_le_length_mul {c : ℕ} : ∀ l : List ℕ, (∀ d ∈ l, d ≤ c) → l.sum ≤ l.length * c
  | [], _ => by simp
  | a :: t, h => by have := list_sum_le_length_mul t fun d hd => h d (List.mem_cons_of_mem a hd); have := h a List.mem_cons_self; simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]; linarith

theorem div_sub_one_le_factorial_factorization {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    (m : ℝ) / ((p : ℝ) - 1) ≤ ((Nat.factorial m).factorization p : ℝ) + (Nat.log p m : ℝ) + 1 := by
  have hleg : (p - 1) * (Nat.factorial m).factorization p = m - (p.digits m).sum := by rw [Nat.factorization_def (Nat.factorial m) hp]; exact hp.sub_one_mul_multiplicity_factorial
  have hdig : (p.digits m).sum ≤ (Nat.log p m + 1) * (p - 1) := by
    rw [← Nat.length_digits p m hp.one_lt (Nat.ne_of_gt hm)]; exact list_sum_le_length_mul (p.digits m) fun d hd => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hd)
  have hnat : m ≤ (p - 1) * ((Nat.factorial m).factorization p + Nat.log p m + 1) := by have h1 : m ≤ (m - (p.digits m).sum) + (p.digits m).sum := le_tsub_add; rw [← hleg] at h1; nlinarith
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := (by exact_mod_cast hp.two_le)
  have hcast : (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (((Nat.factorial m).factorization p : ℝ) + (Nat.log p m : ℝ) + 1) := (by exact_mod_cast hnat)
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at hcast; exact (div_le_iff₀' (by linarith : (0 : ℝ) < (p : ℝ) - 1)).mpr hcast

theorem small_prime_log_div_sub_one_le (D : ℕ) (hD : 2 ≤ D) :
    ∑ p ∈ (Finset.Icc 2 (D ^ 2)).filter Nat.Prime, Real.log p / ((p : ℝ) - 1) ≤
      (19 / 8 : ℝ) * Real.log D + (17 / 16 : ℝ) * Real.log 16 := by
  set y := D ^ 2; set m := 16 * y; set S := (Finset.Icc 2 y).filter Nat.Prime
  have hy1 : 1 ≤ y := Nat.one_le_pow 2 D (by linarith); have hm1 : 1 ≤ m := le_trans hy1 (Nat.le_mul_of_pos_left y (by norm_num))
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy1; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hsum : (m : ℝ) * ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ (∑ p ∈ S, ((Nat.factorial m).factorization p : ℝ) * Real.log p) + (S.card : ℝ) * (Real.log m + Real.log y) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p hpS => ?_
    have hp := (Finset.mem_filter.mp hpS).2; have hbase := mul_le_mul_of_nonneg_right (div_sub_one_le_factorial_factorization hp hm1) (Real.log_natCast_nonneg p)
    have hlog_pow : (Nat.log p m : ℝ) * Real.log p ≤ Real.log m := by rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _) (by exact_mod_cast Nat.pow_log_le_self p (Nat.ne_of_gt hm1))
    have hlog_py := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2 : (p : ℝ) ≤ y)
    linarith [show (m : ℝ) / ((p : ℝ) - 1) * Real.log p = (m : ℝ) * (Real.log p / ((p : ℝ) - 1)) by ring]
  have hfac_sum : ∑ p ∈ S, ((Nat.factorial m).factorization p : ℝ) * Real.log p ≤ (m : ℝ) * Real.log m :=
    le_trans (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hpS => Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpS).2,
      Nat.dvd_factorial (Finset.mem_filter.mp hpS).2.pos (le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2 (Nat.le_mul_of_pos_left y (by norm_num))), Nat.factorial_ne_zero m⟩)
      fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)) (by rw [Real.log_nat_eq_sum_factorization]; rfl)) (log_factorial_le_mul_log m hm1)
  have hcard : (S.card : ℝ) ≤ (y : ℝ) := by
    have hsub : S ⊆ Finset.Icc 1 y := fun p hpS => Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).1], (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2⟩
    exact_mod_cast (by simpa [Nat.card_Icc] using Finset.card_le_card hsub : S.card ≤ y)
  have hcomb : (m : ℝ) * ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) ≤ (m : ℝ) * Real.log m + (y : ℝ) * (Real.log m + Real.log y) := by
    linarith [mul_le_mul_of_nonneg_right hcard (add_nonneg (Real.log_natCast_nonneg m) (Real.log_natCast_nonneg y))]
  have hlog_y : Real.log (y : ℝ) = 2 * Real.log (D : ℝ) := (by dsimp [y]; rw [Nat.cast_pow, Real.log_pow]; norm_num)
  have hlog_m : Real.log (m : ℝ) = Real.log 16 + 2 * Real.log (D : ℝ) := (by dsimp [m]; rw [Nat.cast_mul, Real.log_mul (by norm_num) hy_pos.ne', hlog_y]; norm_num)
  have hm_eq : (m : ℝ) = 16 * (y : ℝ) := (by dsimp [m]; push_cast; ring)
  refine le_trans ((le_div_iff₀' hm_pos).mpr hcomb) ?_; rw [hlog_m, hlog_y, hm_eq,
    show (16 * (y : ℝ) * (Real.log 16 + 2 * Real.log D) + (y : ℝ) * (Real.log 16 + 2 * Real.log D + 2 * Real.log D)) / (16 * (y : ℝ)) = (9 / 4 : ℝ) * Real.log D + (17 / 16 : ℝ) * Real.log 16 by field_simp [hy_pos.ne']; ring]
  linarith [Real.log_natCast_nonneg D]

/-! ## Section 4: Split-Prime Bounds, Signed Deficit & Quotient-Zone Ratio -/

def splitWindowPrimes (D : ℕ) : Finset ℕ := (Finset.Ioo (D ^ 2) (D ^ 6)).filter (fun p => Nat.Prime p ∧ p % 2 = 1 ∧ ∃ r < p, p ∣ r ^ 2 + D)

private lemma cube_le_three_mul_half_sub {D : ℕ} (hD : 3 ≤ D) : D ^ 3 ≤ 3 * ((D ^ 3 - 2) / 2) := by
  have h27 : 27 ≤ D ^ 3 := Nat.pow_le_pow_left hD 3; have hmod : (D ^ 3 - 2) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  linarith [Nat.div_add_mod (D ^ 3 - 2) 2, Nat.sub_add_cancel (by linarith : 2 ≤ D ^ 3)]

private lemma splitWindowPrime_bounds {D p : ℕ} (hD : 3 ≤ D) (hpS : p ∈ splitWindowPrimes D) :
    Nat.Prime p ∧ p % 2 = 1 ∧ D ^ 2 < p ∧ p < D ^ 6 ∧ Nat.log p (D ^ 6) ≤ 2 ∧ Real.log (p : ℝ) ≤ 6 * Real.log D := by
  have hm := Finset.mem_filter.mp hpS; have hoo := Finset.mem_Ioo.mp hm.1
  have hlt3 : D ^ 6 < p ^ 3 := (by rw [show D ^ 6 = (D ^ 2) ^ 3 by ring]; exact Nat.pow_lt_pow_left hoo.1 (by norm_num))
  refine ⟨hm.2.1, hm.2.2.1, hoo.1, hoo.2, Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (pow_ne_zero 6 (Nat.ne_of_gt (by linarith))) hlt3), ?_⟩
  simpa [Real.log_pow] using Real.log_le_log (Nat.cast_pos.mpr hm.2.1.pos) (by exact_mod_cast le_of_lt hoo.2 : (p : ℝ) ≤ (D : ℝ) ^ 6)

private lemma physProdV_large_prime_log_gt (D : ℕ) (hD : 8192 ≤ D)
    (hsqf : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D) :
    (2 * (((D ^ 3 - 2) / 2 : ℕ) : ℝ) / 260) * Real.log D <
      ∑ p ∈ splitWindowPrimes D, ((physProdV D ((D ^ 3 - 2) / 2)).factorization p : ℝ) * Real.log p := by
  set H : ℕ := (D ^ 3 - 2) / 2; have hD3 : 3 ≤ D := (by linarith); have hH_ge : D ^ 3 ≤ 3 * H := cube_le_three_mul_half_sub hD3
  have hH1 : 1 ≤ H := (by have := Nat.pow_le_pow_left hD3 3; linarith)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1; have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hlogV_gt : 2 * (H : ℝ) * (3 * Real.log D - Real.log 3 - 1) < Real.log (physProdV D H : ℝ) := by
    have hfac_lt : ∀ n, 1 ≤ n → (Nat.factorial n) ^ 2 < physProdV D n := fun n hn =>
      Nat.le_induction (by simpa [physProdV] using sq_lt_physSample D 1 hD3 le_rfl) (fun k _ ih => by
        rw [physProdV, Finset.prod_Icc_succ_top (Nat.succ_pos k), mul_comm, Nat.factorial_succ, mul_pow]
        exact Nat.mul_lt_mul_of_lt_of_le' (sq_lt_physSample D (k + 1) hD3 (Nat.succ_pos k)) (le_of_lt ih) (pow_pos (Nat.factorial_pos k) 2)) n hn
    have hlog1 : 2 * Real.log (Nat.factorial H : ℝ) < Real.log (physProdV D H : ℝ) := by
      simpa [Real.log_pow] using Real.log_lt_log (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos H)) 2) (by exact_mod_cast hfac_lt H hH1 : ((Nat.factorial H : ℝ) ^ 2) < (physProdV D H : ℝ))
    have hlogH : 3 * Real.log D - Real.log 3 ≤ Real.log H := by
      have hR : (D : ℝ) ^ 3 ≤ 3 * (H : ℝ) := (by exact_mod_cast hH_ge)
      calc 3 * Real.log D - Real.log 3 = Real.log ((D : ℝ) ^ 3 / 3) := by rw [Real.log_div (pow_ne_zero 3 hD_pos.ne') (by norm_num), Real.log_pow]; norm_num
        _ ≤ Real.log H := Real.log_le_log (by positivity) (by linarith)
    nlinarith [mul_log_sub_add_one_le_log_factorial H hH1]
  set S_sm := (Finset.Icc 2 (D ^ 2)).filter (fun p => Nat.Prime p ∧ p % 2 = 1)
  have hpf_sub : (physProdV D H).primeFactors ⊆ S_sm ∪ splitWindowPrimes D := fun p hpV => by
    have hp := Nat.prime_of_mem_primeFactors hpV
    have hex : ∀ s : Finset ℕ, p ∣ ∏ i ∈ s, physSample D i → ∃ i ∈ s, p ∣ physSample D i := fun s =>
      Finset.induction_on s (fun h => absurd h (Nat.not_dvd_of_pos_of_lt zero_lt_one hp.one_lt)) fun a t ha ih h => by
        rw [Finset.prod_insert ha] at h; exact (hp.dvd_mul.mp h).elim (fun h1 => ⟨a, Finset.mem_insert_self a t, h1⟩) fun h2 => let ⟨i, hi, hpi⟩ := ih h2; ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
    obtain ⟨i, hi, hpi⟩ := hex (Finset.Icc 1 H) (Nat.dvd_of_mem_primeFactors hpV)
    have hodd : p % 2 = 1 := (Nat.mod_two_eq_zero_or_one p).resolve_left fun h0 => by
      have h := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpi); rw [physSample_odd D i (Finset.mem_Icc.mp hi).1] at h; norm_num at h
    by_cases hle : p ≤ D ^ 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩, hp, hodd⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨Nat.lt_of_not_ge hle, lt_of_le_of_lt (Nat.le_of_dvd (Nat.add_pos_right _ (by linarith)) hpi) (physSample_lt_pow_six D i hD3 (Finset.mem_Icc.mp hi).2)⟩, hp, hodd, ?_⟩)
      set x := if D % 2 = 1 then 2 * i else 2 * i - 1; exact ⟨x % p, Nat.mod_lt x hp.pos, (Nat.ModEq.dvd_iff (((Nat.mod_modEq x p).pow 2).add_right D) (dvd_refl p)).mpr hpi⟩
  have hlogV_split : Real.log (physProdV D H : ℝ) ≤ (∑ p ∈ S_sm, ((physProdV D H).factorization p : ℝ) * Real.log p) +
      (∑ p ∈ splitWindowPrimes D, ((physProdV D H).factorization p : ℝ) * Real.log p) := by
    rw [Real.log_nat_eq_sum_factorization]; change ∑ p ∈ (physProdV D H).primeFactors, ((physProdV D H).factorization p : ℝ) * Real.log p ≤ _
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => ((physProdV D H).factorization p : ℝ) * Real.log p) hpf_sub fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    have hunion := Finset.sum_union_inter (s₁ := S_sm) (s₂ := splitWindowPrimes D) (f := fun p => ((physProdV D H).factorization p : ℝ) * Real.log p)
    linarith [Finset.sum_nonneg (s := S_sm ∩ splitWindowPrimes D) (f := fun p => ((physProdV D H).factorization p : ℝ) * Real.log p) fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)]
  have hsm_le : ∑ p ∈ S_sm, ((physProdV D H).factorization p : ℝ) * Real.log p ≤
      2 * (H : ℝ) * ((19 / 8 : ℝ) * Real.log D + (17 / 16 : ℝ) * Real.log 16) + 12 * (D : ℝ) ^ 2 * Real.log D := by
    have h1 : ∑ p ∈ S_sm, ((physProdV D H).factorization p : ℝ) * Real.log p ≤ 2 * (H : ℝ) * (∑ p ∈ S_sm, Real.log p / ((p : ℝ) - 1)) + (S_sm.card : ℝ) * (12 * Real.log D) := by
      rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p hpS => ?_
      have hf := (Finset.mem_filter.mp hpS).2; have hv := mul_le_mul_of_nonneg_right (physProdV_factorization_le hf.1 hf.2 hD3 (hsqf p hf.1 hf.2) le_rfl) (Real.log_natCast_nonneg p)
      have hlog_pow : (Nat.log p (D ^ 6) : ℝ) * Real.log p ≤ 6 * Real.log D := by
        simpa [Real.log_pow] using Real.log_le_log (pow_pos (Nat.cast_pos.mpr hf.1.pos) _) (by exact_mod_cast Nat.pow_log_le_self p (pow_ne_zero 6 (Nat.ne_of_gt (by linarith))) : ((p : ℝ) ^ Nat.log p (D ^ 6)) ≤ (D : ℝ) ^ 6)
      linarith [show 2 * (H : ℝ) / ((p : ℝ) - 1) * Real.log p = 2 * (H : ℝ) * (Real.log p / ((p : ℝ) - 1)) by ring]
    have hcard : (S_sm.card : ℝ) ≤ (D : ℝ) ^ 2 := by
      have hsub : S_sm ⊆ Finset.Icc 1 (D ^ 2) := fun p hpS => Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).1], (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2⟩
      exact_mod_cast (by simpa [Nat.card_Icc] using Finset.card_le_card hsub : S_sm.card ≤ D ^ 2)
    have hsub_all : S_sm ⊆ (Finset.Icc 2 (D ^ 2)).filter Nat.Prime := fun p hpS => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpS).1, (Finset.mem_filter.mp hpS).2.1⟩
    have hsum_all := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun p hp _ => by have hp2 : (2 : ℝ) ≤ (p : ℝ) := (by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le); exact div_nonneg (Real.log_natCast_nonneg p) (by linarith)) (small_prime_log_div_sub_one_le D (by linarith))
    nlinarith [Real.log_natCast_nonneg D]
  have hD_big : (8192 : ℝ) ≤ (D : ℝ) := (by exact_mod_cast hD)
  have hlogD_ge : 13 * Real.log 2 ≤ Real.log D := (by simpa [Real.log_pow] using Real.log_le_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 13) (by linarith : (2 : ℝ) ^ 13 ≤ D))
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := (by rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num)
  have hH_R : (D : ℝ) ^ 3 ≤ 3 * (H : ℝ) := (by exact_mod_cast hH_ge)
  have h12_bound : 12 * (D : ℝ) ^ 2 * Real.log D ≤ 2 * (H : ℝ) * ((1 / 40 : ℝ) * Real.log D) := by linarith [mul_le_mul_of_nonneg_right (by nlinarith : 12 * (D : ℝ) ^ 2 ≤ 2 * (H : ℝ) * (1 / 40 : ℝ)) (Real.log_natCast_nonneg D)]
  have hconst_gap : (1 / 260 : ℝ) * Real.log D < (3 * Real.log D - Real.log 3 - 1) - ((19 / 8 : ℝ) * Real.log D + (17 / 16 : ℝ) * Real.log 16) - (1 / 40 : ℝ) * Real.log D := by rw [hlog16]; linarith [two_lt_three_mul_log_two, log_three_lt_two_mul_log_two]
  linarith [mul_lt_mul_of_pos_left hconst_gap (by linarith : (0 : ℝ) < 2 * (H : ℝ))]

theorem allConductor_splitPrime_harmonic_floor_ge_8192 (D : ℕ) (hD : 8192 ≤ D)
    (hsqf : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D) :
    1 / (18720 * (D : ℝ) ^ 3) < ∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ) := by
  set H : ℕ := (D ^ 3 - 2) / 2; have hD3 : 3 ≤ D := (by linarith); have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by linarith : 1 < D))
  have hup : ∑ p ∈ splitWindowPrimes D, ((physProdV D H).factorization p : ℝ) * Real.log p ≤ 24 * ((H : ℝ) + (D : ℝ) ^ 6) * Real.log D * ∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hpS => ?_
    obtain ⟨hp, hodd, _, hlt6, hlog2, hlogp⟩ := splitWindowPrime_bounds hD3 hpS
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos; have hp2 : (2 : ℝ) ≤ (p : ℝ) := (by exact_mod_cast hp.two_le)
    have hv := physProdV_factorization_le hp hodd hD3 (hsqf p hp hodd) le_rfl
    have hv1 : 2 * (H : ℝ) / ((p : ℝ) - 1) ≤ 4 * (H : ℝ) / (p : ℝ) := (by rw [div_le_div_iff₀ (by linarith) hp_pos]; nlinarith)
    have hv2 : 2 * (Nat.log p (D ^ 6) : ℝ) ≤ 4 * (D : ℝ) ^ 6 / (p : ℝ) := by
      have h1 : (Nat.log p (D ^ 6) : ℝ) ≤ 2 := (by exact_mod_cast hlog2); have h2 : (p : ℝ) ≤ (D : ℝ) ^ 6 := (by exact_mod_cast le_of_lt hlt6); rw [le_div_iff₀ hp_pos]; nlinarith
    have htot : ((physProdV D H).factorization p : ℝ) ≤ 4 * ((H : ℝ) + (D : ℝ) ^ 6) / (p : ℝ) := by linarith [show 4 * (H : ℝ) / (p : ℝ) + 4 * (D : ℝ) ^ 6 / (p : ℝ) = 4 * ((H : ℝ) + (D : ℝ) ^ 6) / (p : ℝ) by ring]
    linarith [mul_le_mul htot hlogp (Real.log_natCast_nonneg p) (by positivity), show (4 * ((H : ℝ) + (D : ℝ) ^ 6) / (p : ℝ)) * (6 * Real.log D) = 24 * ((H : ℝ) + (D : ℝ) ^ 6) * Real.log D * (1 / (p : ℝ)) by ring]
  have hlt : 2 * (H : ℝ) / 260 < 24 * ((H : ℝ) + (D : ℝ) ^ 6) * ∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ) := (by nlinarith [lt_of_lt_of_le (physProdV_large_prime_log_gt D hD hsqf) hup])
  have hH_R : (D : ℝ) ^ 3 ≤ 3 * (H : ℝ) := (by exact_mod_cast cube_le_three_mul_half_sub hD3); have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hD3_ge : (1 : ℝ) ≤ (D : ℝ) ^ 3 := (by exact_mod_cast Nat.one_le_pow 3 D (by linarith)); have h6 : (D : ℝ) ^ 6 = (D : ℝ) ^ 3 * (D : ℝ) ^ 3 := (by ring)
  have hratio : (H : ℝ) + (D : ℝ) ^ 6 ≤ 6 * (D : ℝ) ^ 3 * (H : ℝ) := (by nlinarith)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 18720 * (D : ℝ) ^ 3)]
  nlinarith [Finset.sum_nonneg (s := splitWindowPrimes D) (f := fun (p : ℕ) => (1 : ℝ) / (p : ℝ)) fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)]

theorem allConductor_splitPrime_card_floor_ge_8192 (D : ℕ) (hD : 8192 ≤ D)
    (hsqf : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D) :
    (D : ℝ) ^ 2 / 1600 < ((splitWindowPrimes D).card : ℝ) := by
  set H : ℕ := (D ^ 3 - 2) / 2; have hD3 : 3 ≤ D := (by linarith); have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by linarith : 1 < D))
  have hup : ∑ p ∈ splitWindowPrimes D, ((physProdV D H).factorization p : ℝ) * Real.log p ≤ ((splitWindowPrimes D).card : ℝ) * ((2 * (H : ℝ) / (D : ℝ) ^ 2 + 4) * (6 * Real.log D)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun p hpS => ?_
    obtain ⟨hp, hodd, hgt2, _, hlog2, hlogp⟩ := splitWindowPrime_bounds hD3 hpS
    have hv := physProdV_factorization_le hp hodd hD3 (hsqf p hp hodd) le_rfl; have hgtR : (D : ℝ) ^ 2 + 1 ≤ (p : ℝ) := (by exact_mod_cast hgt2)
    have hv1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (H : ℝ)) (by positivity) (by linarith : (D : ℝ) ^ 2 ≤ (p : ℝ) - 1)
    have hv2 : (Nat.log p (D ^ 6) : ℝ) ≤ 2 := (by exact_mod_cast hlog2); exact mul_le_mul (by linarith) hlogp (Real.log_natCast_nonneg p) (by positivity)
  have hlt : 2 * (H : ℝ) / 260 < ((splitWindowPrimes D).card : ℝ) * (6 * (2 * (H : ℝ) / (D : ℝ) ^ 2 + 4)) := (by nlinarith [lt_of_lt_of_le (physProdV_large_prime_log_gt D hD hsqf) hup])
  have hH_R : (D : ℝ) ^ 3 ≤ 3 * (H : ℝ) := (by exact_mod_cast cube_le_three_mul_half_sub hD3); have hD_big : (8192 : ℝ) ≤ (D : ℝ) := (by exact_mod_cast hD)
  have h78 : 78 * (D : ℝ) ^ 2 ≤ (H : ℝ) := (by nlinarith); have hfac_eq : (D : ℝ) ^ 2 * (6 * (2 * (H : ℝ) / (D : ℝ) ^ 2 + 4)) = 12 * (H : ℝ) + 24 * (D : ℝ) ^ 2 := (by field_simp [hD_pos.ne']; ring)
  nlinarith [mul_lt_mul_of_pos_left hlt (pow_pos hD_pos 2)]

theorem signed_species_deficit_eq (P Q : Finset ℕ) (χ : ℕ → ℤ)
    (hP : ∀ p ∈ P, χ p = 1 ∨ χ p = -1) (hQ : ∀ n ∈ Q, χ n = 1 ∨ χ n = -1) :
    (P.card : ℤ) + (∑ p ∈ P, χ p) + ((Q.card : ℤ) - ∑ n ∈ Q, χ n) =
      2 * ((P.filter (fun p => χ p = 1)).card : ℤ) + 2 * ((Q.filter (fun n => χ n = -1)).card : ℤ) := by
  have h1 : (P.card : ℤ) + ∑ p ∈ P, χ p = 2 * ((P.filter (fun p => χ p = 1)).card : ℤ) := by
    rw [show (P.card : ℤ) = ∑ _ ∈ P, (1 : ℤ) by simp, ← Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => (hP p hp).elim (fun h => by simp [h]) (fun h => by simp [h])
  have h2 : (Q.card : ℤ) - ∑ n ∈ Q, χ n = 2 * ((Q.filter (fun n => χ n = -1)).card : ℤ) := by
    rw [show (Q.card : ℤ) = ∑ _ ∈ Q, (1 : ℤ) by simp, ← Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn => (hQ n hn).elim (fun h => by simp [h]) (fun h => by simp [h])
  rw [h1, h2]

theorem signed_species_deficit_ge_two_mul_splitPrimes (P Q : Finset ℕ) (χ : ℕ → ℤ)
    (hP : ∀ p ∈ P, χ p = 1 ∨ χ p = -1) (hQ : ∀ n ∈ Q, χ n = 1 ∨ χ n = -1) :
    2 * ((P.filter (fun p => χ p = 1)).card : ℤ) ≤ (P.card : ℤ) + (∑ p ∈ P, χ p) + ((Q.card : ℤ) - ∑ n ∈ Q, χ n) := by
  rw [signed_species_deficit_eq P Q χ hP hQ]; linarith [Nat.cast_nonneg (α := ℤ) (Q.filter (fun n => χ n = -1)).card]

theorem splitPrime_harmonic_floor_of_witness (D p : ℕ) (hD : 3 ≤ D) (hp : Nat.Prime p)
    (hp_gt : D ^ 2 < p) (hp_le : p ≤ 2 * D ^ 2) (hroot : ∃ r < p, p ∣ r ^ 2 + D) :
    p ∈ splitWindowPrimes D ∧ 1 / (18720 * (D : ℝ) ^ 3) < ∑ q ∈ splitWindowPrimes D, (1 : ℝ) / (q : ℝ) := by
  have hodd : p % 2 = 1 := (Nat.mod_two_eq_zero_or_one p).resolve_left fun h0 => by have h2 := (hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num); nlinarith
  have hlt6 : p < D ^ 6 := by
    have hmul := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by norm_num : 2 < 3 ^ 4) (Nat.pow_le_pow_left hD 4)) (Nat.pow_pos (by linarith : 0 < D) (n := 2))
    rw [show D ^ 4 * D ^ 2 = D ^ 6 by ring] at hmul; linarith
  have hmem : p ∈ splitWindowPrimes D := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hp_gt, hlt6⟩, hp, hodd, hroot⟩
  refine ⟨hmem, lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun (q : ℕ) => (1 : ℝ) / (q : ℝ)) (fun q _ => div_nonneg zero_le_one (Nat.cast_nonneg q)) hmem)⟩
  have hD_R : (3 : ℝ) ≤ (D : ℝ) := (by exact_mod_cast hD); have hp_R : (p : ℝ) ≤ 2 * (D : ℝ) ^ 2 := (by exact_mod_cast hp_le)
  exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hp.pos) (by nlinarith)

noncomputable def dirichletPrefixSum (rD : ℕ → ℝ) (β : ℝ) (T : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 T, rD n * Real.exp (-β * Real.log n)

theorem quotient_zone_square_bonus_ratio_lower_bound (D : ℕ) (hD : 3 ≤ D)
    (β : ℝ) (_ : 0 < β) (hβ1 : β ≤ 1) (rD : ℕ → ℝ) (hrD_nonneg : ∀ n, 0 ≤ rD n) (hrD_one : 1 ≤ rD 1)
    (hrD_le_tau : ∀ n ∈ Finset.Icc 1 (D ^ 2), rD n ≤ (((Finset.Icc 1 n).filter (· ∣ n)).card : ℝ))
    (hrD_split : ∀ p ∈ splitWindowPrimes D, ∀ m ∈ Finset.Icc 1 (D ^ 2), 2 * rD m ≤ rD (p * m))
    (hrD_sq : ∀ k ∈ Finset.Ioc D (2 * D), 1 ≤ rD (k ^ 2)) :
    1 + 2 * (∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ)) + 1 / (4 * (D : ℝ) * (1 + 2 * Real.log D) ^ 2) ≤
      dirichletPrefixSum rD β (D ^ 10) / dirichletPrefixSum rD β (D ^ 2) := by
  set M := D ^ 2; set Y := D ^ 10; have hM1 : 1 ≤ M := Nat.one_le_pow 2 D (by linarith)
  have hMY : M ≤ Y := (by rw [show Y = M * D ^ 8 by dsimp [M, Y]; ring]; exact Nat.le_mul_of_pos_right M (Nat.pow_pos (by linarith)))
  have hexp1 : ∀ n : ℕ, 1 ≤ n → Real.exp (-1 * Real.log (n : ℝ)) = 1 / (n : ℝ) := fun n hn => by rw [neg_one_mul, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hn), one_div]
  have hS_pos : ∀ γ : ℝ, 1 ≤ dirichletPrefixSum rD γ M := fun γ => by
    have h1 := Finset.single_le_sum (f := fun n => rD n * Real.exp (-γ * Real.log n)) (fun n _ => mul_nonneg (hrD_nonneg n) (Real.exp_pos _).le) (Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩)
    rw [Nat.cast_one, Real.log_one, mul_zero, Real.exp_zero, mul_one] at h1; exact le_trans hrD_one h1
  have hsplit_sum : ∀ γ : ℝ, dirichletPrefixSum rD γ Y = dirichletPrefixSum rD γ M + ∑ n ∈ Finset.Ioc M Y, rD n * Real.exp (-γ * Real.log n) := fun γ => by
    unfold dirichletPrefixSum
    have hu : Finset.Icc 1 Y = Finset.Icc 1 M ∪ Finset.Ioc M Y := by ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; exact ⟨fun ⟨h1, h2⟩ => (le_or_gt n M).imp (fun h => ⟨h1, h⟩) (fun h => ⟨h, h2⟩), fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, le_trans h2 hMY⟩) (fun ⟨h1, h2⟩ => ⟨le_trans hM1 (le_of_lt h1), h2⟩)⟩
    rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 => by linarith [(Finset.mem_Icc.mp h1).2, (Finset.mem_Ioc.mp h2).1])]
  have hS1_pos : 0 < dirichletPrefixSum rD 1 M := lt_of_lt_of_le zero_lt_one (hS_pos 1); have hSb_pos : 0 < dirichletPrefixSum rD β M := lt_of_lt_of_le zero_lt_one (hS_pos β)
  have hbeta_red : dirichletPrefixSum rD 1 Y / dirichletPrefixSum rD 1 M ≤ dirichletPrefixSum rD β Y / dirichletPrefixSum rD β M := by
    set c := Real.exp ((1 - β) * Real.log (M : ℝ))
    have hpref : dirichletPrefixSum rD β M ≤ c * dirichletPrefixSum rD 1 M := by
      rw [dirichletPrefixSum, dirichletPrefixSum, Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
      have hle : Real.exp (-β * Real.log (n : ℝ)) ≤ c * Real.exp (-1 * Real.log (n : ℝ)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1) (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ M)])
      linarith [mul_le_mul_of_nonneg_left hle (hrD_nonneg n)]
    have htail : c * ∑ n ∈ Finset.Ioc M Y, rD n * Real.exp (-1 * Real.log n) ≤ ∑ n ∈ Finset.Ioc M Y, rD n * Real.exp (-β * Real.log n) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
      have hle : c * Real.exp (-1 * Real.log (n : ℝ)) ≤ Real.exp (-β * Real.log (n : ℝ)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.log_le_log (Nat.cast_pos.mpr hM1) (by exact_mod_cast le_of_lt (Finset.mem_Ioc.mp hn).1 : (M : ℝ) ≤ n)])
      linarith [mul_le_mul_of_nonneg_left hle (hrD_nonneg n)]
    have ht_nn : 0 ≤ ∑ n ∈ Finset.Ioc M Y, rD n * Real.exp (-1 * Real.log n) := Finset.sum_nonneg fun n _ => mul_nonneg (hrD_nonneg n) (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hpref ht_nn; have h2 := mul_le_mul_of_nonneg_right htail hS1_pos.le
    rw [hsplit_sum 1, hsplit_sum β, add_div, add_div, div_self hS1_pos.ne', div_self hSb_pos.ne']
    exact add_le_add le_rfl ((div_le_div_iff₀ hS1_pos hSb_pos).mpr (by linarith))
  have hS1_le : dirichletPrefixSum rD 1 M ≤ (1 + 2 * Real.log D) ^ 2 := by
    have h1 : dirichletPrefixSum rD 1 M ≤ ∑ n ∈ Finset.Icc 1 M, (((Finset.Icc 1 n).filter (· ∣ n)).card : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum fun n hn => by rw [hexp1 n (Finset.mem_Icc.mp hn).1, mul_one_div]; exact div_le_div_of_nonneg_right (hrD_le_tau n hn) (Nat.cast_nonneg n)
    have h2 : ∑ n ∈ Finset.Icc 1 M, (((Finset.Icc 1 n).filter (· ∣ n)).card : ℝ) / (n : ℝ) ≤ (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 := by
      have hrew : ∑ n ∈ Finset.Icc 1 M, (((Finset.Icc 1 n).filter (· ∣ n)).card : ℝ) / (n : ℝ) = ∑ a ∈ Finset.Icc 1 M, ∑ n ∈ (Finset.Icc 1 M).filter (a ∣ ·), (1 : ℝ) / (n : ℝ) := by
        have hstep : ∀ n ∈ Finset.Icc 1 M, (((Finset.Icc 1 n).filter (· ∣ n)).card : ℝ) / (n : ℝ) = ∑ a ∈ Finset.Icc 1 M, if a ∣ n then (1 : ℝ) / (n : ℝ) else 0 := fun n hn => by
          have heq : (Finset.Icc 1 n).filter (· ∣ n) = (Finset.Icc 1 M).filter (· ∣ n) := by ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨fun ⟨⟨h1, h2⟩, hd⟩ => ⟨⟨h1, le_trans h2 (Finset.mem_Icc.mp hn).2⟩, hd⟩, fun ⟨⟨h1, _⟩, hd⟩ => ⟨⟨h1, Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hd⟩, hd⟩⟩
          rw [heq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_filter]
      rw [hrew, sq, Finset.sum_mul_sum]; refine Finset.sum_le_sum fun a ha => ?_; set Ta := (Finset.Icc 1 M).filter (a ∣ ·)
      have hinj : Set.InjOn (· / a) (Ta : Set ℕ) := fun n1 h1 n2 h2 hd => by dsimp only at hd; rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2, hd, Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2]
      have hsub : Ta.image (· / a) ⊆ Finset.Icc 1 M := Finset.image_subset_iff.mpr fun n hn => Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 (Finset.mem_filter.mp hn).2) (Finset.mem_Icc.mp ha).1, le_trans (Nat.div_le_self n a) (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩
      have hval : ∑ n ∈ Ta, (1 : ℝ) / (n : ℝ) = ∑ b ∈ Ta.image (· / a), (1 : ℝ) / (a : ℝ) * (1 / (b : ℝ)) := by rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun n hn => ?_; have hm : (a : ℝ) * ((n / a : ℕ) : ℝ) = (n : ℝ) := (by exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2); rw [← hm]; ring
      rw [hval]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hlogM : Real.log (M : ℝ) = 2 * Real.log D := (by dsimp [M]; rw [Nat.cast_pow, Real.log_pow]; norm_num)
    exact le_trans (le_trans h1 h2) (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (by linarith [harmonic_sum_le_one_add_log M hM1]) 2)
  have htail_ge : 2 * (∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ)) * dirichletPrefixSum rD 1 M + 1 / (4 * (D : ℝ)) ≤ ∑ n ∈ Finset.Ioc M Y, rD n * Real.exp (-1 * Real.log n) := by
    set Bsplit := (splitWindowPrimes D).biUnion (fun p => (Finset.Icc 1 M).image (fun m => p * m)); set Bsq := (Finset.Ioc D (2 * D)).image (fun k => k ^ 2)
    have hBsplit_sub : Bsplit ⊆ Finset.Ioc M Y := fun n hn => by
      rcases Finset.mem_biUnion.mp hn with ⟨p, hp, hpm⟩; rcases Finset.mem_image.mp hpm with ⟨m, hm, rfl⟩
      have hoo := Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1; have hm' := Finset.mem_Icc.mp hm
      exact Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hoo.1 (Nat.le_mul_of_pos_right p hm'.1), le_trans (Nat.mul_le_mul (le_of_lt hoo.2) hm'.2) (by rw [show Y = (D ^ 6 * D ^ 2) * D ^ 2 by dsimp [Y]; ring]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by linarith)))⟩
    have hBsq_sub : Bsq ⊆ Finset.Ioc M Y := fun n hn => by
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩; have hk' := Finset.mem_Ioc.mp hk; have h4 : 4 ≤ D ^ 8 := le_trans (by norm_num : 4 ≤ 3 ^ 8) (Nat.pow_le_pow_left hD 8)
      exact Finset.mem_Ioc.mpr ⟨Nat.pow_lt_pow_left hk'.1 (by norm_num), le_trans (Nat.pow_le_pow_left hk'.2 2) (by rw [show (2 * D) ^ 2 = 4 * D ^ 2 by ring, show Y = D ^ 8 * D ^ 2 by dsimp [Y]; ring]; exact Nat.mul_le_mul_right _ h4)⟩
    have hdisj_sq : Disjoint Bsplit Bsq := Finset.disjoint_left.mpr fun n hn1 hn2 => by
      rcases Finset.mem_biUnion.mp hn1 with ⟨p, hp, hpm⟩; rcases Finset.mem_image.mp hpm with ⟨m, _, rfl⟩; rcases Finset.mem_image.mp hn2 with ⟨k, hk, heq⟩
      have hplek := Nat.le_of_dvd (lt_trans (by linarith) (Finset.mem_Ioc.mp hk).1) ((Finset.mem_filter.mp hp).2.1.dvd_of_dvd_pow ⟨m, heq⟩); nlinarith [(Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_Ioc.mp hk).2]
    have hpw_disj : Set.PairwiseDisjoint (splitWindowPrimes D : Set ℕ) (fun p => (Finset.Icc 1 M).image (fun m => p * m)) := fun p hp q hq hpq => by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro n hnp hnq; rcases Finset.mem_image.mp hnp with ⟨m, _, rfl⟩; rcases Finset.mem_image.mp hnq with ⟨k, hk, heq⟩
      have hp_pr := (Finset.mem_filter.mp hp).2.1; have hq_pr := (Finset.mem_filter.mp hq).2.1
      exact (hp_pr.dvd_mul.mp ⟨m, heq⟩).elim (fun hd => hpq ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp_pr.ne_one))
        fun hd => by have hkM : k ≤ D ^ 2 := (Finset.mem_Icc.mp hk).2; linarith [Nat.le_of_dvd (Finset.mem_Icc.mp hk).1 hd, (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).1]
    have hsplit_lb : 2 * (∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ)) * dirichletPrefixSum rD 1 M ≤ ∑ n ∈ Bsplit, rD n * Real.exp (-1 * Real.log n) := by
      rw [Finset.sum_biUnion hpw_disj, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_; have hp_pr := (Finset.mem_filter.mp hp).2.1
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp_pr.pos h), dirichletPrefixSum, Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
      have hm1 := (Finset.mem_Icc.mp hm).1; rw [hexp1 (p * m) (Nat.mul_pos hp_pr.pos hm1), hexp1 m hm1, Nat.cast_mul]
      linarith [mul_le_mul_of_nonneg_right (hrD_split p hp m hm) (div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m))), show 2 * (1 / (p : ℝ)) * (rD m * (1 / (m : ℝ))) = (2 * rD m) * (1 / ((p : ℝ) * (m : ℝ))) by ring]
    have hsq_lb : 1 / (4 * (D : ℝ)) ≤ ∑ n ∈ Bsq, rD n * Real.exp (-1 * Real.log n) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.pow_left_injective (by norm_num : 2 ≠ 0) h)]
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith); have hcard : ((Finset.Ioc D (2 * D)).card : ℝ) = (D : ℝ) := (by rw [Nat.card_Ioc, show 2 * D - D = D by rw [two_mul, Nat.add_sub_cancel]])
      rw [show 1 / (4 * (D : ℝ)) = ∑ _ ∈ Finset.Ioc D (2 * D), (1 : ℝ) / (4 * (D : ℝ) ^ 2) by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hD_pos.ne']]
      refine Finset.sum_le_sum fun k hk => ?_; have hk' := Finset.mem_Ioc.mp hk; have hk_pos : 0 < k := lt_trans (by linarith) hk'.1
      rw [hexp1 (k ^ 2) (pow_pos hk_pos 2), Nat.cast_pow]; have hkR : (k : ℝ) ≤ 2 * (D : ℝ) := (by exact_mod_cast hk'.2)
      linarith [one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr hk_pos) 2) (by nlinarith : (k : ℝ) ^ 2 ≤ 4 * (D : ℝ) ^ 2), mul_le_mul_of_nonneg_right (hrD_sq k hk) (div_nonneg zero_le_one (sq_nonneg (k : ℝ)))]
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => rD n * Real.exp (-1 * Real.log n)) (Finset.union_subset hBsplit_sub hBsq_sub) fun n _ _ => mul_nonneg (hrD_nonneg n) (Real.exp_pos _).le
    rw [Finset.sum_union hdisj_sq] at hsum_ge; linarith
  have h1_step : 1 + 2 * (∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ)) + 1 / (4 * (D : ℝ) * (1 + 2 * Real.log D) ^ 2) ≤ dirichletPrefixSum rD 1 Y / dirichletPrefixSum rD 1 M := by
    rw [hsplit_sum 1, add_div, div_self hS1_pos.ne']; have hdiv_ge := div_le_div_of_nonneg_right htail_ge hS1_pos.le; rw [add_div, mul_div_cancel_right₀ _ hS1_pos.ne'] at hdiv_ge
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by linarith)
    have hsq_term : 1 / (4 * (D : ℝ) * (1 + 2 * Real.log D) ^ 2) ≤ (1 / (4 * (D : ℝ))) / dirichletPrefixSum rD 1 M := by rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hS1_le (by positivity))
    linarith
  exact le_trans h1_step hbeta_red

end

end ExactFlickerTheorem.RiemannHypothesis.Research.AllConductorSplitPrimeWindowAndHarmonicFloorBridge
