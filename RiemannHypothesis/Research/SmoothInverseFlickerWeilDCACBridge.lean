module

public import RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge
public import RiemannHypothesis.Research.LemniscateSpineUnificationAndPrimeOuterVoidBridge
public import RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge
public import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge

open Complex Matrix
open scoped Classical BigOperators Matrix
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor (wOrth)
open ExactFlickerTheorem.RiemannHypothesis.Research.WaveObstructionInverseFlickerGapTimingAndLKB4QuartetBridge (fullWaveTile invFlickerProd segNormSq obstruction_inverseFlicker_exact_complement_on_fullWaveTile offline_quartet_six_squared_segments_collapse_and_energy)
open ExactFlickerTheorem.RiemannHypothesis.Research.LemniscateSpineUnificationAndPrimeOuterVoidBridge (inv3D_C)
open ExactFlickerTheorem.RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge (burauMat gaussMatDag squierH2 squierH3 squierH2_burau_unitary squierH3_burau_unitary)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge (GaussRat gaussRatConj gaussRatConj_mul gaussRatNormSq)
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge (log_two_atanh_threeTerm_sandwich)

@[expose] public section

/-! # Run 23 (`24-M1`) — Smooth Inverse-Flicker Weil DC/AC, Sharp `wOrth` Abel & `5iBER` Group Bridge
Quarantined `ℝ`/`ℂ` bridge (`LAW-5`, `< 450`L, purely finite-sum / algebraic, zero fractional powers):
1. Run 34 clipped first-owner pullback + `invFlickerProd` weld, `2^{|P|}-1` discrepancy, Abel transfer, `lcm(1..D)` (`R34-GUARD-09`), Möbius replay;
2. Sharp full-tile `wOrth` prefix-sum norm `W(d-1)/2`, `2×`-sharper Abel bound, and `W=6, d=2` equality witness;
3. `R34-GUARD-05` central-spline negativity (`∀ h ≥ 15`), whitened DC/AC PSD, and congruence invariance (`R34-GUARD-08`);
4. `#085` Klein-4 orbit-stabilizer + `15-M5`/`16-M3` weld, Squier braid-word unitarity, and Schur block-diagonalization. -/

-- Section 1: Clipped First-Owner Pullback, `2^|P|-1` Discrepancy, `lcm(1..D)` & Möbius Replay

/-- Discrete Abel summation by parts on `Finset.range (K + 1)` with prefix sums `∑_{i ≤ j} a i`. -/
theorem discrete_abel_summation_by_parts (K : ℕ) (a b : ℕ → ℝ) :
    ∑ j ∈ Finset.range (K + 1), a j * b j = (∑ i ∈ Finset.range (K + 1), a i) * b K +
      ∑ j ∈ Finset.range K, (∑ i ∈ Finset.range (j + 1), a i) * (b j - b (j + 1)) := by
  induction K with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ (fun j => a j * b j) (k + 1), ih, Finset.sum_range_succ (fun j => (∑ i ∈ Finset.range (j + 1), a i) * (b j - b (j + 1))) k, Finset.sum_range_succ a (k + 1)]; ring

private lemma le_mul_iff_ceil_div_le {A u d : ℕ} (hd : 0 < d) : A ≤ d * u ↔ (A + d - 1) / d ≤ u := by
  have h1 : A + d - 1 + 1 = A + d := Nat.sub_add_cancel (le_trans hd (Nat.le_add_left d A))
  exact ⟨fun h => Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (by nlinarith)), fun h => by have := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_of_le h); nlinarith⟩
private lemma mul_lt_iff_lt_ceil_div {B u d : ℕ} (hd : 0 < d) : d * u < B ↔ u < (B + d - 1) / d := by rw [← not_le, ← not_le, le_mul_iff_ceil_div_le hd]
private lemma coprime_iff_pf_not_dvd {u W : ℕ} (hW : 1 ≤ W) : Nat.Coprime u W ↔ ∀ p ∈ W.primeFactors, ¬ p ∣ u := by
  have hW0 : W ≠ 0 := by linarith
  refine ⟨fun hc p hp hpu => (Nat.mem_primeFactors.mp hp).1.not_dvd_one (hc ▸ Nat.dvd_gcd hpu (Nat.mem_primeFactors.mp hp).2.1), fun h => ?_⟩
  by_contra hnc; set g := Nat.gcd u W
  exact h g.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hnc, dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right u W), hW0⟩) (dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left u W))

/-- **Run 34 Clipped First-Owner Pullback Bijection:** `W`-clear composites in `[A, B)` with least
    prime factor `d` correspond bijectively to `P`-clear cofactors `u ∈ [max d ⌈A/d⌉, ⌈B/d⌉)`. -/
theorem clipped_firstOwner_pullback_iff {A B W d n : ℕ} (hA : 2 ≤ A) (_hAB : A ≤ B) (hW : 1 ≤ W)
    (hd : Nat.Prime d) (hdW : Nat.Coprime d W) :
    let P := W.primeFactors ∪ (Finset.range d).filter Nat.Prime
    (n ∈ Finset.Ico A B ∧ ¬ Nat.Prime n ∧ Nat.Coprime n W ∧ n.minFac = d) ↔
      ∃ u : ℕ, n = d * u ∧ max d ((A + d - 1) / d) ≤ u ∧ u < (B + d - 1) / d ∧ ∀ p ∈ P, ¬ p ∣ u := by
  dsimp only; set P := W.primeFactors ∪ (Finset.range d).filter Nat.Prime; constructor
  · rintro ⟨hnIco, hnp, hcop, hmf⟩; obtain ⟨hAn, hnB⟩ := Finset.mem_Ico.mp hnIco; have hdvd : d ∣ n := hmf ▸ Nat.minFac_dvd n
    refine ⟨n / d, (Nat.mul_div_cancel' hdvd).symm, max_le
        (Nat.le_of_mul_le_mul_left (by rw [Nat.mul_div_cancel' hdvd, ← sq]; exact hmf ▸ Nat.minFac_sq_le_self (by linarith) hnp) hd.pos)
        ((le_mul_iff_ceil_div_le hd.pos).mp (by rw [Nat.mul_div_cancel' hdvd]; exact hAn)),
      (mul_lt_iff_lt_ceil_div hd.pos).mp (by rw [Nat.mul_div_cancel' hdvd]; exact hnB), fun p hp hpu => ?_⟩
    rcases Finset.mem_union.mp hp with hpW | hpd
    · exact (coprime_iff_pf_not_dvd hW).mp ((Nat.coprime_mul_iff_left.mp (by rw [Nat.mul_div_cancel' hdvd]; exact hcop)).2) p hpW hpu
    · obtain ⟨hpr, hpp⟩ := Finset.mem_filter.mp hpd
      linarith [Nat.minFac_le_of_dvd hpp.two_le (dvd_trans hpu (Nat.div_dvd_of_dvd hdvd)), Finset.mem_range.mp hpr]
  · rintro ⟨u, rfl, hlo, hhi, hclear⟩; have hdu : d ≤ u := le_trans (le_max_left _ _) hlo
    have hnp : ¬ Nat.Prime (d * u) := fun hpr => by rcases hpr.eq_one_or_self_of_dvd d (dvd_mul_right d u) with h1 | hself <;> nlinarith [hd.two_le]
    have hmf : (d * u).minFac = d := (eq_or_lt_of_le (Nat.minFac_le_of_dvd hd.two_le (dvd_mul_right d u))).resolve_right fun hlt => by
      have hpr_m := Nat.minFac_prime (by nlinarith [hd.two_le] : d * u ≠ 1)
      rcases hpr_m.dvd_mul.mp (Nat.minFac_dvd (d * u)) with hmd | hmu
      · exact (hd.eq_one_or_self_of_dvd _ hmd).elim hpr_m.ne_one (fun he => by linarith)
      · exact hclear _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpr_m⟩)) hmu
    exact ⟨Finset.mem_Ico.mpr ⟨(le_mul_iff_ceil_div_le hd.pos).mpr (le_trans (le_max_right _ _) hlo), (mul_lt_iff_lt_ceil_div hd.pos).mpr hhi⟩,
      hnp, Nat.coprime_mul_iff_left.mpr ⟨hdW, (coprime_iff_pf_not_dvd hW).mpr fun p hpW => hclear p (Finset.mem_union_left _ hpW)⟩, hmf⟩

/-- **`16-M3.invFlickerProd` ↔ Run 34 Clipped First-Owner Pullback Weld on `fullWaveTile W q`:** -/
theorem fullWaveTile_invFlickerProd_zero_pullback_iff {W q d n : ℕ}
    (hW : 2 ≤ W) (hq : 1 ≤ q) (hqW : q + 1 ≤ W) (hd : Nat.Prime d) (hdW : Nat.Coprime d W) :
    let P := W.primeFactors ∪ (Finset.range d).filter Nat.Prime
    (n ∈ fullWaveTile W q ∧ invFlickerProd W n = 0 ∧ Nat.Coprime n W ∧ n.minFac = d) ↔
      ∃ u : ℕ, n = d * u ∧ max d ((q * W + d - 1) / d) ≤ u ∧ u < ((q + 1) * W + d - 1) / d ∧ ∀ p ∈ P, ¬ p ∣ u :=
  (and_congr_right fun hn => by rw [((obstruction_inverseFlicker_exact_complement_on_fullWaveTile hW hq hqW).1 n hn).2.2.2]).trans
    (clipped_firstOwner_pullback_iff (A := q * W) (B := (q + 1) * W) (n := n) (by nlinarith) (by nlinarith) (by linarith) hd hdW)

/-- Count of integers in `[l, r)` clearing every prime in `P`. -/
def clearCount (P : Finset ℕ) (l r : ℕ) : ℕ := ((Finset.Ico l r).filter (fun u => ∀ p ∈ P, ¬ p ∣ u)).card
private lemma prod_one_sub {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∏ x ∈ s, (1 - f x) = ∑ J ∈ s.powerset, (-1 : ℝ) ^ J.card * ∏ x ∈ J, f x := by
  simp_rw [sub_eq_add_neg, add_comm (1 : ℝ), Finset.prod_add, Finset.prod_const_one, mul_one, Finset.prod_neg]
private lemma prime_finset_prod_dvd_iff {J : Finset ℕ} (hJ : ∀ p ∈ J, Nat.Prime p) (u : ℕ) : (∏ p ∈ J, p) ∣ u ↔ ∀ p ∈ J, p ∣ u := by
  induction J using Finset.induction with | empty => simp | insert a s ha ih =>
    have hsP : ∀ p ∈ s, Nat.Prime p := fun p hp => hJ p (Finset.mem_insert_of_mem hp)
    have hcop := Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes (hJ a (Finset.mem_insert_self a s)) (hsP p hp)).mpr (fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha]
    exact ⟨fun h p hp => (Finset.mem_insert.mp hp).elim (fun h1 => h1 ▸ dvd_trans (dvd_mul_right _ _) h) (fun hps => (ih hsP).mp (dvd_trans (dvd_mul_left _ _) h) p hps),
      fun h => hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s)) ((ih hsP).mpr fun p hp => h p (Finset.mem_insert_of_mem hp))⟩
private lemma multCount_discrepancy_lt_one {a l r : ℕ} (ha : 0 < a) (hlr : l ≤ r) :
    |(((Finset.Ico l r).filter (fun u => a ∣ u)).card : ℝ) - ((r : ℝ) - (l : ℝ)) / (a : ℝ)| < 1 := by
  have him : (Finset.Ico l r).filter (fun u => a ∣ u) = (Finset.Ico ((l + a - 1) / a) ((r + a - 1) / a)).image (fun k => a * k) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]; constructor
    · rintro ⟨⟨hl, hr⟩, ⟨k, rfl⟩⟩; exact ⟨k, ⟨(le_mul_iff_ceil_div_le ha).mp hl, (mul_lt_iff_lt_ceil_div ha).mp hr⟩, rfl⟩
    · rintro ⟨k, ⟨hl, hr⟩, rfl⟩; exact ⟨⟨(le_mul_iff_ceil_div_le ha).mpr hl, (mul_lt_iff_lt_ceil_div ha).mpr hr⟩, dvd_mul_right a k⟩
  have hcard : ((Finset.Ico l r).filter (fun u => a ∣ u)).card = (r + a - 1) / a - (l + a - 1) / a := by
    rw [him, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left ha h), Nat.card_Ico]
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hceil : ∀ x : ℕ, (0 : ℝ) ≤ (((x + a - 1) / a : ℕ) : ℝ) - (x : ℝ) / (a : ℝ) ∧ (((x + a - 1) / a : ℕ) : ℝ) - (x : ℝ) / (a : ℝ) < 1 := fun x => by
    have h1 : x + a - 1 + 1 = x + a := Nat.sub_add_cancel (le_trans ha (Nat.le_add_left a x))
    have hlo : (x : ℝ) ≤ (a : ℝ) * (((x + a - 1) / a : ℕ) : ℝ) := by exact_mod_cast (show x ≤ a * ((x + a - 1) / a) by have := Nat.div_add_mod (x + a - 1) a; have := Nat.mod_lt (x + a - 1) ha; nlinarith)
    have hhi : (a : ℝ) * (((x + a - 1) / a : ℕ) : ℝ) < (x : ℝ) + (a : ℝ) := by exact_mod_cast (show a * ((x + a - 1) / a) < x + a by have := Nat.mul_div_le (x + a - 1) a; linarith)
    have hmul : (a : ℝ) * ((((x + a - 1) / a : ℕ) : ℝ) - (x : ℝ) / (a : ℝ)) = (a : ℝ) * (((x + a - 1) / a : ℕ) : ℝ) - (x : ℝ) := by field_simp [haR.ne']
    exact ⟨by nlinarith, by nlinarith⟩
  rw [hcard, Nat.cast_sub (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hlr a) 1)),
    show (((r + a - 1) / a : ℕ) : ℝ) - (((l + a - 1) / a : ℕ) : ℝ) - ((r : ℝ) - (l : ℝ)) / (a : ℝ) =
      ((((r + a - 1) / a : ℕ) : ℝ) - (r : ℝ) / (a : ℝ)) - ((((l + a - 1) / a : ℕ) : ℝ) - (l : ℝ) / (a : ℝ)) by ring, abs_lt]
  exact ⟨by linarith [(hceil r).1, (hceil l).2], by linarith [(hceil r).2, (hceil l).1]⟩

/-- **Run 34 Width-Independent `2^{|P|} - 1` Clear-Count Discrepancy Bound (`∀ l ≤ r`):** -/
theorem prefix_clear_discrepancy_le_twoPow_sub_one {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {l r : ℕ} (hlr : l ≤ r) :
    |(clearCount P l r : ℝ) - (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ((r : ℝ) - (l : ℝ))| ≤ (2 : ℝ) ^ P.card - 1 := by
  have hpt : ∀ u : ℕ, (if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) = ∑ J ∈ P.powerset, (-1 : ℝ) ^ J.card * (if (∏ p ∈ J, p) ∣ u then (1 : ℝ) else 0) := fun u => by
    have h1 : (if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) = ∏ p ∈ P, (1 - (if p ∣ u then (1 : ℝ) else 0)) := by
      by_cases hall : ∀ p ∈ P, ¬ p ∣ u
      · rw [ite_eq_left hall]; exact (Finset.prod_eq_one fun p hp => by rw [ite_eq_right (hall p hp), sub_zero]).symm
      · rw [ite_eq_right hall]; push Not at hall; obtain ⟨p, hp, hpu⟩ := hall; exact (Finset.prod_eq_zero hp (by rw [ite_eq_left hpu, sub_self])).symm
    rw [h1, prod_one_sub]; refine Finset.sum_congr rfl fun J hJ => ?_; congr 1
    have hJP : ∀ p ∈ J, Nat.Prime p := fun p hp => hP p (Finset.mem_powerset.mp hJ hp)
    by_cases hdvd : (∏ p ∈ J, p) ∣ u
    · rw [ite_eq_left hdvd]; exact Finset.prod_eq_one fun p hp => ite_eq_left ((prime_finset_prod_dvd_iff hJP u).mp hdvd p hp)
    · rw [ite_eq_right hdvd]; have hex : ∃ p ∈ J, ¬ p ∣ u := by by_contra hall; push Not at hall; exact hdvd ((prime_finset_prod_dvd_iff hJP u).mpr hall)
      obtain ⟨p, hp, hnp⟩ := hex; exact Finset.prod_eq_zero hp (ite_eq_right hnp)
  have hclear_eq : (clearCount P l r : ℝ) = ∑ J ∈ P.powerset, (-1 : ℝ) ^ J.card * (((Finset.Ico l r).filter (fun u => (∏ p ∈ J, p) ∣ u)).card : ℝ) := by
    rw [show (clearCount P l r : ℝ) = ∑ u ∈ Finset.Ico l r, (if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) by unfold clearCount; rw [← Finset.sum_filter]; simp,
      Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_comm]; exact Finset.sum_congr rfl fun J _ => by rw [← Finset.mul_sum, ← Finset.sum_filter]; simp
  have hdens_eq : (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ((r : ℝ) - (l : ℝ)) = ∑ J ∈ P.powerset, (-1 : ℝ) ^ J.card * (((r : ℝ) - (l : ℝ)) / ((∏ p ∈ J, p : ℕ) : ℝ)) := by
    rw [prod_one_sub, Finset.sum_mul]; exact Finset.sum_congr rfl fun J _ => by rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]; ring
  rw [hclear_eq, hdens_eq, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun J _ => by ring : ∀ J ∈ P.powerset, (-1 : ℝ) ^ J.card * (((Finset.Ico l r).filter (fun u => (∏ p ∈ J, p) ∣ u)).card : ℝ) -
      (-1 : ℝ) ^ J.card * (((r : ℝ) - (l : ℝ)) / ((∏ p ∈ J, p : ℕ) : ℝ)) = (-1 : ℝ) ^ J.card * ((((Finset.Ico l r).filter (fun u => (∏ p ∈ J, p) ∣ u)).card : ℝ) - ((r : ℝ) - (l : ℝ)) / ((∏ p ∈ J, p : ℕ) : ℝ))),
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset P),
    show (-1 : ℝ) ^ (∅ : Finset ℕ).card * ((((Finset.Ico l r).filter (fun u => (∏ p ∈ (∅ : Finset ℕ), p) ∣ u)).card : ℝ) - ((r : ℝ) - (l : ℝ)) / ((∏ p ∈ (∅ : Finset ℕ), p : ℕ) : ℝ)) = 0 by
      simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, one_dvd, Finset.filter_true, Nat.card_Ico, Nat.cast_sub hlr, Nat.cast_one, div_one, sub_self], zero_add]
  calc _ ≤ ∑ J ∈ P.powerset.erase ∅, |(-1 : ℝ) ^ J.card * ((((Finset.Ico l r).filter (fun u => (∏ p ∈ J, p) ∣ u)).card : ℝ) - ((r : ℝ) - (l : ℝ)) / ((∏ p ∈ J, p : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ P.powerset.erase ∅, (1 : ℝ) := Finset.sum_le_sum fun J hJ => by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact le_of_lt (multCount_discrepancy_lt_one (Finset.prod_pos fun p hp => (hP p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hJ) hp)).pos) hlr)
    _ = (2 : ℝ) ^ P.card - 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.empty_mem_powerset P), Finset.card_powerset, Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl

/-- **Run 34 Abel-Summed Weighted Pullback Error Transfer:** -/
theorem weighted_pullback_abel_error_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {l r : ℕ} (hlr : l < r) (w : ℕ → ℝ) :
    let ρ := ∏ p ∈ P, (1 - 1 / (p : ℝ))
    |∑ u ∈ Finset.Ico l r, ((if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - ρ) * w u| ≤
      ((2 : ℝ) ^ P.card - 1) * (|w (r - 1)| + ∑ u ∈ Finset.Ico l (r - 1), |w u - w (u + 1)|) := by
  dsimp only; set ρ := ∏ p ∈ P, (1 - 1 / (p : ℝ)); set K := r - 1 - l
  have hrm1 : l + K = r - 1 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt hlr)
  have hr_eq : l + (K + 1) = r := by have := Nat.sub_add_cancel (by linarith : 1 ≤ r); linarith
  set a : ℕ → ℝ := fun j => (if ∀ p ∈ P, ¬ p ∣ (l + j) then (1 : ℝ) else 0) - ρ
  have hC : ∀ k : ℕ, |∑ i ∈ Finset.range (k + 1), a i| ≤ (2 : ℝ) ^ P.card - 1 := fun k => by
    have hc : (clearCount P l (l + (k + 1)) : ℝ) = ∑ i ∈ Finset.range (k + 1), (if ∀ p ∈ P, ¬ p ∣ (l + i) then (1 : ℝ) else 0) := by
      unfold clearCount; rw [show ((Finset.Ico l (l + (k + 1))).filter (fun u => ∀ p ∈ P, ¬ p ∣ u)).card = ∑ u ∈ Finset.Ico l (l + (k + 1)), if ∀ p ∈ P, ¬ p ∣ u then 1 else 0 by rw [← Finset.sum_filter]; simp, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]; push_cast; rfl
    rw [show ∑ i ∈ Finset.range (k + 1), a i = (clearCount P l (l + (k + 1)) : ℝ) - ρ * (((l + (k + 1) : ℕ) : ℝ) - (l : ℝ)) by
      dsimp only [a]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]; push_cast; ring]
    exact prefix_clear_discrepancy_le_twoPow_sub_one hP (Nat.le_add_right l (k + 1))
  have hvar : ∑ j ∈ Finset.range K, |w (l + j) - w (l + (j + 1))| = ∑ u ∈ Finset.Ico l (r - 1), |w u - w (u + 1)| := by
    rw [← hrm1, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]; exact Finset.sum_congr rfl fun j _ => by rw [add_assoc]
  rw [show ∑ u ∈ Finset.Ico l r, ((if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - ρ) * w u = ∑ j ∈ Finset.range (K + 1), a j * w (l + j) by rw [← hr_eq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left],
    discrete_abel_summation_by_parts K a (fun j => w (l + j))]
  have h1 : |(∑ i ∈ Finset.range (K + 1), a i) * w (l + K)| ≤ ((2 : ℝ) ^ P.card - 1) * |w (r - 1)| := by rw [hrm1, abs_mul]; exact mul_le_mul_of_nonneg_right (hC K) (abs_nonneg _)
  have h2 : |∑ j ∈ Finset.range K, (∑ i ∈ Finset.range (j + 1), a i) * (w (l + j) - w (l + (j + 1)))| ≤ ((2 : ℝ) ^ P.card - 1) * ∑ u ∈ Finset.Ico l (r - 1), |w u - w (u + 1)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => show |(∑ i ∈ Finset.range (j + 1), a i) * (w (l + j) - w (l + (j + 1)))| ≤ ((2 : ℝ) ^ P.card - 1) * |w (l + j) - w (l + (j + 1))| by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC j) (abs_nonneg _)).trans_eq (by rw [← Finset.mul_sum, hvar]))
  linarith [abs_add_le ((∑ i ∈ Finset.range (K + 1), a i) * w (l + K)) (∑ j ∈ Finset.range K, (∑ i ∈ Finset.range (j + 1), a i) * (w (l + j) - w (l + (j + 1))))]

/-- **Cutoff-Free Arbitrary-Depth `lcm(1..D)` Divisibility (`R34-GUARD-09` Repair):** -/
theorem arbitrary_depth_lcm_divides_all_rungs :
    (∀ D e : ℕ, 1 ≤ e → e ≤ D → e ∣ (Finset.Icc 1 D).lcm id) ∧
    (Finset.Icc 1 15).lcm id = 360360 ∧ ¬ (16 ∣ 360360) ∧ (Finset.Icc 1 16).lcm id = 720720 ∧ (Finset.Icc 1 17).lcm id = 12252240 := by
  have hlcm : ∀ n : ℕ, (Finset.Icc 1 (n + 1)).lcm id = Nat.lcm (n + 1) ((Finset.Icc 1 n).lcm id) := fun n => by
    have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl (fun hlt => Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩),
        fun hx => hx.elim (fun h => by rw [h]; exact ⟨Nat.succ_pos n, le_rfl⟩) (fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩)⟩
    rw [h, Finset.lcm_insert, id_eq]; rfl
  have h15 : (Finset.Icc 1 15).lcm id = 360360 := by simp only [hlcm, Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.lcm_empty]; norm_num [Nat.lcm]
  have h16 : (Finset.Icc 1 16).lcm id = 720720 := by rw [hlcm 15, h15]; norm_num [Nat.lcm]
  exact ⟨fun _ _ h1 hD => Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, hD⟩), h15, by norm_num, h16, by rw [hlcm 16, h16]; norm_num [Nat.lcm]⟩

/-- Elementary squarefree Möbius function `μ(d)` (zero `ArithmeticFunction` bloat). -/
def muNat (d : ℕ) : ℤ := if Squarefree d then (-1 : ℤ) ^ d.primeFactors.card else 0
private lemma sum_divisors_muNat {k : ℕ} (hk : 1 ≤ k) : ∑ d ∈ k.divisors, (muNat d : ℝ) = if k = 1 then 1 else 0 := by
  by_cases hk1 : k = 1; · subst hk1; simp [muNat]
  · rw [ite_eq_right hk1]; set p := k.minFac; have hp : Nat.Prime p := Nat.minFac_prime hk1; have hpk : p ∣ k := Nat.minFac_dvd k
    have hk0 : k ≠ 0 := by linarith
    set S := k.divisors.filter Squarefree
    have hS : ∑ d ∈ k.divisors, (muNat d : ℝ) = ∑ d ∈ S, (muNat d : ℝ) := by
      have h0 : ∑ d ∈ k.divisors.filter (fun d => ¬ Squarefree d), (muNat d : ℝ) = 0 := Finset.sum_eq_zero fun d hd => by simp [muNat, (Finset.mem_filter.mp hd).2]
      rw [← Finset.sum_filter_add_sum_filter_not k.divisors Squarefree, h0, add_zero]
    have hpair : S.filter (fun d => p ∣ d) = (S.filter (fun d => ¬ p ∣ d)).image (fun d => p * d) := by
      ext x; simp only [S, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]; constructor
      · rintro ⟨⟨⟨hxk, _⟩, hsq⟩, hpx⟩
        exact ⟨x / p, ⟨⟨⟨dvd_trans (Nat.div_dvd_of_dvd hpx) hxk, hk0⟩, hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpx)⟩, fun hpd => hp.not_isUnit (hsq p (by rw [← Nat.mul_div_cancel' hpx]; exact mul_dvd_mul_left p hpd))⟩, Nat.mul_div_cancel' hpx⟩
      · rintro ⟨d, ⟨⟨⟨hdk, _⟩, hsq⟩, hnpd⟩, rfl⟩; have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnpd
        exact ⟨⟨⟨hcop.mul_dvd_of_dvd_of_dvd hpk hdk, hk0⟩, (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq⟩⟩, dvd_mul_right p d⟩
    rw [hS, ← Finset.sum_filter_add_sum_filter_not S (fun d => p ∣ d), hpair, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.sum_congr rfl fun d hd => ?_, Finset.sum_neg_distrib, neg_add_cancel]
    obtain ⟨hSd, hnpd⟩ := Finset.mem_filter.mp hd; have hsq : Squarefree d := (Finset.mem_filter.mp hSd).2
    have hsq_pd : Squarefree (p * d) := (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hnpd)).mpr ⟨hp.squarefree, hsq⟩
    have hpf : (p * d).primeFactors = insert p d.primeFactors := by rw [Nat.primeFactors_mul hp.ne_zero hsq.ne_zero, hp.primeFactors]; ext x; simp
    simp only [muNat, ite_eq_left hsq_pd, ite_eq_left hsq, hpf, Finset.card_insert_of_notMem (fun hm => hnpd (Nat.mem_primeFactors.mp hm).2.1), pow_succ]; push_cast; ring

/-- **Run 34 `PS_SQ` Signed Square-Dilation Möbius Replay Identity:** -/
theorem signed_square_dilation_replay_identity (Λ f : ℕ → ℝ) :
    (∀ m : ℕ, 1 ≤ m → ∑ d ∈ m.divisors, (muNat d : ℝ) * (∑ u ∈ (m / d).divisors, Λ u) * f (m ^ 2) = Λ m * f (m ^ 2)) ∧
    (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (∑ d ∈ m.divisors, (muNat d : ℝ) * (∑ u ∈ (m / d).divisors, Λ u)) * f (m ^ 2) = ∑ m ∈ Finset.Icc 1 M, Λ m * f (m ^ 2)) := by
  have hsingle : ∀ m : ℕ, 1 ≤ m → ∑ d ∈ m.divisors, (muNat d : ℝ) * (∑ u ∈ (m / d).divisors, Λ u) = Λ m := fun m hm => by
    have hm0 : m ≠ 0 := by linarith
    have hdiv_iff : ∀ d u : ℕ, d ∣ m → (u ∣ m / d ↔ d * u ∣ m) := fun d u hdm => by
      have h1 : d * u ∣ m ↔ d * u ∣ d * (m / d) := by rw [Nat.mul_div_cancel' hdm]
      exact (mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos hdm hm).ne').symm.trans h1.symm
    have hpair : ∀ d ∈ m.divisors, (muNat d : ℝ) * (∑ u ∈ (m / d).divisors, Λ u) = ∑ u ∈ m.divisors, if d * u ∣ m then (muNat d : ℝ) * Λ u else 0 := fun d hd => by
      obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
      have hsub : (m / d).divisors = m.divisors.filter (fun u => d * u ∣ m) := by
        ext u; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨hu, _⟩ => let h := (hdiv_iff d u hdm).mp hu; ⟨⟨dvd_trans (dvd_mul_left u d) h, hm0⟩, h⟩,
          fun ⟨_, hdu⟩ => ⟨(hdiv_iff d u hdm).mpr hdu, (Nat.div_pos (Nat.le_of_dvd hm hdm) (Nat.pos_of_dvd_of_pos hdm hm)).ne'⟩⟩
      rw [Finset.mul_sum, hsub, Finset.sum_filter]
    have hinner : ∀ u ∈ m.divisors, (∑ d ∈ m.divisors, if d * u ∣ m then (muNat d : ℝ) * Λ u else 0) = Λ u * (if m / u = 1 then (1 : ℝ) else 0) := fun u hu => by
      obtain ⟨hum, _⟩ := Nat.mem_divisors.mp hu
      have hmu_pos : 1 ≤ m / u := Nat.div_pos (Nat.le_of_dvd hm hum) (Nat.pos_of_dvd_of_pos hum hm)
      have hsub : m.divisors.filter (fun d => d * u ∣ m) = (m / u).divisors := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨fun ⟨_, hdu⟩ => ⟨(hdiv_iff u d hum).mpr (mul_comm d u ▸ hdu), by linarith⟩,
          fun ⟨hd, _⟩ => let h := mul_comm u d ▸ (hdiv_iff u d hum).mp hd; ⟨⟨dvd_trans (dvd_mul_right d u) h, hm0⟩, h⟩⟩
      rw [← Finset.sum_filter, hsub, ← Finset.sum_mul, mul_comm, sum_divisors_muNat hmu_pos]
    rw [Finset.sum_congr rfl hpair, Finset.sum_comm, Finset.sum_congr rfl hinner, Finset.sum_eq_single m]
    · rw [Nat.div_self hm, ite_eq_left rfl, mul_one]
    · intro u hu hum; rw [ite_eq_right (fun h1 => hum (by have := Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1; rw [h1, mul_one] at this; exact this)), mul_zero]
    · exact fun hnot => absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩) hnot
  exact ⟨fun m hm => by rw [← Finset.sum_mul, hsingle m hm], fun M => Finset.sum_congr rfl fun m hm => by rw [hsingle m (Finset.mem_Icc.mp hm).1]⟩

-- Section 2: Run 34 Exact Sharp Full-Tile `wOrth` Abel Bound (`2×` Sharper)

/-- **Exact Sharp Full-Tile `wOrth` Prefix-Sum Norm (`∑_{j < W} |C_j| = W(d - 1)/2`):** -/
theorem fullTile_wOrth_prefix_sum_abs_eq {W q d : ℕ} (hW : 1 ≤ W) (hd : 2 ≤ d) (hdW : d ∣ W) :
    (∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), (wOrth d (q * W + i) 0 : ℝ) = (d : ℝ) - 1 - ((j % d : ℕ) : ℝ)) ∧
    (∑ i ∈ Finset.range W, (wOrth d (q * W + i) 0 : ℝ) = 0) ∧
    (∑ j ∈ Finset.range W, |∑ i ∈ Finset.range (j + 1), (wOrth d (q * W + i) 0 : ℝ)| = (W : ℝ) * ((d : ℝ) - 1) / 2) := by
  have hd_pos : 0 < d := by linarith
  obtain ⟨m, rfl⟩ := hdW
  have hmod : ∀ i : ℕ, (q * (d * m) + i) % d = i % d := fun i => by rw [show q * (d * m) + i = i + (q * m) * d by ring, Nat.add_mul_mod_self_right]
  have hpref : ∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), (wOrth d (q * (d * m) + i) 0 : ℝ) = (d : ℝ) - 1 - ((j % d : ℕ) : ℝ) := fun j => by
    induction j with | zero => have h0 := hmod 0; rw [add_zero, Nat.zero_mod] at h0; simp [wOrth, h0] | succ k ih =>
      rw [Finset.sum_range_succ, ih]; have hmod1 : (k + 1) % d = (k % d + 1) % d := by rw [Nat.add_mod, Nat.mod_eq_of_lt (by linarith : 1 < d)]
      rcases eq_or_lt_of_le (Nat.add_one_le_iff.mpr (Nat.mod_lt k hd_pos)) with heq | hlt
      · have hk1 : (k + 1) % d = 0 := by rw [hmod1, heq, Nat.mod_self]
        have hw : (wOrth d (q * (d * m) + (k + 1)) 0 : ℝ) = (d : ℝ) - 1 := by unfold wOrth; rw [hmod, hk1, Nat.zero_mod, ite_eq_left rfl]; push_cast; rfl
        have heqR : ((k % d : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast heq
        rw [hw, hk1]; push_cast; linarith
      · have hk1 : (k + 1) % d = k % d + 1 := by rw [hmod1, Nat.mod_eq_of_lt hlt]
        have hw : (wOrth d (q * (d * m) + (k + 1)) 0 : ℝ) = -1 := by unfold wOrth; rw [hmod, hk1, Nat.zero_mod, ite_eq_right (Nat.succ_ne_zero _)]; push_cast; rfl
        rw [hw, hk1]; push_cast; ring
  have hm1 : 1 ≤ m := by by_contra hm0; have := Nat.eq_zero_of_not_pos (by linarith : ¬ 0 < m); rw [this, mul_zero] at hW; linarith
  have hW_zero : ∑ i ∈ Finset.range (d * m), (wOrth d (q * (d * m) + i) 0 : ℝ) = 0 := by
    have h1 := hpref (d * m - 1); rw [Nat.sub_add_cancel hW] at h1
    have hdecomp : d * m - 1 = (d - 1) + (m - 1) * d := by have := Nat.sub_add_cancel (by linarith : 1 ≤ d); have := Nat.sub_add_cancel hm1; have := Nat.sub_add_cancel hW; nlinarith
    rw [h1, hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.sub_lt hd_pos Nat.zero_lt_one), Nat.cast_sub (by linarith)]; push_cast; ring
  have hblock : ∑ r ∈ Finset.range d, ((d : ℝ) - 1 - (r : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have hsr : ∀ n : ℕ, ∑ r ∈ Finset.range n, (r : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := fun n => by induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsr d]; ring
  have hblocks : ∀ k : ℕ, ∑ j ∈ Finset.range (k * d), ((d : ℝ) - 1 - ((j % d : ℕ) : ℝ)) = ((k * d : ℕ) : ℝ) * ((d : ℝ) - 1) / 2 := fun k => by
    induction k with | zero => simp | succ k ih =>
      rw [show (k + 1) * d = k * d + d by ring, Finset.sum_range_add, ih, Finset.sum_congr rfl (fun r hr => by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]), hblock]; push_cast; ring
  refine ⟨hpref, hW_zero, ?_⟩; rw [Finset.sum_congr rfl fun j _ => by rw [hpref j, abs_of_nonneg]; linarith [show ((j % d : ℕ) : ℝ) + 1 ≤ (d : ℝ) from by exact_mod_cast Nat.add_one_le_iff.mpr (Nat.mod_lt j hd_pos)], mul_comm d m]; exact hblocks m

/-- **Run 34 `2×`-Sharper Full-Tile `wOrth` Abel Bound on `fullWaveTile W q`:** -/
theorem fullTile_wOrth_abel_sharp_bound {W q d : ℕ} (hW : 1 ≤ W) (hd : 2 ≤ d) (hdW : d ∣ W)
    (b : ℕ → ℝ) {M_diff : ℝ} (hM : ∀ j < W - 1, |b j - b (j + 1)| ≤ M_diff) :
    |∑ n ∈ fullWaveTile W q, (wOrth d n 0 : ℝ) * b (n - q * W)| ≤ ((W : ℝ) * ((d : ℝ) - 1) / 2) * M_diff ∧
    |∑ j ∈ Finset.range W, (wOrth d (q * W + j) 0 : ℝ) * b j| ≤ ((W : ℝ) * ((d : ℝ) - 1) / 2) * M_diff := by
  obtain ⟨_, hW_zero, habs_eq⟩ := fullTile_wOrth_prefix_sum_abs_eq (q := q) hW hd hdW
  have htile : ∑ n ∈ fullWaveTile W q, (wOrth d n 0 : ℝ) * b (n - q * W) = ∑ j ∈ Finset.range W, (wOrth d (q * W + j) 0 : ℝ) * b j := by
    unfold fullWaveTile Topologies.CoordinateGridTopology.waveGridFinset
    rw [Finset.sum_Ico_eq_sum_range, show (q + 1) * W - q * W = W by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel_left]
  have hab := discrete_abel_summation_by_parts (W - 1) (fun i => (wOrth d (q * W + i) 0 : ℝ)) b
  rw [Nat.sub_add_cancel hW, hW_zero, zero_mul, zero_add] at hab
  have habs_m1 : ∑ j ∈ Finset.range (W - 1), |∑ i ∈ Finset.range (j + 1), (wOrth d (q * W + i) 0 : ℝ)| = (W : ℝ) * ((d : ℝ) - 1) / 2 := by
    have hstep := Finset.sum_range_succ (fun j => |∑ i ∈ Finset.range (j + 1), (wOrth d (q * W + i) 0 : ℝ)|) (W - 1)
    rw [Nat.sub_add_cancel hW, hW_zero, abs_zero, add_zero] at hstep; linarith
  have hrange : |∑ j ∈ Finset.range W, (wOrth d (q * W + j) 0 : ℝ) * b j| ≤ ((W : ℝ) * ((d : ℝ) - 1) / 2) * M_diff := by
    rw [hab]; exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj =>
      show |(∑ i ∈ Finset.range (j + 1), (wOrth d (q * W + i) 0 : ℝ)) * (b j - b (j + 1))| ≤
        |∑ i ∈ Finset.range (j + 1), (wOrth d (q * W + i) 0 : ℝ)| * M_diff by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM j (Finset.mem_range.mp hj)) (abs_nonneg _)).trans_eq (by rw [← Finset.sum_mul, habs_m1]))
  exact ⟨htile ▸ hrange, hrange⟩

/-- **Exact Sharpness Witness (`W = 6, d = 2, b j = j`, Attaining Equality `= 3`):** -/
theorem fullTile_wOrth_abel_equality_witness_6_2 (q : ℕ) :
    |∑ j ∈ Finset.range 6, (wOrth 2 (q * 6 + j) 0 : ℝ) * (j : ℝ)| = 3 ∧ ((6 : ℝ) * ((2 : ℝ) - 1) / 2) * 1 = 3 := by
  have hmod : ∀ j : ℕ, (q * 6 + j) % 2 = j % 2 := fun j => by rw [show q * 6 + j = j + (3 * q) * 2 by ring, Nat.add_mul_mod_self_right]
  refine ⟨?_, by norm_num⟩; simp only [Finset.sum_range_succ, Finset.sum_range_zero, wOrth, hmod]; norm_num

-- Section 3: `R34-GUARD-05` Central-Spline Negativity & Whitened / Congruence Spectral Laws

/-- Run 34 `R34-GUARD-05` spline energy `J(h)`, deviation `E(h)`, and upper envelope `U(h)`. -/
noncomputable def r34SplineJ (h : ℝ) : ℝ := (210 / 151 : ℝ) / h ^ 2 + 8 * (840 / 151 : ℝ) / h ^ 4 + 16 * (6300 / 151 : ℝ) / h ^ 6
noncomputable def r34SplineE (h : ℝ) : ℝ := 16 * (210 / 151 : ℝ) / h ^ 2 + 32 * (840 / 151 : ℝ) / h ^ 4
noncomputable def r34Guard05Envelope (h : ℝ) : ℝ := 17 * r34SplineJ h - (315 / 302 : ℝ) * h + (8 * h + 20) * r34SplineE h

/-- **Run 34 `R34-GUARD-05` Central-Spline Negativity (`∀ h ≥ 15`, Exact Rational Witnesses):** -/
theorem r34_guard05_central_spline_negativity_ge15 :
    r34Guard05Envelope 15 = -18146513 / 15288750 ∧ r34Guard05Envelope 15 < -118 / 100 ∧
    r34Guard05Envelope 20 = -63923769 / 6040000 ∧ r34Guard05Envelope 20 < -1058 / 100 ∧
    (∀ h : ℝ, 15 ≤ h → r34Guard05Envelope h ≤ r34Guard05Envelope 15 ∧ r34Guard05Envelope h < 0) ∧ (2 / 3 : ℝ) < Real.log 2 := by
  have h15 : r34Guard05Envelope 15 = -18146513 / 15288750 := by unfold r34Guard05Envelope r34SplineJ r34SplineE; norm_num
  have h20 : r34Guard05Envelope 20 = -63923769 / 6040000 := by unfold r34Guard05Envelope r34SplineJ r34SplineE; norm_num
  have hexp : ∀ h : ℝ, h ≠ 0 → r34Guard05Envelope h = -(315 / 302 : ℝ) * h + (26880 / 151 : ℝ) / h + (70770 / 151 : ℝ) / h ^ 2 +
      (215040 / 151 : ℝ) / h ^ 3 + (651840 / 151 : ℝ) / h ^ 4 + (1713600 / 151 : ℝ) / h ^ 6 := fun h hh => by unfold r34Guard05Envelope r34SplineJ r34SplineE; field_simp [hh]; ring
  have hmono : ∀ h : ℝ, 15 ≤ h → r34Guard05Envelope h ≤ r34Guard05Envelope 15 := fun h hh => by
    rw [hexp h (by linarith), hexp 15 (by norm_num)]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 26880 / 151) (by norm_num) hh,
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 70770 / 151) (by positivity) (pow_le_pow_left₀ (by norm_num) hh 2),
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 215040 / 151) (by positivity) (pow_le_pow_left₀ (by norm_num) hh 3),
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 651840 / 151) (by positivity) (pow_le_pow_left₀ (by norm_num) hh 4),
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1713600 / 151) (by positivity) (pow_le_pow_left₀ (by norm_num) hh 6)]
  exact ⟨h15, by rw [h15]; norm_num, h20, by rw [h20]; norm_num,
    fun h hh => ⟨hmono h hh, lt_of_le_of_lt (hmono h hh) (by rw [h15]; norm_num)⟩,
    lt_of_lt_of_le (by norm_num : (2 / 3 : ℝ) < 842 / 1215) log_two_atanh_threeTerm_sandwich.1⟩

/-- Real quadratic form `vᵀ M v` on `Fin n → ℝ`. -/
def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ := dotProduct v (M *ᵥ v)
private lemma dotProduct_mulVec_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    dotProduct v (A *ᵥ w) = dotProduct (Aᵀ *ᵥ v) w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Whitened DC/AC PSD & Strict Positivity Criterion:** -/
theorem whitened_dc_ac_psd_of_rayleigh_ge_neg_one {n : ℕ} (D R : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (hD : 0 < quadForm D v) :
    quadForm (D + R) v = quadForm D v + quadForm R v ∧ ((-1 : ℝ) ≤ quadForm R v / quadForm D v ↔ -(quadForm D v) ≤ quadForm R v) ∧
    (-(quadForm D v) ≤ quadForm R v → 0 ≤ quadForm (D + R) v) ∧ (-(quadForm D v) < quadForm R v → 0 < quadForm (D + R) v) ∧
    (|quadForm R v| < quadForm D v → 0 < quadForm (D + R) v) := by
  have hadd : quadForm (D + R) v = quadForm D v + quadForm R v := by unfold quadForm; rw [Matrix.add_mulVec, dotProduct_add]
  exact ⟨hadd, by rw [le_div_iff₀ hD]; ring_nf, fun h => by linarith, fun h => by linarith, fun h => by linarith [(abs_lt.mp h).1]⟩

/-- **Congruence Invariance of Inertia & Generalized Rayleigh Spectrum (`R34-GUARD-08`):** -/
theorem congruence_preserves_posDef_and_rayleigh_spectrum {n : ℕ} (T U : Matrix (Fin n) (Fin n) ℝ) (hUT : U * T = 1) (hTU : T * U = 1) :
    (∀ M : Matrix (Fin n) (Fin n) ℝ, ∀ v : Fin n → ℝ, quadForm (T * M * Tᵀ) v = quadForm M (Tᵀ *ᵥ v)) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ v : Fin n → ℝ, v ≠ 0 → 0 < quadForm (T * M * Tᵀ) v) ↔ (∀ w : Fin n → ℝ, w ≠ 0 → 0 < quadForm M w)) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℝ, (∃ v : Fin n → ℝ, quadForm (T * M * Tᵀ) v < 0) ↔ (∃ w : Fin n → ℝ, quadForm M w < 0)) ∧
    (∀ D R : Matrix (Fin n) (Fin n) ℝ, ∀ v : Fin n → ℝ, quadForm (T * R * Tᵀ) v / quadForm (T * D * Tᵀ) v = quadForm R (Tᵀ *ᵥ v) / quadForm D (Tᵀ *ᵥ v)) := by
  have hT_U : Tᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUT, Matrix.transpose_one]
  have hU_T : Uᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, hTU, Matrix.transpose_one]
  have hpull : ∀ M v, quadForm (T * M * Tᵀ) v = quadForm M (Tᵀ *ᵥ v) := fun M v => by unfold quadForm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
  have hsurj : ∀ w : Fin n → ℝ, Tᵀ *ᵥ (Uᵀ *ᵥ w) = w := fun w => by rw [Matrix.mulVec_mulVec, hT_U, Matrix.one_mulVec]
  have hne : ∀ v : Fin n → ℝ, Tᵀ *ᵥ v ≠ 0 ↔ v ≠ 0 := fun v =>
    ⟨fun h hv => h (by rw [hv, Matrix.mulVec_zero]), fun hv h0 => hv (by have := congrArg (Uᵀ *ᵥ ·) h0; rwa [Matrix.mulVec_mulVec, hU_T, Matrix.one_mulVec, Matrix.mulVec_zero] at this)⟩
  exact ⟨hpull, fun M => ⟨fun h w hw => by have h1 := h (Uᵀ *ᵥ w) ((hne _).mp (by rw [hsurj]; exact hw)); rwa [hpull, hsurj] at h1,
      fun h v hv => by rw [hpull]; exact h _ ((hne v).mpr hv)⟩,
    fun M => ⟨fun ⟨v, hv⟩ => ⟨Tᵀ *ᵥ v, hpull M v ▸ hv⟩, fun ⟨w, hw⟩ => ⟨Uᵀ *ᵥ w, by rw [hpull, hsurj]; exact hw⟩⟩, fun D R v => by rw [hpull R v, hpull D v]⟩

-- Section 4: `5iBER` Complex Group Hardening on `#085` (`V_4`, Squier Braid Words & Schur Split)

/-- Unit-circle inversion `u ↦ 1 / conj(u)` on `ℂ` (welded to `15-M5.inv3D_C 1`). -/
noncomputable def circleInv (u : ℂ) : ℂ := (starRingEnd ℂ u)⁻¹

/-- **`#085` Klein-4 Orbit–Stabilizer Critical-Line Theorem & `15-M5`/`16-M3` Quartet Weld:** -/
theorem mobius085_klein4_orbit_stabilizer_critical_line :
    (∀ u : ℂ, circleInv u = inv3D_C 1 u) ∧ (∀ u : ℂ, circleInv (circleInv u) = u) ∧
    (∀ u : ℂ, starRingEnd ℂ (circleInv u) = circleInv (starRingEnd ℂ u) ∧ starRingEnd ℂ (circleInv u) = u⁻¹) ∧
    (∀ u : ℂ, u ≠ 0 → (circleInv u = u ↔ Complex.normSq u = 1)) ∧
    (∀ s : ℂ, s ≠ 0 → let u := (1 : ℂ) - s⁻¹
      4 * (1 - Complex.normSq u) ^ 2 / Complex.normSq (1 - u) ^ 2 = 4 * (2 * s.re - 1) ^ 2 ∧
      4 * (1 - Complex.normSq u) ^ 2 / Complex.normSq (1 - u) ^ 2 = (∑ e : Fin 6, segNormSq s.re s.im e) - (∑ e : Fin 6, segNormSq (1 / 2) s.im e)) := by
  refine ⟨fun u => by unfold circleInv inv3D_C; apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, Complex.normSq_conj],
    fun u => by unfold circleInv; rw [map_inv₀, Complex.conj_conj, inv_inv],
    fun u => by unfold circleInv; rw [map_inv₀, Complex.conj_conj]; exact ⟨rfl, rfl⟩, fun u hu => ?_, fun s hs => ?_⟩
  · have hcu : starRingEnd ℂ u ≠ 0 := fun h => hu (by simpa using congrArg (starRingEnd ℂ) h)
    unfold circleInv; constructor
    · intro h; have h1 : u * starRingEnd ℂ u = 1 := by rw [mul_comm, ← mul_inv_cancel₀ hcu, h]
      rw [Complex.mul_conj] at h1; exact_mod_cast h1
    · intro h; exact (eq_inv_of_mul_eq_one_left (by rw [Complex.mul_conj, h]; norm_num)).symm
  · dsimp only; have hns_ne : Complex.normSq s ≠ 0 := (Complex.normSq_pos.mpr hs).ne'
    have hns1mu : Complex.normSq (1 - ((1 : ℂ) - s⁻¹)) = (Complex.normSq s)⁻¹ := by rw [show (1 : ℂ) - (1 - s⁻¹) = s⁻¹ by ring, map_inv₀]
    have hns_u : 1 - Complex.normSq ((1 : ℂ) - s⁻¹) = (2 * s.re - 1) / Complex.normSq s := by
      rw [show (1 : ℂ) - s⁻¹ = (s - 1) / s by field_simp [hs], map_div₀,
        show Complex.normSq (s - 1) = Complex.normSq s - 2 * s.re + 1 by simp [Complex.normSq_apply]; ring]; field_simp [hns_ne]; ring
    have hmain : 4 * (1 - Complex.normSq ((1 : ℂ) - s⁻¹)) ^ 2 / Complex.normSq (1 - ((1 : ℂ) - s⁻¹)) ^ 2 = 4 * (2 * s.re - 1) ^ 2 := by rw [hns_u, hns1mu]; field_simp [hns_ne]
    exact ⟨hmain, hmain.trans (offline_quartet_six_squared_segments_collapse_and_energy s.re s.im).2.2.2.2.1.symm⟩

/-- **Squier Arbitrary Braid-Word Hermitian Preservation (`ℂ` Monoid Homomorphism):** -/
theorem squier_braid_word_preserves_hermitian_form {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (w : List (Matrix (Fin d) (Fin d) ℂ)) (hw : ∀ M ∈ w, M * H * Mᴴ = H) : w.prod * H * (w.prod)ᴴ = H := by
  induction w with | nil => simp [Matrix.conjTranspose_one] | cons M ws ih =>
    rw [List.prod_cons, Matrix.conjTranspose_mul, show (M * ws.prod) * H * ((ws.prod)ᴴ * Mᴴ) = M * (ws.prod * H * (ws.prod)ᴴ) * Mᴴ by simp only [Matrix.mul_assoc],
      ih fun N hN => hw N (List.mem_cons_of_mem M hN), hw M List.mem_cons_self]

/-- **Squier `H₂` / `H₃` Arbitrary Braid-Word Unitarity Upgrade (Reusing `SquierPsi1`):** -/
theorem squierH2_H3_braid_word_unitary {s : GaussRat} (hs : gaussRatNormSq s = 1) :
    (∀ w2 : List (Fin 2), let W2 := (w2.map fun j => burauMat 2 j (s ^ 2)).prod; W2 * squierH2 s * gaussMatDag W2 = squierH2 s) ∧
    (∀ w3 : List (Fin 3), let W3 := (w3.map fun j => burauMat 3 j (s ^ 2)).prod; W3 * squierH3 s * gaussMatDag W3 = squierH3 s) := by
  have hdag1 : ∀ {d : ℕ}, gaussMatDag (1 : Matrix (Fin d) (Fin d) GaussRat) = 1 := fun {d} => by
    apply Matrix.ext; intro i j; simp only [gaussMatDag, Matrix.of_apply, Matrix.one_apply]
    by_cases h : j = i; · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp
  have hdagM : ∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) GaussRat), gaussMatDag (A * B) = gaussMatDag B * gaussMatDag A := fun {d} A B => by
    apply Matrix.ext; intro i j; simp only [gaussMatDag, Matrix.of_apply, Matrix.mul_apply]
    have hadd : ∀ (t : Finset (Fin d)) (f : Fin d → GaussRat), gaussRatConj (∑ k ∈ t, f k) = ∑ k ∈ t, gaussRatConj (f k) := fun t f => by
      induction t using Finset.induction with | empty => simp | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp
    rw [hadd]; exact Finset.sum_congr rfl fun k _ => by rw [gaussRatConj_mul, mul_comm]
  have hgen : ∀ {d : ℕ} (H : Matrix (Fin d) (Fin d) GaussRat) (w : List (Matrix (Fin d) (Fin d) GaussRat)),
      (∀ M ∈ w, M * H * gaussMatDag M = H) → w.prod * H * gaussMatDag w.prod = H := fun {d} H w hw => by
    induction w with | nil => simp [hdag1] | cons M ws ih =>
      rw [List.prod_cons, hdagM, show M * ws.prod * H * (gaussMatDag ws.prod * gaussMatDag M) = M * (ws.prod * H * gaussMatDag ws.prod) * gaussMatDag M by simp only [Matrix.mul_assoc],
        ih fun N hN => hw N (List.mem_cons_of_mem M hN), hw M List.mem_cons_self]
  exact ⟨fun w2 => hgen (squierH2 s) _ fun M hM => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hM; exact squierH2_burau_unitary hs j,
    fun w3 => hgen (squierH3 s) _ fun M hM => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hM; exact squierH3_burau_unitary hs j⟩

/-- **Commuting-Involution Schur Block-Diagonalization (`E_+ ⊕ E_-` Orthogonal Split):** -/
theorem commuting_involution_schur_block_diagonalization {n : ℕ}
    (M J : Matrix (Fin n) (Fin n) ℝ) (hMT : Mᵀ = M) (hJ2 : J * J = 1) (hJT : Jᵀ = J) (hJM : J * M = M * J) :
    (∀ vp vm : Fin n → ℝ, J *ᵥ vp = vp → J *ᵥ vm = -vm →
      J *ᵥ (M *ᵥ vp) = M *ᵥ vp ∧ J *ᵥ (M *ᵥ vm) = -(M *ᵥ vm) ∧ dotProduct vp (M *ᵥ vm) = 0 ∧ dotProduct vp vm = 0) ∧
    (∀ v : Fin n → ℝ, let vp := (1 / 2 : ℝ) • (v + J *ᵥ v); let vm := (1 / 2 : ℝ) • (v - J *ᵥ v)
      v = vp + vm ∧ J *ᵥ vp = vp ∧ J *ᵥ vm = -vm ∧ quadForm M v = quadForm M vp + quadForm M vm) := by
  have horth : ∀ vp vm : Fin n → ℝ, J *ᵥ vp = vp → J *ᵥ vm = -vm →
      J *ᵥ (M *ᵥ vp) = M *ᵥ vp ∧ J *ᵥ (M *ᵥ vm) = -(M *ᵥ vm) ∧ dotProduct vp (M *ᵥ vm) = 0 ∧ dotProduct vp vm = 0 := fun vp vm hvp hvm => by
    have hMp : J *ᵥ (M *ᵥ vp) = M *ᵥ vp := by rw [Matrix.mulVec_mulVec, hJM, ← Matrix.mulVec_mulVec, hvp]
    have hMm : J *ᵥ (M *ᵥ vm) = -(M *ᵥ vm) := by rw [Matrix.mulVec_mulVec, hJM, ← Matrix.mulVec_mulVec, hvm, Matrix.mulVec_neg]
    have hdot : ∀ w : Fin n → ℝ, J *ᵥ w = -w → dotProduct vp w = 0 := fun w hw => by
      have hneg : dotProduct vp w = -dotProduct vp w := by conv_lhs => rw [← hvp, ← hJT]; rw [← dotProduct_mulVec_transpose, hw, dotProduct_neg]
      linarith
    exact ⟨hMp, hMm, hdot (M *ᵥ vm) hMm, hdot vm hvm⟩
  refine ⟨horth, fun v => ?_⟩; dsimp only; set vp := (1 / 2 : ℝ) • (v + J *ᵥ v); set vm := (1 / 2 : ℝ) • (v - J *ᵥ v)
  have hsum : v = vp + vm := by funext i; dsimp only [vp, vm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hJvp : J *ᵥ vp = vp := by dsimp only [vp]; rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hJ2, Matrix.one_mulVec, add_comm]
  have hJvm : J *ᵥ vm = -vm := by dsimp only [vm]; rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hJ2, Matrix.one_mulVec, ← smul_neg, neg_sub]
  have hc1 := (horth vp vm hJvp hJvm).2.2.1
  have hc2 : dotProduct vm (M *ᵥ vp) = 0 := by rw [dotProduct_mulVec_transpose M vm vp, hMT, dotProduct_comm, hc1]
  refine ⟨hsum, hJvp, hJvm, ?_⟩; unfold quadForm; conv_lhs => rw [hsum]
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hc1, hc2]; ring

end
end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge
