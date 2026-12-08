module

public import Goldbach.Research.SemiprimeDifference
public import Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge
public import Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
public import Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (RationalPincer pincerWidthQ radixAnchor_prod)
open ExactFlickerTheorem.Topologies.ModularSignatures (chi4Nat)
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions (catalanWeightQ)
open ExactFlickerTheorem.PrimePulseGenerator.SquareOnsetWaveSumBridge (endpointSumFromTo)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules (bigOmega_mul_prime_gpf)
open ExactFlickerTheorem.Goldbach.Research.SemiprimeDifference (product_sub_shifted_predecessors)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge (mur_sq_sub_sq_eq_band)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (b_pulse_z b_pulse_z_eq_one_iff_dvd b_pulse_z_eq_zero_iff_not_dvd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge (common_cutoff_residual_depthFive)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
  (additiveRung additiveRung_eq_radix atom_pulse_iff sixthAtomQuotient sixth_atom_readout cubicValue)

/-!
# `26-M2b` — `varFlogWitness` Absorber Transfer, Depth-5 Lock vs. Escape, `#150` `Pven` Catalan Sandwich & Pronic/Cubic Bridges
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` & `LAW-5` clean):
(1) `V3.1-GB-02` `varFlogWitness` absorber transfer (`+`/`-` & `eDepthExec`/`additiveRung` lock), `R36-GUARD-W2-01`
    `7^6 = 117649` escape vs. `{2,3,5,7}` depth-5 lock below `11^6 = 1771561`, and `#150` `RationalPincer` Catalan sandwich;
(2) Pronic midpoint `N*(N+1)` universal rectangle difference, difference-of-pronics identity, even-parity lock, & Oppermann MUR split;
(3) Monic cubic shared-root coefficient absorption, consecutive-integer `|p| = 1` exclusion, & master bundle.
-/

-- Private Constructive Helpers
private theorem eDepthExec_eq_of_dvd_not_succ {n p e : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    (hdvd : p ^ e ∣ n) (hnot : ¬ (p ^ (e + 1) ∣ n)) : eDepthExec n p = e := by
  obtain ⟨hd0, hnot0⟩ := eDepthExec_spec hn hp
  exact le_antisymm
    (by by_contra hgt; exact hnot (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd0))
    (by by_contra hgt; exact hnot0 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hdvd))

private theorem eDepthExec_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : eDepthExec (p ^ k) p = k :=
  eDepthExec_eq_of_dvd_not_succ (Nat.pow_pos hp.pos) hp.two_le (dvd_refl _)
    (Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hp.pos) (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)))

private theorem bigOmega_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : bigOmega (p ^ k) = k := by
  induction k with
  | zero => unfold bigOmega primeDivisorSupport; simp
  | succ k ih => rw [pow_succ', bigOmega_mul_prime_gpf hp (Nat.pow_pos hp.pos), ih]

private theorem headClearPred_six_of_coprime_30 {n : ℕ} (hcop : Nat.Coprime n 30) : headClearPred 6 n := by
  intro q hq hq6 hdvd; have hq2 : 2 ≤ q := hq.two_le
  have hd30 : q ∣ 30 := by interval_cases q <;> first | (norm_num; done) | (exfalso; norm_num at hq)
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hd30)

private theorem headClearPred_ten_of_coprime_210 {n : ℕ} (hcop : Nat.Coprime n 210) : headClearPred 10 n := by
  intro q hq hq10 hdvd; have hq2 : 2 ≤ q := hq.two_le
  have hd210 : q ∣ 210 := by interval_cases q <;> first | (norm_num; done) | (exfalso; norm_num at hq)
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hd210)

private theorem odd_mod_four_eq_one_or_three {n : ℕ} (hodd : n % 2 = 1) : n % 4 = 1 ∨ n % 4 = 3 := by
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  have hm2 : (n % 4) % 2 = 1 := by rw [Nat.mod_mod_of_dvd n (⟨2, rfl⟩ : 2 ∣ 4)]; exact hodd
  interval_cases h : n % 4 <;> first | exact Or.inl rfl | exact Or.inr rfl | norm_num at hm2

private theorem chi4Nat_of_mod_four_one {n : ℕ} (h : n % 4 = 1) : chi4Nat n = 1 := by
  have h2 : n % 2 = 1 := by rw [← Nat.mod_mod_of_dvd n (⟨2, rfl⟩ : 2 ∣ 4), h]
  unfold chi4Nat; simp [h2, h]

private theorem chi4Nat_of_mod_four_three {n : ℕ} (h : n % 4 = 3) : chi4Nat n = -1 := by
  have h2 : n % 2 = 1 := by rw [← Nat.mod_mod_of_dvd n (⟨2, rfl⟩ : 2 ∣ 4), h]
  unfold chi4Nat; simp [h2, h]

-- Section 1: `V3.1-GB-02` `varFlogWitness` Absorber Transfer, Depth-5 Lock vs. Escape & `#150` Catalan Sandwich

/-- **1. `varFlogWitness` Additive Absorber Transfer:** `p ^ k ∣ W` transfers divisibility across `W + δ`. -/
theorem varFlogWitness_absorber_transfer {W δ p k : ℕ} (hW : p ^ k ∣ W) :
    p ^ k ∣ W + δ ↔ p ^ k ∣ δ :=
  Nat.dvd_add_right hW

/-- **2. `varFlogWitness` Subtractive Absorber Transfer:** for `δ ≤ W`, `p ^ k ∣ W` transfers divisibility across `W - δ`. -/
theorem varFlogWitness_absorber_transfer_sub {W δ p k : ℕ} (hδ : δ ≤ W) (hW : p ^ k ∣ W) :
    p ^ k ∣ W - δ ↔ p ^ k ∣ δ := by
  refine ⟨fun hsub => ?_, fun hd => Nat.dvd_sub hW hd⟩
  rw [← Nat.sub_add_cancel hδ] at hW; exact (Nat.dvd_add_right hsub).mp hW

/-- **3. `varFlogWitness` Valuation Depth & Newtonian Rung Lock:** preserves `eDepthExec` and `b_pulse_z` rungs when `eDepthExec δ p < k`. -/
theorem varFlogWitness_absorber_depth_transfer {W δ p k : ℕ}
    (hp : 2 ≤ p) (hδ : 1 ≤ δ) (hW : p ^ k ∣ W) (hlt : eDepthExec δ p < k) :
    eDepthExec (W + δ) p = eDepthExec δ p ∧
    (δ < W → eDepthExec (W - δ) p = eDepthExec δ p) ∧
    (∀ j : ℕ, j ≤ k → b_pulse_z (W + δ) (additiveRung p j) = b_pulse_z δ (additiveRung p j)) := by
  set e := eDepthExec δ p; obtain ⟨hd_e, hnd_e1⟩ := eDepthExec_spec hδ hp
  have hWe : p ^ e ∣ W := dvd_trans (pow_dvd_pow p (Nat.le_of_lt hlt)) hW
  have hWe1 : p ^ (e + 1) ∣ W := dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) hW
  have hplus_pos : 1 ≤ W + δ := Nat.le_add_left_of_le hδ
  have hplus : eDepthExec (W + δ) p = e := eDepthExec_eq_of_dvd_not_succ hplus_pos hp
    ((varFlogWitness_absorber_transfer hWe).mpr hd_e) (fun h => hnd_e1 ((varFlogWitness_absorber_transfer hWe1).mp h))
  refine ⟨hplus, fun hδW => eDepthExec_eq_of_dvd_not_succ (Nat.sub_pos_of_lt hδW) hp
    ((varFlogWitness_absorber_transfer_sub hδW.le hWe).mpr hd_e)
    (fun h => hnd_e1 ((varFlogWitness_absorber_transfer_sub hδW.le hWe1).mp h)), fun j _ => ?_⟩
  have hpp : 1 ≤ p := le_trans (by norm_num) hp
  have hrung_pos : 1 ≤ additiveRung p j := by rw [additiveRung_eq_radix p hpp, radixAnchor_prod]; exact Nat.pow_pos hpp
  by_cases hj : j ≤ e
  · exact ((atom_pulse_iff hplus_pos hp j).mpr (hplus.symm ▸ hj)).trans ((atom_pulse_iff hδ hp j).mpr hj).symm
  · have h1 := (b_pulse_z_eq_zero_iff_not_dvd hplus_pos hrung_pos).mpr fun hd =>
      hj (hplus ▸ (atom_pulse_iff hplus_pos hp j).mp ((b_pulse_z_eq_one_iff_dvd hplus_pos hrung_pos).mpr hd))
    have h2 := (b_pulse_z_eq_zero_iff_not_dvd hδ hrung_pos).mpr fun hd =>
      hj ((atom_pulse_iff hδ hp j).mp ((b_pulse_z_eq_one_iff_dvd hδ hrung_pos).mpr hd))
    exact h1.trans h2.symm

/-- **4. `R36-GUARD-W2-01` Sharp `{2, 3, 5}` Depth-5 Escape Witness (`7 ^ 6 = 117649`):** escapes at `7^6`, locked for all `n < 7^6`. -/
theorem r36_guard_w2_01_depth5_escape_235_witness :
    7 ^ 6 = 117649 ∧ Nat.Coprime 117649 30 ∧ eDepthExec 117649 7 = 6 ∧
    bigOmega (7 ^ 6) = 6 ∧ sixthAtomQuotient (7 ^ 6) 7 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → n < 7 ^ 6 → Nat.Coprime n 30 →
      bigOmega n ≤ 5 ∧ ∀ p : ℕ, p.Prime → sixthAtomQuotient n p = 0 ∧ eDepthExec n p ≤ 5) := by
  have h7p : Nat.Prime 7 := by norm_num
  have hpow : 7 ^ 6 = 117649 := by norm_num
  have hed : eDepthExec (7 ^ 6) 7 = 6 := eDepthExec_prime_pow h7p 6
  have hq6 : sixthAtomQuotient (7 ^ 6) 7 = 1 := by
    have h := (sixth_atom_readout (by norm_num : 1 ≤ 7 ^ 6) (by norm_num : 2 ≤ 7)).1; rw [hed] at h; simpa using h
  exact ⟨hpow, by norm_num, hpow ▸ hed, bigOmega_prime_pow h7p 6, hq6,
    fun n hn hlt hcop => common_cutoff_residual_depthFive hn le_rfl (Nat.one_mul n) (headClearPred_six_of_coprime_30 hcop) hlt⟩

/-- **5. Sharp `{2, 3, 5, 7}` Depth-5 Lock Below `11 ^ 6 = 1771561` (Clearing `10 ^ 6`):** locked for all `n < 11^6`. -/
theorem depth5_lock_2357_below_eleven_pow6 :
    11 ^ 6 = 1771561 ∧ 10 ^ 6 < 11 ^ 6 ∧ Nat.Coprime (11 ^ 6) 210 ∧
    eDepthExec (11 ^ 6) 11 = 6 ∧ bigOmega (11 ^ 6) = 6 ∧
    (∀ n : ℕ, 1 ≤ n → n < 11 ^ 6 → Nat.Coprime n 210 →
      bigOmega n ≤ 5 ∧ ∀ p : ℕ, p.Prime → sixthAtomQuotient n p = 0 ∧ eDepthExec n p ≤ 5) := by
  have h11p : Nat.Prime 11 := by norm_num
  exact ⟨by norm_num, by norm_num, by norm_num, eDepthExec_prime_pow h11p 6, bigOmega_prime_pow h11p 6,
    fun n hn hlt hcop => common_cutoff_residual_depthFive hn le_rfl (Nat.one_mul n) (headClearPred_ten_of_coprime_210 hcop) hlt⟩

/-- Pure-`ℚ` `#150` `RationalPincer` endpoints, enclosure predicate, and unsigned `Pven` Catalan weight. -/
def pincerLoQ (I : RationalPincer) : ℚ := Rat.divInt I.loNum (I.loDen : ℤ)
def pincerHiQ (I : RationalPincer) : ℚ := Rat.divInt I.hiNum (I.hiDen : ℤ)
def pincerEncloses (I : RationalPincer) (q : ℚ) : Prop := pincerLoQ I ≤ q ∧ q ≤ pincerHiQ I
def pvenCatalanWeight (S : Finset ℕ) : ℚ := ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 2

/-- Pure `ℤ / ℕ` additive and subtractive `#150` `RationalPincer` combinators. -/
def pincerAdd (I J : RationalPincer) : RationalPincer where
  loNum := I.loNum * (J.loDen : ℤ) + J.loNum * (I.loDen : ℤ); loDen := I.loDen * J.loDen
  hiNum := I.hiNum * (J.hiDen : ℤ) + J.hiNum * (I.hiDen : ℤ); hiDen := I.hiDen * J.hiDen
  hlo := Nat.mul_pos I.hlo J.hlo; hhi := Nat.mul_pos I.hhi J.hhi
  hord := by
    have hI := Int.mul_le_mul_of_nonneg_right I.hord (Int.mul_nonneg (Int.natCast_nonneg J.loDen) (Int.natCast_nonneg J.hiDen))
    have hJ := Int.mul_le_mul_of_nonneg_right J.hord (Int.mul_nonneg (Int.natCast_nonneg I.loDen) (Int.natCast_nonneg I.hiDen))
    push_cast; linarith

def pincerSub (I J : RationalPincer) : RationalPincer where
  loNum := I.loNum * (J.hiDen : ℤ) - J.hiNum * (I.loDen : ℤ); loDen := I.loDen * J.hiDen
  hiNum := I.hiNum * (J.loDen : ℤ) - J.loNum * (I.hiDen : ℤ); hiDen := I.hiDen * J.loDen
  hlo := Nat.mul_pos I.hlo J.hhi; hhi := Nat.mul_pos I.hhi J.hlo
  hord := by
    have hI := Int.mul_le_mul_of_nonneg_right I.hord (Int.mul_nonneg (Int.natCast_nonneg J.loDen) (Int.natCast_nonneg J.hiDen))
    have hJ := Int.mul_le_mul_of_nonneg_right J.hord (Int.mul_nonneg (Int.natCast_nonneg I.loDen) (Int.natCast_nonneg I.hiDen))
    push_cast; linarith

private theorem pincerWidthQ_eq_sub (I : RationalPincer) : pincerWidthQ I = pincerHiQ I - pincerLoQ I := by
  have hlo : ((I.loDen : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt I.hlo)
  have hhi : ((I.hiDen : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt I.hhi)
  unfold pincerWidthQ pincerHiQ pincerLoQ
  rw [Rat.divInt_eq_div, Rat.divInt_eq_div, Rat.divInt_eq_div, div_sub_div _ _ hhi hlo]; push_cast; ring

/-- **6. `#150` `RationalPincer` Enclosure & Width Additivity:** `pincerAdd` and `pincerSub` preserve enclosure and add widths. -/
theorem pincerAdd_sub_enclosure_and_width (I J : RationalPincer) (x y : ℚ)
    (hx : pincerEncloses I x) (hy : pincerEncloses J y) :
    (pincerLoQ (pincerAdd I J) = pincerLoQ I + pincerLoQ J ∧ pincerHiQ (pincerAdd I J) = pincerHiQ I + pincerHiQ J ∧
      pincerEncloses (pincerAdd I J) (x + y) ∧ pincerWidthQ (pincerAdd I J) = pincerWidthQ I + pincerWidthQ J) ∧
    (pincerLoQ (pincerSub I J) = pincerLoQ I - pincerHiQ J ∧ pincerHiQ (pincerSub I J) = pincerHiQ I - pincerLoQ J ∧
      pincerEncloses (pincerSub I J) (x - y) ∧ pincerWidthQ (pincerSub I J) = pincerWidthQ I + pincerWidthQ J) := by
  have hIlo : ((I.loDen : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt I.hlo)
  have hIhi : ((I.hiDen : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt I.hhi)
  have hJlo : ((J.loDen : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt J.hlo)
  have hJhi : ((J.hiDen : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt J.hhi)
  have hAddLo : pincerLoQ (pincerAdd I J) = pincerLoQ I + pincerLoQ J := by
    unfold pincerLoQ pincerAdd; dsimp only; rw [Rat.divInt_eq_div, Rat.divInt_eq_div, Rat.divInt_eq_div, div_add_div _ _ hIlo hJlo]; push_cast; ring
  have hAddHi : pincerHiQ (pincerAdd I J) = pincerHiQ I + pincerHiQ J := by
    unfold pincerHiQ pincerAdd; dsimp only; rw [Rat.divInt_eq_div, Rat.divInt_eq_div, Rat.divInt_eq_div, div_add_div _ _ hIhi hJhi]; push_cast; ring
  have hSubLo : pincerLoQ (pincerSub I J) = pincerLoQ I - pincerHiQ J := by
    unfold pincerLoQ pincerHiQ pincerSub; dsimp only; rw [Rat.divInt_eq_div, Rat.divInt_eq_div, Rat.divInt_eq_div, div_sub_div _ _ hIlo hJhi]; push_cast; ring
  have hSubHi : pincerHiQ (pincerSub I J) = pincerHiQ I - pincerLoQ J := by
    unfold pincerHiQ pincerLoQ pincerSub; dsimp only; rw [Rat.divInt_eq_div, Rat.divInt_eq_div, Rat.divInt_eq_div, div_sub_div _ _ hIhi hJlo]; push_cast; ring
  exact ⟨⟨hAddLo, hAddHi, ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩, by
      rw [pincerWidthQ_eq_sub, pincerWidthQ_eq_sub, pincerWidthQ_eq_sub, hAddLo, hAddHi]; ring⟩,
    ⟨hSubLo, hSubHi, ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩, by
      rw [pincerWidthQ_eq_sub, pincerWidthQ_eq_sub, pincerWidthQ_eq_sub, hSubLo, hSubHi]; ring⟩⟩

/-- **7. Pure-`ℚ` `#150` Disjoint `Pven` Catalan Conservation & Chiral Sandwich:**
    Exact prime/composite and chiral `W⁺/W⁻` conservation, `|W_plus - W_minus| ≤ W_all`, and `#150` pincer enclosure. -/
theorem pven_catalan_chiral_sandwich_conservation (S : Finset ℕ) (hodd : ∀ n ∈ S, n % 2 = 1)
    (I_p I_c I_plus I_minus : RationalPincer)
    (hIp : pincerEncloses I_p (pvenCatalanWeight (S.filter Nat.Prime)))
    (hIc : pincerEncloses I_c (pvenCatalanWeight (S.filter (fun n => ¬ Nat.Prime n))))
    (hIplus : pincerEncloses I_plus (pvenCatalanWeight (S.filter (fun n => n % 4 = 1))))
    (hIminus : pincerEncloses I_minus (pvenCatalanWeight (S.filter (fun n => n % 4 = 3)))) :
    let W_all := pvenCatalanWeight S
    let W_prime := pvenCatalanWeight (S.filter Nat.Prime)
    let W_comp := pvenCatalanWeight (S.filter (fun n => ¬ Nat.Prime n))
    let W_plus := pvenCatalanWeight (S.filter (fun n => n % 4 = 1))
    let W_minus := pvenCatalanWeight (S.filter (fun n => n % 4 = 3))
    let C_signed : ℚ := ∑ n ∈ S, catalanWeightQ n
    W_all = W_prime + W_comp ∧ W_all = W_plus + W_minus ∧ C_signed = W_plus - W_minus ∧
    |W_plus - W_minus| ≤ W_all ∧ |C_signed| ≤ W_all ∧
    pincerEncloses (pincerAdd I_p I_c) W_all ∧ pincerEncloses (pincerSub I_plus I_minus) C_signed := by
  dsimp only
  have hpc : pvenCatalanWeight S = pvenCatalanWeight (S.filter Nat.Prime) + pvenCatalanWeight (S.filter (fun n => ¬ Nat.Prime n)) :=
    (Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun n => (1 : ℚ) / (n : ℚ) ^ 2)).symm
  have hfilt : S.filter (fun n => ¬ (n % 4 = 1)) = S.filter (fun n => n % 4 = 3) := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hnS, hne1⟩ => ⟨hnS, (odd_mod_four_eq_one_or_three (hodd n hnS)).resolve_left hne1⟩,
      fun ⟨hnS, h3⟩ => ⟨hnS, by rw [h3]; norm_num⟩⟩
  have hpm : pvenCatalanWeight S = pvenCatalanWeight (S.filter (fun n => n % 4 = 1)) +
      pvenCatalanWeight (S.filter (fun n => n % 4 = 3)) := by
    unfold pvenCatalanWeight; rw [← hfilt]
    exact (Finset.sum_filter_add_sum_filter_not S (fun n => n % 4 = 1) (fun n => (1 : ℚ) / (n : ℚ) ^ 2)).symm
  have hCs : ∑ n ∈ S, catalanWeightQ n = pvenCatalanWeight (S.filter (fun n => n % 4 = 1)) -
      pvenCatalanWeight (S.filter (fun n => n % 4 = 3)) := by
    have hsplit : ∑ n ∈ S, catalanWeightQ n = (∑ n ∈ S.filter (fun n => n % 4 = 1), catalanWeightQ n) +
        (∑ n ∈ S.filter (fun n => n % 4 = 3), catalanWeightQ n) := by
      rw [← hfilt]; exact (Finset.sum_filter_add_sum_filter_not S (fun n => n % 4 = 1) catalanWeightQ).symm
    have hpos : ∑ n ∈ S.filter (fun n => n % 4 = 1), catalanWeightQ n = pvenCatalanWeight (S.filter (fun n => n % 4 = 1)) :=
      Finset.sum_congr rfl fun n hn => by unfold catalanWeightQ; rw [chi4Nat_of_mod_four_one (Finset.mem_filter.mp hn).2]; simp
    have hneg : ∑ n ∈ S.filter (fun n => n % 4 = 3), catalanWeightQ n = -pvenCatalanWeight (S.filter (fun n => n % 4 = 3)) := by
      unfold pvenCatalanWeight; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n hn => by unfold catalanWeightQ; rw [chi4Nat_of_mod_four_three (Finset.mem_filter.mp hn).2]; simp [neg_div]
    rw [hsplit, hpos, hneg]; ring
  have hWplus_nn : 0 ≤ pvenCatalanWeight (S.filter (fun n => n % 4 = 1)) := Finset.sum_nonneg fun _ _ => by positivity
  have hWminus_nn : 0 ≤ pvenCatalanWeight (S.filter (fun n => n % 4 = 3)) := Finset.sum_nonneg fun _ _ => by positivity
  have habs : |pvenCatalanWeight (S.filter (fun n => n % 4 = 1)) - pvenCatalanWeight (S.filter (fun n => n % 4 = 3))| ≤
      pvenCatalanWeight S := abs_le.mpr ⟨by linarith, by linarith⟩
  have hAdd := (pincerAdd_sub_enclosure_and_width I_p I_c _ _ hIp hIc).1.2.2.1
  have hSub := (pincerAdd_sub_enclosure_and_width I_plus I_minus _ _ hIplus hIminus).2.2.2.1
  exact ⟨hpc, hpm, hCs, habs, hCs ▸ habs, hpc ▸ hAdd, hCs ▸ hSub⟩

-- Section 2: Pronic Midpoint `N * (N + 1)` & `SemiprimeDifference` Half-Shell Bridge

/-- **8. Universal Pronic Rectangle Difference (Zero Primality):** welded directly to `SemiprimeDifference`. -/
theorem pronic_universal_rectangle_difference {N : ℕ} (hN : 2 ≤ N) :
    N * (N + 1) - ((N - 1) * N - 1) = (N + 1) ^ 2 - N ^ 2 ∧
    N * (N + 1) - ((N - 1) * N - 1) = 2 * N + 1 ∧ (N + 1) ^ 2 - N ^ 2 = 2 * N + 1 := by
  have hprod := product_sub_shifted_predecessors (p := N) (q := N + 1) hN (by linarith)
  rw [Nat.add_sub_cancel] at hprod
  have h2N1 : N + (N + 1) = 2 * N + 1 := by ring
  have hsq : (N + 1) ^ 2 - N ^ 2 = 2 * N + 1 := Nat.sub_eq_of_eq_add (by ring)
  exact ⟨by rw [hprod, h2N1, hsq], hprod.trans h2N1, hsq⟩

/-- **9. Difference-of-Pronics Identity (`ℤ` unconditional and `ℕ` for `d ≤ N`):** -/
theorem difference_of_pronics_identity (Nz dz : ℤ) {N d : ℕ} (hd : d ≤ N) :
    (Nz - dz) * (Nz + 1 + dz) = Nz * (Nz + 1) - dz * (dz + 1) ∧
    (N - d) * (N + 1 + d) + d * (d + 1) = N * (N + 1) ∧
    (N - d) * (N + 1 + d) = N * (N + 1) - d * (d + 1) := by
  have hadd : (N - d) * (N + 1 + d) + d * (d + 1) = N * (N + 1) := by
    nlinarith [congrArg (· * (N + 1 + d)) (Nat.sub_add_cancel hd)]
  exact ⟨by ring, hadd, (Nat.sub_eq_of_eq_add hadd.symm).symm⟩

/-- **10. Difference-of-Pronics Even-Parity Lock:** excludes all odd primes and odd semiprimes centered on `N * (N + 1)`. -/
theorem difference_of_pronics_even_parity_lock {N d : ℕ} (hd : d ≤ N) :
    2 ∣ (N - d) * (N + 1 + d) ∧
    (∀ p : ℕ, p.Prime → 3 ≤ p → p ≠ (N - d) * (N + 1 + d)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p * q ≠ (N - d) * (N + 1 + d)) := by
  have hsum : (N - d) + (N + 1 + d) = 2 * N + 1 := by linarith [Nat.sub_add_cancel hd]
  have heven : 2 ∣ (N - d) * (N + 1 + d) := by
    rcases Nat.mod_two_eq_zero_or_one (N - d) with h0 | h1
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
    · have hdm : 2 * ((N - d) / 2) + 1 = N - d := by rw [← h1]; exact Nat.div_add_mod (N - d) 2
      have hle : (N - d) / 2 ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le N d)
      exact dvd_mul_of_dvd_right ⟨N - (N - d) / 2, by linarith [Nat.sub_add_cancel hle]⟩ _
  refine ⟨heven, fun p hp hp3 heq => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (heq.symm ▸ heven); linarith,
    fun p q hp hq hp3 hq3 heq => ?_⟩
  rcases Nat.prime_two.dvd_mul.mp (heq.symm ▸ heven) with h2p | h2q
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p; linarith
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q; linarith

/-- **11. Oppermann Pronic Half-Shell Partition & MUR Radius Split:** disjoint partition across `N*(N+1)` and MUR radius zones. -/
theorem oppermann_pronic_halfShell_mur_split {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    let I_N := Finset.Ioo (N ^ 2) ((N + 1) ^ 2); let L_N := Finset.Ioo (N ^ 2) (N * (N + 1)); let U_N := Finset.Ioo (N * (N + 1)) ((N + 1) ^ 2)
    (I_N = L_N ∪ {N * (N + 1)} ∪ U_N ∧ Disjoint L_N {N * (N + 1)} ∧ Disjoint L_N U_N ∧ Disjoint {N * (N + 1)} U_N) ∧
    (L_N.card = N - 1 ∧ U_N.card = N ∧ L_N.card + 1 + U_N.card = 2 * N ∧ I_N.card = 2 * N) ∧
    (N * (N + 1) < (N + 1) ^ 2 - r ^ 2 ↔ r ^ 2 < N + 1) ∧ ((N + 1) ^ 2 - r ^ 2 ∈ U_N ↔ r ^ 2 < N + 1) ∧
    ((N + 1) ^ 2 - r ^ 2 = N * (N + 1) ↔ r ^ 2 = N + 1) ∧
    ((N ^ 2 < (N + 1) ^ 2 - r ^ 2 ∧ (N + 1) ^ 2 - r ^ 2 < N * (N + 1)) ↔ N + 1 < r ^ 2 ∧ r ^ 2 < 2 * N + 1) ∧
    ((N + 1) ^ 2 - r ^ 2 ∈ L_N ↔ N + 1 < r ^ 2 ∧ r ^ 2 < 2 * N + 1) ∧
    (r < N + 1 → (N + 1) ^ 2 - r ^ 2 = 2 * endpointSumFromTo r N + (N + 1 - r)) := by
  dsimp only
  set I_N := Finset.Ioo (N ^ 2) ((N + 1) ^ 2); set L_N := Finset.Ioo (N ^ 2) (N * (N + 1)); set U_N := Finset.Ioo (N * (N + 1)) ((N + 1) ^ 2)
  have hlt1 : N ^ 2 < N * (N + 1) := by nlinarith
  have hlt2 : N * (N + 1) < (N + 1) ^ 2 := by nlinarith
  have hunion : I_N = L_N ∪ {N * (N + 1)} ∪ U_N := by
    ext x; simp only [I_N, L_N, U_N, Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun ⟨hlo, hhi⟩ => (lt_trichotomy x (N * (N + 1))).elim (fun h => Or.inl (Or.inl ⟨hlo, h⟩))
        fun h => h.elim (fun he => Or.inl (Or.inr he)) (fun hg => Or.inr ⟨hg, hhi⟩),
      fun h => h.elim (fun h1 => h1.elim (fun ⟨hlo, hhi⟩ => ⟨hlo, lt_trans hhi hlt2⟩) (fun he => he ▸ ⟨hlt1, hlt2⟩))
        (fun ⟨hlo, hhi⟩ => ⟨lt_trans hlt1 hlo, hhi⟩)⟩
  have hdLM : Disjoint L_N {N * (N + 1)} := Finset.disjoint_left.mpr fun x hx hm => by
    have := (Finset.mem_Ioo.mp hx).2; rw [Finset.mem_singleton.mp hm] at this; exact lt_irrefl _ this
  have hdLU : Disjoint L_N U_N := Finset.disjoint_left.mpr fun x hx hy => lt_irrefl x (lt_trans (Finset.mem_Ioo.mp hx).2 (Finset.mem_Ioo.mp hy).1)
  have hdMU : Disjoint {N * (N + 1)} U_N := Finset.disjoint_left.mpr fun x hm hy => by
    have := (Finset.mem_Ioo.mp hy).1; rw [Finset.mem_singleton.mp hm] at this; exact lt_irrefl _ this
  have hcardL : L_N.card = N - 1 := by rw [Nat.card_Ioo]; exact congrArg (· - 1) (Nat.sub_eq_of_eq_add (by ring))
  have hcardU : U_N.card = N := by rw [Nat.card_Ioo, show (N + 1) ^ 2 - N * (N + 1) = N + 1 from Nat.sub_eq_of_eq_add (by ring), Nat.add_sub_cancel]
  have hcardI : I_N.card = 2 * N := by rw [Nat.card_Ioo, show (N + 1) ^ 2 - N ^ 2 = 2 * N + 1 from Nat.sub_eq_of_eq_add (by ring), Nat.add_sub_cancel]
  have hcardSum : L_N.card + 1 + U_N.card = 2 * N := by rw [hcardL, hcardU, Nat.sub_add_cancel hN]; ring
  have hlt_top : (N + 1) ^ 2 - r ^ 2 < (N + 1) ^ 2 := Nat.sub_lt (by nlinarith) (Nat.pow_pos hr)
  have hle_of_pos : ∀ {k : ℕ}, k < (N + 1) ^ 2 - r ^ 2 → r ^ 2 ≤ (N + 1) ^ 2 := fun h => by
    by_contra hgt; rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hgt)] at h; exact Nat.not_lt_zero _ h
  have hUpper : N * (N + 1) < (N + 1) ^ 2 - r ^ 2 ↔ r ^ 2 < N + 1 :=
    ⟨fun h => by nlinarith [Nat.sub_add_cancel (hle_of_pos h)], fun h => by nlinarith [Nat.sub_add_cancel (show r ^ 2 ≤ (N + 1) ^ 2 by nlinarith)]⟩
  have hMid : (N + 1) ^ 2 - r ^ 2 = N * (N + 1) ↔ r ^ 2 = N + 1 :=
    ⟨fun h => by nlinarith [Nat.sub_add_cancel (hle_of_pos (show 0 < (N + 1) ^ 2 - r ^ 2 by rw [h]; nlinarith))],
     fun h => Nat.sub_eq_of_eq_add (by nlinarith)⟩
  have hLower : (N ^ 2 < (N + 1) ^ 2 - r ^ 2 ∧ (N + 1) ^ 2 - r ^ 2 < N * (N + 1)) ↔ N + 1 < r ^ 2 ∧ r ^ 2 < 2 * N + 1 :=
    ⟨fun ⟨h1, h2⟩ => by have hs := Nat.sub_add_cancel (hle_of_pos h1); exact ⟨by nlinarith, by nlinarith⟩,
     fun ⟨h1, h2⟩ => by have hs := Nat.sub_add_cancel (show r ^ 2 ≤ (N + 1) ^ 2 by nlinarith); exact ⟨by nlinarith, by nlinarith⟩⟩
  exact ⟨⟨hunion, hdLM, hdLU, hdMU⟩, ⟨hcardL, hcardU, hcardSum, hcardI⟩, hUpper,
    by rw [Finset.mem_Ioo, and_iff_left hlt_top]; exact hUpper, hMid, hLower,
    by rw [Finset.mem_Ioo]; exact hLower, fun hrlt => by simpa using mur_sq_sub_sq_eq_band hrlt⟩

-- Section 3: Monic Cubic Coefficient Absorption & Consecutive-Integer Common-Root Locks

/-- **12. Monic Cubic Shared-Root Coefficient Absorption (`ℤ`):** `p * (e₁' - e₁) = e₂' - e₂` and `p ∣ (e₂' - e₂)`. -/
theorem cubic_shared_root_coefficient_absorption {p e₁ e₂ e₁' e₂' n : ℤ}
    (h1 : p ^ 3 - e₁ * p ^ 2 + e₂ * p - n = 0) (h2 : p ^ 3 - e₁' * p ^ 2 + e₂' * p - n = 0) (hp : p ≠ 0) :
    p * (e₁' - e₁) = e₂' - e₂ ∧ p ∣ (e₂' - e₂) ∧ cubicValue (-e₁) e₂ (-n) p = 0 ∧ cubicValue (-e₁') e₂' (-n) p = 0 := by
  have hfac : p * (p * (e₁' - e₁) - (e₂' - e₂)) = 0 := by linear_combination h1 - h2
  have heq : p * (e₁' - e₁) = e₂' - e₂ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hp)
  exact ⟨heq, ⟨e₁' - e₁, heq.symm⟩, by unfold cubicValue; linear_combination h1, by unfold cubicValue; linear_combination h2⟩

/-- **13. Consecutive-Integer Monic Cubics Have No Common Root `|p| ≥ 2`:** forces `p ∣ 1` and `|p| = 1`. -/
theorem consecutive_integer_cubics_no_common_root_ge_two {p e₁ e₂ e₁' e₂' n : ℤ}
    (h1 : p ^ 3 - e₁ * p ^ 2 + e₂ * p - n = 0) (h2 : p ^ 3 - e₁' * p ^ 2 + e₂' * p - (n + 1) = 0) :
    p * ((e₁' - e₁) * p - (e₂' - e₂)) = -1 ∧ p ∣ (1 : ℤ) ∧ |p| = 1 ∧ ¬ (2 ≤ |p|) ∧ ¬ (2 ≤ p) := by
  have hprod : p * ((e₁' - e₁) * p - (e₂' - e₂)) = -1 := by linear_combination h1 - h2
  have hdvd : p ∣ (1 : ℤ) := ⟨-((e₁' - e₁) * p - (e₂' - e₂)), by linear_combination hprod⟩
  have habs : |p| = 1 := by rw [← Int.natCast_natAbs, Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hdvd)]; rfl
  exact ⟨hprod, hdvd, habs, by linarith, fun hp2 => by linarith [le_abs_self p]⟩

-- Section 4: Master Summary Bundle (`v3_1_gb_varFlog_depth5_pronic_cubic_bundle`)

/-- Compact `v3.1.0` `26-M2b` master summary bundle (`def`, not `abbrev`). -/
def V31GBVarFlogDepth5PronicCubicBundle : Prop :=
  (∀ {W δ p k : ℕ}, p ^ k ∣ W → (p ^ k ∣ W + δ ↔ p ^ k ∣ δ) ∧ (δ ≤ W → (p ^ k ∣ W - δ ↔ p ^ k ∣ δ))) ∧
  (7 ^ 6 = 117649 ∧ Nat.Coprime 117649 30 ∧ eDepthExec 117649 7 = 6 ∧ bigOmega (7 ^ 6) = 6 ∧
    ∀ n : ℕ, 1 ≤ n → n < 7 ^ 6 → Nat.Coprime n 30 → bigOmega n ≤ 5) ∧
  (11 ^ 6 = 1771561 ∧ 10 ^ 6 < 11 ^ 6 ∧ ∀ n : ℕ, 1 ≤ n → n < 11 ^ 6 → Nat.Coprime n 210 → bigOmega n ≤ 5) ∧
  (∀ (S : Finset ℕ), (∀ n ∈ S, n % 2 = 1) →
    pvenCatalanWeight S = pvenCatalanWeight (S.filter Nat.Prime) + pvenCatalanWeight (S.filter (fun n => ¬ Nat.Prime n)) ∧
    |pvenCatalanWeight (S.filter (fun n => n % 4 = 1)) - pvenCatalanWeight (S.filter (fun n => n % 4 = 3))| ≤ pvenCatalanWeight S) ∧
  (∀ {N : ℕ}, 2 ≤ N → N * (N + 1) - ((N - 1) * N - 1) = (N + 1) ^ 2 - N ^ 2 ∧ N * (N + 1) - ((N - 1) * N - 1) = 2 * N + 1) ∧
  (∀ (Nz dz : ℤ) {N d : ℕ}, d ≤ N → (Nz - dz) * (Nz + 1 + dz) = Nz * (Nz + 1) - dz * (dz + 1) ∧
    (N - d) * (N + 1 + d) = N * (N + 1) - d * (d + 1) ∧ 2 ∣ (N - d) * (N + 1 + d)) ∧
  (∀ {N r : ℕ}, 1 ≤ N → 1 ≤ r → (Finset.Ioo (N ^ 2) (N * (N + 1))).card = N - 1 ∧
    (Finset.Ioo (N * (N + 1)) ((N + 1) ^ 2)).card = N ∧
    (N * (N + 1) < (N + 1) ^ 2 - r ^ 2 ↔ r ^ 2 < N + 1) ∧
    ((N ^ 2 < (N + 1) ^ 2 - r ^ 2 ∧ (N + 1) ^ 2 - r ^ 2 < N * (N + 1)) ↔ N + 1 < r ^ 2 ∧ r ^ 2 < 2 * N + 1)) ∧
  (∀ {p e₁ e₂ e₁' e₂' n : ℤ}, p ^ 3 - e₁ * p ^ 2 + e₂ * p - n = 0 → p ^ 3 - e₁' * p ^ 2 + e₂' * p - n = 0 →
    p ≠ 0 → p * (e₁' - e₁) = e₂' - e₂ ∧ p ∣ (e₂' - e₂)) ∧
  (∀ {p e₁ e₂ e₁' e₂' n : ℤ}, p ^ 3 - e₁ * p ^ 2 + e₂ * p - n = 0 → p ^ 3 - e₁' * p ^ 2 + e₂' * p - (n + 1) = 0 →
    p * ((e₁' - e₁) * p - (e₂' - e₂)) = -1 ∧ p ∣ (1 : ℤ) ∧ ¬ (2 ≤ |p|))

/-- **14. Master Summary Theorem:** unconditional proof of `V31GBVarFlogDepth5PronicCubicBundle`. -/
theorem v3_1_gb_varFlog_depth5_pronic_cubic_bundle : V31GBVarFlogDepth5PronicCubicBundle := by
  have h235 := r36_guard_w2_01_depth5_escape_235_witness; have h2357 := depth5_lock_2357_below_eleven_pow6
  refine ⟨fun hW => ⟨varFlogWitness_absorber_transfer hW, fun hδ => varFlogWitness_absorber_transfer_sub hδ hW⟩,
    ⟨h235.1, h235.2.1, h235.2.2.1, h235.2.2.2.1, fun n hn hlt hc => (h235.2.2.2.2.2 n hn hlt hc).1⟩,
    ⟨h2357.1, h2357.2.1, fun n hn hlt hc => (h2357.2.2.2.2.2 n hn hlt hc).1⟩, fun S hodd => ?_,
    fun hN => ⟨(pronic_universal_rectangle_difference hN).1, (pronic_universal_rectangle_difference hN).2.1⟩,
    fun Nz dz {_N _d} hle => ⟨(difference_of_pronics_identity Nz dz hle).1,
      (difference_of_pronics_identity Nz dz hle).2.2, (difference_of_pronics_even_parity_lock hle).1⟩,
    fun hN hr => let h := oppermann_pronic_halfShell_mur_split hN hr; ⟨h.2.1.1, h.2.1.2.1, h.2.2.1, h.2.2.2.2.2.1⟩,
    fun h1 h2 hp => let h := cubic_shared_root_coefficient_absorption h1 h2 hp; ⟨h.1, h.2.1⟩,
    fun h1 h2 => let h := consecutive_integer_cubics_no_common_root_ge_two h1 h2; ⟨h.1, h.2.1, h.2.2.2.1⟩⟩
  let trivialPincer (q : ℚ) : RationalPincer :=
    { loNum := q.num, loDen := q.den, hiNum := q.num, hiDen := q.den, hlo := q.den_pos, hhi := q.den_pos, hord := le_rfl }
  have hTriv (q : ℚ) : pincerEncloses (trivialPincer q) q := by
    have heq : Rat.divInt q.num (q.den : ℤ) = q := Rat.num_divInt_den q
    exact ⟨by simp [pincerLoQ, trivialPincer, heq], by simp [pincerHiQ, trivialPincer, heq]⟩
  have hcat := pven_catalan_chiral_sandwich_conservation S hodd
    (trivialPincer _) (trivialPincer _) (trivialPincer _) (trivialPincer _) (hTriv _) (hTriv _) (hTriv _) (hTriv _)
  exact ⟨hcat.1, hcat.2.2.2.1⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge
