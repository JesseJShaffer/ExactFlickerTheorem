module

public import Goldbach.Research.PairedContinuation.NativeERHEightOctantExtinctionAndSplitUnitaryBridge
public import Goldbach.Research.PairedContinuation.PrimePronicAndCubicPronicExactSpeciesCutoffBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeERHOrientedSemiprimeAndRoughFlipBridge

open scoped BigOperators
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)
open ShiftParitySplitCollisionAndFibGearBridge (CompMultSignChar)
open NativeERHEightOctantExtinctionAndSplitUnitaryBridge
  (twoPowBigOmegaSubFour phiOddSquarefreeSelector pureDiscretePrimeExEpstein
   eightOctant_rightHalfPlane_extinction_iff_no_split_prime sqa_primeSq_twoPowBigOmega_zero_and_phiOdd_negTwo
   oddD_shift2D_parity_flip_forces_split_prime_gt_Dsq)
open PrimePronicAndCubicPronicExactSpeciesCutoffBridge (roughFrom ConsecutiveSplitPrimes splitPrimeEx_prefix_exact_cutoff)
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega primeDivisorSupport mem_primeDivisorSupport_iff)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (omega5UP)
open LimitsAndBounds.GPFownershipRules (bigOmega_prime_eq_one bigOmega_mul_prime_gpf)

@[expose] public section

/-!
# `27-M4b` — Native ERH Oriented Semiprime, `D^4` Seam, `SAITO-ERH-GUARD-03` & Rough-Flip Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`, log-free, zero analytic imports):
1. Semiprime incidence `(1 + χ(a))(1 + χ(b)) = 2[χ(ab) = +1](1 + χ(a))` & `2(C + T_a) = 4P` over `ℚ`;
2. `D^4`-seam geometry (`Lower triangle` vs. `Cross`), conservation `C = C_lo + C_cross`, `T = T_lo + T_cross`, & `|T| ≤ α C`;
3. `SAITO-ERH-GUARD-03`: all-`D` unit symmetry (`u ↦ D - u`, `u ↦ u⁻¹ mod D`), `8 ∣ x^2 - 1` `PrimeEX` extinction, & `D = 7` twin semiprimes;
4. `V3.2-ERH-02` `Φ_odd` (`0` vs. `-2`) dichotomy, `+2D` rough-flip cutoff lock (`27-M3a`), & `R37-GUARD-W1-03` `{30, 210}` absorption.
-/

/-- Constructive odd quadratic character modulo `7` (`+1` on `{1, 2, 4}`, `-1` on `{3, 5, 6}`, `0` on `0`). -/
def chiMod7 (n : ℕ) : ℤ := match n % 7 with | 1 | 2 | 4 => 1 | 3 | 5 | 6 => -1 | _ => 0
/-- Constructive fixed-primorial coprimality indicator `c_W(n) = 1` iff `Nat.Coprime n W`. -/
def primorialIndicator (W n : ℕ) : ℕ := if Nat.Coprime n W then 1 else 0
/-- Reduced residue units `(ℤ/Dℤ)^×` represented inside `Finset.range D`. -/
def oddUnitsFinset (D : ℕ) : Finset ℕ := (Finset.range D).filter (fun u => Nat.Coprime u D)

private def modInvNat (D u : ℕ) : ℕ := (Nat.gcdA u D % (D : ℤ)).toNat
private theorem primeDivisorSupport_mul_distinct_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
    primeDivisorSupport (a * b) = {a, b} := by
  ext r; rw [mem_primeDivisorSupport_iff (Nat.mul_pos ha.pos hb.pos), Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hr, hd⟩ => (hr.dvd_mul.mp hd).elim (fun h => Or.inl ((Nat.prime_dvd_prime_iff_eq hr ha).mp h))
      (fun h => Or.inr ((Nat.prime_dvd_prime_iff_eq hr hb).mp h)),
    fun h => h.elim (by rintro rfl; exact ⟨ha, dvd_mul_right r b⟩) (by rintro rfl; exact ⟨hb, dvd_mul_left r a⟩)⟩
private theorem compMultSignChar_add_mul {D : ℕ} {χ : ℕ → ℤ} (hχ : CompMultSignChar D χ) (a k : ℕ) : χ (a + k * D) = χ a := by
  induction k with | zero => simp | succ k ih => rw [Nat.succ_mul, ← add_assoc, hχ.periodic, ih]
private theorem compMultSignChar_mod {D : ℕ} {χ : ℕ → ℤ} (hχ : CompMultSignChar D χ) (a : ℕ) : χ (a % D) = χ a := by
  rw [← compMultSignChar_add_mul hχ (a % D) (a / D), mul_comm, Nat.mod_add_div]
private theorem compMultSignChar_odd_sum_mul {D a b k : ℕ} {χ : ℕ → ℤ} (hD : 1 ≤ D)
    (hχ : CompMultSignChar D χ) (hodd : χ (D - 1) = -1) (hab : a + b = k * D) : χ b = - χ a := by
  have hid : (D - 1) * a + k * D = b + a * D := by
    rw [← hab, show (D - 1) * a + (a + b) = ((D - 1) + 1) * a + b by ring, Nat.sub_add_cancel hD]; ring
  rw [← compMultSignChar_add_mul hχ b a, ← hid, compMultSignChar_add_mul hχ, hχ.map_mul, hodd]; ring
private theorem compMultSignChar_shift_neg {D u : ℕ} {χ : ℕ → ℤ} (hχ : CompMultSignChar D χ)
    (hu1 : 1 ≤ u) (huD : u < D) : χ ((D - u) ^ 2 - 1) = χ (u ^ 2 - 1) := by
  have hDu : (D - u) + u = D := Nat.sub_add_cancel huD.le
  have hsum : (D - u) ^ 2 - 1 + (2 * u) * D = (u ^ 2 - 1) + D * D := by
    apply Nat.add_right_cancel (m := 1)
    have h1 := Nat.sub_add_cancel (Nat.one_le_pow 2 (D - u) (Nat.sub_pos_of_lt huD))
    have h2 := Nat.sub_add_cancel (Nat.one_le_pow 2 u hu1)
    nlinarith
  rw [← compMultSignChar_add_mul hχ ((D - u) ^ 2 - 1) (2 * u), hsum, compMultSignChar_add_mul hχ]
private theorem unit_pos_of_mem {D u : ℕ} (hD : 2 ≤ D) (hu : u ∈ oddUnitsFinset D) : 1 ≤ u ∧ u < D ∧ Nat.Coprime u D := by
  obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hu
  exact ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0] at hcop; linarith [show D = 1 by simpa [Nat.Coprime] using hcop],
    Finset.mem_range.mp hlt, hcop⟩
private theorem modInvNat_spec {D u : ℕ} (hD : 2 ≤ D) (hu : u ∈ oddUnitsFinset D) :
    modInvNat D u ∈ oddUnitsFinset D ∧ (u * modInvNat D u) % D = 1 ∧ modInvNat D (modInvNat D u) = u := by
  have hstep : ∀ x ∈ oddUnitsFinset D, modInvNat D x < D ∧ (x * modInvNat D x) % D = 1 ∧ Nat.Coprime (modInvNat D x) D := by
    intro x hx; obtain ⟨_, _, hxcop⟩ := unit_pos_of_mem hD hx; have hDpos : (0 : ℤ) < (D : ℤ) := by positivity
    have hcast : (modInvNat D x : ℤ) = Nat.gcdA x D % (D : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hDpos))
    have hbez : (x : ℤ) * Nat.gcdA x D = 1 + (-(Nat.gcdB x D)) * (D : ℤ) := by
      have hg := Nat.gcd_eq_gcd_ab x D; rw [hxcop.gcd_eq_one] at hg; push_cast at hg; linarith
    have hmul_z : ((x * modInvNat D x : ℕ) : ℤ) % (D : ℤ) = 1 := by
      rw [Nat.cast_mul, hcast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, hbez, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (show 1 < D by linarith))
    have hmul : (x * modInvNat D x) % D = 1 := by exact_mod_cast (Int.natCast_emod _ _).trans hmul_z
    refine ⟨Int.ofNat_lt.mp (hcast.symm ▸ Int.emod_lt_of_pos _ hDpos), hmul,
      Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)⟩
    have hdiv := Nat.div_add_mod (x * modInvNat D x) D; rw [hmul] at hdiv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)).mp (hdiv.symm ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) x)
  obtain ⟨hvlt, huv, hvcop⟩ := hstep u hu
  have hvmem : modInvNat D u ∈ oddUnitsFinset D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvlt, hvcop⟩
  obtain ⟨hwlt, hvw, _⟩ := hstep (modInvNat D u) hvmem; obtain ⟨_, hult, _⟩ := unit_pos_of_mem hD hu
  refine ⟨hvmem, huv, ?_⟩; set v := modInvNat D u; set w := modInvNat D v
  calc w = ((u * v) % D * w) % D := by rw [huv, one_mul, Nat.mod_eq_of_lt hwlt]
    _ = u := by rw [Nat.mod_mul_mod, mul_assoc, ← Nat.mul_mod_mod, hvw, mul_one, Nat.mod_eq_of_lt hult]
private theorem finset_sum_zero_of_involution {S : Finset ℕ} {g : ℕ → ℕ} {f : ℕ → ℤ}
    (hmem : ∀ x ∈ S, g x ∈ S) (hinv : ∀ x ∈ S, g (g x) = x) (hflip : ∀ x ∈ S, f (g x) = - f x) : (∑ x ∈ S, f x) = 0 := by
  have hbi : ∑ x ∈ S, f x = ∑ x ∈ S, f (g x) := Finset.sum_nbij g hmem
    (fun x₁ hx₁ x₂ hx₂ heq => by have := congrArg g heq; rwa [hinv x₁ hx₁, hinv x₂ hx₂] at this)
    (fun y hy => ⟨g y, hmem y hy, hinv y hy⟩) (fun x hx => by rw [hinv x hx])
  linarith [show ∑ x ∈ S, f (g x) = - ∑ x ∈ S, f x by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hflip]
private theorem finset_card_eq_of_involution {A B : Finset ℕ} {g : ℕ → ℕ} (hAB : ∀ x ∈ A, g x ∈ B)
    (hBA : ∀ y ∈ B, g y ∈ A) (hinvA : ∀ x ∈ A, g (g x) = x) (hinvB : ∀ y ∈ B, g (g y) = y) : A.card = B.card :=
  Finset.card_bij (fun x _ => g x) hAB
    (fun x₁ hx₁ x₂ hx₂ heq => by have := congrArg g heq; rwa [hinvA x₁ hx₁, hinvA x₂ hx₂] at this) (fun y hy => ⟨g y, hBA y hy, hinvB y hy⟩)
private theorem lt_seven_cases : ∀ {r : ℕ}, r < 7 → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6
  | 0, _ => Or.inl rfl | 1, _ => Or.inr (Or.inl rfl) | 2, _ => Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl))) | 4, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) | _ + 7, h => False.elim (by linarith)
private theorem primorial_absorption_general {W B n : ℕ} (hW : ∀ p : ℕ, p.Prime → p ∣ W → p ≤ B)
    (hclr : headClearPred B n) : Nat.Coprime n W ∧ primorialIndicator W n = 1 := by
  have hcop : Nat.Coprime n W := by
    by_contra hnc; have hm := Nat.minFac_prime hnc
    exact hclr _ hm (hW _ hm (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right n W))) (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left n W))
  exact ⟨hcop, by simp [primorialIndicator, hcop]⟩

/-- **1. Exact Semiprime Factor-Incidence Identity (`Saito 19UP` / `CHARACTER.md`):**
    `(1 + χ(a))(1 + χ(b)) = 2[χ(ab) = +1](1 + χ(a))` (`4, 0, 0, 0`), wired to `pureDiscretePrimeExEpstein`. -/
theorem semiprime_factor_incidence_identity {χ : ℕ → ℤ} {a b : ℕ}
    (hmul : χ (a * b) = χ a * χ b) (ha : χ a = 1 ∨ χ a = -1) (hb : χ b = 1 ∨ χ b = -1) :
    (1 + χ a) * (1 + χ b) = (if χ (a * b) = 1 then (2 : ℤ) else 0) * (1 + χ a) ∧
    (χ a = 1 ∧ χ b = 1 → (1 + χ a) * (1 + χ b) = 4) ∧ (χ a = 1 ∧ χ b = -1 → (1 + χ a) * (1 + χ b) = 0) ∧
    (χ a = -1 ∧ χ b = 1 → (1 + χ a) * (1 + χ b) = 0) ∧ (χ a = -1 ∧ χ b = -1 → (1 + χ a) * (1 + χ b) = 0) ∧
    (a.Prime → b.Prime → a ≠ b →
      pureDiscretePrimeExEpstein χ (a * b) = (1 + χ a) * (1 + χ b) ∧
      pureDiscretePrimeExEpstein χ (a * b) = (if χ (a * b) = 1 then (2 : ℤ) else 0) * (1 + χ a)) := by
  have hmain : (1 + χ a) * (1 + χ b) = (if χ (a * b) = 1 then (2 : ℤ) else 0) * (1 + χ a) := by
    rw [hmul]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> norm_num
  refine ⟨hmain, fun ⟨h1, h2⟩ => by rw [h1, h2]; norm_num, fun ⟨h1, h2⟩ => by rw [h1, h2]; norm_num,
    fun ⟨h1, h2⟩ => by rw [h1, h2]; norm_num, fun ⟨h1, h2⟩ => by rw [h1, h2]; norm_num, fun hpa hpb hne => ?_⟩
  have hpx : pureDiscretePrimeExEpstein χ (a * b) = (1 + χ a) * (1 + χ b) := by
    unfold pureDiscretePrimeExEpstein; rw [primeDivisorSupport_mul_distinct_primes hpa hpb hne, Finset.prod_pair hne]
  exact ⟨hpx, hpx.trans hmain⟩
/-- **2. Oriented Semiprime Finite Weighted Mass Identity (`2(C + T_a) = 4P`, Pure `ℚ`).** -/
theorem oriented_semiprime_weighted_mass_identity (S : Finset ℕ) (w : ℕ → ℚ) (χ : ℕ → ℤ) (a b : ℕ → ℕ)
    (hmul : ∀ n ∈ S, χ (a n * b n) = χ (a n) * χ (b n)) (ha : ∀ n ∈ S, χ (a n) = 1 ∨ χ (a n) = -1)
    (hb : ∀ n ∈ S, χ (b n) = 1 ∨ χ (b n) = -1) :
    let Spos := S.filter (fun n => χ (a n * b n) = 1); let C := ∑ n ∈ Spos, w n; let Ta := ∑ n ∈ Spos, w n * (χ (a n) : ℚ)
    let P := ∑ n ∈ Spos.filter (fun n => χ (a n) = 1), w n; let I := ∑ n ∈ Spos.filter (fun n => χ (a n) = -1), w n
    C = P + I ∧ Ta = P - I ∧ (∑ n ∈ S, w n * ((1 + χ (a n) : ℤ) : ℚ) * ((1 + χ (b n) : ℤ) : ℚ)) = 2 * (C + Ta) ∧
    2 * (C + Ta) = 4 * P ∧ (Ta ≥ -C / 2 ↔ I ≤ 3 * P) := by
  intro Spos C Ta P I
  have hneg_eq : Spos.filter (fun n => χ (a n) = -1) = Spos.filter (fun n => ¬ χ (a n) = 1) := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hn, hm⟩ => ⟨hn, by rw [hm]; norm_num⟩, fun ⟨hn, hne⟩ => ⟨hn, (ha n (Finset.mem_filter.mp hn).1).resolve_left hne⟩⟩
  have hC : C = P + I := by
    change ∑ n ∈ Spos, w n = (∑ n ∈ Spos.filter (fun n => χ (a n) = 1), w n) + (∑ n ∈ Spos.filter (fun n => χ (a n) = -1), w n)
    rw [hneg_eq, Finset.sum_filter_add_sum_filter_not]
  have hT : Ta = P - I := by
    have hsp := (Finset.sum_filter_add_sum_filter_not Spos (fun n => χ (a n) = 1) (fun n => w n * (χ (a n) : ℚ))).symm
    have h1 : ∑ n ∈ Spos.filter (fun n => χ (a n) = 1), w n * (χ (a n) : ℚ) = P := Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]; simp
    have h2 : ∑ n ∈ Spos.filter (fun n => χ (a n) = -1), w n * (χ (a n) : ℚ) = -I := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]; simp
    change ∑ n ∈ Spos, w n * (χ (a n) : ℚ) = P - I; rw [hsp, ← hneg_eq, h1, h2, sub_eq_add_neg]
  have hsum : (∑ n ∈ S, w n * ((1 + χ (a n) : ℤ) : ℚ) * ((1 + χ (b n) : ℤ) : ℚ)) = 2 * (C + Ta) := by
    have hpt : ∀ n ∈ S, w n * ((1 + χ (a n) : ℤ) : ℚ) * ((1 + χ (b n) : ℤ) : ℚ) =
        if χ (a n * b n) = 1 then 2 * (w n + w n * (χ (a n) : ℚ)) else 0 := fun n hn => by
      have hidq : ((1 + χ (a n) : ℤ) : ℚ) * ((1 + χ (b n) : ℤ) : ℚ) = (((if χ (a n * b n) = 1 then (2 : ℤ) else 0) * (1 + χ (a n)) : ℤ) : ℚ) := by
        exact_mod_cast (semiprime_factor_incidence_identity (hmul n hn) (ha n hn) (hb n hn)).1
      rw [mul_assoc, hidq]; by_cases h1 : χ (a n * b n) = 1 <;> simp only [h1, ↓reduceIte]
      · push_cast; ring
      · norm_num
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
    change ∑ n ∈ Spos, 2 * (w n + w n * (χ (a n) : ℚ)) = 2 * (C + Ta); rw [← Finset.mul_sum, Finset.sum_add_distrib]
  exact ⟨hC, hT, hsum, by rw [hC, hT]; ring, by rw [hC, hT]; constructor <;> intro h <;> linarith⟩
/-- **3. Physical `D^4`-Seam Face Geometry (`CHARACTER.md` Table 1):** `a < D^4`, `b ≠ D^4`, `b < D^6`, Lower/Cross split. -/
theorem fourthRoot_semiprime_d4Seam_geometry {D a b : ℕ} (hb : b.Prime)
    (hlo : D ^ 2 < a) (hab : a < b) (hhi : a * b ≤ D ^ 8) :
    a < D ^ 4 ∧ b ≠ D ^ 4 ∧ b < D ^ 6 ∧ ((a < b ∧ b < D ^ 4) ∨ (D ^ 4 < b ∧ b ≤ D ^ 8 / a ∧ b < D ^ 6)) := by
  have hD2 : 2 ≤ D := by
    by_contra hlt; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (not_le.mp hlt)) with rfl | rfl
    · exact absurd hhi (by nlinarith [hb.pos])
    · norm_num at hlo hhi; nlinarith
  have ha4 : a < D ^ 4 := by
    by_contra hge; have hle := not_lt.mp hge
    linarith [Nat.mul_lt_mul_of_le_of_lt hle (hle.trans_lt hab) (by nlinarith), show D ^ 8 = D ^ 4 * D ^ 4 by ring]
  have hbne : b ≠ D ^ 4 := fun h => by
    rw [show D ^ 4 = D ^ 2 * D ^ 2 by ring] at h; exact Nat.not_prime_mul (by nlinarith) (by nlinarith) (h ▸ hb)
  have hb6 : b < D ^ 6 := Nat.lt_of_mul_lt_mul_left (show D ^ 2 * b < D ^ 2 * D ^ 6 by
    nlinarith [Nat.mul_lt_mul_of_pos_right hlo hb.pos, show D ^ 2 * D ^ 6 = D ^ 8 by ring])
  exact ⟨ha4, hbne, hb6, (lt_or_gt_of_ne hbne).elim (fun hlt => Or.inl ⟨hab, hlt⟩)
    (fun hgt => Or.inr ⟨hgt, (Nat.le_div_iff_mul_le (by nlinarith)).mpr (by rw [mul_comm]; exact hhi), hb6⟩)⟩
/-- **4. `D^4`-Seam Face Split Conservation & Pure-`ℚ` Margin Transfer (`|T| ≤ α C` & `α = 1/3`).** -/
theorem d4Seam_face_split_conservation_and_margin_transfer (D : ℕ) (S : Finset ℕ) (w : ℕ → ℚ) (χ : ℕ → ℤ) (a seam : ℕ → ℕ) :
    let Slo := S.filter (fun n => seam n ≤ D ^ 4); let Scross := S.filter (fun n => D ^ 4 < seam n)
    let C := ∑ n ∈ S, w n; let Clo := ∑ n ∈ Slo, w n; let Ccross := ∑ n ∈ Scross, w n
    let T := ∑ n ∈ S, w n * (χ (a n) : ℚ); let Tlo := ∑ n ∈ Slo, w n * (χ (a n) : ℚ); let Tcross := ∑ n ∈ Scross, w n * (χ (a n) : ℚ)
    C = Clo + Ccross ∧ T = Tlo + Tcross ∧
    (∀ α : ℚ, |Tlo| ≤ α * Clo → |Tcross| ≤ α * Ccross →
      |T| ≤ α * C ∧ 2 * (1 - α) * C ≤ 2 * (C + T) ∧ (0 < C → α < 1 → 0 < 2 * (C + T))) ∧
    (|Tlo| ≤ (1 / 3 : ℚ) * Clo → |Tcross| ≤ (1 / 3 : ℚ) * Ccross → |T| ≤ (1 / 3 : ℚ) * C ∧ (4 / 3 : ℚ) * C ≤ 2 * (C + T)) := by
  intro Slo Scross C Clo Ccross T Tlo Tcross
  have hcr : Scross = S.filter (fun n => ¬ seam n ≤ D ^ 4) := by ext n; simp only [Scross, Finset.mem_filter, not_le]
  have hC : C = Clo + Ccross := by change ∑ n ∈ S, w n = (∑ n ∈ Slo, w n) + (∑ n ∈ Scross, w n); rw [hcr]; exact (Finset.sum_filter_add_sum_filter_not S _ w).symm
  have hT : T = Tlo + Tcross := by
    change ∑ n ∈ S, w n * (χ (a n) : ℚ) = (∑ n ∈ Slo, w n * (χ (a n) : ℚ)) + (∑ n ∈ Scross, w n * (χ (a n) : ℚ))
    rw [hcr]; exact (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have htr : ∀ α : ℚ, |Tlo| ≤ α * Clo → |Tcross| ≤ α * Ccross →
      |T| ≤ α * C ∧ 2 * (1 - α) * C ≤ 2 * (C + T) ∧ (0 < C → α < 1 → 0 < 2 * (C + T)) := fun α hlo hhi => by
    have habs : |T| ≤ α * C := by rw [hT, hC]; linarith [abs_add_le Tlo Tcross]
    exact ⟨habs, by linarith [(abs_le.mp habs).1], fun hCp hα => by nlinarith [(abs_le.mp habs).1]⟩
  exact ⟨hC, hT, htr, fun h1 h2 => let h := htr (1 / 3) h1 h2; ⟨h.1, by linarith [h.2.1]⟩⟩
/-- **5. `SAITO-ERH-GUARD-03` Unit Symmetry, Identical Split/Inert Histograms & Quarter-Unit Cap.** -/
theorem saito_erh_guard03_unit_symmetry_and_zero_sum {D : ℕ} {χ : ℕ → ℤ}
    (hD : 3 ≤ D) (hχ : CompMultSignChar D χ) (hodd : χ (D - 1) = -1) :
    let U := oddUnitsFinset D
    (∀ u ∈ U, D - u ∈ U ∧ χ (D - u) = - χ u ∧ χ ((D - u) ^ 2 - 1) = χ (u ^ 2 - 1)) ∧
    (∀ s : ℤ, (U.filter (fun u => χ u = 1 ∧ χ (u ^ 2 - 1) = s)).card = (U.filter (fun u => χ u = -1 ∧ χ (u ^ 2 - 1) = s)).card) ∧
    (∑ u ∈ U, χ u) = 0 ∧ (∑ u ∈ U, χ u * χ (u ^ 2 - 1)) = 0 ∧ (∑ u ∈ U, χ (u ^ 2 - 1)) = 0 ∧
    4 * (U.filter (fun u => χ u = -1 ∧ χ (u ^ 2 - 1) = -1)).card ≤ U.card := by
  intro U; have hD2 : 2 ≤ D := by linarith
  have hneg : ∀ u ∈ U, D - u ∈ U ∧ χ (D - u) = - χ u ∧ χ ((D - u) ^ 2 - 1) = χ (u ^ 2 - 1) := fun u hu => by
    obtain ⟨hu1, huD, hcop⟩ := unit_pos_of_mem hD2 hu
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.sub_lt (by linarith) hu1), (Nat.coprime_self_sub_left huD.le).mpr hcop⟩,
      compMultSignChar_odd_sum_mul (by linarith) hχ hodd (by rw [one_mul, Nat.add_sub_of_le huD.le]), compMultSignChar_shift_neg hχ hu1 huD⟩
  have hneg_inv : ∀ u ∈ U, D - (D - u) = u := fun u hu => Nat.sub_sub_self (unit_pos_of_mem hD2 hu).2.1.le
  have hhist : ∀ s : ℤ, (U.filter (fun u => χ u = 1 ∧ χ (u ^ 2 - 1) = s)).card = (U.filter (fun u => χ u = -1 ∧ χ (u ^ 2 - 1) = s)).card := fun s =>
    finset_card_eq_of_involution (g := fun u => D - u)
      (fun u hu => let ⟨hU, h1, hs⟩ := Finset.mem_filter.mp hu; let ⟨hm, hn, hsh⟩ := hneg u hU; Finset.mem_filter.mpr ⟨hm, by rw [hn, h1], by rw [hsh, hs]⟩)
      (fun v hv => let ⟨hU, hm1, hs⟩ := Finset.mem_filter.mp hv; let ⟨hm, hn, hsh⟩ := hneg v hU; Finset.mem_filter.mpr ⟨hm, by rw [hn, hm1]; norm_num, by rw [hsh, hs]⟩)
      (fun u hu => hneg_inv u (Finset.mem_filter.mp hu).1) (fun v hv => hneg_inv v (Finset.mem_filter.mp hv).1)
  have hinv_prop : ∀ u ∈ U, modInvNat D u ∈ U ∧ χ (modInvNat D u) = χ u ∧ χ ((modInvNat D u) ^ 2 - 1) = - χ (u ^ 2 - 1) := fun u hu => by
    obtain ⟨hvmem, huv, _⟩ := modInvNat_spec hD2 hu; set v := modInvNat D u
    obtain ⟨hu1, _, hucop⟩ := unit_pos_of_mem hD2 hu; obtain ⟨hv1, _, hvcop⟩ := unit_pos_of_mem hD2 hvmem
    have hχuv : χ u * χ v = 1 := by rw [← hχ.map_mul, ← compMultSignChar_mod hχ, huv, hχ.map_one]
    have hχv : χ v = χ u := by
      rcases hχ.coprime_sign u hucop with h1 | h1 <;> rcases hχ.coprime_sign v hvcop with h2 | h2 <;> rw [h1, h2] at hχuv ⊢ <;> linarith
    have hsq1 : (u * v) ^ 2 % D = 1 := by rw [pow_two, Nat.mul_mod, huv]; exact Nat.mod_eq_of_lt (by linarith)
    have hdm := Nat.div_add_mod ((u * v) ^ 2) D; rw [hsq1] at hdm
    have hadd : (u ^ 2 - 1) + u ^ 2 * (v ^ 2 - 1) = ((u * v) ^ 2 / D) * D := by
      rw [mul_comm _ D, ← Nat.sub_eq_of_eq_add hdm.symm]; apply Nat.add_right_cancel (m := 1)
      have h1 := Nat.sub_add_cancel (Nat.one_le_pow 2 u hu1); have h2 := Nat.sub_add_cancel (Nat.one_le_pow 2 v hv1)
      have h3 := Nat.sub_add_cancel (Nat.one_le_pow 2 (u * v) (Nat.mul_pos hu1 hv1)); nlinarith [mul_pow u v 2]
    have hres := compMultSignChar_odd_sum_mul (by linarith) hχ hodd hadd
    have hu2 : χ (u ^ 2) = 1 := by rw [pow_two, hχ.map_mul]; rcases hχ.coprime_sign u hucop with h | h <;> rw [h] <;> norm_num
    rw [hχ.map_mul, hu2, one_mul] at hres; exact ⟨hvmem, hχv, hres⟩
  have hq : 4 * (U.filter (fun u => χ u = -1 ∧ χ (u ^ 2 - 1) = -1)).card ≤ U.card := by
    set Bmm := U.filter (fun u => χ u = -1 ∧ χ (u ^ 2 - 1) = -1); set Bmp := U.filter (fun u => χ u = -1 ∧ χ (u ^ 2 - 1) = 1)
    set Um := U.filter (fun u => χ u = -1); set Up := U.filter (fun u => χ u = 1)
    have hbm : Bmm.card = Bmp.card := finset_card_eq_of_involution (g := modInvNat D)
      (fun u hu => let ⟨hU, hc, hs⟩ := Finset.mem_filter.mp hu; let ⟨hm, hχv, hsh⟩ := hinv_prop u hU; Finset.mem_filter.mpr ⟨hm, by rw [hχv, hc], by rw [hsh, hs]; norm_num⟩)
      (fun v hv => let ⟨hU, hc, hs⟩ := Finset.mem_filter.mp hv; let ⟨hm, hχv, hsh⟩ := hinv_prop v hU; Finset.mem_filter.mpr ⟨hm, by rw [hχv, hc], by rw [hsh, hs]⟩)
      (fun u hu => (modInvNat_spec hD2 (Finset.mem_filter.mp hu).1).2.2) (fun v hv => (modInvNat_spec hD2 (Finset.mem_filter.mp hv).1).2.2)
    have hpm : Up.card = Um.card := finset_card_eq_of_involution (g := fun u => D - u)
      (fun u hu => let ⟨hU, h1⟩ := Finset.mem_filter.mp hu; let ⟨hm, hn, _⟩ := hneg u hU; Finset.mem_filter.mpr ⟨hm, by rw [hn, h1]⟩)
      (fun v hv => let ⟨hU, hm1⟩ := Finset.mem_filter.mp hv; let ⟨hm, hn, _⟩ := hneg v hU; Finset.mem_filter.mpr ⟨hm, by rw [hn, hm1]; norm_num⟩)
      (fun u hu => hneg_inv u (Finset.mem_filter.mp hu).1) (fun v hv => hneg_inv v (Finset.mem_filter.mp hv).1)
    have hle1 : Bmm.card + Bmp.card ≤ Um.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith [h1.2, h2.2])]
      exact Finset.card_le_card (Finset.union_subset (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩))
    have hle2 : Up.card + Um.card ≤ U.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith)]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U))
    linarith
  exact ⟨hneg, hhist, finset_sum_zero_of_involution (fun u hu => (hneg u hu).1) hneg_inv (fun u hu => (hneg u hu).2.1),
    finset_sum_zero_of_involution (fun u hu => (hneg u hu).1) hneg_inv (fun u hu => by rw [(hneg u hu).2.1, (hneg u hu).2.2]; ring),
    finset_sum_zero_of_involution (fun u hu => (hinv_prop u hu).1) (fun u hu => (modInvNat_spec hD2 hu).2.2) (fun u hu => (hinv_prop u hu).2.2), hq⟩
/-- **6. `SAITO-ERH-GUARD-03` `8 ∣ x^2 - 1` Extinction for Inert `2` (`D ≡ 3 (mod 8)`).** -/
theorem odd_sq_sub_one_dvd_eight_and_primeEx_extinction {χ : ℕ → ℤ} :
    (∀ x : ℕ, Odd x → 8 ∣ x ^ 2 - 1) ∧
    (χ 2 = -1 → ∀ m : ℕ, 1 ≤ m → 8 ∣ m → pureDiscretePrimeExEpstein χ m = 0) ∧
    (χ 2 = -1 → ∀ x : ℕ, Odd x → 3 ≤ x → pureDiscretePrimeExEpstein χ (x ^ 2 - 1) = 0) := by
  have hdvd8 : ∀ x : ℕ, Odd x → 8 ∣ x ^ 2 - 1 := by
    rintro x ⟨k, rfl⟩; rw [Nat.sub_eq_of_eq_add (show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring)]
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j * (j + j + 1), by ring⟩
    · exact ⟨(2 * j + 1) * (j + 1), by ring⟩
  have hkill : χ 2 = -1 → ∀ m : ℕ, 1 ≤ m → 8 ∣ m → pureDiscretePrimeExEpstein χ m = 0 := fun h2 m hm h8 => by
    unfold pureDiscretePrimeExEpstein
    exact Finset.prod_eq_zero ((mem_primeDivisorSupport_iff hm).mpr ⟨Nat.prime_two, dvd_trans (by norm_num) h8⟩) (by rw [h2]; norm_num)
  exact ⟨hdvd8, hkill, fun h2 x hx hx3 => hkill h2 (x ^ 2 - 1) (Nat.le_sub_of_add_le (by nlinarith)) (hdvd8 x hx)⟩
/-- **7. Constructive Odd Character Law for `chiMod7` (`D = 7`).** -/
theorem chiMod7_compMultSignChar_and_odd : CompMultSignChar 7 chiMod7 ∧ chiMod7 (7 - 1) = -1 ∧ chiMod7 2 = 1 := by
  have hmul_lt : ∀ x y : ℕ, x < 7 → y < 7 → chiMod7 (x * y) = chiMod7 x * chiMod7 y := fun x y hx hy => by
    rcases lt_seven_cases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases lt_seven_cases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hmod : ∀ t : ℕ, chiMod7 t = chiMod7 (t % 7) := fun t => by unfold chiMod7; rw [Nat.mod_mod]
  refine ⟨⟨rfl, fun a b => ?_, fun a => by unfold chiMod7; rw [Nat.add_mod_right], fun n hcop => ?_, fun n hnc => ?_⟩, rfl, rfl⟩
  · calc chiMod7 (a * b) = chiMod7 ((a % 7 * (b % 7)) % 7) := by rw [hmod, Nat.mul_mod]
      _ = chiMod7 a * chiMod7 b := by rw [← hmod, hmul_lt _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)), ← hmod, ← hmod]
  · have hne0 : n % 7 ≠ 0 := fun h0 => (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mp hcop.symm (Nat.dvd_of_mod_eq_zero h0)
    rw [hmod]; rcases lt_seven_cases (Nat.mod_lt n (by norm_num)) with h | h | h | h | h | h | h <;> rw [h]
    · exact False.elim (hne0 h)
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  · have hdvd : 7 ∣ n := by by_contra hnd; exact hnc ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm
    unfold chiMod7; rw [Nat.mod_eq_zero_of_dvd hdvd]; rfl
/-- **8. `SAITO-ERH-GUARD-03` `D = 7` Twin Semiprime Witness (`1439 * 3329` vs. `1151 * 3041`).** -/
theorem saito_erh_guard03_D7_twin_semiprime_witness :
    Nat.Prime 1439 ∧ Nat.Prime 3329 ∧ Nat.Prime 1151 ∧ Nat.Prime 3041 ∧
    (720 ≤ 1439 ∧ 1439 < 3329 ∧ 3329 < 5040 ∧ 7 ^ 2 < 1439 ∧ 1439 * 3329 ≤ 7 ^ 8) ∧
    (720 ≤ 1151 ∧ 1151 < 3041 ∧ 3041 < 5040 ∧ 7 ^ 2 < 1151 ∧ 1151 * 3041 ≤ 7 ^ 8) ∧
    (3329 - 1439 = 1890 ∧ 3041 - 1151 = 1890) ∧ (1439 % 144 = 143 ∧ 3329 % 144 = 17 ∧ 1151 % 144 = 143 ∧ 3041 % 144 = 17) ∧
    ((1439 * 3329) % 1008 = 415 ∧ (1151 * 3041) % 1008 = 415) ∧
    (chiMod7 (1439 ^ 2 - 1) = 1 ∧ chiMod7 (3329 ^ 2 - 1) = 1 ∧ chiMod7 (1151 ^ 2 - 1) = 1 ∧ chiMod7 (3041 ^ 2 - 1) = 1) ∧
    (1439 % 7 = 4 ∧ 3329 % 7 = 4 ∧ 1151 % 7 = 3 ∧ 3041 % 7 = 3) ∧
    (chiMod7 1439 = 1 ∧ chiMod7 3329 = 1 ∧ chiMod7 1151 = -1 ∧ chiMod7 3041 = -1) ∧
    (chiMod7 (1439 * 3329) = 1 ∧ chiMod7 (1151 * 3041) = 1) ∧
    pureDiscretePrimeExEpstein chiMod7 (1439 * 3329) = 4 ∧ pureDiscretePrimeExEpstein chiMod7 (1151 * 3041) = 0 := by
  obtain ⟨hp1, hp2, hq1, hq2⟩ : Nat.Prime 1439 ∧ Nat.Prime 3329 ∧ Nat.Prime 1151 ∧ Nat.Prime 3041 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hχ := chiMod7_compMultSignChar_and_odd.1
  exact ⟨hp1, hp2, hq1, hq2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨rfl, rfl, rfl, rfl⟩, by norm_num, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
    by rw [((semiprime_factor_incidence_identity (hχ.map_mul 1439 3329) (Or.inl rfl) (Or.inl rfl)).2.2.2.2.2 hp1 hp2 (by norm_num)).1]; rfl,
    by rw [((semiprime_factor_incidence_identity (hχ.map_mul 1151 3041) (Or.inr rfl) (Or.inr rfl)).2.2.2.2.2 hq1 hq2 (by norm_num)).1]; rfl⟩
/-- **9. Sharp `Φ_odd = 0` (`P-2`) vs. `-2` (`SQ-A`) Inert-Desert Dichotomy (`V3.2-ERH-02`).** -/
theorem inertDesert_Q3_phiOdd_sharp_dichotomy :
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → bigOmega (p * q) = 2 ∧ omega5UP (p * q) = 2 ∧ Squarefree (p * q) ∧
      twoPowBigOmegaSubFour (p * q) = 0 ∧ phiOddSquarefreeSelector (p * q) = 0) ∧
    (∀ p : ℕ, p.Prime → bigOmega (p ^ 2) = 2 ∧ omega5UP (p ^ 2) = 1 ∧ ¬ Squarefree (p ^ 2) ∧
      twoPowBigOmegaSubFour (p ^ 2) = 0 ∧ phiOddSquarefreeSelector (p ^ 2) = -2) ∧
    (∀ {D : ℕ} {χ : ℕ → ℤ}, 1 ≤ D → CompMultSignChar D χ → (∀ p : ℕ, p.Prime → D ^ 2 < p → p ≤ D ^ 8 → χ p ≠ 1) →
      ∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 8 → headClearPred (D ^ 2) n → Nat.Coprime n D → χ n = 1 →
        twoPowBigOmegaSubFour n = 0 ∧
        ((Squarefree n ∧ omega5UP n = 2 ∧ phiOddSquarefreeSelector n = 0) ∨
         (¬ Squarefree n ∧ omega5UP n = 1 ∧ n = n.minFac ^ 2 ∧ phiOddSquarefreeSelector n = -2)) ∧
        phiOddSquarefreeSelector n = if omega5UP n = 1 then -2 else 0) ∧
    (∀ S : Finset ℕ, (∀ n ∈ S, omega5UP n = 1 ∨ omega5UP n = 2) →
      (∑ n ∈ S, phiOddSquarefreeSelector n) = -2 * ((S.filter (fun n => omega5UP n = 1)).card : ℤ)) := by
  have hp2 : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → bigOmega (p * q) = 2 ∧ omega5UP (p * q) = 2 ∧ Squarefree (p * q) ∧
      twoPowBigOmegaSubFour (p * q) = 0 ∧ phiOddSquarefreeSelector (p * q) = 0 := fun p q hp hq hne => by
    have hΩ : bigOmega (p * q) = 2 := by rw [bigOmega_mul_prime_gpf hp hq.pos, bigOmega_prime_eq_one hq]
    have hω : omega5UP (p * q) = 2 := by change (primeDivisorSupport (p * q)).card = 2; rw [primeDivisorSupport_mul_distinct_primes hp hq hne, Finset.card_pair hne]
    have hsf : Squarefree (p * q) := fun r ⟨k, hk⟩ => by
      by_contra hnu; have hm := Nat.minFac_prime (show r ≠ 1 from fun h1 => hnu (h1 ▸ isUnit_one))
      have hmd : r.minFac * r.minFac ∣ p * q := dvd_trans (Nat.mul_dvd_mul (Nat.minFac_dvd r) (Nat.minFac_dvd r)) ⟨k, hk⟩
      rcases hm.dvd_mul.mp (dvd_trans (dvd_mul_right _ _) hmd) with hmp | hmq
      · rw [(Nat.prime_dvd_prime_iff_eq hm hp).mp hmp] at hmd; exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hmd))
      · rw [(Nat.prime_dvd_prime_iff_eq hm hq).mp hmq, mul_comm p q] at hmd; exact hne.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((Nat.mul_dvd_mul_iff_left hq.pos).mp hmd))
    exact ⟨hΩ, hω, hsf, by unfold twoPowBigOmegaSubFour; rw [hΩ]; norm_num, by unfold phiOddSquarefreeSelector; rw [hω]; norm_num⟩
  have hsq : ∀ p : ℕ, p.Prime → bigOmega (p ^ 2) = 2 ∧ omega5UP (p ^ 2) = 1 ∧ ¬ Squarefree (p ^ 2) ∧
      twoPowBigOmegaSubFour (p ^ 2) = 0 ∧ phiOddSquarefreeSelector (p ^ 2) = -2 := fun p hp => by
    simpa only [pow_two] using sqa_primeSq_twoPowBigOmega_zero_and_phiOdd_negTwo hp
  refine ⟨hp2, hsq, fun hD hχ hno n hlo hhi hclr hcop hχ1 => ?_, fun S hS => ?_⟩
  · obtain ⟨_, hmp, hqp, hrec, _, _, _, _, _, _, h2Ω, _⟩ := ((eightOctant_rightHalfPlane_extinction_iff_no_split_prime hD hχ).mp hno n hlo hhi hclr hcop).2 hχ1
    by_cases heq : n.minFac = n / n.minFac
    · have hnsq : n = n.minFac ^ 2 := by rw [pow_two]; rw [← heq] at hrec; exact hrec
      obtain ⟨_, hω1, hnsf, _, hphi⟩ := hsq n.minFac hmp; rw [← hnsq] at hω1 hnsf hphi
      exact ⟨h2Ω, Or.inr ⟨hnsf, hω1, hnsq, hphi⟩, by rw [hω1]; exact hphi⟩
    · obtain ⟨_, hω2, hsf, _, hphi⟩ := hp2 n.minFac (n / n.minFac) hmp hqp heq; rw [← hrec] at hω2 hsf hphi
      exact ⟨h2Ω, Or.inl ⟨hsf, hω2, hphi⟩, by rw [hω2]; simpa using hphi⟩
  · have hpt : ∀ n ∈ S, phiOddSquarefreeSelector n = if omega5UP n = 1 then (-2 : ℤ) else 0 := fun n hn => by
      rcases hS n hn with h | h <;> unfold phiOddSquarefreeSelector <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
/-- **10. `+2D` Odd-Parity Rough-Flip Split-Prime Forcing & `27-M3a` Split-Prefix Cutoff Lock (`V3.2-ERH-02`).** -/
theorem shift2D_roughFlip_forces_splitPrime_and_prefixCutoff_lock {D n s t : ℕ} {χ : ℕ → ℤ}
    (hD : 1 ≤ D) (hχ : CompMultSignChar D χ) (hn : 1 ≤ n) (hcop : Nat.Coprime n D)
    (hclr_n : headClearPred (D ^ 2) n) (hclr_s : headClearPred (D ^ 2) (n + 2 * D)) (hodd : Odd (bigOmega n + bigOmega (n + 2 * D))) :
    (∃ p : ℕ, p.Prime ∧ (p ∣ n ∨ p ∣ n + 2 * D) ∧ D ^ 2 < p ∧ χ p = 1) ∧
    (ConsecutiveSplitPrimes χ s t → (∀ r : ℕ, r.Prime → D ^ 2 < r → χ r = 1 → s ≤ r) → s ≤ n + 2 * D ∧
      ∀ m : ℕ, (m = n ∨ m = n + 2 * D) → 2 ≤ m → m < s * t → (∀ r : ℕ, r.Prime → r ∣ m → χ r = 1) →
        (((m.Prime ∧ χ m = 1) ∨ ∃ k : ℕ, 2 ≤ k ∧ m = s ^ k) ∧ omega5UP m = 1 ∧ pureDiscretePrimeExEpstein χ m = 2) ∧
        (m < s ^ 3 → m ≠ s ^ 2 → m.Prime ∧ χ m = 1)) := by
  obtain ⟨p, hpr, hdvd, hgt, hχp⟩ := oddD_shift2D_parity_flip_forces_split_prime_gt_Dsq hD hχ hn hcop hclr_n hclr_s hodd
  have hside : p ∣ n ∨ p ∣ n + 2 * D := hpr.dvd_mul.mp hdvd
  refine ⟨⟨p, hpr, hside, hgt, hχp⟩, fun hst hleast => ⟨?_, fun m hm hm2 hlt hsplit => ?_⟩⟩
  · exact (hleast p hpr hgt hχp).trans (hside.elim (fun h => (Nat.le_of_dvd hn h).trans (by linarith)) (Nat.le_of_dvd (by linarith)))
  · have hclr_m : headClearPred (D ^ 2) m := hm.elim (fun h => h ▸ hclr_n) (fun h => h ▸ hclr_s)
    have hcut := splitPrimeEx_prefix_exact_cutoff hst hm2 hlt fun r hr hrm =>
      ⟨hleast r hr (lt_of_not_ge fun hle => hclr_m r hr hle hrm) (hsplit r hr hrm), hsplit r hr hrm⟩
    exact ⟨hcut.1, hcut.2.1⟩
/-- **11. `R37-GUARD-W1-03` Fixed-Primorial `{30, 210}` Absorption Inside `V_{D^2}` for All `D ≥ 3`.** -/
theorem r37_guard_w1_03_primorial_30_210_absorption {D : ℕ} (hD : 3 ≤ D) :
    (∀ n : ℕ, (headClearPred (D ^ 2) n ∨ roughFrom (D ^ 2 + 1) n) →
      Nat.Coprime n 30 ∧ primorialIndicator 30 n = 1 ∧ Nat.Coprime n 210 ∧ primorialIndicator 210 n = 1) ∧
    (∀ (S : Finset ℕ) (f : ℕ → ℤ), (∀ n ∈ S, headClearPred (D ^ 2) n) →
      (∑ n ∈ S, (primorialIndicator 30 n : ℤ) * f n) = (∑ n ∈ S, f n) ∧
      (∑ n ∈ S, (primorialIndicator 210 n : ℤ) * f n) = (∑ n ∈ S, f n)) ∧
    (∀ W : ℕ, Nat.Coprime D W → Nat.lcm D W = D * W) ∧ Nat.lcm 163 210 = 34230 := by
  have hDsq : 9 ≤ D ^ 2 := by nlinarith
  have h210 : ∀ p : ℕ, p.Prime → p ∣ 210 → p ≤ D ^ 2 := fun p hp hd => by
    have h7 : p ≤ 7 := (hp.dvd_mul.mp (show p ∣ (2 * (3 * 5)) * 7 from hd)).elim
      (fun h30 => (hp.dvd_mul.mp h30).elim (fun h => (Nat.le_of_dvd (by norm_num) h).trans (by norm_num))
        (fun h35 => (hp.dvd_mul.mp h35).elim (fun h => (Nat.le_of_dvd (by norm_num) h).trans (by norm_num))
          (fun h => (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)))) (Nat.le_of_dvd (by norm_num))
    linarith
  have hpt : ∀ n : ℕ, (headClearPred (D ^ 2) n ∨ roughFrom (D ^ 2 + 1) n) →
      Nat.Coprime n 30 ∧ primorialIndicator 30 n = 1 ∧ Nat.Coprime n 210 ∧ primorialIndicator 210 n = 1 := fun n h => by
    have hclr : headClearPred (D ^ 2) n := h.elim id fun hr p hp hle hd => by linarith [hr.2 p hp hd]
    obtain ⟨c30, i30⟩ := primorial_absorption_general (W := 30) (fun p hp hd => h210 p hp (dvd_trans hd (by norm_num))) hclr
    obtain ⟨c210, i210⟩ := primorial_absorption_general (W := 210) h210 hclr; exact ⟨c30, i30, c210, i210⟩
  refine ⟨hpt, fun S f hS => ⟨Finset.sum_congr rfl fun n hn => by rw [(hpt n (Or.inl (hS n hn))).2.1]; simp,
      Finset.sum_congr rfl fun n hn => by rw [(hpt n (Or.inl (hS n hn))).2.2.2]; simp⟩,
    fun W hcop => Nat.Coprime.lcm_eq_mul hcop, Nat.Coprime.lcm_eq_mul ((by norm_num : Nat.Prime 163).coprime_iff_not_dvd.mpr (by norm_num))⟩
/-- **12. Master `v3.2.0` Oriented Semiprime, `D^4` Seam, `SAITO-ERH-GUARD-03` & Rough-Flip Bundle (`27-M4b`).** -/
theorem v3_2_native_erh_oriented_semiprime_and_roughFlip_bundle {D : ℕ} {χ : ℕ → ℤ}
    (hD : 3 ≤ D) (hχ : CompMultSignChar D χ) (hodd : χ (D - 1) = -1) :
    (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime a D → Nat.Coprime b D →
      pureDiscretePrimeExEpstein χ (a * b) = (if χ (a * b) = 1 then (2 : ℤ) else 0) * (1 + χ a)) ∧
    ((∑ u ∈ oddUnitsFinset D, χ (u ^ 2 - 1)) = 0 ∧
     4 * ((oddUnitsFinset D).filter (fun u => χ u = -1 ∧ χ (u ^ 2 - 1) = -1)).card ≤ (oddUnitsFinset D).card) ∧
    (χ 2 = -1 → ∀ x : ℕ, Odd x → 3 ≤ x → pureDiscretePrimeExEpstein χ (x ^ 2 - 1) = 0) ∧
    (pureDiscretePrimeExEpstein chiMod7 (1439 * 3329) = 4 ∧ pureDiscretePrimeExEpstein chiMod7 (1151 * 3041) = 0) ∧
    (∀ n : ℕ, headClearPred (D ^ 2) n → primorialIndicator 30 n = 1 ∧ primorialIndicator 210 n = 1) := by
  refine ⟨fun a b ha hb hne hca hcb =>
      ((semiprime_factor_incidence_identity (hχ.map_mul a b) (hχ.coprime_sign a hca) (hχ.coprime_sign b hcb)).2.2.2.2.2 ha hb hne).2,
    let hs := saito_erh_guard03_unit_symmetry_and_zero_sum hD hχ hodd; ⟨hs.2.2.2.2.1, hs.2.2.2.2.2⟩,
    odd_sq_sub_one_dvd_eight_and_primeEx_extinction.2.2,
    let hw := saito_erh_guard03_D7_twin_semiprime_witness; ⟨hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun n hn => let ha := (r37_guard_w1_03_primorial_30_210_absorption hD).1 n (Or.inl hn); ⟨ha.2.1, ha.2.2.2⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeERHOrientedSemiprimeAndRoughFlipBridge
