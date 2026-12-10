module

public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
public import FlickerWaveform.PrefixCoset_Definition
public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge

open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
open LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
open scoped BigOperators

@[expose] public section

/-! # Sharp `4 W_N` Maximal Square Invariance, Marked LPF-Owner Acyclicity & Linear-Work Mirrored Gram (`#170`, Pillar 36)
Pure discrete `ℕ / ℤ` canonical Stage-6 spine module (`LAW-4` & `LAW-5` clean, zero finite receipts,
zero opt-in research imports):
1. Universal & per-unit `4 W_N` sharp square invariance (`squareInvariant_4W`, `squareInvariant_maximal`,
   signed Newtonian maximality `D_max(W, a) = 4W`, exact unit square-phase count `∏ (p_i - 1)/2`, unified
   anchor chain `W_N ∣ 4 W_N ∣ headOnlyMinAnchor N B ∣ N!`, guarded carried mod-24 square quotient
   transport, intervening composite bridge `Γ_q`, multi-offset CRT overlap `K_W(H) / K_A(H)`, affine `P_{n+1}` clock);
2. Self-contained canonical local-support acyclicity & unconditional marked two-arm first-owner auto-acyclicity (`|H_x^{LPF}| ≤ 2`);
3. Shared-array `O(D)` linear-work mirrored valuation Gram matvec bit-equal to `#169`'s 6-branch `mirroredGram`;
4. All-power fixed-cofactor uniqueness (`e ≥ 2, t ≥ 1`) via the native difference-of-squares bypass. -/

/-! ## Section 1: Universal & Per-Unit `4 W_N` Sharp Square Invariance, Anchor Chain & Coset Transport -/

def sqShift (W a j : ℤ) : ℤ := (a + j * W) ^ 2 - a ^ 2
private theorem prime_dvd_finset_prod_nat {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hd : p ∣ ∏ q ∈ S, q) : ∃ q ∈ S, p ∣ q := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using hd))
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hd
      exact (hp.dvd_mul.mp hd).elim (fun h1 => ⟨a, Finset.mem_insert_self a s, h1⟩)
        (fun h2 => let ⟨q, hq, hpq⟩ := ih h2; ⟨q, Finset.mem_insert_of_mem hq, hpq⟩)
private theorem coprime_of_mod_eq {a b m : ℕ} (hab : a % m = b % m) (h : Nat.Coprime b m) : Nat.Coprime a m := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hab, ← Nat.gcd_rec, Nat.gcd_comm]; exact h
private theorem odd_of_coprime_even {u m : ℕ} (h2m : 2 ∣ m) (hcop : Nat.Coprime u m) : u % 2 = 1 :=
  (Nat.mod_two_eq_zero_or_one u).elim (fun h0 => False.elim (Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) h2m))) id
private theorem int_even_or_odd (j : ℤ) : (∃ k : ℤ, j = 2 * k) ∨ (∃ k : ℤ, j = 2 * k + 1) := by
  have he : 2 * (j / 2) + j % 2 = j := Int.mul_ediv_add_emod j 2
  exact (eq_or_lt_of_le (Int.emod_nonneg j (by norm_num : (2 : ℤ) ≠ 0))).elim (fun h0 => Or.inl ⟨j / 2, by linarith⟩) fun hpos =>
    have h1 : j % 2 = 1 := le_antisymm (Int.lt_add_one_iff.mp (Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 2))) (Int.add_one_le_iff.mpr hpos)
    Or.inr ⟨j / 2, by linarith⟩
theorem squareInvariant_even_translation (w a k : ℤ) : (4 * (2 * w)) ∣ (a + (2 * k) * (2 * w)) ^ 2 - a ^ 2 := ⟨k * (a + 2 * k * w), by ring⟩
theorem squareInvariant_odd_translation (v t k : ℤ) :
    (4 * (2 * (2 * v + 1))) ∣ ((2 * t + 1) + (2 * k + 1) * (2 * (2 * v + 1))) ^ 2 - (2 * t + 1) ^ 2 := ⟨(2 * k + 1) * (t + k * (2 * v + 1) + v + 1), by ring⟩
/-- Universal `4 W` square invariance for `W = 2(2v + 1)` and odd `a = 2t + 1`. -/
theorem squareInvariant_4W (v t j : ℤ) : 4 * (2 * (2 * v + 1)) ∣ ((2 * t + 1) + j * (2 * (2 * v + 1))) ^ 2 - (2 * t + 1) ^ 2 :=
  (int_even_or_odd j).elim (fun ⟨k, hk⟩ => hk ▸ squareInvariant_even_translation (2 * v + 1) (2 * t + 1) k) fun ⟨k, hk⟩ => hk ▸ squareInvariant_odd_translation v t k
/-- Exact parity decomposition of canonical `primorialUpTo N` (`N ≥ 2`): `primorialUpTo N = 2 * (2v + 1)`. -/
theorem primorialUpTo_eq_two_mul_odd {N : ℕ} (hN : 2 ≤ N) : ∃ v : ℕ, primorialUpTo N = 2 * (2 * v + 1) := by
  have h2mem : 2 ∈ derivedGeneratorFinset N := mem_derivedGeneratorFinset_iff_prime.mpr ⟨hN, Nat.prime_two⟩
  set w : ℕ := ∏ p ∈ (derivedGeneratorFinset N).erase 2, p
  have hfac : primorialUpTo N = 2 * w := (Finset.mul_prod_erase (derivedGeneratorFinset N) (fun x => x) h2mem).symm
  have hnd2 : ¬ (2 ∣ w) := fun hd => by
    obtain ⟨p, hpMem, h2p⟩ := prime_dvd_finset_prod_nat Nat.prime_two hd
    exact (Finset.mem_erase.mp hpMem).1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
      (mem_derivedGeneratorFinset_iff_prime.mp (Finset.mem_erase.mp hpMem).2).2).mp h2p).symm
  have hmod : w % 2 = 1 := (Nat.mod_two_eq_zero_or_one w).elim (fun h0 => False.elim (hnd2 (Nat.dvd_of_mod_eq_zero h0))) id
  set v := w / 2; have hw : w = 2 * v + 1 := by have h := Nat.div_add_mod w 2; rw [hmod] at h; exact h.symm
  exact ⟨v, by rw [hfac, hw]⟩
theorem primorialUpTo_squareInvariant_4W {N : ℕ} (hN : 2 ≤ N) (t j : ℤ) :
    4 * (primorialUpTo N : ℤ) ∣ ((2 * t + 1) + j * (primorialUpTo N : ℤ)) ^ 2 - (2 * t + 1) ^ 2 := by
  obtain ⟨v, hv⟩ := primorialUpTo_eq_two_mul_odd hN
  rw [show (primorialUpTo N : ℤ) = 2 * (2 * (v : ℤ) + 1) by exact_mod_cast hv]; exact squareInvariant_4W v t j
/-- Universal 1-line sharpness: any modulus dividing `(1 + W)^2 - 1` and `(1 + 2W)^2 - 1` divides `4W`. -/
theorem squareInvariant_maximal (m W : ℤ) (h1 : m ∣ (1 + W) ^ 2 - 1) (h2 : m ∣ (1 + 2 * W) ^ 2 - 1) : m ∣ 4 * W := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2
  exact ⟨4 * k - l, by calc 4 * W = 4 * ((1 + W) ^ 2 - 1) - ((1 + 2 * W) ^ 2 - 1) := by ring
    _ = m * (4 * k - l) := by rw [hk, hl]; ring⟩
theorem sqShift_newtonian_signed (W a j : ℤ) : sqShift W a j = j * sqShift W a 1 + j * (j - 1) * W ^ 2 := by unfold sqShift; ring
theorem sqShift_second_diff (W a : ℤ) : sqShift W a 2 - 2 * sqShift W a 1 = 2 * W ^ 2 := by unfold sqShift; ring
theorem sqShift_all_j_dvd_iff (m W a : ℤ) : (∀ j : ℤ, m ∣ sqShift W a j) ↔ m ∣ sqShift W a 1 ∧ m ∣ 2 * W ^ 2 := by
  refine ⟨fun hall => ⟨hall 1, by rw [← sqShift_second_diff W a]; exact dvd_sub (hall 2) (dvd_mul_of_dvd_right (hall 1) 2)⟩, fun ⟨h1, h2⟩ j => ?_⟩
  rw [sqShift_newtonian_signed W a j]
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ j * (j - 1) := (int_even_or_odd j).elim (fun ⟨k, hk⟩ => ⟨k * (2 * k - 1), by rw [hk]; ring⟩) fun ⟨k, hk⟩ => ⟨(2 * k + 1) * k, by rw [hk]; ring⟩
  rw [show j * (j - 1) * W ^ 2 = q * (2 * W ^ 2) by rw [hq]; ring]; exact dvd_add (dvd_mul_of_dvd_right h1 j) (dvd_mul_of_dvd_right h2 q)
/-- Exact maximal square-invariant modulus `D_max(W, a) = W * gcd(2a + W, 2W)` for ANY `0 < W` (`PF-09`). -/
theorem sqShift_maximal_gcd_iff {W : ℤ} (hW : 0 < W) (m a : ℤ) :
    (∀ j : ℤ, m ∣ sqShift W a j) ↔ m ∣ W * (Int.gcd (2 * a + W) (2 * W) : ℤ) := by
  rw [sqShift_all_j_dvd_iff, show sqShift W a 1 = W * (2 * a + W) by unfold sqShift; ring, show 2 * W ^ 2 = W * (2 * W) by ring]
  have hgcd_mul : ((Int.gcd (W * (2 * a + W)) (W * (2 * W)) : ℕ) : ℤ) = W * (Int.gcd (2 * a + W) (2 * W) : ℤ) := by
    rw [Int.gcd_mul_left, Nat.cast_mul, Int.natAbs_of_nonneg (le_of_lt hW)]
  exact ⟨fun ⟨hd1, hd2⟩ => Int.natAbs_dvd.mp (hgcd_mul ▸ Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (Int.natAbs_dvd.mpr hd1) (Int.natAbs_dvd.mpr hd2))),
    fun hdm => by rw [← hgcd_mul] at hdm; exact ⟨dvd_trans hdm (Int.gcd_dvd_left _ _), dvd_trans hdm (Int.gcd_dvd_right _ _)⟩⟩
/-- Strengthened per-unit maximality: for EVERY odd `w` and EVERY unit `a : ℤ` coprime to `2w`, `D_max(2w, a) = 4 * (2w)`. -/
theorem per_unit_squareInvariant_maximal_4W {w : ℕ} (hw_odd : w % 2 = 1) (a : ℤ) (hcop : Int.gcd a (2 * (w : ℤ)) = 1) :
    (2 * (w : ℤ)) * (Int.gcd (2 * a + 2 * (w : ℤ)) (2 * (2 * (w : ℤ))) : ℤ) = 4 * (2 * (w : ℤ)) := by
  have ha_odd : ¬ ((2 : ℤ) ∣ a) := fun h2a => by
    have h2g : 2 ∣ Int.gcd a (2 * (w : ℤ)) := Int.dvd_gcd h2a ⟨(w : ℤ), by ring⟩; rw [hcop] at h2g; norm_num at h2g
  have h2aw : (2 : ℤ) ∣ a + (w : ℤ) := (int_even_or_odd a).elim (fun ⟨k, hk⟩ => False.elim (ha_odd ⟨k, hk⟩)) fun ⟨k, hk⟩ => by
    set d := w / 2; have hw_eq : (w : ℤ) = 2 * (d : ℤ) + 1 := by have h := Nat.div_add_mod w 2; rw [hw_odd] at h; exact_mod_cast (show w = 2 * d + 1 from h.symm)
    exact ⟨k + (d : ℤ) + 1, by rw [hk, hw_eq]; ring⟩
  obtain ⟨u, hu⟩ := h2aw
  have hgcd_uw : Int.gcd u (w : ℤ) = 1 := by
    by_contra hne; set g := Int.gcd u (w : ℤ); have hp : g.minFac.Prime := Nat.minFac_prime hne
    have hpg : (g.minFac : ℤ) ∣ (g : ℤ) := by exact_mod_cast Nat.minFac_dvd g
    have hpu := dvd_trans hpg (Int.gcd_dvd_left u (w : ℤ)); have hpw := dvd_trans hpg (Int.gcd_dvd_right u (w : ℤ))
    have hpa : (g.minFac : ℤ) ∣ a := by rw [show a = 2 * u - (w : ℤ) by linarith]; exact dvd_sub (dvd_mul_of_dvd_right hpu 2) hpw
    have hp1 : g.minFac ∣ Int.gcd a (2 * (w : ℤ)) := Int.dvd_gcd hpa (dvd_mul_of_dvd_right hpw 2); rw [hcop] at hp1; exact hp.not_dvd_one hp1
  rw [show 2 * a + 2 * (w : ℤ) = 4 * u by linarith, show 2 * (2 * (w : ℤ)) = 4 * (w : ℤ) by ring,
      Int.gcd_mul_left, show (4 : ℤ).natAbs = 4 by norm_num, hgcd_uw, mul_one]; push_cast; ring
theorem per_unit_squareInvariant_4W_iff {w : ℕ} (hw_pos : 0 < w) (hw_odd : w % 2 = 1) (m a : ℤ) (hcop : Int.gcd a (2 * (w : ℤ)) = 1) :
    (∀ j : ℤ, m ∣ sqShift (2 * (w : ℤ)) a j) ↔ m ∣ 4 * (2 * (w : ℤ)) := by
  rw [sqShift_maximal_gcd_iff (by positivity : (0 : ℤ) < 2 * (w : ℤ)) m a, per_unit_squareInvariant_maximal_4W hw_odd a hcop]
private theorem card_unit_squares_mod_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ((Topologies.ModularTopologies.unitResidueFinset q).image (fun a => (a * a) % q)).card = (q - 1) / 2 := by
  have hq_odd : q % 2 = 1 := (Nat.mod_two_eq_zero_or_one q).elim
    (fun h0 => False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm)) id
  set m := (q - 1) / 2
  have h2m_lt : 2 * m + 1 = q := by
    have hq_eq : q = 2 * (q / 2) + 1 := by have := Nat.div_add_mod q 2; linarith
    have hdiv := Nat.div_add_mod (q - 1) 2
    rw [show (q - 1) % 2 = 0 by rw [Nat.sub_eq_of_eq_add hq_eq]; exact Nat.mul_mod_right 2 (q / 2), add_zero] at hdiv
    change 2 * m = q - 1 at hdiv; linarith [Nat.sub_add_cancel hq.one_le]
  have himg : (Topologies.ModularTopologies.unitResidueFinset q).image (fun a => (a * a) % q) = (Finset.Icc 1 m).image (fun a => (a * a) % q) := by
    ext y; simp only [Finset.mem_image, Finset.mem_Icc, Topologies.ModularTopologies.unitResidueFinset, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨a, ⟨ha_lt, ha_cop⟩, hy⟩ => ?_, fun ⟨a, ⟨ha1, ham⟩, hy⟩ =>
      ⟨a, ⟨by linarith, (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 (by linarith))).symm⟩, hy⟩⟩
    subst hy; have ha1 : 1 ≤ a := (Nat.eq_zero_or_pos a).elim (fun h0 => by subst h0; have hq1 := (Nat.coprime_zero_left q).mp ha_cop; have hq2' := hq.two_le; linarith) id
    rcases le_or_gt a m with hle | hgt
    · exact ⟨a, ⟨ha1, hle⟩, rfl⟩
    · refine ⟨q - a, ⟨by linarith [Nat.sub_add_cancel (le_of_lt ha_lt)], by linarith [Nat.sub_add_cancel (le_of_lt ha_lt)]⟩, ?_⟩
      simpa [Nat.add_mul_mod_self_left] using congrArg (· % q) (show (q - a) * (q - a) + q * (2 * a) = a * a + q * q by zify [le_of_lt ha_lt]; ring)
  rw [himg, Finset.card_image_of_injOn]; · simp [Nat.card_Icc]
  · intro a ha b hb heq; obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp ha; obtain ⟨hb1, hbm⟩ := Finset.mem_Icc.mp hb
    have haux : ∀ x y : ℕ, 1 ≤ x → x ≤ m → 1 ≤ y → y ≤ m → x < y → (x * x) % q = (y * y) % q → False := fun x y hx1 hxm hy1 hym hxy hmod => by
      have hsq : x * x ≤ y * y := Nat.mul_le_mul (le_of_lt hxy) (le_of_lt hxy)
      have hdvd : q ∣ (y + x) * (y - x) := by rw [show (y + x) * (y - x) = y * y - x * x by zify [le_of_lt hxy, hsq]; ring]; exact (Nat.modEq_iff_dvd' hsq).mp hmod
      exact (hq.dvd_mul.mp hdvd).elim (fun h1 => Nat.not_dvd_of_pos_of_lt (by linarith) (by linarith) h1) (fun h2 => Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hxy) (by linarith [Nat.sub_add_cancel (le_of_lt hxy)]) h2)
    exact (lt_trichotomy a b).elim (fun h => False.elim (haux a b ha1 ham hb1 hbm h heq)) fun h => h.elim id fun h => False.elim (haux b a hb1 hbm ha1 ham h heq.symm)
def unitSquarePhasesMod4W (S : Finset ℕ) : Finset ℕ :=
  let W := 2 * ∏ p ∈ S, p
  (Topologies.ModularTopologies.unitResidueFinset W).image (fun a => (a * a) % (4 * W))
/-- Exact unit square-phase cardinality `∏_{p ∈ S} (p - 1)/2` modulo `4 * (2 * ∏ p ∈ S, p)` for distinct odd primes `S`. -/
theorem card_unitSquarePhasesMod4W (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (unitSquarePhasesMod4W S).card = ∏ p ∈ S, (p - 1) / 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have hU : Topologies.ModularTopologies.unitResidueFinset 2 = ({1} : Finset ℕ) := by
      ext r; simp only [Topologies.ModularTopologies.unitResidueFinset, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hr2, hcop⟩ => (Nat.eq_zero_or_pos r).elim (fun h0 => by subst h0; norm_num [Nat.Coprime] at hcop)
        (fun hp => le_antisymm (Nat.le_of_lt_succ hr2) hp), fun h => by subst h; exact ⟨by norm_num, by norm_num⟩⟩
    unfold unitSquarePhasesMod4W; simp [hU]
  | @insert q s hq_not ih =>
    have hq_pr := (hS q (Finset.mem_insert_self q s)).1; have hq_ne2 := (hS q (Finset.mem_insert_self q s)).2
    have hs_all : ∀ p ∈ s, p.Prime ∧ p ≠ 2 := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq_not, ← ih hs_all, ← card_unit_squares_mod_odd_prime hq_pr hq_ne2]
    set w := ∏ p ∈ s, p; set W := 2 * w
    have hw_odd : w % 2 = 1 := (Nat.mod_two_eq_zero_or_one w).elim (fun h0 => False.elim (by
      obtain ⟨p, hpMem, h2p⟩ := prime_dvd_finset_prod_nat Nat.prime_two (Nat.dvd_of_mod_eq_zero h0)
      exact (hs_all p hpMem).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs_all p hpMem).1).mp h2p).symm)) id
    have hW_pos : 0 < W := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (hs_all p hp).1.ne_zero))
    have hq_cop_2 : Nat.Coprime q 2 := hq_pr.coprime_iff_not_dvd.mpr fun h => hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp h)
    have hq_cop_w : Nat.Coprime q w := hq_pr.coprime_iff_not_dvd.mpr fun hd => by
      obtain ⟨p, hpMem, hqp⟩ := prime_dvd_finset_prod_nat hq_pr hd; exact hq_not (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_all p hpMem).1).mp hqp) ▸ hpMem)
    have hq_cop_W := hq_cop_2.mul_right hq_cop_w
    have hq_cop_4W : Nat.Coprime q (4 * W) := (show Nat.Coprime q (2 * 2) from hq_cop_2.mul_right hq_cop_2).mul_right hq_cop_W
    have hW_ins : 2 * ∏ p ∈ insert q s, p = q * W := by rw [Finset.prod_insert hq_not]; ring
    have hsq4W : ∀ x y : ℕ, x % W = y % W → y % 2 = 1 → (x * x) % (4 * W) = (y * y) % (4 * W) := fun x y hxy hy_odd => by
      obtain ⟨j, hj⟩ : (W : ℤ) ∣ (x : ℤ) - (y : ℤ) := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hxy))
      set v := w / 2; set t := y / 2
      have hdiv4W : (4 * (W : ℤ)) ∣ ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) := by
        have hw_c : (W : ℤ) = 2 * (2 * (v : ℤ) + 1) := by have h := Nat.div_add_mod w 2; rw [hw_odd] at h; exact_mod_cast (show W = 2 * (2 * v + 1) by unfold W; exact congrArg (2 * ·) h.symm)
        have hy_c : (y : ℤ) = 2 * (t : ℤ) + 1 := by have h := Nat.div_add_mod y 2; rw [hy_odd] at h; exact_mod_cast (show y = 2 * t + 1 from h.symm)
        rw [show (x : ℤ) = (y : ℤ) + j * (W : ℤ) by linarith, hw_c, hy_c]; exact squareInvariant_4W v t j
      exact_mod_cast (show ((x * x % (4 * W) : ℕ) : ℤ) = ((y * y % (4 * W) : ℕ) : ℤ) by
        rw [Int.natCast_emod, Int.natCast_emod, show ((x * x : ℕ) : ℤ) = (x : ℤ) ^ 2 by push_cast; ring, show ((y * y : ℕ) : ℤ) = (y : ℤ) ^ 2 by push_cast; ring]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv4W))
    rw [mul_comm, ← Finset.card_product]; apply Finset.card_bij (fun x _ => (x % (4 * W), x % q))
    · intro x hx; unfold unitSquarePhasesMod4W at hx; dsimp only at hx; rw [hW_ins] at hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨_, ha_cop⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a % W, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hW_pos),
        coprime_of_mod_eq (Nat.mod_mod a W) (Nat.Coprime.coprime_mul_left_right ha_cop)⟩, ?_⟩,
        Finset.mem_image.mpr ⟨a % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq_pr.pos),
        coprime_of_mod_eq (Nat.mod_mod a q) (Nat.Coprime.coprime_mul_right_right ha_cop)⟩, ?_⟩⟩
      · change (a % W * (a % W)) % (4 * W) = (a * a) % (4 * (q * W)) % (4 * W); rw [show 4 * (q * W) = (4 * W) * q by ring, Nat.mod_mul_right_mod]
        exact (hsq4W a (a % W) (Nat.mod_mod a W).symm (by rw [Nat.mod_mod_of_dvd a ⟨w, by ring⟩]; exact odd_of_coprime_even ⟨q * w, by ring⟩ ha_cop)).symm
      · change (a % q * (a % q)) % q = (a * a) % (4 * (q * W)) % q; rw [show 4 * (q * W) = q * (4 * W) by ring, Nat.mod_mul_right_mod, ← Nat.mul_mod]
    · intro x hx y hy hpair; unfold unitSquarePhasesMod4W at hx hy; dsimp only at hx hy; rw [hW_ins] at hx hy
      obtain ⟨ax, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨ay, _, rfl⟩ := Finset.mem_image.mp hy
      have hpos4 : 0 < 4 * (q * W) := Nat.mul_pos (by norm_num) (Nat.mul_pos hq_pr.pos hW_pos)
      have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hq_cop_4W.symm).mp ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
      rw [Nat.ModEq, show 4 * W * q = 4 * (q * W) by ring, Nat.mod_eq_of_lt (Nat.mod_lt _ hpos4), Nat.mod_eq_of_lt (Nat.mod_lt _ hpos4)] at hboth; exact hboth
    · rintro ⟨u, v⟩ huv; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv; unfold unitSquarePhasesMod4W at hu; dsimp only at hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨_, ha_cop⟩ := Finset.mem_filter.mp ha; obtain ⟨_, hb_cop⟩ := Finset.mem_filter.mp hb
      let crt := Nat.chineseRemainder hq_cop_W b a; set c := crt.val % (q * W)
      have hcq : c % q = b % q := (show c ≡ crt.val [MOD q] by rw [Nat.ModEq, Nat.mod_mul_right_mod]).trans crt.property.1
      have hcW : c % W = a % W := (show c ≡ crt.val [MOD W] by rw [Nat.ModEq, Nat.mod_mul_left_mod]).trans crt.property.2
      have hccop : Nat.Coprime c (q * W) := Nat.Coprime.mul_right (coprime_of_mod_eq hcq hb_cop) (coprime_of_mod_eq hcW ha_cop)
      have h1 : (c * c) % (4 * (q * W)) % (4 * W) = (a * a) % (4 * W) := by rw [show 4 * (q * W) = (4 * W) * q by ring, Nat.mod_mul_right_mod]; exact hsq4W c a hcW (odd_of_coprime_even ⟨w, by ring⟩ ha_cop)
      have h2 : (c * c) % (4 * (q * W)) % q = (b * b) % q := by rw [show 4 * (q * W) = q * (4 * W) by ring, Nat.mod_mul_right_mod, Nat.mul_mod, hcq, ← Nat.mul_mod]
      have hmem : (c * c) % (4 * (q * W)) ∈ unitSquarePhasesMod4W (insert q s) := by
        unfold unitSquarePhasesMod4W; dsimp only; rw [hW_ins]; exact Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq_pr.pos hW_pos)), hccop⟩, rfl⟩
      exact ⟨(c * c) % (4 * (q * W)), hmem, Prod.ext h1 h2⟩
/-- Unified anchor divisibility chain `W_N ∣ 4 * W_N ∣ headOnlyMinAnchor N B ∣ N!` for `4 ≤ B`, `2 * B ≤ N`. -/
theorem unified_anchor_divisibility_chain {N B : ℕ} (hB : 4 ≤ B) (hNB : 2 * B ≤ N) :
    primorialUpTo N ∣ 4 * primorialUpTo N ∧ 4 * primorialUpTo N ∣ headOnlyMinAnchor N B ∧ headOnlyMinAnchor N B ∣ Nat.factorial N := by
  have hN2 : 2 ≤ N := (by linarith); have hB1 : 1 ≤ B := (by linarith)
  refine ⟨⟨4, by ring⟩, ?_, ?_⟩
  · have hfilt : derivedGeneratorFinset N = (Finset.Icc 1 N).filter Nat.Prime := by
      ext p; simp only [mem_derivedGeneratorFinset_iff_prime, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hpN, hp⟩ => ⟨⟨hp.one_le, hpN⟩, hp⟩, fun ⟨⟨_, hpN⟩, hp⟩ => ⟨hpN, hp⟩⟩
    have h2mem : 2 ∈ (Finset.Icc 1 N).filter Nat.Prime := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, hN2⟩, Nat.prime_two⟩
    have hm2 : 2 ≤ maxValInRange 2 B := by
      have hvp4 : vpNat 2 4 = 2 := (vpNat_eq_iff (by norm_num) (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      unfold maxValInRange; exact le_trans (le_of_eq hvp4.symm) (Finset.le_sup (f := vpNat 2) (Finset.mem_Icc.mpr ⟨(by norm_num : 1 ≤ 4), hB⟩))
    have h4W : 4 * primorialUpTo N = 8 * ∏ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).erase 2, p := by unfold primorialUpTo; rw [hfilt, ← Finset.mul_prod_erase ((Finset.Icc 1 N).filter Nat.Prime) (fun x => x) h2mem]; ring
    have hA : headOnlyMinAnchor N B = 2 ^ (1 + maxValInRange 2 B) * ∏ p ∈ ((Finset.Icc 1 N).filter Nat.Prime).erase 2, p ^ (1 + maxValInRange p B) := by
      unfold headOnlyMinAnchor; rw [← Finset.mul_prod_erase ((Finset.Icc 1 N).filter Nat.Prime) (fun p => p ^ (1 + maxValInRange p B)) h2mem]
    rw [h4W, hA]; exact mul_dvd_mul (dvd_trans (by norm_num : 8 ∣ 2 ^ 3) (pow_dvd_pow 2 (by linarith)))
      (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => dvd_trans (by rw [pow_one]) (pow_dvd_pow p (Nat.le_add_right 1 _)))
  · have hfact : ∀ M : ℕ, korialProd 1 M = Nat.factorial M := fun M => by
      induction M with | zero => simp [korialProd] | succ k ih => unfold korialProd; rw [Finset.prod_range_succ, ← korialProd, ih, Nat.factorial_succ, Nat.add_comm 1 k, Nat.mul_comm]
    refine headOnlyMinAnchor_dvd_of_all_translation_lock hB1 (Nat.factorial_pos N) fun p hp hpN r hr1 hrB t _ => ?_
    rw [← hfact N]; exact (korialProd_uniform_valuation_lock le_rfl hNB hp hpN hr1 hrB).2.2.1
theorem anchor_chain_small_N_separations :
    (2 ∣ 4 * 2 ∧ ¬ (4 * 2 ∣ Nat.factorial 2)) ∧ (6 ∣ 4 * 6 ∧ ¬ (4 * 6 ∣ Nat.factorial 3)) ∧ ¬ (72 : ℕ) ∣ Nat.factorial 4 := by norm_num [Nat.factorial]
/-- Guarded mod-24 square quotient transport (`PF-08`): general carried identity FIRST. -/
theorem mod24_square_quotient_transport_carried {p : ℕ} (hcop : Nat.Coprime p 6) (t r : ℕ) :
    ((24 * t + r) * p ^ 2) / 24 = p ^ 2 * t + ((p ^ 2 - 1) * r) / 24 + r / 24 := by
  have hp_odd : p % 2 = 1 := odd_of_coprime_even (by norm_num) hcop
  have hp_mod3 : p % 3 = 1 ∨ p % 3 = 2 := (Nat.eq_zero_or_pos (p % 3)).elim
    (fun h0 => False.elim (Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num))))
    (fun hp => (eq_or_lt_of_le hp).elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr (le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt p (by norm_num))) h2)))
  set d2 := p / 2; have hp_eq2 : p = 2 * d2 + 1 := by have h := Nat.div_add_mod p 2; rw [hp_odd] at h; exact h.symm
  have hp_sq1 : 1 ≤ p ^ 2 := by rw [hp_eq2]; nlinarith
  have h8 : 8 ∣ p ^ 2 - 1 := by
    obtain ⟨k, hk⟩ : 2 ∣ d2 * (d2 + 1) := (Nat.mod_two_eq_zero_or_one d2).elim (fun h0 => dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _)
      (fun h1 => dvd_mul_of_dvd_right ⟨d2 / 2 + 1, by have := Nat.div_add_mod d2 2; linarith⟩ _)
    have hkz : (d2 : ℤ) * ((d2 : ℤ) + 1) = 2 * (k : ℤ) := by exact_mod_cast hk
    refine ⟨k, ?_⟩; zify [hp_sq1]; rw [hp_eq2]; push_cast; linarith
  have h3 : 3 ∣ p ^ 2 - 1 := by
    set d3 := p / 3
    rcases hp_mod3 with h1 | h2
    · have hp_eq : p = 3 * d3 + 1 := by have h := Nat.div_add_mod p 3; rw [h1] at h; exact h.symm
      refine ⟨d3 * (3 * d3 + 2), ?_⟩; zify [hp_sq1]; rw [hp_eq]; push_cast; ring
    · have hp_eq : p = 3 * d3 + 2 := by have h := Nat.div_add_mod p 3; rw [h2] at h; exact h.symm
      refine ⟨(d3 + 1) * (3 * d3 + 1), ?_⟩; zify [hp_sq1]; rw [hp_eq]; push_cast; ring
  obtain ⟨z, hz⟩ : 24 ∣ p ^ 2 - 1 := (by norm_num : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8 h3
  have hpsq : p ^ 2 = 24 * z + 1 := by linarith [Nat.sub_add_cancel hp_sq1]
  have hnum : (24 * t + r) * p ^ 2 = r + 24 * (p ^ 2 * t + z * r) := by calc (24 * t + r) * p ^ 2 = 24 * (p ^ 2 * t) + r * (24 * z + 1) := by rw [← hpsq]; ring
    _ = r + 24 * (p ^ 2 * t + z * r) := by ring
  rw [hnum, Nat.add_mul_div_left _ _ (by norm_num : 0 < 24), hz, show 24 * z * r = 24 * (z * r) by ring, Nat.mul_div_right _ (by norm_num : 0 < 24)]; ring
theorem mod24_square_quotient_transport_canonical {p : ℕ} (hcop : Nat.Coprime p 6) {t r : ℕ} (hr : r < 24) :
    ((24 * t + r) * p ^ 2) / 24 = p ^ 2 * t + ((p ^ 2 - 1) * r) / 24 := by
  rw [mod24_square_quotient_transport_carried hcop t r, Nat.div_eq_of_lt hr, add_zero]
theorem mod24_square_quotient_carry_negative_control :
    ((24 * 0 + 25) * 5 ^ 2) / 24 = 26 ∧ 5 ^ 2 * 0 + ((5 ^ 2 - 1) * 25) / 24 = 25 ∧ 26 ≠ 25 := by norm_num
def interveningCompositeBridge (p q : ℕ) : ℕ := ∏ k ∈ Finset.Ioo p q, k
theorem intervening_composite_bridge_primorial_and_factorial {p q : ℕ}
    (hpq : p < q) (hq : q.Prime) (hadj : ∀ k : ℕ, p < k → k < q → ¬ k.Prime) :
    primorialUpTo q = q * primorialUpTo p ∧ Nat.factorial q = q * interveningCompositeBridge p q * Nat.factorial p := by
  constructor
  · have hins : derivedGeneratorFinset q = insert q (derivedGeneratorFinset p) := by
      ext k; simp only [mem_derivedGeneratorFinset_iff_prime, Finset.mem_insert]
      exact ⟨fun ⟨hkq, hk⟩ => (eq_or_lt_of_le hkq).elim Or.inl fun hlt => (le_or_gt k p).elim (fun hkp => Or.inr ⟨hkp, hk⟩) (fun hpk => False.elim (hadj k hpk hlt hk)),
        fun h => h.elim (fun e => by subst e; exact ⟨le_rfl, hq⟩) (fun ⟨hkp, hk⟩ => ⟨le_trans hkp (le_of_lt hpq), hk⟩)⟩
    unfold primorialUpTo; rw [hins, Finset.prod_insert fun h => Nat.not_le_of_gt hpq (mem_derivedGeneratorFinset_iff_prime.mp h).1]
  · have hfact : ∀ m : ℕ, Nat.factorial m = ∏ k ∈ Finset.Icc 1 m, k := fun m => by
      induction m with | zero => simp | succ n ih =>
        rw [Nat.factorial_succ, ih, show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; exact ⟨fun ⟨h1, hle⟩ => (eq_or_lt_of_le hle).elim Or.inl fun hlt => Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩,
            fun h => h.elim (fun e => by subst e; exact ⟨Nat.succ_pos n, le_rfl⟩) fun ⟨h1, hle⟩ => ⟨h1, Nat.le_succ_of_le hle⟩⟩, Finset.prod_insert (by simp)]
    rw [hfact q, hfact p]; unfold interveningCompositeBridge
    have hpart : Finset.Icc 1 q = insert q (Finset.Ioo p q ∪ Finset.Icc 1 p) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
      exact ⟨fun ⟨h1, hkq⟩ => (eq_or_lt_of_le hkq).elim Or.inl fun hlt => (le_or_gt k p).elim (fun hle => Or.inr (Or.inr ⟨h1, hle⟩)) (fun hgt => Or.inr (Or.inl ⟨hgt, hlt⟩)),
        fun h => h.elim (fun e => by subst e; exact ⟨hq.one_le, le_rfl⟩) fun h2 => h2.elim (fun ⟨hpk, hkq⟩ => ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le p) hpk), le_of_lt hkq⟩) (fun ⟨h1, hkp⟩ => ⟨h1, le_trans hkp (le_of_lt hpq)⟩)⟩
    rw [hpart, Finset.prod_insert (by simp [hpq]), Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_le_of_gt (Finset.mem_Ioo.mp h1).1 (Finset.mem_Icc.mp h2).2), mul_assoc]
def multiOffsetSurvMod (H : Finset ℕ) (m : ℕ) : Finset ℕ := (Finset.range m).filter (fun x => ∀ h ∈ H, Nat.Coprime (x + h) m)
theorem card_multiOffsetSurvMod_prime (H : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (multiOffsetSurvMod H p).card = p - (H.image (fun h => h % p)).card := by
  set F := (Finset.range p).filter (fun x => ∃ h ∈ H, p ∣ x + h)
  have hcompl : multiOffsetSurvMod H p = Finset.range p \ F := by
    ext x; simp only [multiOffsetSurvMod, F, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    exact ⟨fun ⟨hx, hall⟩ => ⟨hx, fun ⟨_, ⟨h, hh, hdiv⟩⟩ => hp.not_dvd_one ((hall h hh).gcd_eq_one ▸ Nat.dvd_gcd hdiv dvd_rfl)⟩,
      fun ⟨hx, hnot⟩ => ⟨hx, fun h hh => (hp.coprime_iff_not_dvd.mpr fun hdiv => hnot ⟨hx, ⟨h, hh, hdiv⟩⟩).symm⟩⟩
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_range]; congr 1
  apply Finset.card_bij (fun x _ => (p - x) % p)
  · intro x hx; obtain ⟨hx_lt, ⟨h, hh, hdiv⟩⟩ := Finset.mem_filter.mp hx
    have h1 : (p - x + (x + h)) % p = ((p - x) % p + (x + h) % p) % p := Nat.add_mod _ _ _
    rw [Nat.mod_eq_zero_of_dvd hdiv, add_zero, Nat.mod_mod, ← add_assoc, Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hx_lt)), Nat.add_mod_left] at h1
    rw [← h1]; exact Finset.mem_image_of_mem _ hh
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1; have hx₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
    rcases Nat.eq_zero_or_pos x₁ with rfl | hp₁ <;> rcases Nat.eq_zero_or_pos x₂ with rfl | hp₂
    · rfl
    · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos hp₂)] at heq; linarith [Nat.sub_pos_of_lt hx₂_lt]
    · rw [Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos hp₁)] at heq; linarith [Nat.sub_pos_of_lt hx₁_lt]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt hp.pos hp₁), Nat.mod_eq_of_lt (Nat.sub_lt hp.pos hp₂)] at heq; linarith [Nat.sub_add_cancel (le_of_lt hx₁_lt), Nat.sub_add_cancel (le_of_lt hx₂_lt)]
  · intro r hr; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hr; set x := (p - h % p) % p; have hr_lt := Nat.mod_lt h hp.pos
    have hdiv : p ∣ x + h := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod x h, show x % p = (p - h % p) % p from Nat.mod_mod _ _, Nat.mod_add_mod, Nat.sub_add_cancel (le_of_lt hr_lt), Nat.mod_self])
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ⟨h, hh, hdiv⟩⟩, (Nat.eq_zero_or_pos (h % p)).elim
      (fun h0 => by rw [show x = 0 by unfold x; rw [h0, Nat.sub_zero, Nat.mod_self], Nat.sub_zero, Nat.mod_self, h0])
      (fun hpos => by rw [show x = p - h % p from Nat.mod_eq_of_lt (Nat.sub_lt hp.pos hpos), Nat.sub_sub_self (le_of_lt hr_lt), Nat.mod_eq_of_lt hr_lt])⟩
theorem card_multiOffsetSurvMod_mul (H : Finset ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    (multiOffsetSurvMod H (m * n)).card = (multiOffsetSurvMod H m).card * (multiOffsetSurvMod H n).card := by
  rw [← Finset.card_product]; apply Finset.card_bij (fun x _ => (x % m, x % n))
  · intro x hx; obtain ⟨_, hall⟩ := Finset.mem_filter.mp hx
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; simp [multiOffsetSurvMod] at hx
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp [multiOffsetSurvMod] at hx
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hm), fun h hh => coprime_of_mod_eq (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) (Nat.Coprime.coprime_mul_right_right (hall h hh))⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hn), fun h hh => coprime_of_mod_eq (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) (Nat.Coprime.coprime_mul_left_right (hall h hh))⟩⟩
  · intro x hx y hy hpair; have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1), Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)] at hboth; exact hboth
  · rintro ⟨a, b⟩ hab; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; simp [multiOffsetSurvMod] at ha
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by subst h0; simp [multiOffsetSurvMod] at hb
    let crt := Nat.chineseRemainder hcop a b; set c := crt.val % (m * n)
    have hcm : c % m = a % m := (show c ≡ crt.val [MOD m] by rw [Nat.ModEq, Nat.mod_mul_right_mod]).trans crt.property.1
    have hcn : c % n = b % n := (show c ≡ crt.val [MOD n] by rw [Nat.ModEq, Nat.mod_mul_left_mod]).trans crt.property.2
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn)), fun h hh => Nat.Coprime.mul_right (coprime_of_mod_eq (by rw [Nat.add_mod, hcm, ← Nat.add_mod]) ((Finset.mem_filter.mp ha).2 h hh)) (coprime_of_mod_eq (by rw [Nat.add_mod, hcn, ← Nat.add_mod]) ((Finset.mem_filter.mp hb).2 h hh))⟩,
      Prod.ext (by rw [hcm, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)]) (by rw [hcn, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)])⟩
theorem card_multiOffsetSurvMod_squarefree (H S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (multiOffsetSurvMod H (∏ p ∈ S, p)).card = ∏ p ∈ S, (p - (H.image (fun h => h % p)).card) := by
  induction S using Finset.induction_on with
  | empty => have h1 : multiOffsetSurvMod H 1 = ({0} : Finset ℕ) := by ext x; simp [multiOffsetSurvMod]
             simp [h1]
  | @insert p s hp_not ih =>
      have hp := hS p (Finset.mem_insert_self p s); have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := hp.coprime_iff_not_dvd.mpr fun hd => by obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod_nat hp hd; exact hp_not (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hpq) ▸ hq)
      rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, card_multiOffsetSurvMod_mul H hcop, card_multiOffsetSurvMod_prime H hp, ih hs]
theorem card_multiOffsetSurv_lifted (H : Finset ℕ) (Γ W : ℕ) (hW : 0 < W) :
    ((Finset.range (Γ * W)).filter (fun x => ∀ h ∈ H, Nat.Coprime (x + h) W)).card = Γ * (multiOffsetSurvMod H W).card := by
  calc _ = (Finset.range Γ ×ˢ multiOffsetSurvMod H W).card := by
        apply Finset.card_bij (fun x _ => (x / W, x % W))
        · intro x hx; obtain ⟨hx_lt, hall⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr (Finset.mem_range.mp hx_lt)), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hW), fun h hh => coprime_of_mod_eq (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]) (hall h hh)⟩⟩
        · intro x _ y _ hpair; rw [← Nat.div_add_mod x W, ← Nat.div_add_mod y W, (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2]
        · rintro ⟨q, r⟩ hqr; obtain ⟨hq, hr⟩ := Finset.mem_product.mp hqr; have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
          exact ⟨q * W + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (by linarith : q * W + r < (q + 1) * W) (Nat.mul_le_mul_right W (Nat.succ_le_of_lt (Finset.mem_range.mp hq)))),
            fun h hh => by rw [show q * W + r + h = (r + h) + q * W by ring]; exact (coprime_add_mul_self (r + h) q W).mpr ((Finset.mem_filter.mp hr).2 h hh)⟩,
            Prod.ext (by rw [Nat.mul_comm q W, Nat.mul_add_div hW, Nat.div_eq_of_lt hr_lt, add_zero]) (by rw [Nat.mul_comm q W, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt])⟩
    _ = Γ * (multiOffsetSurvMod H W).card := by rw [Finset.card_product, Finset.card_range]
theorem affine_pn1_clock_identities (W Γ t c a : ℤ) : W * (Γ * t + c) + a = t * (Γ * W) + c * W + a := by ring
theorem translation_lock_divisibility (m A j h : ℤ) (hm : m ∣ A) : m ∣ j * A + h ↔ m ∣ h := by
  obtain ⟨k, hk⟩ := hm; exact ⟨fun ⟨l, hl⟩ => ⟨l - j * k, by calc h = (j * A + h) - j * A := by ring
    _ = m * l - j * (m * k) := by rw [hl, hk]
    _ = m * (l - j * k) := by ring⟩, fun ⟨l, hl⟩ => ⟨j * k + l, by rw [hk, hl]; ring⟩⟩
theorem clock_120_7_1_and_void_not_prime_controls :
    ((6 * 120 + 1 : ℕ) % 7 = 0 ∧ (4 * 120 + 31 : ℕ) % 7 = 0 ∧ (2 * 120 + 61 : ℕ) % 7 = 0 ∧ (91 : ℕ) % 7 = 0) ∧ ((30 + 1 : ℕ) = 31 ∧ (120 + 1 : ℕ) = 11 * 11) := by norm_num

/-! ## Section 2: Self-Contained Canonical Local-Support & Marked LPF-Owner Auto-Acyclicity -/

def canonicalHitMult (L : Finset ℕ) (A : ℕ → Finset ℕ) (x : ℕ) : ℕ := (L.filter fun q => x ∈ A q).card
def canonicalCoveredCarrier (V L : Finset ℕ) (A : ℕ → Finset ℕ) : Finset ℕ := V.filter fun x => 0 < canonicalHitMult L A x
def canonicalInducedEdges (E : Finset (ℕ × ℕ)) (S : Finset ℕ) : Finset (ℕ × ℕ) := E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
def canonicalForestCap (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ) (E : Finset (ℕ × ℕ)) : ℤ :=
  (∑ q ∈ L, ∑ x ∈ V.filter (fun x => x ∈ A q), w x) - (∑ e ∈ E, ∑ x ∈ V.filter (fun x => x ∈ A e.1 ∧ x ∈ A e.2), w x)
/-- Self-contained exact local-support forest-cap slack identity (zero research imports). -/
theorem canonical_forest_cap_exact_slack (V L : Finset ℕ) (w : ℕ → ℤ) (A : ℕ → Finset ℕ)
    (E : Finset (ℕ × ℕ)) (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L) :
    canonicalForestCap V L w A E - (∑ x ∈ canonicalCoveredCarrier V L A, w x) =
      ∑ x ∈ canonicalCoveredCarrier V L A, w x * (((canonicalHitMult L A x : ℤ) - 1) - ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ)) := by
  have h1 : (∑ q ∈ L, ∑ x ∈ V.filter (fun x => x ∈ A q), w x) = ∑ x ∈ canonicalCoveredCarrier V L A, w x * (canonicalHitMult L A x : ℤ) := by
    calc _ = ∑ q ∈ L, ∑ x ∈ V, (if x ∈ A q then w x else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ x ∈ V, ∑ q ∈ L, (if x ∈ A q then w x else 0) := Finset.sum_comm
      _ = ∑ x ∈ V, w x * (canonicalHitMult L A x : ℤ) := Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      _ = _ := by unfold canonicalCoveredCarrier; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ => (Nat.eq_zero_or_pos (canonicalHitMult L A x)).elim (fun h0 => by simp [h0]) (fun hp => by simp [hp])
  have h2 : (∑ e ∈ E, ∑ x ∈ V.filter (fun x => x ∈ A e.1 ∧ x ∈ A e.2), w x) = ∑ x ∈ canonicalCoveredCarrier V L A, w x * ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) := by
    calc _ = ∑ e ∈ E, ∑ x ∈ V, (if x ∈ A e.1 ∧ x ∈ A e.2 then w x else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ x ∈ V, ∑ e ∈ E, (if x ∈ A e.1 ∧ x ∈ A e.2 then w x else 0) := Finset.sum_comm
      _ = ∑ x ∈ V, w x * ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) := Finset.sum_congr rfl fun x _ => by
            have hfilt : (E.filter fun e => x ∈ A e.1 ∧ x ∈ A e.2) = canonicalInducedEdges E (L.filter fun q => x ∈ A q) := by
              ext e; simp only [canonicalInducedEdges, Finset.mem_filter]; exact ⟨fun ⟨he, h1, h2⟩ => ⟨he, ⟨(hEL e he).1, h1⟩, ⟨(hEL e he).2, h2⟩⟩, fun ⟨he, ⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨he, h1, h2⟩⟩
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = _ := by
            unfold canonicalCoveredCarrier; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => (Nat.eq_zero_or_pos (canonicalHitMult L A x)).elim (fun h0 => ?_) (fun hp => by simp [hp])
            have hempty : canonicalInducedEdges E (L.filter fun q => x ∈ A q) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by have : 0 < canonicalHitMult L A x := Finset.card_pos.mpr ⟨e.1, (Finset.mem_filter.mp he).2.1⟩; linarith
            simp [h0, hempty]
  unfold canonicalForestCap; rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem canonical_localSupport_forestCap_ge_covered (V L : Finset ℕ) (w : ℕ → ℤ)
    (A : ℕ → Finset ℕ) (E : Finset (ℕ × ℕ)) (hw : ∀ x ∈ V, 0 ≤ w x) (hEL : ∀ e ∈ E, e.1 ∈ L ∧ e.2 ∈ L)
    (hloc : ∀ x ∈ canonicalCoveredCarrier V L A, ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ) ≤ (canonicalHitMult L A x : ℤ) - 1) :
    (∑ x ∈ canonicalCoveredCarrier V L A, w x) ≤ canonicalForestCap V L w A E := by
  have hs := canonical_forest_cap_exact_slack V L w A E hEL
  have hn : 0 ≤ ∑ x ∈ canonicalCoveredCarrier V L A, w x * (((canonicalHitMult L A x : ℤ) - 1) - ((canonicalInducedEdges E (L.filter fun q => x ∈ A q)).card : ℤ)) :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x (Finset.mem_filter.mp hx).1) (sub_nonneg.mpr (hloc x hx))
  linarith
/-- Marked two-arm first-owner auto-acyclicity (`|H_x^{LPF}| ≤ 2`): any pairwise-disjoint lower & upper
    families make EVERY cross-arm edge set `E_cross` unconditionally locally acyclic. -/
theorem markedTwoArmFirstOwner_auto_acyclic (V L_idx U_idx : Finset ℕ) (L_set U_set : ℕ → Finset ℕ) (E_cross : Finset (ℕ × ℕ))
    (hL_disj : ∀ p₁ ∈ L_idx, ∀ p₂ ∈ L_idx, p₁ ≠ p₂ → Disjoint (L_set p₁) (L_set p₂))
    (hU_disj : ∀ q₁ ∈ U_idx, ∀ q₂ ∈ U_idx, q₁ ≠ q₂ → Disjoint (U_set q₁) (U_set q₂))
    (hE : ∀ e ∈ E_cross, e.1 ∈ L_idx ∧ e.2 ∈ U_idx) :
    let L_tag : Finset ℕ := L_idx.image (fun p => 2 * p) ∪ U_idx.image (fun q => 2 * q + 1)
    let A_tag : ℕ → Finset ℕ := fun k => if k % 2 = 0 then L_set (k / 2) else U_set (k / 2)
    let E_tag : Finset (ℕ × ℕ) := E_cross.image (fun e => (2 * e.1, 2 * e.2 + 1))
    (∀ x : ℕ, canonicalHitMult L_tag A_tag x ≤ 2) ∧
    (∀ x ∈ canonicalCoveredCarrier V L_tag A_tag, ((canonicalInducedEdges E_tag (L_tag.filter fun k => x ∈ A_tag k)).card : ℤ) ≤ (canonicalHitMult L_tag A_tag x : ℤ) - 1) ∧
    ((canonicalCoveredCarrier V L_tag A_tag).card : ℤ) ≤ canonicalForestCap V L_tag (fun _ => 1) A_tag E_tag := by
  dsimp only; set L_tag := L_idx.image (fun p => 2 * p) ∪ U_idx.image (fun q => 2 * q + 1)
  set A_tag : ℕ → Finset ℕ := fun k => if k % 2 = 0 then L_set (k / 2) else U_set (k / 2)
  set E_tag := E_cross.image (fun e => (2 * e.1, 2 * e.2 + 1))
  have hEL_tag : ∀ e ∈ E_tag, e.1 ∈ L_tag ∧ e.2 ∈ L_tag := fun e he => by
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hE _ hpq).1), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hE _ hpq).2)⟩
  have hL_le1 : ∀ x : ℕ, (L_idx.filter fun p => x ∈ L_set p).card ≤ 1 := fun x => Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ =>
    (by by_contra hne; exact Finset.disjoint_left.mp (hL_disj p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 hne) (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2)
  have hU_le1 : ∀ x : ℕ, (U_idx.filter fun q => x ∈ U_set q).card ≤ 1 := fun x => Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ =>
    (by by_contra hne; exact Finset.disjoint_left.mp (hU_disj q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 hne) (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2)
  have hA_even : ∀ p : ℕ, A_tag (2 * p) = L_set p := fun p => by unfold A_tag; simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right p (by norm_num : 0 < 2)]
  have hA_odd : ∀ q : ℕ, A_tag (2 * q + 1) = U_set q := fun q => by
    unfold A_tag; simp only [show (2 * q + 1) % 2 ≠ 0 by rw [Nat.mul_add_mod]; norm_num, ↓reduceIte, show (2 * q + 1) / 2 = q by rw [Nat.mul_add_div (by norm_num : 0 < 2)]; norm_num]
  have hhit_eq : ∀ x : ℕ, canonicalHitMult L_tag A_tag x = (L_idx.filter fun p => x ∈ L_set p).card + (U_idx.filter fun q => x ∈ U_set q).card := fun x => by
    unfold canonicalHitMult
    have hsplit : L_tag.filter (fun k => x ∈ A_tag k) = (L_idx.filter fun p => x ∈ L_set p).image (fun p => 2 * p) ∪ (U_idx.filter fun q => x ∈ U_set q).image (fun q => 2 * q + 1) := by
      ext k; simp only [L_tag, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      exact ⟨fun ⟨h, hxk⟩ => h.elim (fun ⟨p, hp, e⟩ => by subst e; rw [hA_even] at hxk; exact Or.inl ⟨p, ⟨hp, hxk⟩, rfl⟩) (fun ⟨q, hq, e⟩ => by subst e; rw [hA_odd] at hxk; exact Or.inr ⟨q, ⟨hq, hxk⟩, rfl⟩),
        fun h => h.elim (fun ⟨p, ⟨hp, hxp⟩, e⟩ => by subst e; rw [hA_even]; exact ⟨Or.inl ⟨p, hp, rfl⟩, hxp⟩) (fun ⟨q, ⟨hq, hxq⟩, e⟩ => by subst e; rw [hA_odd]; exact ⟨Or.inr ⟨q, hq, rfl⟩, hxq⟩)⟩
    have hdisj : Disjoint ((L_idx.filter fun p => x ∈ L_set p).image (fun p => 2 * p)) ((U_idx.filter fun q => x ∈ U_set q).image (fun q => 2 * q + 1)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 => by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk1; obtain ⟨q, _, hEq⟩ := Finset.mem_image.mp hk2
                                                   have hmod := congrArg (· % 2) hEq; rw [Nat.mul_mod_right, Nat.mul_add_mod] at hmod; norm_num at hmod
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h => by linarith), Finset.card_image_of_injective _ (fun _ _ h => by linarith)]
  have hedge_le : ∀ x : ℕ, (canonicalInducedEdges E_tag (L_tag.filter fun k => x ∈ A_tag k)).card ≤ (L_idx.filter fun p => x ∈ L_set p).card * (U_idx.filter fun q => x ∈ U_set q).card := fun x => by
    have hsub : canonicalInducedEdges E_tag (L_tag.filter fun k => x ∈ A_tag k) ⊆ ((L_idx.filter fun p => x ∈ L_set p).image (fun p => 2 * p)) ×ˢ ((U_idx.filter fun q => x ∈ U_set q).image (fun q => 2 * q + 1)) := fun e he => by
      obtain ⟨he_mem, he1, he2⟩ := Finset.mem_filter.mp he; obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp he_mem
      have hx1 := (Finset.mem_filter.mp he1).2; have hx2 := (Finset.mem_filter.mp he2).2; rw [hA_even] at hx1; rw [hA_odd] at hx2
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(hE _ hpq).1, hx1⟩), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨(hE _ hpq).2, hx2⟩)⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = _ := by rw [Finset.card_product, Finset.card_image_of_injective _ (fun _ _ h => by linarith), Finset.card_image_of_injective _ (fun _ _ h => by linarith)]
  have hloc : ∀ x ∈ canonicalCoveredCarrier V L_tag A_tag, ((canonicalInducedEdges E_tag (L_tag.filter fun k => x ∈ A_tag k)).card : ℤ) ≤ (canonicalHitMult L_tag A_tag x : ℤ) - 1 := fun x hx => by
    have hpos : 0 < canonicalHitMult L_tag A_tag x := (Finset.mem_filter.mp hx).2; rw [hhit_eq x] at hpos ⊢
    set l := (L_idx.filter fun p => x ∈ L_set p).card; set u := (U_idx.filter fun q => x ∈ U_set q).card
    have hed : ((canonicalInducedEdges E_tag (L_tag.filter fun k => x ∈ A_tag k)).card : ℤ) ≤ (l : ℤ) * (u : ℤ) := by exact_mod_cast hedge_le x
    have hlz : (l : ℤ) = 0 ∨ (l : ℤ) = 1 := (Nat.eq_zero_or_pos l).elim (fun h0 => Or.inl (by exact_mod_cast h0)) (fun hp => Or.inr (by exact_mod_cast le_antisymm (hL_le1 x) hp))
    have huz : (u : ℤ) = 0 ∨ (u : ℤ) = 1 := (Nat.eq_zero_or_pos u).elim (fun h0 => Or.inl (by exact_mod_cast h0)) (fun hp => Or.inr (by exact_mod_cast le_antisymm (hU_le1 x) hp))
    have hposz : (0 : ℤ) < (l : ℤ) + (u : ℤ) := by exact_mod_cast hpos
    push_cast; rcases hlz with h0 | h1 <;> rcases huz with u0 | u1 <;> (try rw [h0] at hed hposz ⊢) <;> (try rw [h1] at hed hposz ⊢) <;> (try rw [u0] at hed hposz ⊢) <;> (try rw [u1] at hed hposz ⊢) <;> linarith
  refine ⟨fun x => by rw [hhit_eq x]; exact Nat.add_le_add (hL_le1 x) (hU_le1 x), hloc, ?_⟩
  simpa [Finset.sum_const, nsmul_eq_mul] using canonical_localSupport_forestCap_ge_covered V L_tag (fun _ => 1) A_tag E_tag (fun _ _ => by norm_num) hEL_tag hloc
theorem markedTwoArmFirstOwner_overlap_credit (V L_idx U_idx : Finset ℕ) (L_set U_set : ℕ → Finset ℕ) (E_cross : Finset (ℕ × ℕ))
    (hL_disj : ∀ p₁ ∈ L_idx, ∀ p₂ ∈ L_idx, p₁ ≠ p₂ → Disjoint (L_set p₁) (L_set p₂))
    (hU_disj : ∀ q₁ ∈ U_idx, ∀ q₂ ∈ U_idx, q₁ ≠ q₂ → Disjoint (U_set q₁) (U_set q₂)) (hE : ∀ e ∈ E_cross, e.1 ∈ L_idx ∧ e.2 ∈ U_idx) :
    (∑ e ∈ E_cross, (V ∩ L_set e.1 ∩ U_set e.2).card) ≤ ((V ∩ L_idx.biUnion L_set) ∩ (V ∩ U_idx.biUnion U_set)).card := by
  have hpw : Set.PairwiseDisjoint (↑E_cross : Set (ℕ × ℕ)) (fun e => V ∩ L_set e.1 ∩ U_set e.2) := fun e₁ he₁ e₂ he₂ hne => by
    change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_inter] at hx1 hx2
    exact (eq_or_ne e₁.1 e₂.1).elim (fun h1 => Finset.disjoint_left.mp (hU_disj e₁.2 (hE e₁ he₁).2 e₂.2 (hE e₂ he₂).2 fun h2 => hne (Prod.ext h1 h2)) hx1.2 hx2.2)
      fun h1 => Finset.disjoint_left.mp (hL_disj e₁.1 (hE e₁ he₁).1 e₂.1 (hE e₂ he₂).1 h1) hx1.1.2 hx2.1.2
  rw [← Finset.card_biUnion hpw]; refine Finset.card_le_card fun x hx => ?_
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx; simp only [Finset.mem_inter, Finset.mem_biUnion] at hxe ⊢
  exact ⟨⟨hxe.1.1, ⟨e.1, (hE e he).1, hxe.1.2⟩⟩, ⟨hxe.1.1, ⟨e.2, (hE e he).2, hxe.2⟩⟩⟩

/-! ## Section 3: Exact `O(D)` Shared Prefix/Suffix Mirrored Valuation Gram Matvec (`#169` Extension) -/

def prefixScanArray (f : ℕ → ℤ) : ℕ → Array ℤ
  | 0 => #[0]
  | n + 1 => let arr := prefixScanArray f n; arr.push (arr.getD n 0 + f n)
private theorem array_getD_eq_getElem (a : Array ℤ) (i : ℕ) (hi : i < a.size) : a.getD i 0 = a[i] := by simp [Array.getD, hi]
theorem prefixScanArray_size (f : ℕ → ℤ) (D : ℕ) : (prefixScanArray f D).size = D + 1 := by
  induction D with | zero => rfl | succ n ih => unfold prefixScanArray; simp [ih]
theorem prefixScanArray_getD (f : ℕ → ℤ) (D k : ℕ) (hk : k ≤ D) : (prefixScanArray f D).getD k 0 = ∑ l ∈ Finset.range k, f l := by
  induction D generalizing k with
  | zero => have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; rfl
  | succ n ih =>
      unfold prefixScanArray; set arr := prefixScanArray f n; have hsz : arr.size = n + 1 := prefixScanArray_size f n
      rcases eq_or_lt_of_le hk with rfl | hlt
      · have hp : n + 1 < (arr.push (arr.getD n 0 + f n)).size := by simp [hsz]
        rw [array_getD_eq_getElem _ _ hp, show (arr.push (arr.getD n 0 + f n))[n + 1]'hp = (arr.push (arr.getD n 0 + f n))[arr.size]'(by simp) by simp [hsz], Array.getElem_push_eq, ih n le_rfl, Finset.sum_range_succ]
      · have hkn : k ≤ n := Nat.le_of_lt_succ hlt; have hk_lt : k < arr.size := by rw [hsz]; exact Nat.lt_succ_of_le hkn
        rw [array_getD_eq_getElem _ _ (by simp [hsz]; linarith), Array.getElem_push_lt hk_lt, ← array_getD_eq_getElem arr k hk_lt]; exact ih k hkn
/-- `O(D)` mirrored valuation Gram matvec built from ONE shared pair of precomputed prefix arrays
    (`prefX` and `prefR`) directly from `#169`'s unilateral depth counts `C_k` and imbalances `Δ_k^L, Δ_k^R`. -/
def linearMirroredGramMatvec (C dL dR x : ℕ → ℤ) (p v D : ℕ) : Array ℤ :=
  let prefX := prefixScanArray x D; let prefR := prefixScanArray (fun l => dR l * x l) D
  let totalR := prefR.getD D 0; let outerR := if v + 1 ≤ D then totalR - prefR.getD (v + 1) 0 else 0
  let tailDot := ((p : ℤ) - 1) * prefX.getD (min D v) 0 - (if v < D then x v else 0)
  Array.ofFn (n := D) fun idx =>
    let k := idx.val
    if k < v then ((p : ℤ) - 1) * dL k * prefX.getD k 0 + (((p : ℤ) - 1) * C k + ((p : ℤ) - 2) * dL k) * x k + ((p : ℤ) - 1) * (totalR - prefR.getD (k + 1) 0)
    else if k = v then ((p : ℤ) - 1) * dL v * prefX.getD v 0 + (-C v - dL v - dR v) * x v - outerR
    else dL k * tailDot
private theorem sum_Ico_eq_sub_range (g : ℕ → ℤ) {m D : ℕ} (hm : m ≤ D) :
    (∑ l ∈ Finset.Ico m D, g l) = (∑ l ∈ Finset.range D, g l) - (∑ l ∈ Finset.range m, g l) := by
  have h1 : Finset.range D = Finset.range m ∪ Finset.Ico m D := by
    ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    exact ⟨fun hl => (Nat.lt_or_ge l m).elim Or.inl fun h => Or.inr ⟨h, hl⟩, fun h => h.elim (fun h1 => lt_of_lt_of_le h1 hm) fun h2 => h2.2⟩
  rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_le_of_gt (Finset.mem_range.mp h1) (Finset.mem_Ico.mp h2).1)]; ring
private theorem sum_range_split_at (g : ℕ → ℤ) {k D : ℕ} (hk : k < D) :
    (∑ l ∈ Finset.range D, g l) = (∑ l ∈ Finset.range k, g l) + g k + (∑ l ∈ Finset.Ico (k + 1) D, g l) := by
  rw [sum_Ico_eq_sub_range g (Nat.succ_le_of_lt hk), Finset.sum_range_succ]; ring
/-- Bit-exact equality of `linearMirroredGramMatvec` against `#169`'s 6-branch `mirroredGram` across `v = 0`, `v < D`, `v ≥ D`. -/
theorem linearMirroredGramMatvec_exact (S : Finset ℤ) (E : ℤ) (p v D : ℕ)
    (hv : (p : ℤ) ^ v ∣ E ∧ ¬ ((p : ℤ) ^ (v + 1) ∣ E)) (x : ℕ → ℤ) :
    let C := maskedDepthCount S p; let dL := maskedDelta S p; let dR := fun l => ∑ s ∈ S, depthBand p l (E - s)
    (linearMirroredGramMatvec C dL dR x p v D).size = D ∧
    ∀ k : ℕ, k < D → (linearMirroredGramMatvec C dL dR x p v D).getD k 0 = ∑ l ∈ Finset.range D, mirroredGram S E p k l * x l := by
  dsimp only; set C := maskedDepthCount S p; set dL := maskedDelta S p; set dR : ℕ → ℤ := fun l => ∑ s ∈ S, depthBand p l (E - s)
  refine ⟨by unfold linearMirroredGramMatvec; simp, fun k hk => ?_⟩
  unfold linearMirroredGramMatvec; dsimp only; rw [array_getD_eq_getElem _ k (by simp [hk]), Array.getElem_ofFn]
  rcases Nat.lt_or_ge k v with hkv | hvk
  · simp only [hkv, ↓reduceIte]
    rw [prefixScanArray_getD x D k (le_of_lt hk), prefixScanArray_getD (fun l => dR l * x l) D D le_rfl, prefixScanArray_getD (fun l => dR l * x l) D (k + 1) (Nat.succ_le_of_lt hk),
        sum_range_split_at (fun l => mirroredGram S E p k l * x l) hk, ← sum_Ico_eq_sub_range (fun l => dR l * x l) (Nat.succ_le_of_lt hk)]
    have hlow : (∑ l ∈ Finset.range k, mirroredGram S E p k l * x l) = ((p : ℤ) - 1) * dL k * ∑ l ∈ Finset.range k, x l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl => by rw [(mirroredGram_locked_offdiag S E p v k l hv).2 (Finset.mem_range.mp hl) (le_of_lt hkv)]
    have hhi : (∑ l ∈ Finset.Ico (k + 1) D, mirroredGram S E p k l * x l) = ((p : ℤ) - 1) * ∑ l ∈ Finset.Ico (k + 1) D, dR l * x l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl => (le_or_gt l v).elim
        (fun hlv => by rw [(mirroredGram_locked_offdiag S E p v k l hv).1 (Nat.lt_of_succ_le (Finset.mem_Ico.mp hl).1) hlv]; ring)
        (fun hvl => by rw [mirroredGram_eq_right_outer_of_gt S E p v k l hv hvl]; unfold mirroredTailCoeff; simp only [hkv, ↓reduceIte]; ring)
    rw [hlow, mirroredGram_locked_diag S E p v k hv hkv, hhi]
  · rcases eq_or_lt_of_le hvk with hkv_eq | hgt
    · subst hkv_eq; have hv1D : v + 1 ≤ D := Nat.succ_le_of_lt hk; simp only [Nat.lt_irrefl v, hv1D, ↓reduceIte]
      rw [prefixScanArray_getD x D v (le_of_lt hk), prefixScanArray_getD (fun l => dR l * x l) D D le_rfl, prefixScanArray_getD (fun l => dR l * x l) D (v + 1) hv1D,
          sum_range_split_at (fun l => mirroredGram S E p v l * x l) hk, ← sum_Ico_eq_sub_range (fun l => dR l * x l) hv1D]
      have hlow : (∑ l ∈ Finset.range v, mirroredGram S E p v l * x l) = ((p : ℤ) - 1) * dL v * ∑ l ∈ Finset.range v, x l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl => by rw [(mirroredGram_locked_offdiag S E p v v l hv).2 (Finset.mem_range.mp hl) le_rfl]
      have hhi : (∑ l ∈ Finset.Ico (v + 1) D, mirroredGram S E p v l * x l) = - ∑ l ∈ Finset.Ico (v + 1) D, dR l * x l := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l hl => by
          rw [mirroredGram_eq_right_outer_of_gt S E p v v l hv (Nat.lt_of_succ_le (Finset.mem_Ico.mp hl).1)]; unfold mirroredTailCoeff; simp only [Nat.lt_irrefl v, ↓reduceIte]; ring
      rw [hlow, mirroredGram_central_pivot S E p v hv, hhi]; ring
    · have hvD : v < D := lt_trans hgt hk
      simp only [Nat.not_lt_of_gt hgt, Nat.ne_of_gt hgt, hvD, ↓reduceIte, min_eq_right (le_of_lt hvD)]
      rw [prefixScanArray_getD x D v (le_of_lt hvD), sum_range_split_at (fun l => mirroredGram S E p k l * x l) hvD]
      have hlow : (∑ l ∈ Finset.range v, mirroredGram S E p k l * x l) = dL k * (((p : ℤ) - 1) * ∑ l ∈ Finset.range v, x l) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl => by
          rw [mirroredGram_eq_left_outer_of_gt S E p v k l hv hgt]; unfold mirroredTailCoeff; simp only [Finset.mem_range.mp hl, ↓reduceIte]; ring
      have hmid : mirroredGram S E p k v * x v = dL k * (-x v) := by
        rw [mirroredGram_eq_left_outer_of_gt S E p v k v hv hgt]; unfold mirroredTailCoeff; simp only [Nat.lt_irrefl v, ↓reduceIte]; ring
      have hhi : (∑ l ∈ Finset.Ico (v + 1) D, mirroredGram S E p k l * x l) = 0 := Finset.sum_eq_zero fun l hl => by
        rw [mirroredGram_eq_zero_of_both_gt S E p v k l hv hgt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hl).1), zero_mul]
      rw [hlow, hmid, hhi]; ring
theorem linearMirroredGram_postMoment_ops_lt_dense {D : ℕ} (hD : 11 ≤ D) : 18 * D + 16 < D * (2 * D - 1) := by
  have h1 : 1 ≤ 2 * D := by linarith
  zify [h1]; nlinarith

/-! ## Section 4: All-Power Fixed-Cofactor Uniqueness (`PF-10`, Difference-of-Squares Bypass) -/

/-- All-power fixed-cofactor uniqueness in open pronic shells `(N^2, N^2 + 2N]` (`e ≥ 2, t ≥ 1, p, q ≥ 1`). -/
theorem shell_fixed_cofactor_power_unique {N e t p q : ℕ} (he : 2 ≤ e) (ht : 1 ≤ t) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hp_lo : N * N < p ^ e * t) (hp_hi : p ^ e * t ≤ N * N + 2 * N)
    (hq_lo : N * N < q ^ e * t) (hq_hi : q ^ e * t ≤ N * N + 2 * N) : p = q := by
  have haux : ∀ a b : ℕ, 1 ≤ a → a < b → N * N < a ^ e * t → b ^ e * t ≤ N * N + 2 * N → False := fun a b ha hab ha_lo hb_hi => by
    set c : ℕ := a ^ (e - 2) * t; have hc1 : 1 ≤ c := Nat.mul_pos (Nat.one_le_pow _ a ha) ht
    have ha2c : a ^ 2 * c = a ^ e * t := by rw [show a ^ 2 * c = (a ^ 2 * a ^ (e - 2)) * t by unfold c; ring, ← pow_add, Nat.add_sub_cancel' he]
    have hb2c : b ^ 2 * c ≤ b ^ e * t := by
      have h1 : b ^ 2 * a ^ (e - 2) * t ≤ b ^ 2 * b ^ (e - 2) * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left (b ^ 2) (Nat.pow_le_pow_left (le_of_lt hab) (e - 2)))
      rw [show b ^ 2 * c = b ^ 2 * a ^ (e - 2) * t by unfold c; ring]; rwa [← pow_add, Nat.add_sub_cancel' he] at h1
    have hstep : a ^ 2 * c + (2 * a + 1) * c ≤ b ^ 2 * c := le_trans (le_of_eq (by ring : a ^ 2 * c + (2 * a + 1) * c = (a + 1) ^ 2 * c)) (Nat.mul_le_mul_right c (Nat.pow_le_pow_left (Nat.succ_le_of_lt hab) 2))
    have hgap : 2 * N + 1 ≤ (2 * a + 1) * c := by
      by_contra hle; have hsq_le := Nat.pow_le_pow_left (Nat.le_of_not_gt hle) 2
      have hmul : N * N + 1 ≤ a ^ 2 * c * c := le_trans (by rw [ha2c]; exact ha_lo) (Nat.le_mul_of_pos_right _ hc1)
      have hsq_exp : ((2 * a + 1) * c) ^ 2 = 4 * (a ^ 2 * c * c) + (4 * a + 1) * (c * c) := by ring
      nlinarith
    linarith
  exact (lt_trichotomy p q).elim (fun h => False.elim (haux p q hp h hp_lo hq_hi)) fun h => h.elim id fun h => False.elim (haux q p hq h hq_lo hp_hi)

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge
