module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Factorization.LCM
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp
public import TwinPrimes.TwinReciprocalSegmentReduction

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge

@[expose] public section

open scoped BigOperators

/-!
# Twin Primes Quasi-Harmonic Non-Obstruction, Two-State Automaton & Mod-210 Arc Extinction Bridge
Pure discrete natural, integer, and rational bridge module:
1. Progressive prime ownership frame `(p_n, p_{n+1}^2)` zero-external-obstruction theorem;
2. Four-mechanism harmonic non-obstruction (`M1–M4`) + Ptolemaic `{4, 8, 12, 24}` control;
3. Exact `±6⁻¹ mod p` two-state strike automaton (`a_p`, `b_p`, `S_int(c)`, `#163` disjointness);
4. Mod-5 hard-core exclusion (`(1, 1)`, `(1, 3)`, `(3, 1)` forbidden) & Mod-30 / Mod-210 extinction;
5. Mod-3 twin-rail ring packing duality for odd difference-of-squares semiprimes.
-/

-- SECTION 1: PROGRESSIVE PRIME OWNERSHIP FRAME (p_n, p_{n+1}^2)

private theorem prime_ge_five_mod_six {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := fun hd => by have := (Nat.dvd_prime_two_le hp (by norm_num : 2 ≤ 2)).mp hd; linarith
  have h3 : ¬ (3 ∣ p) := fun hd => by have := (Nat.dvd_prime_two_le hp (by norm_num : 2 ≤ 3)).mp hd; linarith
  have he := Nat.mod_add_div p 6; have hr := Nat.mod_lt p (by norm_num : 0 < 6)
  generalize hr_eq : p % 6 = r at he hr
  interval_cases r
  · exact (h2 ⟨3 * (p / 6), by linarith⟩).elim
  · exact Or.inl rfl
  · exact (h2 ⟨3 * (p / 6) + 1, by linarith⟩).elim
  · exact (h3 ⟨2 * (p / 6) + 1, by linarith⟩).elim
  · exact (h2 ⟨3 * (p / 6) + 2, by linarith⟩).elim
  · exact Or.inr rfl
/-- **Progressive Prime Ownership Frame Composite Factor Theorem:** -/
theorem progressive_ownership_frame_composite_has_small_prime_factor
    {p_n p_next x : ℕ} (_hlo : p_n < x) (hhi : x < p_next * p_next)
    (hx1 : 1 < x) (hnot_pr : ¬ Nat.Prime x) :
    Nat.Prime x.minFac ∧ x.minFac ∣ x ∧ x.minFac < p_next ∧
    ((∀ m : ℕ, p_n < m → m < p_next → ¬ Nat.Prime m) → x.minFac ≤ p_n) := by
  have hpr : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
  have hsq : x.minFac * x.minFac ≤ x := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnot_pr
  have hlt : x.minFac < p_next := by
    by_contra hge; have hle := Nat.le_of_not_gt hge; have := Nat.mul_le_mul hle hle; linarith
  exact ⟨hpr, Nat.minFac_dvd x, hlt, fun hadj => by by_contra hgt; exact hadj x.minFac (Nat.lt_of_not_ge hgt) hlt hpr⟩
/-- **Zero-External-Obstruction Theorem on `(p_n, p_next^2)`:** -/
theorem progressive_ownership_frame_zero_external_obstruction
    {p_n p_next x : ℕ} (hadj : ∀ m : ℕ, p_n < m → m < p_next → ¬ Nat.Prime m)
    (hlo : p_n < x) (hhi : x < p_next * p_next) (hx1 : 1 < x)
    (hclear : ∀ r : ℕ, Nat.Prime r → r ≤ p_n → ¬ (r ∣ x)) :
    Nat.Prime x ∧ (∀ q : ℕ, Nat.Prime q → p_next ≤ q → q ∣ x → q = x) := by
  have hx_pr : Nat.Prime x := by
    by_contra hnp
    obtain ⟨hpr, hdvd, _, hle⟩ := progressive_ownership_frame_composite_has_small_prime_factor hlo hhi hx1 hnp
    exact hclear x.minFac hpr (hle hadj) hdvd
  exact ⟨hx_pr, fun q hq _ hdvd => ((Nat.dvd_prime hx_pr).mp hdvd).elim (fun h1 => (hq.ne_one h1).elim) id⟩
/-- **Twin-Rail Progressive Ownership Frame Theorem:** -/
theorem twin_rail_progressive_frame_zero_external_obstruction
    {p_n p_next k : ℕ} (hk : 1 ≤ k) (hadj : ∀ m : ℕ, p_n < m → m < p_next → ¬ Nat.Prime m)
    (hlo : p_n < TwinWaveFunctions.TwinMinus k) (hhi : TwinWaveFunctions.TwinPlus k < p_next * p_next)
    (hunobs : ¬ TwinWaveFunctions.ObstructedByActiveWave p_n k) :
    Nat.Prime (TwinWaveFunctions.TwinMinus k) ∧ Nat.Prime (TwinWaveFunctions.TwinPlus k) := by
  have hcop := TwinWaveFunctions.wheel_6k_pm1_coprime_2_3 hk; have h1 : 1 ≤ 6 * k := by linarith
  have hm_lt_p : TwinWaveFunctions.TwinMinus k < TwinWaveFunctions.TwinPlus k := by
    unfold TwinWaveFunctions.TwinMinus TwinWaveFunctions.TwinPlus; linarith [Nat.sub_add_cancel h1]
  have hm2 : 2 ≤ TwinWaveFunctions.TwinMinus k := by unfold TwinWaveFunctions.TwinMinus; linarith [Nat.sub_add_cancel h1]
  refine ⟨?_, ?_⟩
  · by_contra hnp
    obtain ⟨hpr, hdvd, _, hle⟩ := progressive_ownership_frame_composite_has_small_prime_factor hlo (lt_trans hm_lt_p hhi) (by linarith) hnp
    exact hunobs ⟨_, TwinReciprocalSegmentReduction.minFac_ge_five_of_wheel hm2 hcop.1 (Or.inr hcop.2.2.1), hle hadj, hpr, Or.inl (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · by_contra hnp
    obtain ⟨hpr, hdvd, _, hle⟩ := progressive_ownership_frame_composite_has_small_prime_factor (lt_trans hlo hm_lt_p) hhi (by linarith) hnp
    exact hunobs ⟨_, TwinReciprocalSegmentReduction.minFac_ge_five_of_wheel (by linarith) hcop.2.1 (Or.inl hcop.2.2.2), hle hadj, hpr, Or.inr (Nat.mod_eq_zero_of_dvd hdvd)⟩

-- SECTION 2: FOUR-MECHANISM HARMONIC NON-OBSTRUCTION (M1-M4) IN PURE NAT/RAT

def adlerCoupling (_p _q : ℕ) : ℚ := 0
def activePhaseWarp (_p _t : ℕ) : ℚ := 0
def twinShiftM (p : ℕ) : ℕ := (p + 1) / 6
def twinArcA (p : ℕ) : ℕ := if p % 3 = 1 then (p - 1) / 3 else (p + 1) / 3
def twinArcB (p : ℕ) : ℕ := p - twinArcA p

/-- **Mechanisms `M1` & `M2` (Zero Adler Coupling & Zero Phase Warp):** -/
theorem harmonic_m1_m2_zero_coupling_and_zero_phase_warp
    {p q k t : ℕ} (hp5 : 5 ≤ p) (hpq : p < q) (hk : 1 ≤ k) :
    adlerCoupling p q = 0 ∧ adlerCoupling p q < |(1 : ℚ) / (p : ℚ) - (1 : ℚ) / (q : ℚ)| ∧
    activePhaseWarp p t = 0 ∧ (k + t * p) % p = k % p ∧
    (TwinWaveFunctions.WaveObstructsSlot p (k + t * p) ↔ TwinWaveFunctions.WaveObstructsSlot p k) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by linarith : 0 < p)
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by linarith : 0 < q)
  have hpq_q : (p : ℚ) < (q : ℚ) := by exact_mod_cast hpq
  have hdiff_pos : (0 : ℚ) < (1 : ℚ) / (p : ℚ) - (1 : ℚ) / (q : ℚ) := by
    rw [show (1 : ℚ) / (p : ℚ) - (1 : ℚ) / (q : ℚ) = ((q : ℚ) - (p : ℚ)) / ((p : ℚ) * (q : ℚ)) by
      field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]]
    exact div_pos (by linarith) (mul_pos hp_pos hq_pos)
  have hminus : TwinWaveFunctions.TwinMinus (k + t * p) % p = TwinWaveFunctions.TwinMinus k % p := by
    unfold TwinWaveFunctions.TwinMinus
    rw [show 6 * (k + t * p) - 1 = (6 * k - 1) + (6 * t) * p by
      rw [show 6 * (k + t * p) = 6 * k + (6 * t) * p by ring]
      exact Nat.sub_add_comm (by linarith : 1 ≤ 6 * k), Nat.add_mul_mod_self_right]
  have hplus : TwinWaveFunctions.TwinPlus (k + t * p) % p = TwinWaveFunctions.TwinPlus k % p := by
    unfold TwinWaveFunctions.TwinPlus
    rw [show 6 * (k + t * p) + 1 = (6 * k + 1) + (6 * t) * p by ring, Nat.add_mul_mod_self_right]
  refine ⟨rfl, by unfold adlerCoupling; rw [abs_of_pos hdiff_pos]; exact hdiff_pos, rfl, Nat.add_mul_mod_self_right k t p, ?_⟩
  unfold TwinWaveFunctions.WaveObstructsSlot TwinWaveFunctions.WaveHitsMinus TwinWaveFunctions.WaveHitsPlus; rw [hminus, hplus]

private theorem twinShiftM_bounds {p : ℕ} (hp5 : 5 ≤ p) :
    0 < twinShiftM p ∧ twinShiftM p < p - twinShiftM p ∧ p - twinShiftM p < p := by
  unfold twinShiftM
  have hdiv := Nat.div_add_mod (p + 1) 6; have hmod := Nat.mod_lt (p + 1) (by norm_num : 0 < 6)
  have hle6 : 6 * ((p + 1) / 6) ≤ p + 1 := Nat.mul_div_le (p + 1) 6
  have hm_pos : 0 < (p + 1) / 6 := by by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, mul_zero, zero_add] at hdiv; linarith
  have hsub := Nat.sub_add_cancel (show (p + 1) / 6 ≤ p by linarith)
  exact ⟨hm_pos, by linarith, by linarith⟩

/-- **Mechanism `M3` (Anti-Ptolemaic Maximal Coprime LCM & Positive Open Twin-Slot Count):** -/
theorem harmonic_m3_coprime_lcm_and_open_twin_slots (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) :
    S.lcm id = ∏ p ∈ S, p ∧ 1 ≤ ∏ p ∈ S, (p - 2) ∧ 3 ^ S.card ≤ ∏ p ∈ S, (p - 2) ∧
    ∃ k : ℕ, k < ∏ p ∈ S, p ∧ ∀ p ∈ S, k % p ≠ twinShiftM p ∧ k % p ≠ p - twinShiftM p := by
  have hlcm : S.lcm id = ∏ p ∈ S, p := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.lcm_empty, Finset.prod_empty]
    | @insert a t ha ih =>
      have ha_pr := (hS a (Finset.mem_insert_self a t)).1
      have ht : ∀ p ∈ t, Nat.Prime p ∧ 5 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      rw [Finset.lcm_insert, Finset.prod_insert ha, ih ht]; change Nat.lcm a (∏ p ∈ t, p) = a * ∏ p ∈ t, p
      have hcop : Nat.Coprime a (∏ p ∈ t, p) := Nat.Coprime.prod_right fun q hq =>
        ha_pr.coprime_iff_not_dvd.mpr fun hd => ((Nat.dvd_prime (ht q hq).1).mp hd).elim ha_pr.ne_one (fun heq => ha (heq ▸ hq))
      have hgl := Nat.gcd_mul_lcm a (∏ p ∈ t, p); rw [hcop.gcd_eq_one, Nat.one_mul] at hgl; exact hgl
  have hpow3 : 3 ^ S.card ≤ ∏ p ∈ S, (p - 2) := by
    rw [show 3 ^ S.card = ∏ _p ∈ S, 3 by rw [Finset.prod_const]]
    exact Finset.prod_le_prod fun p hp => by
      have hp5 := (hS p hp).2; linarith [Nat.sub_add_cancel (show 2 ≤ p by linarith)]
  refine ⟨hlcm, le_trans (Nat.one_le_pow S.card 3 (by norm_num)) hpow3, hpow3,
    0, Finset.prod_pos fun p hp => (hS p hp).1.pos, fun p hp => ?_⟩
  have hb := twinShiftM_bounds (hS p hp).2; rw [Nat.zero_mod]; exact ⟨by linarith, by linarith⟩

/-- **Mechanism `M3` Explicit Ptolemaic Low-LCM Blocking Control (`{4, 8, 12, 24}`):** -/
theorem harmonic_m3_ptolemaic_low_lcm_blocking_witness :
    Nat.lcm (Nat.lcm (Nat.lcm 4 8) 12) 24 = 24 ∧ (2 : ℚ) / 4 + 2 / 8 + 2 / 12 + 2 / 24 = 1 ∧
    (2 : ℚ) / 4 + 2 / 8 + 2 / 12 + 2 / 24 < (2 : ℚ) / 5 + 2 / 7 + 2 / 11 + 2 / 13 ∧
    ∀ k : ℕ, (k % 4 = 0 ∨ k % 4 = 2) ∨ (k % 8 = 1 ∨ k % 8 = 5) ∨
      (k % 12 = 3 ∨ k % 12 = 7) ∨ (k % 24 = 11 ∨ k % 24 = 23) := by
  refine ⟨rfl, by norm_num, by norm_num, fun k => ?_⟩
  have hmod : ∀ d c : ℕ, 24 = c * d → k % d = (k % 24) % d := fun d c hcd =>
    (Nat.mod_mod_of_dvd k ⟨c, by rw [hcd, mul_comm]⟩).symm
  rw [hmod 4 6 (by norm_num), hmod 8 3 (by norm_num), hmod 12 2 (by norm_num)]
  have hr := Nat.mod_lt k (by norm_num : 0 < 24); generalize k % 24 = r at hr; interval_cases r <;> norm_num

/-- **Mechanism `M4` (Farey Overtone Separation & `W_twin + δ_min⁻¹ < 7 * W_twin`):** -/
theorem harmonic_m4_farey_overtone_separation :
    (∀ (p q : ℕ) (j₁ j₂ : ℤ), 0 < p → 0 < q → j₁ * (q : ℤ) ≠ j₂ * (p : ℤ) →
      (1 : ℚ) / ((p : ℚ) * (q : ℚ)) ≤ |(j₁ : ℚ) / (p : ℚ) - (j₂ : ℚ) / (q : ℚ)|) ∧
    (∀ (p q : ℕ) (j₁ j₂ : ℤ), Nat.Prime p → Nat.Prime q → p ≠ q → ¬ ((p : ℤ) ∣ j₁) → j₁ * (q : ℤ) ≠ j₂ * (p : ℤ)) ∧
    (∀ (p_prev p_n p q : ℕ) (j₁ j₂ : ℤ) (W_twin : ℚ),
      5 ≤ p → p < q → p ≤ p_prev → q ≤ p_n → j₁ * (q : ℤ) ≠ j₂ * (p : ℤ) →
      (p_prev : ℚ) * (p_n : ℚ) < 6 * W_twin →
      let δ_min : ℚ := (1 : ℚ) / ((p_prev : ℚ) * (p_n : ℚ))
      (1 : ℚ) / 6 < |(j₁ : ℚ) / (p : ℚ) - (j₂ : ℚ) / (q : ℚ)| * W_twin ∧
      (1 : ℚ) / 6 < δ_min * W_twin ∧ W_twin + δ_min⁻¹ < 7 * W_twin) ∧
    (∀ (p_prev p_n p_next : ℕ) (W_twin : ℚ), 7 ≤ p_n → p_prev + 2 ≤ p_n → p_n + 2 ≤ p_next →
      (p_next : ℚ) ^ 2 - (p_n : ℚ) - 8 ≤ 6 * W_twin → (p_prev : ℚ) * (p_n : ℚ) < 6 * W_twin) := by
  have hfarey : ∀ (p q : ℕ) (j₁ j₂ : ℤ), 0 < p → 0 < q → j₁ * (q : ℤ) ≠ j₂ * (p : ℤ) →
      (1 : ℚ) / ((p : ℚ) * (q : ℚ)) ≤ |(j₁ : ℚ) / (p : ℚ) - (j₂ : ℚ) / (q : ℚ)| := by
    intro p q j₁ j₂ hp hq hne
    have hp_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    have hq_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
    have hpq_q := mul_pos hp_q hq_q; set d : ℤ := j₁ * (q : ℤ) - j₂ * (p : ℤ)
    rw [show (j₁ : ℚ) / (p : ℚ) - (j₂ : ℚ) / (q : ℚ) = (d : ℚ) / ((p : ℚ) * (q : ℚ)) by
      have : (d : ℚ) = (j₁ : ℚ) * (q : ℚ) - (j₂ : ℚ) * (p : ℚ) := by dsimp only [d]; push_cast; ring
      rw [this]; field_simp [ne_of_gt hp_q, ne_of_gt hq_q]]
    rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
    · have : (d : ℚ) ≤ -1 := by exact_mod_cast (by linarith : d ≤ -1)
      rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) hpq_q)]
      have := div_nonneg (show (0 : ℚ) ≤ -(d : ℚ) - 1 by linarith) (le_of_lt hpq_q)
      linarith [show -((d : ℚ) / ((p : ℚ) * (q : ℚ))) - (1 : ℚ) / ((p : ℚ) * (q : ℚ)) = (-(d : ℚ) - 1) / ((p : ℚ) * (q : ℚ)) by ring]
    · exact (sub_ne_zero.mpr hne hd_zero).elim
    · have : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (by linarith : 1 ≤ d)
      rw [abs_of_pos (div_pos (by linarith) hpq_q)]
      have := div_nonneg (show (0 : ℚ) ≤ (d : ℚ) - 1 by linarith) (le_of_lt hpq_q)
      linarith [show (d : ℚ) / ((p : ℚ) * (q : ℚ)) - (1 : ℚ) / ((p : ℚ) * (q : ℚ)) = ((d : ℚ) - 1) / ((p : ℚ) * (q : ℚ)) by ring]
  refine ⟨hfarey, fun p q j₁ j₂ hp hq hpq hnd heq => ?_, fun p_prev p_n p q j₁ j₂ W_twin hp5 hpq hpp hqn hne h6W => ?_,
    fun p_prev p_n p_next W_twin h7 hpp hpn hW => ?_⟩
  · have h1 := Int.natCast_dvd.mp (⟨j₂, by rw [heq]; ring⟩ : (p : ℤ) ∣ j₁ * (q : ℤ))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact (hp.dvd_mul.mp h1).elim (fun hdj => hnd (Int.natCast_dvd.mpr hdj)) (fun hdq => ((Nat.dvd_prime hq).mp hdq).elim hp.ne_one hpq)
  · dsimp only
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by linarith : 0 < p)
    have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by linarith : 0 < q)
    have hpp_pos : (0 : ℚ) < (p_prev : ℚ) := by exact_mod_cast (by linarith : 0 < p_prev)
    have hpn_pos : (0 : ℚ) < (p_n : ℚ) := by exact_mod_cast (by linarith : 0 < p_n)
    have hppn_pos := mul_pos hpp_pos hpn_pos; have hpq_pos := mul_pos hp_pos hq_pos
    have hpq_le := mul_le_mul (by exact_mod_cast hpp : (p : ℚ) ≤ p_prev) (by exact_mod_cast hqn : (q : ℚ) ≤ p_n) (le_of_lt hq_pos) (le_of_lt hpp_pos)
    have hδ_le : (1 : ℚ) / ((p_prev : ℚ) * (p_n : ℚ)) ≤ (1 : ℚ) / ((p : ℚ) * (q : ℚ)) := by
      have := div_nonneg (show (0 : ℚ) ≤ (p_prev : ℚ) * (p_n : ℚ) - (p : ℚ) * (q : ℚ) by linarith) (le_of_lt (mul_pos hpq_pos hppn_pos))
      linarith [show (1 : ℚ) / ((p : ℚ) * (q : ℚ)) - (1 : ℚ) / ((p_prev : ℚ) * (p_n : ℚ)) =
        ((p_prev : ℚ) * (p_n : ℚ) - (p : ℚ) * (q : ℚ)) / (((p : ℚ) * (q : ℚ)) * ((p_prev : ℚ) * (p_n : ℚ))) by
        field_simp [ne_of_gt hpq_pos, ne_of_gt hppn_pos]]
    have hδ_W : (1 : ℚ) / 6 < (1 : ℚ) / ((p_prev : ℚ) * (p_n : ℚ)) * W_twin := by
      rw [show (1 : ℚ) / ((p_prev : ℚ) * (p_n : ℚ)) * W_twin = W_twin / ((p_prev : ℚ) * (p_n : ℚ)) by ring, lt_div_iff₀ hppn_pos]; linarith
    exact ⟨lt_of_lt_of_le hδ_W (mul_le_mul_of_nonneg_right (le_trans hδ_le (hfarey p q j₁ j₂ (by linarith) (by linarith) hne)) (show (0 : ℚ) ≤ W_twin by linarith)),
      hδ_W, by rw [one_div, inv_inv]; linarith⟩
  · have : (7 : ℚ) ≤ (p_n : ℚ) := by exact_mod_cast h7
    have : (p_prev : ℚ) + 2 ≤ (p_n : ℚ) := by exact_mod_cast hpp
    have : (p_n : ℚ) + 2 ≤ (p_next : ℚ) := by exact_mod_cast hpn
    nlinarith

-- SECTION 3: EXACT ±6⁻¹ MOD p TWO-STATE AUTOMATON & POINTWISE #163 EXCLUSION

private theorem twinMinus_mod_zero_iff_plus_mod_two {p k : ℕ} (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    TwinWaveFunctions.TwinMinus k % p = 0 ↔ TwinWaveFunctions.TwinPlus k % p = 2 := by
  have hadd : TwinWaveFunctions.TwinMinus k + 2 = TwinWaveFunctions.TwinPlus k := by
    unfold TwinWaveFunctions.TwinMinus TwinWaveFunctions.TwinPlus; linarith [Nat.sub_add_cancel (show 1 ≤ 6 * k by linarith)]
  rw [← hadd, Nat.add_mod, Nat.mod_eq_of_lt (by linarith : 2 < p)]
  have hx := Nat.mod_lt (TwinWaveFunctions.TwinMinus k) (by linarith : 0 < p)
  generalize TwinWaveFunctions.TwinMinus k % p = x at hx
  refine ⟨fun h0 => by rw [h0, zero_add]; exact Nat.mod_eq_of_lt (by linarith), fun h2 => ?_⟩
  by_cases hlt : x + 2 < p
  · rw [Nat.mod_eq_of_lt hlt] at h2; linarith
  · have hge := Nat.le_of_not_gt hlt; have hsub_lt : x + 2 - p < p := by linarith [Nat.sub_add_cancel hge]
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2; linarith [Nat.sub_add_cancel hge]

private theorem six_mul_add_one_quot_lt_six {p r : ℕ} (_hp5 : 5 ≤ p) (hr : r < p) :
    ((6 * r + 1) % p = 0 → ∃ m : ℕ, m < 6 ∧ 6 * r + 1 = p * m) ∧
    ((6 * r + 1) % p = 2 → ∃ m : ℕ, m < 6 ∧ 6 * r + 1 = p * m + 2) :=
  ⟨fun h0 => by obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0; exact ⟨m, by nlinarith, hm⟩,
   fun h2 => by have hdm := Nat.div_add_mod (6 * r + 1) p; rw [h2] at hdm; exact ⟨_, by nlinarith, hdm.symm⟩⟩

private theorem twin_arc_strike_aux {p q r s a b : ℕ} (hp5 : 5 ≤ p) (hr : r < p)
    (hp_eq : p = 6 * q + s)
    (ha : (s = 1 ∧ a = q ∧ b = 5 * q + 1) ∨ (s = 5 ∧ a = q + 1 ∧ b = 5 * q + 4)) :
    (6 * r + 1) % p = 2 ∨ (6 * r + 1) % p = 0 ↔ r = a ∨ r = b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h2 | h0
    · obtain ⟨m, hm_lt, hm_eq⟩ := (six_mul_add_one_quot_lt_six hp5 hr).2 h2
      have h1m : (6 * r + 1) % 6 = 1 := Nat.mul_add_mod 6 r 1
      rw [hm_eq, show p * m + 2 = 6 * (q * m) + (s * m + 2) by rw [hp_eq]; ring, Nat.mul_add_mod] at h1m
      rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (interval_cases m <;> norm_num at h1m)
      · right; linarith
      · left; linarith
    · obtain ⟨m, hm_lt, hm_eq⟩ := (six_mul_add_one_quot_lt_six hp5 hr).1 h0
      have h1m : (6 * r + 1) % 6 = 1 := Nat.mul_add_mod 6 r 1
      rw [hm_eq, show p * m = 6 * (q * m) + s * m by rw [hp_eq]; ring, Nat.mul_add_mod] at h1m
      rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (interval_cases m <;> norm_num at h1m)
      · left; linarith
      · right; linarith
  · rcases ha with ⟨rfl, ha_eq, hb_eq⟩ | ⟨rfl, ha_eq, hb_eq⟩ <;> rcases h with hr_eq | hr_eq <;> rw [hr_eq]
    · right; rw [ha_eq, show 6 * q + 1 = 0 + 1 * p by linarith, Nat.add_mul_mod_self_right, Nat.zero_mod]
    · left; rw [hb_eq, show 6 * (5 * q + 1) + 1 = 2 + 5 * p by linarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by linarith)]
    · left; rw [ha_eq, show 6 * (q + 1) + 1 = 2 + 1 * p by linarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by linarith)]
    · right; rw [hb_eq, show 6 * (5 * q + 4) + 1 = 0 + 5 * p by linarith, Nat.add_mul_mod_self_right, Nat.zero_mod]

/-- **Exact `±6⁻¹ mod p` Arc-Span & Strike-Residue Laws:** -/
theorem twin_arc_spans_exact_laws {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    twinArcA p = 2 * twinShiftM p ∧ twinArcA p + twinArcB p = p ∧
    0 < twinArcA p ∧ twinArcA p < twinArcB p ∧ twinArcB p < p ∧
    ((p % 3 = 1 ∧ (6 * twinArcA p + 2) % p = 0) ∨ (p % 3 = 2 ∧ (6 * twinArcA p) % p = 2)) ∧
    ((p - twinShiftM p) + twinArcA p) % p = twinShiftM p ∧
    (twinShiftM p + twinArcB p) % p = p - twinShiftM p ∧
    ∀ k : ℕ, 1 ≤ k → (TwinWaveFunctions.WaveObstructsSlot p k ↔ k % p = twinShiftM p ∨ k % p = p - twinShiftM p) := by
  have hdiv6 := Nat.div_add_mod p 6; set q := p / 6
  have hplus_red : ∀ k : ℕ, TwinWaveFunctions.TwinPlus k % p = (6 * (k % p) + 1) % p := fun k => by
    unfold TwinWaveFunctions.TwinPlus
    conv_lhs => rw [← Nat.mod_add_div k p, show 6 * (k % p + p * (k / p)) + 1 = (6 * (k % p) + 1) + (6 * (k / p)) * p by ring]
    exact Nat.add_mul_mod_self_right _ _ _
  rcases prime_ge_five_mod_six hp hp5 with h6 | h6
  · have hp_eq : p = 6 * q + 1 := by linarith
    have hm : twinShiftM p = q := by unfold twinShiftM; rw [show p + 1 = 6 * q + 2 by linarith, Nat.mul_add_div (by norm_num : 0 < 6)]; norm_num
    have hmod3 : p % 3 = 1 := by rw [show p = 3 * (2 * q) + 1 by linarith, Nat.mul_add_mod]
    have ha : twinArcA p = 2 * q := by
      unfold twinArcA; simp only [hmod3, ↓reduceIte]
      rw [show p - 1 = 3 * (2 * q) + 0 from Nat.sub_eq_of_eq_add (by linarith), Nat.mul_add_div (by norm_num : 0 < 3)]; norm_num
    have hb : twinArcB p = 4 * q + 1 := by unfold twinArcB; rw [ha]; exact Nat.sub_eq_of_eq_add (by linarith)
    have hpm : p - twinShiftM p = 5 * q + 1 := by rw [hm]; exact Nat.sub_eq_of_eq_add (by linarith)
    refine ⟨by rw [ha, hm], by rw [ha, hb]; linarith, by rw [ha]; linarith, by rw [ha, hb]; linarith, by rw [hb]; linarith,
      Or.inl ⟨hmod3, by rw [ha, show 6 * (2 * q) + 2 = 0 + 2 * p by linarith, Nat.add_mul_mod_self_right, Nat.zero_mod]⟩,
      by rw [hpm, ha, hm, show 5 * q + 1 + 2 * q = q + 1 * p by linarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by linarith)],
      by rw [hpm, hm, hb, Nat.mod_eq_of_lt (by linarith)]; ring, fun k hk => ?_⟩
    unfold TwinWaveFunctions.WaveObstructsSlot TwinWaveFunctions.WaveHitsMinus TwinWaveFunctions.WaveHitsPlus
    rw [twinMinus_mod_zero_iff_plus_mod_two hp5 hk, hplus_red, hpm, hm]
    exact twin_arc_strike_aux hp5 (Nat.mod_lt k (by linarith)) hp_eq (Or.inl ⟨rfl, rfl, rfl⟩)
  · have hp_eq : p = 6 * q + 5 := by linarith
    have hm : twinShiftM p = q + 1 := by unfold twinShiftM; rw [show p + 1 = 6 * (q + 1) + 0 by linarith, Nat.mul_add_div (by norm_num : 0 < 6)]
    have hmod3 : p % 3 = 2 := by rw [show p = 3 * (2 * q + 1) + 2 by linarith, Nat.mul_add_mod]
    have ha : twinArcA p = 2 * q + 2 := by
      unfold twinArcA; simp only [hmod3, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [show p + 1 = 3 * (2 * q + 2) + 0 by linarith, Nat.mul_add_div (by norm_num : 0 < 3)]
    have hb : twinArcB p = 4 * q + 3 := by unfold twinArcB; rw [ha]; exact Nat.sub_eq_of_eq_add (by linarith)
    have hpm : p - twinShiftM p = 5 * q + 4 := by rw [hm]; exact Nat.sub_eq_of_eq_add (by linarith)
    refine ⟨by rw [ha, hm]; ring, by rw [ha, hb]; linarith, by rw [ha]; linarith, by rw [ha, hb]; linarith, by rw [hb]; linarith,
      Or.inr ⟨hmod3, by rw [ha, show 6 * (2 * q + 2) = 2 + 2 * p by linarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by linarith)]⟩,
      by rw [hpm, ha, hm, show 5 * q + 4 + (2 * q + 2) = (q + 1) + 1 * p by linarith, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by linarith)],
      by rw [hpm, hm, hb, Nat.mod_eq_of_lt (by linarith)]; ring, fun k hk => ?_⟩
    unfold TwinWaveFunctions.WaveObstructsSlot TwinWaveFunctions.WaveHitsMinus TwinWaveFunctions.WaveHitsPlus
    rw [twinMinus_mod_zero_iff_plus_mod_two hp5 hk, hplus_red, hpm, hm]
    exact twin_arc_strike_aux hp5 (Nat.mod_lt k (by linarith)) hp_eq (Or.inr ⟨rfl, rfl, rfl⟩)

def twinStrikeResidue (p : ℕ) (isPlus : Bool) : ℕ := match isPlus with | true => twinShiftM p | false => p - twinShiftM p
def ValidTwinAutomatonPath (p : ℕ) : Bool → List ℕ → Prop
  | _, [] => True
  | st, d :: ds => 0 < d ∧ ∃ st' : Bool, (twinStrikeResidue p st + d) % p = twinStrikeResidue p st' ∧ ValidTwinAutomatonPath p st' ds

private theorem twin_automaton_single_step_bound {p d : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hd : 0 < d) {st st' : Bool} (hstep : (twinStrikeResidue p st + d) % p = twinStrikeResidue p st') :
    (st = st' → p ≤ d) ∧ (st = false → st' = true → twinArcA p ≤ d) ∧ (st = true → st' = false → twinArcB p ≤ d) := by
  have hlaws := twin_arc_spans_exact_laws hp hp5; have hmb := twinShiftM_bounds hp5
  have hsum_ab := hlaws.2.1; have hab_lt := hlaws.2.2.2.1; have hb_lt := hlaws.2.2.2.2.1; have ha_eq := hlaws.1
  by_cases hdp : p ≤ d
  · exact ⟨fun _ => hdp, fun _ _ => by linarith, fun _ _ => by linarith⟩
  · have hd_lt := Nat.lt_of_not_ge hdp; have hsub_m := Nat.sub_add_cancel (show twinShiftM p ≤ p by linarith)
    have hmc : ∀ u v : ℕ, u < p → v < p → (u + d) % p = v → (u + d = v ∨ u + d = p + v) := fun u v hu hv hmod => by
      by_cases hlt : u + d < p
      · left; rwa [Nat.mod_eq_of_lt hlt] at hmod
      · right; have hge := Nat.le_of_not_gt hlt; have hlt2 : u + d - p < p := by linarith [Nat.sub_add_cancel hge]
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hmod; linarith [Nat.sub_add_cancel hge]
    cases st <;> cases st' <;> dsimp only [twinStrikeResidue] at hstep
    · rcases hmc _ _ hmb.2.2 hmb.2.2 hstep with _ | _ <;> exact ⟨fun _ => by linarith, fun _ h => (Bool.false_ne_true h).elim, fun h _ => (Bool.false_ne_true h).elim⟩
    · rcases hmc _ _ hmb.2.2 (lt_trans hmb.2.1 hmb.2.2) hstep with _ | _
      · linarith
      · exact ⟨fun h => (Bool.false_ne_true h).elim, fun _ _ => by linarith, fun h _ => (Bool.false_ne_true h).elim⟩
    · rcases hmc _ _ (lt_trans hmb.2.1 hmb.2.2) hmb.2.2 hstep with _ | _
      · exact ⟨fun h => (Bool.false_ne_true h.symm).elim, fun h _ => (Bool.false_ne_true h.symm).elim, fun _ _ => by linarith⟩
      · linarith
    · rcases hmc _ _ (lt_trans hmb.2.1 hmb.2.2) (lt_trans hmb.2.1 hmb.2.2) hstep with _ | _ <;>
        exact ⟨fun _ => by linarith, fun h _ => (Bool.false_ne_true h.symm).elim, fun _ h => (Bool.false_ne_true h.symm).elim⟩

private theorem twin_automaton_span_strong {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∀ (ds : List ℕ) (st : Bool), ValidTwinAutomatonPath p st ds →
      (ds.length / 2) * p + (ds.length % 2) * (match st with | true => twinArcB p | false => twinArcA p) ≤ ds.sum
  | [], _, _ => by simp
  | d :: ds, st, ⟨hd, st', hstep, hrest⟩ => by
    have ih := twin_automaton_span_strong hp hp5 ds st' hrest
    have hsb := twin_automaton_single_step_bound hp hp5 hd hstep; have hlaws := twin_arc_spans_exact_laws hp hp5
    have hsum_ab := hlaws.2.1; have hb_lt := hlaws.2.2.2.2.1; have ha_lt := hlaws.2.2.2.1
    simp only [List.length_cons, List.sum_cons]; set L := ds.length; have hdivL := Nat.div_add_mod L 2
    rcases Nat.mod_two_eq_zero_or_one L with hL0 | hL1
    · have hL_eq : L = 2 * (L / 2) := by linarith
      rw [hL0, zero_mul, add_zero] at ih
      rw [show (L + 1) / 2 = L / 2 by rw [hL_eq, Nat.mul_add_div (by norm_num : 0 < 2)]; norm_num,
        show (L + 1) % 2 = 1 by rw [hL_eq, Nat.mul_add_mod], one_mul]
      cases st <;> cases st' <;> dsimp only at ih ⊢ <;> first | (have := hsb.1 rfl; linarith) | (have := hsb.2.1 rfl rfl; linarith) | (have := hsb.2.2 rfl rfl; linarith)
    · rw [hL1, one_mul] at ih
      rw [show (L + 1) / 2 = L / 2 + 1 by rw [show L + 1 = 2 * (L / 2 + 1) + 0 by linarith, Nat.mul_add_div (by norm_num : 0 < 2)],
        show (L + 1) % 2 = 0 by rw [show L + 1 = 2 * (L / 2 + 1) + 0 by linarith, Nat.mul_add_mod], zero_mul, add_zero]
      cases st <;> cases st' <;> dsimp only at ih ⊢ <;> first | (have := hsb.1 rfl; linarith) | (have := hsb.2.1 rfl rfl; linarith) | (have := hsb.2.2 rfl rfl; linarith)

/-- **Exact Order-`c` Two-State Automaton Interior Span Bound (`S_int(c)`):** -/
theorem twin_automaton_interior_span_lower_bound {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (st : Bool) (ds : List ℕ) (hpath : ValidTwinAutomatonPath p st ds) :
    let c := ds.length + 1
    ((c - 1) / 2) * p + ((c - 1) % 2) * twinArcA p ≤ ds.sum := by
  dsimp only; rw [Nat.add_sub_cancel]
  have hstrong := twin_automaton_span_strong hp hp5 ds st hpath
  have hab := le_of_lt (twin_arc_spans_exact_laws hp hp5).2.2.2.1
  cases st <;> dsimp only at hstrong
  · exact hstrong
  · have := Nat.mul_le_mul_left (ds.length % 2) hab; linarith

def twinStrikeSet (p : ℕ) : Finset ℕ := {twinShiftM p, p - twinShiftM p}
def leftMergeStrikeSet (p d_prev : ℕ) : Finset ℕ := ((twinStrikeSet p).image (fun h => (h + d_prev) % p)) \ twinStrikeSet p
def rightMergeStrikeSet (p d_curr : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun r => r ∉ twinStrikeSet p ∧ (r + d_curr) % p ∈ twinStrikeSet p)

/-- **Pointwise `#163` Mutual Exclusion Below `a_p` (`L_j ∩ R_j = ∅`):** -/
theorem pointwise_163_mutual_exclusion_disjoint {p d_prev d_curr : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hd1 : 0 < d_prev) (hd2 : 0 < d_curr) (hsum : d_prev + d_curr < twinArcA p) :
    Disjoint (leftMergeStrikeSet p d_prev) (rightMergeStrikeSet p d_curr) ∧
    leftMergeStrikeSet p d_prev ∩ rightMergeStrikeSet p d_curr = ∅ := by
  have hdisj : Disjoint (leftMergeStrikeSet p d_prev) (rightMergeStrikeSet p d_curr) := by
    rw [Finset.disjoint_left]; intro r hL hR
    obtain ⟨h1, hh1, hr_eq⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hL).1
    have hh2 : (r + d_curr) % p ∈ twinStrikeSet p := (Finset.mem_filter.mp hR).2.2
    have hcomb : (h1 + (d_prev + d_curr)) % p = (r + d_curr) % p := by
      rw [← Nat.add_assoc, Nat.add_mod (h1 + d_prev) d_curr p, hr_eq, Nat.add_mod r (d_curr % p) p, Nat.mod_mod, ← Nat.add_mod]
    have hst : ∀ x ∈ twinStrikeSet p, ∃ st : Bool, x = twinStrikeResidue p st := fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, Finset.mem_singleton.mp h⟩)
    obtain ⟨st1, hst1⟩ := hst h1 hh1; obtain ⟨st2, hst2⟩ := hst _ hh2; rw [hst1, hst2] at hcomb
    have hsb := twin_automaton_single_step_bound hp hp5 (by linarith) hcomb; have hlaws := twin_arc_spans_exact_laws hp hp5
    have ha_lt_b := hlaws.2.2.2.1; have hb_lt_p := hlaws.2.2.2.2.1
    cases st1 <;> cases st2 <;> first | (have := hsb.1 rfl; linarith) | (have := hsb.2.1 rfl rfl; linarith) | (have := hsb.2.2 rfl rfl; linarith)
  exact ⟨hdisj, Finset.disjoint_iff_inter_eq_empty.mp hdisj⟩

-- SECTION 4: MOD-5 HARD-CORE EXCLUSION & MOD-210 MULTI-ORDER ARC EXTINCTION

def mod5Open (k : ℕ) : Prop := k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3
def mod7Open (k : ℕ) : Prop := k % 7 = 0 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨ k % 7 = 4 ∨ k % 7 = 5

/-- **Unconditional Mod-5 Hard-Core Gap Exclusion (`P_n(1, 1) = P_n(1, 3) = P_n(3, 1) = 0`):** -/
theorem mod5_hard_core_gap_exclusion :
    (∀ k : ℕ, 1 ≤ k → (¬ TwinWaveFunctions.WaveObstructsSlot 5 k ↔ mod5Open k)) ∧
    (∀ k : ℕ, ¬ (mod5Open k ∧ mod5Open (k + 1) ∧ mod5Open (k + 2))) ∧
    (∀ k : ℕ, ¬ (mod5Open k ∧ mod5Open (k + 1) ∧ mod5Open (k + 4))) ∧
    (∀ k : ℕ, ¬ (mod5Open k ∧ mod5Open (k + 3) ∧ mod5Open (k + 4))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have h5 := (twin_arc_spans_exact_laws (by norm_num : Nat.Prime 5) (by norm_num)).2.2.2.2.2.2.2.2 k hk
    have hm5 : twinShiftM 5 = 1 := by unfold twinShiftM; norm_num
    rw [h5, hm5]; unfold mod5Open; have hr := Nat.mod_lt k (by norm_num : 0 < 5); generalize k % 5 = r at hr; interval_cases r <;> norm_num
  · intro k ⟨h0, h1, h2⟩; unfold mod5Open at h0 h1 h2; rw [Nat.add_mod k 1 5] at h1; rw [Nat.add_mod k 2 5] at h2
    have hr := Nat.mod_lt k (by norm_num : 0 < 5); generalize k % 5 = r at hr h0 h1 h2; interval_cases r <;> simp_all
  · intro k ⟨h0, h1, h4⟩; unfold mod5Open at h0 h1 h4; rw [Nat.add_mod k 1 5] at h1; rw [Nat.add_mod k 4 5] at h4
    have hr := Nat.mod_lt k (by norm_num : 0 < 5); generalize k % 5 = r at hr h0 h1 h4; interval_cases r <;> simp_all
  · intro k ⟨h0, h3, h4⟩; unfold mod5Open at h0 h3 h4; rw [Nat.add_mod k 3 5] at h3; rw [Nat.add_mod k 4 5] at h4
    have hr := Nat.mod_lt k (by norm_num : 0 < 5); generalize k % 5 = r at hr h0 h3 h4; interval_cases r <;> simp_all

def openMod5Bool (n : ℕ) : Bool := let r := n % 5; r == 0 || r == 2 || r == 3
def openMod7Bool (n : ℕ) : Bool := let r := n % 7; r == 0 || r == 2 || r == 3 || r == 4 || r == 5
def allOpenBool (f : ℕ → Bool) (s : ℕ) : List ℕ → Bool
  | [] => true
  | o :: os => f (s + o) && allOpenBool f s os
def pat5Ok (offs : List ℕ) : Bool :=
  allOpenBool openMod5Bool 0 offs || allOpenBool openMod5Bool 2 offs || allOpenBool openMod5Bool 3 offs
def pat7Ok (offs : List ℕ) : Bool :=
  allOpenBool openMod7Bool 0 offs || allOpenBool openMod7Bool 2 offs ||
  allOpenBool openMod7Bool 3 offs || allOpenBool openMod7Bool 4 offs || allOpenBool openMod7Bool 5 offs
def isPrimaryC3ExtinctMod30 (r : ℕ) : Bool := !(pat5Ok [twinArcA r, r] || pat5Ok [twinArcB r, r])
def isPrimaryC4ExtinctMod210 (r : ℕ) : Bool :=
  !((pat5Ok [twinArcA r, r, r + twinArcA r] && pat7Ok [twinArcA r, r, r + twinArcA r]) ||
    (pat5Ok [twinArcB r, r, r + twinArcB r] && pat7Ok [twinArcB r, r, r + twinArcB r]))
def isPrimaryC5ExtinctMod210 (r : ℕ) : Bool :=
  !((pat5Ok [twinArcA r, r, r + twinArcA r, 2 * r] && pat7Ok [twinArcA r, r, r + twinArcA r, 2 * r]) ||
    (pat5Ok [twinArcB r, r, r + twinArcB r, 2 * r] && pat7Ok [twinArcB r, r, r + twinArcB r, 2 * r]))

private theorem add_mod_eq_of_mod_eq {m a a' b b' : ℕ} (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by rw [Nat.add_mod a b m, ha, hb, ← Nat.add_mod]

private theorem open5_shift {k o o' : ℕ} (ho : o % 5 = o' % 5) (h : mod5Open (k + o)) :
    openMod5Bool (k % 5 + o') = true := by
  have hb : openMod5Bool (k + o) = true := by unfold openMod5Bool mod5Open at *; rcases h with h | h | h <;> rw [h] <;> rfl
  have hc := add_mod_eq_of_mod_eq (Nat.mod_mod k 5).symm ho; unfold openMod5Bool at hb ⊢; rwa [← hc]

private theorem open7_shift {k o o' : ℕ} (ho : o % 7 = o' % 7) (h : mod7Open (k + o)) :
    openMod7Bool (k % 7 + o') = true := by
  have hb : openMod7Bool (k + o) = true := by unfold openMod7Bool mod7Open at *; rcases h with h | h | h | h | h <;> rw [h] <;> rfl
  have hc := add_mod_eq_of_mod_eq (Nat.mod_mod k 7).symm ho; unfold openMod7Bool at hb ⊢; rwa [← hc]

private theorem twinArcA_twinArcB_mod_invariance {p : ℕ} (h6 : p % 6 = 1 ∨ p % 6 = 5) :
    twinArcA p % 5 = twinArcA (p % 30) % 5 ∧ twinArcB p % 5 = twinArcB (p % 30) % 5 ∧
    twinArcA p % 5 = twinArcA (p % 210) % 5 ∧ twinArcB p % 5 = twinArcB (p % 210) % 5 ∧
    twinArcA p % 7 = twinArcA (p % 210) % 7 ∧ twinArcB p % 7 = twinArcB (p % 210) % 7 := by
  have hstep : ∀ (M k3 : ℕ), M = 3 * k3 → 6 ∣ M →
      twinArcA p = twinArcA (p % M) + k3 * (p / M) ∧ twinArcB p = twinArcB (p % M) + (2 * k3) * (p / M) := by
    intro M k3 hM ⟨m6, hm6⟩
    set r := p % M; set q := p / M; have hp_eq : p = r + M * q := (Nat.mod_add_div p M).symm
    have hr6 : r % 6 = p % 6 := by rw [hp_eq, hm6, show r + 6 * m6 * q = r + (m6 * q) * 6 by ring, Nat.add_mul_mod_self_right]
    have hdiv3 : ∀ x : ℕ, (x + M * q) / 3 = x / 3 + k3 * q := fun x => by
      rw [hM, show x + 3 * k3 * q = x + 3 * (k3 * q) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
    have ha_le : twinArcA r ≤ r := by
      unfold twinArcA; split_ifs with h1
      · exact le_trans (Nat.div_le_self (r - 1) 3) (Nat.sub_le r 1)
      · rcases r with _ | _ | r'
        · norm_num
        · norm_num
        · have := Nat.mul_div_le (r' + 1 + 1 + 1) 3; linarith
    have hMq : M * q = 3 * k3 * q := by rw [hM]
    rcases h6 with h61 | h65
    · have hp3 : p % 3 = 1 := by have := Nat.div_add_mod p 6; rw [show p = 3 * (2 * (p / 6)) + 1 by linarith, Nat.mul_add_mod]
      have hr3 : r % 3 = 1 := by have := Nat.div_add_mod r 6; rw [show r = 3 * (2 * (r / 6)) + 1 by linarith, Nat.mul_add_mod]
      have hr1 : 1 ≤ r := by by_contra hr0; have hz := Nat.eq_zero_of_not_pos hr0; rw [hz] at hr3; norm_num at hr3
      have ha_eq : twinArcA p = twinArcA r + k3 * q := by
        unfold twinArcA; simp only [hp3, hr3, ↓reduceIte]; rw [hp_eq, Nat.sub_add_comm hr1, hdiv3]
      exact ⟨ha_eq, by unfold twinArcB; exact Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel ha_le])⟩
    · have hp3 : p % 3 = 2 := by have := Nat.div_add_mod p 6; rw [show p = 3 * (2 * (p / 6) + 1) + 2 by linarith, Nat.mul_add_mod]
      have hr3 : r % 3 = 2 := by have := Nat.div_add_mod r 6; rw [show r = 3 * (2 * (r / 6) + 1) + 2 by linarith, Nat.mul_add_mod]
      have ha_eq : twinArcA p = twinArcA r + k3 * q := by
        unfold twinArcA; simp only [hp3, hr3, OfNat.ofNat_ne_one, ↓reduceIte]; rw [hp_eq, show r + M * q + 1 = (r + 1) + M * q by ring, hdiv3]
      exact ⟨ha_eq, by unfold twinArcB; exact Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel ha_le])⟩
  have hmd : ∀ a b k q d : ℕ, d ∣ k → a = b + k * q → a % d = b % d := fun a b k q d ⟨c, hc⟩ h => by
    rw [h, hc, show b + d * c * q = b + (c * q) * d by ring, Nat.add_mul_mod_self_right]
  obtain ⟨ha30, hb30⟩ := hstep 30 10 (by norm_num) ⟨5, by norm_num⟩
  obtain ⟨ha210, hb210⟩ := hstep 210 70 (by norm_num) ⟨35, by norm_num⟩
  exact ⟨hmd _ _ _ _ 5 ⟨2, by norm_num⟩ ha30, hmd _ _ _ _ 5 ⟨4, by norm_num⟩ hb30, hmd _ _ _ _ 5 ⟨14, by norm_num⟩ ha210,
    hmd _ _ _ _ 5 ⟨28, by norm_num⟩ hb210, hmd _ _ _ _ 7 ⟨10, by norm_num⟩ ha210, hmd _ _ _ _ 7 ⟨20, by norm_num⟩ hb210⟩
/-- **Exact Mod-30 & Mod-210 Multi-Order Primary Arc Extinction Theorem:** -/
theorem mod30_and_mod210_multiorder_arc_extinction :
    ((List.range 30).filter (fun r => Nat.gcd r 30 == 1)).length = 8 ∧
    ((List.range 30).filter (fun r => Nat.gcd r 30 == 1 && isPrimaryC3ExtinctMod30 r)) = [11, 13, 17, 19] ∧
    ((List.range 210).filter (fun r => Nat.gcd r 210 == 1)).length = 48 ∧
    ((List.range 210).filter (fun r => Nat.gcd r 210 == 1 && isPrimaryC3ExtinctMod30 r)).length = 24 ∧
    ((List.range 210).filter (fun r => Nat.gcd r 210 == 1 && isPrimaryC4ExtinctMod210 r)).length = 28 ∧
    ((List.range 210).filter (fun r => Nat.gcd r 210 == 1 && isPrimaryC5ExtinctMod210 r)).length = 42 ∧
    (∀ p k : ℕ, Nat.Prime p → 5 ≤ p → isPrimaryC3ExtinctMod30 (p % 30) = true →
      ¬ (mod5Open k ∧ mod5Open (k + twinArcA p) ∧ mod5Open (k + p)) ∧
      ¬ (mod5Open k ∧ mod5Open (k + twinArcB p) ∧ mod5Open (k + p))) ∧
    (∀ p k : ℕ, Nat.Prime p → 5 ≤ p → isPrimaryC4ExtinctMod210 (p % 210) = true →
      ¬ ((mod5Open k ∧ mod5Open (k + twinArcA p) ∧ mod5Open (k + p) ∧ mod5Open (k + (p + twinArcA p))) ∧
         (mod7Open k ∧ mod7Open (k + twinArcA p) ∧ mod7Open (k + p) ∧ mod7Open (k + (p + twinArcA p)))) ∧
      ¬ ((mod5Open k ∧ mod5Open (k + twinArcB p) ∧ mod5Open (k + p) ∧ mod5Open (k + (p + twinArcB p))) ∧
         (mod7Open k ∧ mod7Open (k + twinArcB p) ∧ mod7Open (k + p) ∧ mod7Open (k + (p + twinArcB p))))) ∧
    (∀ p k : ℕ, Nat.Prime p → 5 ≤ p → isPrimaryC5ExtinctMod210 (p % 210) = true →
      ¬ ((mod5Open k ∧ mod5Open (k + twinArcA p) ∧ mod5Open (k + p) ∧ mod5Open (k + (p + twinArcA p)) ∧ mod5Open (k + 2 * p)) ∧
         (mod7Open k ∧ mod7Open (k + twinArcA p) ∧ mod7Open (k + p) ∧ mod7Open (k + (p + twinArcA p)) ∧ mod7Open (k + 2 * p))) ∧
      ¬ ((mod5Open k ∧ mod5Open (k + twinArcB p) ∧ mod5Open (k + p) ∧ mod5Open (k + (p + twinArcB p)) ∧ mod5Open (k + 2 * p)) ∧
         (mod7Open k ∧ mod7Open (k + twinArcB p) ∧ mod7Open (k + p) ∧ mod7Open (k + (p + twinArcB p)) ∧ mod7Open (k + 2 * p)))) := by
  have hmod_sub : ∀ p M d : ℕ, d ∣ M → p % d = (p % M) % d := fun p M d hd =>
    (Nat.mod_mod_of_dvd p hd).symm
  have hpat5 : ∀ (k : ℕ) (offs : List ℕ), mod5Open k → allOpenBool openMod5Bool (k % 5) offs = true →
      pat5Ok offs = true := fun k offs hk hall => by unfold pat5Ok; rcases hk with h | h | h <;> rw [h] at hall <;> simp [hall]
  have hpat7 : ∀ (k : ℕ) (offs : List ℕ), mod7Open k → allOpenBool openMod7Bool (k % 7) offs = true →
      pat7Ok offs = true := fun k offs hk hall => by unfold pat7Ok; rcases hk with h | h | h | h | h <;> rw [h] at hall <;> simp [hall]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p k hp hp5 hext => ?_, fun p k hp hp5 hext => ?_, fun p k hp hp5 hext => ?_⟩
  · have hinv := twinArcA_twinArcB_mod_invariance (prime_ge_five_mod_six hp hp5); have hp5m := hmod_sub p 30 5 ⟨6, by norm_num⟩
    unfold isPrimaryC3ExtinctMod30 at hext
    refine ⟨fun ⟨h0, h1, h2⟩ => ?_, fun ⟨h0, h1, h2⟩ => ?_⟩
    · have ht := hpat5 k [twinArcA (p % 30), p % 30] h0 (by simp [allOpenBool, open5_shift hinv.1 h1, open5_shift hp5m h2]); rw [ht] at hext; cases hext
    · have ht := hpat5 k [twinArcB (p % 30), p % 30] h0 (by simp [allOpenBool, open5_shift hinv.2.1 h1, open5_shift hp5m h2]); rw [ht] at hext; simp at hext
  · have hinv := twinArcA_twinArcB_mod_invariance (prime_ge_five_mod_six hp hp5)
    have hp5m := hmod_sub p 210 5 ⟨42, by norm_num⟩; have hp7m := hmod_sub p 210 7 ⟨30, by norm_num⟩
    unfold isPrimaryC4ExtinctMod210 at hext
    refine ⟨fun ⟨⟨h50, h51, h52, h53⟩, ⟨h70, h71, h72, h73⟩⟩ => ?_, fun ⟨⟨h50, h51, h52, h53⟩, ⟨h70, h71, h72, h73⟩⟩ => ?_⟩
    · have ht5 := hpat5 k [twinArcA (p % 210), p % 210, p % 210 + twinArcA (p % 210)] h50 (by simp [allOpenBool, open5_shift hinv.2.2.1 h51, open5_shift hp5m h52, open5_shift (add_mod_eq_of_mod_eq hp5m hinv.2.2.1) h53])
      have ht7 := hpat7 k [twinArcA (p % 210), p % 210, p % 210 + twinArcA (p % 210)] h70 (by simp [allOpenBool, open7_shift hinv.2.2.2.2.1 h71, open7_shift hp7m h72, open7_shift (add_mod_eq_of_mod_eq hp7m hinv.2.2.2.2.1) h73])
      rw [ht5, ht7] at hext; cases hext
    · have ht5 := hpat5 k [twinArcB (p % 210), p % 210, p % 210 + twinArcB (p % 210)] h50 (by simp [allOpenBool, open5_shift hinv.2.2.2.1 h51, open5_shift hp5m h52, open5_shift (add_mod_eq_of_mod_eq hp5m hinv.2.2.2.1) h53])
      have ht7 := hpat7 k [twinArcB (p % 210), p % 210, p % 210 + twinArcB (p % 210)] h70 (by simp [allOpenBool, open7_shift hinv.2.2.2.2.2 h71, open7_shift hp7m h72, open7_shift (add_mod_eq_of_mod_eq hp7m hinv.2.2.2.2.2) h73])
      rw [ht5, ht7] at hext; simp at hext
  · have hinv := twinArcA_twinArcB_mod_invariance (prime_ge_five_mod_six hp hp5)
    have hp5m := hmod_sub p 210 5 ⟨42, by norm_num⟩; have hp7m := hmod_sub p 210 7 ⟨30, by norm_num⟩
    have h2p5 : (2 * p) % 5 = (2 * (p % 210)) % 5 := by rw [show 2 * p = p + p by ring, show 2 * (p % 210) = p % 210 + p % 210 by ring]; exact add_mod_eq_of_mod_eq hp5m hp5m
    have h2p7 : (2 * p) % 7 = (2 * (p % 210)) % 7 := by rw [show 2 * p = p + p by ring, show 2 * (p % 210) = p % 210 + p % 210 by ring]; exact add_mod_eq_of_mod_eq hp7m hp7m
    unfold isPrimaryC5ExtinctMod210 at hext
    refine ⟨fun ⟨⟨h50, h51, h52, h53, h54⟩, ⟨h70, h71, h72, h73, h74⟩⟩ => ?_, fun ⟨⟨h50, h51, h52, h53, h54⟩, ⟨h70, h71, h72, h73, h74⟩⟩ => ?_⟩
    · have ht5 := hpat5 k [twinArcA (p % 210), p % 210, p % 210 + twinArcA (p % 210), 2 * (p % 210)] h50 (by simp [allOpenBool, open5_shift hinv.2.2.1 h51, open5_shift hp5m h52, open5_shift (add_mod_eq_of_mod_eq hp5m hinv.2.2.1) h53, open5_shift h2p5 h54])
      have ht7 := hpat7 k [twinArcA (p % 210), p % 210, p % 210 + twinArcA (p % 210), 2 * (p % 210)] h70 (by simp [allOpenBool, open7_shift hinv.2.2.2.2.1 h71, open7_shift hp7m h72, open7_shift (add_mod_eq_of_mod_eq hp7m hinv.2.2.2.2.1) h73, open7_shift h2p7 h74])
      rw [ht5, ht7] at hext; cases hext
    · have ht5 := hpat5 k [twinArcB (p % 210), p % 210, p % 210 + twinArcB (p % 210), 2 * (p % 210)] h50 (by simp [allOpenBool, open5_shift hinv.2.2.2.1 h51, open5_shift hp5m h52, open5_shift (add_mod_eq_of_mod_eq hp5m hinv.2.2.2.1) h53, open5_shift h2p5 h54])
      have ht7 := hpat7 k [twinArcB (p % 210), p % 210, p % 210 + twinArcB (p % 210), 2 * (p % 210)] h70 (by simp [allOpenBool, open7_shift hinv.2.2.2.2.2 h71, open7_shift hp7m h72, open7_shift (add_mod_eq_of_mod_eq hp7m hinv.2.2.2.2.2) h73, open7_shift h2p7 h74])
      rw [ht5, ht7] at hext; simp at hext

-- SECTION 5: SECONDARY MOD-3 TWIN-RAIL RING PACKING DUALITY COROLLARY (v3.23)

/-- **Mod-3 Twin-Rail Ring Packing Duality (`v3.23`):**
    For `x + d^2 = c^2` (`x = c^2 - d^2`): `x ≡ 5 mod 6 → 3 ∣ c ∧ ¬ 3 ∣ d ∧ d ≠ 0` (zero squares),
    while `x ≡ 1 mod 6 → ¬ 3 ∣ c ∧ 3 ∣ d`; specialized to odd semiprimes `x = u * v`. -/
theorem mod3_twin_rail_ring_packing_duality :
    (∀ x c d : ℕ, x + d ^ 2 = c ^ 2 → x % 6 = 5 → 3 ∣ c ∧ ¬ (3 ∣ d) ∧ d ≠ 0) ∧
    (∀ x c d : ℕ, x + d ^ 2 = c ^ 2 → x % 6 = 1 → ¬ (3 ∣ c) ∧ 3 ∣ d) ∧
    (∀ u v : ℕ, u ≤ v → u % 2 = 1 → v % 2 = 1 →
      let c := (u + v) / 2; let d := (v - u) / 2
      u * v + d ^ 2 = c ^ 2 ∧ (c + d) % 2 = 1 ∧
      ((u * v) % 6 = 5 → 3 ∣ c ∧ ¬ (3 ∣ d) ∧ u < v) ∧ ((u * v) % 6 = 1 → ¬ (3 ∣ c) ∧ 3 ∣ d)) := by
  have hmod3 : ∀ x c d : ℕ, x + d ^ 2 = c ^ 2 → (x % 3 + (d % 3) ^ 2 % 3) % 3 = (c % 3) ^ 2 % 3 := fun x c d heq => by
    have h1 : (x + d ^ 2) % 3 = c ^ 2 % 3 := congrArg (· % 3) heq
    rwa [Nat.add_mod, pow_two d, Nat.mul_mod d d 3, ← pow_two (d % 3), pow_two c, Nat.mul_mod c c 3, ← pow_two (c % 3)] at h1
  have hrail5 : ∀ x c d : ℕ, x + d ^ 2 = c ^ 2 → x % 6 = 5 → 3 ∣ c ∧ ¬ (3 ∣ d) ∧ d ≠ 0 := by
    intro x c d heq hx6
    have hx3 : x % 3 = 2 := by have := Nat.div_add_mod x 6; rw [show x = 3 * (2 * (x / 6) + 1) + 2 by linarith, Nat.mul_add_mod]
    have hm := hmod3 x c d heq; rw [hx3] at hm
    have hrc := Nat.mod_lt c (by norm_num : 0 < 3); have hrd := Nat.mod_lt d (by norm_num : 0 < 3)
    generalize hrc_eq : c % 3 = rc at hm hrc; generalize hrd_eq : d % 3 = rd at hm hrd
    interval_cases rc <;> interval_cases rd <;> norm_num at hm
    · exact ⟨Nat.dvd_of_mod_eq_zero hrc_eq, fun hd => by have := Nat.mod_eq_zero_of_dvd hd; linarith, fun hd0 => by rw [hd0] at hrd_eq; norm_num at hrd_eq⟩
    · exact ⟨Nat.dvd_of_mod_eq_zero hrc_eq, fun hd => by have := Nat.mod_eq_zero_of_dvd hd; linarith, fun hd0 => by rw [hd0] at hrd_eq; norm_num at hrd_eq⟩
  have hrail1 : ∀ x c d : ℕ, x + d ^ 2 = c ^ 2 → x % 6 = 1 → ¬ (3 ∣ c) ∧ 3 ∣ d := by
    intro x c d heq hx6
    have hx3 : x % 3 = 1 := by have := Nat.div_add_mod x 6; rw [show x = 3 * (2 * (x / 6)) + 1 by linarith, Nat.mul_add_mod]
    have hm := hmod3 x c d heq; rw [hx3] at hm
    have hrc := Nat.mod_lt c (by norm_num : 0 < 3); have hrd := Nat.mod_lt d (by norm_num : 0 < 3)
    generalize hrc_eq : c % 3 = rc at hm hrc; generalize hrd_eq : d % 3 = rd at hm hrd
    interval_cases rc <;> interval_cases rd <;> norm_num at hm
    · exact ⟨fun hc => by have := Nat.mod_eq_zero_of_dvd hc; linarith, Nat.dvd_of_mod_eq_zero hrd_eq⟩
    · exact ⟨fun hc => by have := Nat.mod_eq_zero_of_dvd hc; linarith, Nat.dvd_of_mod_eq_zero hrd_eq⟩
  refine ⟨hrail5, hrail1, fun u v huv hu hv => ?_⟩
  dsimp only
  have hu2 : u = 2 * (u / 2) + 1 := by linarith [Nat.div_add_mod u 2]
  have hv2 : v = 2 * (v / 2) + 1 := by linarith [Nat.div_add_mod v 2]
  have hqle : u / 2 ≤ v / 2 := by linarith
  have hc_eq : (u + v) / 2 = u / 2 + v / 2 + 1 := by rw [show u + v = 2 * (u / 2 + v / 2 + 1) + 0 by linarith, Nat.mul_add_div (by norm_num : 0 < 2)]
  have hd_eq : (v - u) / 2 = v / 2 - u / 2 := by
    rw [Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hqle] : v = 2 * (v / 2 - u / 2) + 0 + u), Nat.mul_add_div (by norm_num : 0 < 2)]; norm_num
  have hsq : u * v + ((v - u) / 2) ^ 2 = ((u + v) / 2) ^ 2 := by rw [hc_eq, hd_eq]; have := Nat.sub_add_cancel hqle; nlinarith
  have hpar : ((u + v) / 2 + (v - u) / 2) % 2 = 1 := by rw [hc_eq, hd_eq, show u / 2 + v / 2 + 1 + (v / 2 - u / 2) = v by linarith [Nat.sub_add_cancel hqle]]; exact hv
  refine ⟨hsq, hpar, fun h5 => ?_, fun h1 => hrail1 (u * v) _ _ hsq h1⟩
  obtain ⟨hc3, hd3, hd0⟩ := hrail5 (u * v) _ _ hsq h5
  exact ⟨hc3, hd3, (eq_or_lt_of_le huv).elim (fun h => by rw [h, Nat.sub_self, Nat.zero_div] at hd0; exact (hd0 rfl).elim) id⟩

end
end ExactFlickerTheorem.TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
