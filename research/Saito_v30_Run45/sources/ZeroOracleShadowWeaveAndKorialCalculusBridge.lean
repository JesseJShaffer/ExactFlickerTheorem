module

public import Goldbach.Research.PairedContinuation.ExactFlickerInfinitePnPlusOneClosure
public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import Goldbach.Research.PairedContinuation.OMCPureRatchetCore
public import Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse (factorialLighthouse)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactFlickerInfinitePnPlusOneClosure (wave0_causal_lpf_closure_below_sq exactFlicker_closed_to_infinity)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (multilinear_corner_swap_nat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore (lpfOwnerSlice)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37 (dvd_sub_of_le)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (exactSpeciesOf)
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge (exactSpeciesOf_eq_PA_iff_prime)

/-!
# Zero-Oracle Shadow Weave, Newtonian `Δ^k`, K-orial Calculus & Mod-12 Non-Obstruction (`L1`)
Pure discrete `ℕ`/`ℤ` (`LAW-4` & `LAW-5` clean: zero real/complex imports, deterministic).
-/

-- Section 1: Single-Arm `W/2 < q ≤ W` Zero-Closure on `[W, W²/4)` (`R11-POS-GB2`)
theorem singleArm_quarterSq_lpf_bounds {W y : ℕ} (hy2 : 2 ≤ y) (hy_lt : 4 * y < W * W)
    (hy_comp : ¬ Nat.Prime y) :
    2 * y.minFac < W ∧ y.minFac ≤ W / 2 ∧ (W % 2 = 0 → y.minFac < W / 2) ∧
    ∀ q : ℕ, W / 2 < q → q ≤ W → y.minFac ≠ q := by
  have hy0 : 0 < y := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hy2
  have h4_lt : 4 * (y.minFac * y.minFac) < W * W := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 4 (by simpa [sq] using Nat.minFac_sq_le_self hy0 hy_comp)) hy_lt
  have h2_lt : 2 * y.minFac < W := by
    by_contra hge
    have hW := Nat.le_of_not_lt hge
    exact Nat.not_lt_of_ge (by calc W * W ≤ (2 * y.minFac) * (2 * y.minFac) := Nat.mul_le_mul hW hW
      _ = 4 * (y.minFac * y.minFac) := by ring) h4_lt
  have hle_half : y.minFac ≤ W / 2 :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr (by rw [mul_comm]; exact Nat.le_of_lt h2_lt)
  have heven : W % 2 = 0 → y.minFac < W / 2 := fun hmod => by
    have hdm : 2 * (W / 2) = W := by have h := Nat.div_add_mod W 2; rw [hmod, Nat.add_zero] at h; exact h
    by_contra hge
    exact Nat.not_lt_of_ge (by rw [← hdm]; exact Nat.mul_le_mul_left 2 (Nat.le_of_not_lt hge)) h2_lt
  exact ⟨h2_lt, hle_half, heven, fun q hq _ heq => Nat.not_lt_of_ge hle_half (heq ▸ hq)⟩

theorem singleArm_quarterSq_zero_lpf_closure {W y : ℕ} (hW : 2 ≤ W) (hyW : W ≤ y)
    (hy_lt : 4 * y < W * W) (hy_comp : ¬ Nat.Prime y) :
    2 * y.minFac < W ∧ y.minFac ≤ W / 2 ∧ (W % 2 = 0 → y.minFac < W / 2) ∧
    ∀ q : ℕ, W / 2 < q → q ≤ W → y.minFac ≠ q :=
  singleArm_quarterSq_lpf_bounds (Nat.le_trans hW hyW) hy_lt hy_comp

theorem singleArm_quarterSq_lpfOwnerSlice_empty {E W : ℕ} {W_win : Finset ℕ}
    (hwin : ∀ a ∈ W_win, 2 ≤ E - a ∧ 4 * (E - a) < W * W) {q : ℕ} (hq : W / 2 < q) :
    lpfOwnerSlice E W_win q = ∅ ∧ (lpfOwnerSlice E W_win q).card = 0 := by
  have hemp : lpfOwnerSlice E W_win q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
    obtain ⟨ha_miss, hmin⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha_win, _, hnp⟩ := Finset.mem_filter.mp ha_miss
    exact Nat.not_lt_of_ge (singleArm_quarterSq_lpf_bounds (hwin a ha_win).1
      (hwin a ha_win).2 hnp).2.1 (hmin ▸ hq)
  exact ⟨hemp, by rw [hemp, Finset.card_empty]⟩

-- Section 2: Zero-Oracle Wave-0 Prime Builder Soundness (`R11-POS-GB1`)
def b_pulse_z (x q : ℕ) : ℤ := (x : ℤ) / (q : ℤ) - ((x : ℤ) - 1) / (q : ℤ)

private theorem b_pulse_z_of_dvd {x q : ℕ} (hx : 1 ≤ x) (hq : 1 ≤ q) (hdvd : q ∣ x) :
    b_pulse_z x q = 1 := by
  rcases hdvd with ⟨k, rfl⟩; rcases k with _ | k'
  · rw [mul_zero] at hx; linarith
  · have hx_sub : (q * (k' + 1) : ℕ) - 1 = (q - 1) + k' * q := by
      apply Nat.sub_eq_of_eq_add
      have hqk : q * (k' + 1) = q + k' * q := by ring
      have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq; linarith
    have h1 : (q * (k' + 1)) / q = k' + 1 := Nat.mul_div_right (k' + 1) hq
    have h2 : (q * (k' + 1) - 1) / q = k' := by
      rw [hx_sub, Nat.add_mul_div_right _ _ hq,
        Nat.div_eq_zero_iff.mpr (Or.inr (Nat.sub_lt hq Nat.zero_lt_one)), zero_add]
    have hx_sub_z : ((q * (k' + 1) - 1 : ℕ) : ℤ) = ((q * (k' + 1) : ℕ) : ℤ) - 1 := by
      simpa only [Nat.cast_one] using Int.ofNat_sub hx
    unfold b_pulse_z; rw [← hx_sub_z, ← Int.natCast_ediv, ← Int.natCast_ediv, h1, h2]; push_cast; ring

private theorem b_pulse_z_of_not_dvd {x q : ℕ} (hx : 1 ≤ x) (hq : 1 ≤ q) (hndvd : ¬ q ∣ x) :
    b_pulse_z x q = 0 := by
  have hmod_pos : 1 ≤ x % q := Nat.pos_of_ne_zero fun hz => hndvd (Nat.dvd_of_mod_eq_zero hz)
  have hdm : q * (x / q) + x % q = x := Nat.div_add_mod x q
  have hx_sub : x - 1 = (x % q - 1) + (x / q) * q := by
    apply Nat.sub_eq_of_eq_add; have hsub : x % q - 1 + 1 = x % q := Nat.sub_add_cancel hmod_pos
    linarith [mul_comm (x / q) q]
  have h2 : (x - 1) / q = x / q := by
    rw [hx_sub, Nat.add_mul_div_right _ _ hq,
      Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt x hq))), zero_add]
  have hx_sub_z : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by
    simpa only [Nat.cast_one] using Int.ofNat_sub hx
  unfold b_pulse_z; rw [← hx_sub_z, ← Int.natCast_ediv, ← Int.natCast_ediv, h2, sub_self]

theorem b_pulse_z_eq_one_iff_dvd {x q : ℕ} (hx : 1 ≤ x) (hq : 1 ≤ q) :
    b_pulse_z x q = 1 ↔ q ∣ x := by
  by_cases hdvd : q ∣ x
  · rw [b_pulse_z_of_dvd hx hq hdvd]; exact ⟨fun _ => hdvd, fun _ => rfl⟩
  · rw [b_pulse_z_of_not_dvd hx hq hdvd]; exact ⟨fun h => absurd h (by norm_num), fun h => absurd h hdvd⟩

theorem b_pulse_z_eq_zero_iff_not_dvd {x q : ℕ} (hx : 1 ≤ x) (hq : 1 ≤ q) :
    b_pulse_z x q = 0 ↔ ¬ q ∣ x := by
  by_cases hdvd : q ∣ x
  · rw [b_pulse_z_of_dvd hx hq hdvd]; exact ⟨fun h => absurd h (by norm_num), fun h => absurd hdvd h⟩
  · rw [b_pulse_z_of_not_dvd hx hq hdvd]; exact ⟨fun _ => hdvd, fun _ => rfl⟩

def wave0ZeroOraclePulsePrimes (W : ℕ) : Finset ℕ :=
  (Finset.Ico 2 (W * W)).filter
    (fun x => ((Finset.Ico 2 W).filter (fun q => q < x ∧ b_pulse_z x q ≠ 0)).card = 0)

def wave0PrimeOwnerPulseFilter (W : ℕ) : Finset ℕ :=
  (Finset.Ico 2 (W * W)).filter
    (fun x => ((Finset.Ico 2 W).filter (fun q => Nat.Prime q ∧ q < x ∧ b_pulse_z x q ≠ 0)).card = 0)

theorem mem_wave0ZeroOraclePulsePrimes_iff_prime {W x : ℕ} (hx_mem : x ∈ Finset.Ico 2 (W * W)) :
    x ∈ wave0ZeroOraclePulsePrimes W ↔ Nat.Prime x := by
  obtain ⟨hx2, hx_lt⟩ := Finset.mem_Ico.mp hx_mem
  have hx1 : 1 ≤ x := by linarith
  constructor
  · intro hfilt; by_contra hnp
    have hm : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
    have hlt_x : x.minFac < x := lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun e => hnp (e ▸ hm)
    have hemp : (Finset.Ico 2 W).filter (fun q => q < x ∧ b_pulse_z x q ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Finset.mem_filter.mp hfilt).2
    have hmem : x.minFac ∈ (Finset.Ico 2 W).filter (fun q => q < x ∧ b_pulse_z x q ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨hm.two_le, wave0_causal_lpf_closure_below_sq hx2 hx_lt hnp⟩, hlt_x,
        fun hz => (b_pulse_z_eq_zero_iff_not_dvd hx1 hm.pos).mp hz (Nat.minFac_dvd x)⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  · intro hpr
    refine Finset.mem_filter.mpr
      ⟨hx_mem, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun q hq => ?_)⟩
    obtain ⟨hq_ico, hqx, hne0⟩ := Finset.mem_filter.mp hq
    have hq2 : 2 ≤ q := (Finset.mem_Ico.mp hq_ico).1
    apply hne0
    refine (b_pulse_z_eq_zero_iff_not_dvd hx1 (by linarith)).mpr fun hdvd => ?_
    rcases hpr.eq_one_or_self_of_dvd q hdvd with hq1 | hqx_eq
    · linarith
    · exact Nat.ne_of_lt hqx hqx_eq

theorem mem_wave0PrimeOwnerPulseFilter_iff_prime {W x : ℕ} (hx_mem : x ∈ Finset.Ico 2 (W * W)) :
    x ∈ wave0PrimeOwnerPulseFilter W ↔ Nat.Prime x := by
  obtain ⟨hx2, hx_lt⟩ := Finset.mem_Ico.mp hx_mem
  have hx1 : 1 ≤ x := by linarith
  constructor
  · intro hfilt; by_contra hnp
    have hm : Nat.Prime x.minFac := Nat.minFac_prime (by linarith)
    have hlt_x : x.minFac < x := lt_of_le_of_ne (Nat.minFac_le (by linarith)) fun e => hnp (e ▸ hm)
    have hemp : (Finset.Ico 2 W).filter (fun q => Nat.Prime q ∧ q < x ∧ b_pulse_z x q ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Finset.mem_filter.mp hfilt).2
    have hmem : x.minFac ∈ (Finset.Ico 2 W).filter
        (fun q => Nat.Prime q ∧ q < x ∧ b_pulse_z x q ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨hm.two_le, wave0_causal_lpf_closure_below_sq hx2 hx_lt hnp⟩, hm, hlt_x,
        fun hz => (b_pulse_z_eq_zero_iff_not_dvd hx1 hm.pos).mp hz (Nat.minFac_dvd x)⟩
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  · intro hpr
    refine Finset.mem_filter.mpr
      ⟨hx_mem, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun q hq => ?_)⟩
    obtain ⟨_, hq_pr, hqx, hne0⟩ := Finset.mem_filter.mp hq
    apply hne0
    refine (b_pulse_z_eq_zero_iff_not_dvd hx1 hq_pr.pos).mpr fun hdvd => ?_
    rcases hpr.eq_one_or_self_of_dvd q hdvd with hq1 | hqx_eq
    · exact Nat.ne_of_gt hq_pr.one_lt hq1
    · exact Nat.ne_of_lt hqx hqx_eq

theorem wave0ZeroOraclePulsePrimes_eq_filter_prime (W : ℕ) :
    wave0ZeroOraclePulsePrimes W = (Finset.Ico 2 (W * W)).filter Nat.Prime ∧
    wave0PrimeOwnerPulseFilter W = (Finset.Ico 2 (W * W)).filter Nat.Prime ∧
    wave0ZeroOraclePulsePrimes W =
      (Finset.Ico 2 (W * W)).filter (fun x => exactSpeciesOf x = .P_A) := by
  have h1 : wave0ZeroOraclePulsePrimes W = (Finset.Ico 2 (W * W)).filter Nat.Prime := by
    ext x; exact ⟨fun hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        (mem_wave0ZeroOraclePulsePrimes_iff_prime (Finset.mem_filter.mp hx).1).mp hx⟩,
      fun hx => (mem_wave0ZeroOraclePulsePrimes_iff_prime (Finset.mem_filter.mp hx).1).mpr
        (Finset.mem_filter.mp hx).2⟩
  have h2 : wave0PrimeOwnerPulseFilter W = (Finset.Ico 2 (W * W)).filter Nat.Prime := by
    ext x; exact ⟨fun hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
        (mem_wave0PrimeOwnerPulseFilter_iff_prime (Finset.mem_filter.mp hx).1).mp hx⟩,
      fun hx => (mem_wave0PrimeOwnerPulseFilter_iff_prime (Finset.mem_filter.mp hx).1).mpr
        (Finset.mem_filter.mp hx).2⟩
  have h3 : wave0ZeroOraclePulsePrimes W =
      (Finset.Ico 2 (W * W)).filter (fun x => exactSpeciesOf x = .P_A) := by
    rw [h1]; ext x; simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨h, hp⟩ => ⟨h, (exactSpeciesOf_eq_PA_iff_prime h.1).mpr hp⟩,
      fun ⟨h, hs⟩ => ⟨h, (exactSpeciesOf_eq_PA_iff_prime h.1).mp hs⟩⟩
  exact ⟨h1, h2, h3⟩

theorem zeroOraclePulseBuilder_closed_to_infinity {x : ℕ} (hx : 2 ≤ x) :
    ∃ N : ℕ, 2 ≤ N ∧
      let W := factorialLighthouse N
      x ∈ Finset.Ico 2 (W * W) ∧
      (x ∈ wave0ZeroOraclePulsePrimes W ↔ Nat.Prime x) ∧
      (x ∈ wave0ZeroOraclePulsePrimes W ↔ exactSpeciesOf x = .P_A) := by
  obtain ⟨N, hN2, hx_ico, hsp, _⟩ := exactFlicker_closed_to_infinity hx
  refine ⟨N, hN2, ?_⟩
  dsimp only
  have hp := mem_wave0ZeroOraclePulsePrimes_iff_prime hx_ico
  exact ⟨hx_ico, hp, hp.trans hsp.symm⟩

-- ============================================================================
-- Section 3: Discrete Newtonian `Δ^k` Reconstruction & `R11-GUARD-GB1`
-- ============================================================================

def fwdDiff (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n + 1) - f n

def iterFwdDiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, n => f n
  | k + 1, f, n => fwdDiff (iterFwdDiff k f) n

theorem iterFwdDiff_succ_right (k : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    iterFwdDiff (k + 1) f n = iterFwdDiff k f (n + 1) - iterFwdDiff k f n := rfl

theorem iterFwdDiff_succ_shift (k : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    iterFwdDiff (k + 1) f n = iterFwdDiff k (fwdDiff f) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterFwdDiff_succ_right, ih (n + 1), ih n]; rfl

theorem newton_gregory_reconstruct (f : ℕ → ℤ) (n m : ℕ) :
    f (n + m) = ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℤ) * iterFwdDiff k f n := by
  induction m generalizing n with
  | zero => simp [iterFwdDiff]
  | succ m ih =>
      rw [show n + (m + 1) = (n + 1) + m by ring, ih (n + 1)]
      have hstep : ∀ k, (Nat.choose m k : ℤ) * iterFwdDiff k f (n + 1) =
          (Nat.choose m k : ℤ) * iterFwdDiff k f n + (Nat.choose m k : ℤ) * iterFwdDiff (k + 1) f n :=
        fun k => by rw [iterFwdDiff_succ_right]; ring
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun k => (Nat.choose m k : ℤ) * iterFwdDiff k f n) m,
        Finset.sum_range_succ (fun k => (Nat.choose m k : ℤ) * iterFwdDiff (k + 1) f n) m]
      have hcomb :
          (∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℤ) * iterFwdDiff (k + 1) f n) +
            (∑ k ∈ Finset.range m, (Nat.choose m k : ℤ) * iterFwdDiff (k + 1) f n) =
          ∑ k ∈ Finset.range m, (Nat.choose (m + 1) (k + 1) : ℤ) * iterFwdDiff (k + 1) f n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [Nat.choose_succ_succ m k]; push_cast; ring
      have htot :
          (∑ k ∈ Finset.range (m + 1 + 1), (Nat.choose (m + 1) k : ℤ) * iterFwdDiff k f n) =
          (∑ k ∈ Finset.range m, (Nat.choose (m + 1) (k + 1) : ℤ) * iterFwdDiff (k + 1) f n) +
            (Nat.choose (m + 1) 0 : ℤ) * iterFwdDiff 0 f n +
            (Nat.choose (m + 1) (m + 1) : ℤ) * iterFwdDiff (m + 1) f n := by
        rw [Finset.sum_range_succ,
          Finset.sum_range_succ' (fun k => (Nat.choose (m + 1) k : ℤ) * iterFwdDiff k f n) m]
      have h0 : (Nat.choose m 0 : ℤ) = (Nat.choose (m + 1) 0 : ℤ) := by
        rw [Nat.choose_zero_right, Nat.choose_zero_right]
      have hm : (Nat.choose m m : ℤ) = (Nat.choose (m + 1) (m + 1) : ℤ) := by
        rw [Nat.choose_self, Nat.choose_self]
      rw [htot, ← h0, ← hm, ← hcomb]; ring

theorem iterFwdDiff_eq_sum_binomial (f : ℕ → ℤ) (n m : ℕ) :
    iterFwdDiff m f n =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (Nat.choose m k : ℤ) * f (n + k) := by
  induction m generalizing n with
  | zero => simp [iterFwdDiff]
  | succ m ih =>
      rw [iterFwdDiff_succ_right, ih (n + 1), ih n]
      have hs1 :
          (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (Nat.choose m k : ℤ) * f (n + 1 + k)) =
          (∑ k ∈ Finset.range m, (-1 : ℤ) ^ (m - k) * (Nat.choose m k : ℤ) * f (n + (k + 1))) +
            (-1 : ℤ) ^ (m - m) * (Nat.choose m m : ℤ) * f (n + (m + 1)) := by
        rw [Finset.sum_range_succ]; congr 1
        · exact Finset.sum_congr rfl fun k _ => by rw [show n + 1 + k = n + (k + 1) by ring]
        · rw [show n + 1 + m = n + (m + 1) by ring]
      rw [hs1, Finset.sum_range_succ'
        (fun k => (-1 : ℤ) ^ (m - k) * (Nat.choose m k : ℤ) * f (n + k)) m]
      have hcomb :
          (∑ k ∈ Finset.range m, (-1 : ℤ) ^ (m - k) * (Nat.choose m k : ℤ) * f (n + (k + 1))) -
            (∑ k ∈ Finset.range m,
              (-1 : ℤ) ^ (m - (k + 1)) * (Nat.choose m (k + 1) : ℤ) * f (n + (k + 1))) =
          ∑ k ∈ Finset.range m,
            (-1 : ℤ) ^ ((m + 1) - (k + 1)) * (Nat.choose (m + 1) (k + 1) : ℤ) * f (n + (k + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hsub2 : m - k = m - (k + 1) + 1 := by
          have := Nat.sub_add_cancel hkm; have := Nat.sub_add_cancel (Nat.le_of_lt hkm); linarith
        rw [Nat.succ_sub_succ m k, hsub2, pow_succ, Nat.choose_succ_succ m k]; push_cast; ring
      have htot :
          (∑ k ∈ Finset.range (m + 1 + 1),
            (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * f (n + k)) =
          (∑ k ∈ Finset.range m,
            (-1 : ℤ) ^ (m + 1 - (k + 1)) * (Nat.choose (m + 1) (k + 1) : ℤ) * f (n + (k + 1))) +
            (-1 : ℤ) ^ (m + 1 - 0) * (Nat.choose (m + 1) 0 : ℤ) * f (n + 0) +
            (-1 : ℤ) ^ (m + 1 - (m + 1)) * (Nat.choose (m + 1) (m + 1) : ℤ) * f (n + (m + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ'
          (fun k => (-1 : ℤ) ^ (m + 1 - k) * (Nat.choose (m + 1) k : ℤ) * f (n + k)) m]
      have hb0 : (-1 : ℤ) ^ (m + 1 - 0) * (Nat.choose (m + 1) 0 : ℤ) * f (n + 0) =
          -((-1 : ℤ) ^ (m - 0) * (Nat.choose m 0 : ℤ) * f (n + 0)) := by
        rw [Nat.sub_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_zero_right, pow_succ]; ring
      have hbm : (-1 : ℤ) ^ (m + 1 - (m + 1)) * (Nat.choose (m + 1) (m + 1) : ℤ) * f (n + (m + 1)) =
          (-1 : ℤ) ^ (m - m) * (Nat.choose m m : ℤ) * f (n + (m + 1)) := by
        rw [Nat.sub_self, Nat.sub_self, Nat.choose_self, Nat.choose_self]
      rw [htot, ← hcomb, hb0, hbm]; ring

def unsplitSurvPred (E : ℕ) (qs : List ℕ) (k a : ℕ) : Bool :=
  (qs.take k).all (fun q => !(a % q == 0) && !((E - a) % q == 0))

def countBoolIco (lo hi : ℕ) (b : ℕ → Bool) : ℕ :=
  (List.range (hi - lo)).foldl (fun acc i => acc + cond (b (lo + i)) 1 0) 0

def unsplitLocalSurvFinset (E : ℕ) (W_win : Finset ℕ) (qs : List ℕ) (k : ℕ) : ℤ :=
  ((W_win.filter (fun a => ∀ q ∈ qs.take k, b_pulse_z a q = 0 ∧ b_pulse_z (E - a) q = 0)).card : ℤ)

private theorem foldl_countBool_eq_sum (m : ℕ) (f : ℕ → Bool) :
    (List.range m).foldl (fun acc i => acc + cond (f i) 1 0) 0 =
      ∑ i ∈ Finset.range m, if f i = true then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hc : cond (f m) 1 0 = if f m = true then 1 else 0 := by cases f m <;> rfl
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, hc, Finset.sum_range_succ]

theorem unsplitLocalSurvFinset_Ico_eq_count {E lo hi : ℕ} (hlo : 1 ≤ lo) (hhi : hi ≤ E)
    {qs : List ℕ} (hqs : ∀ q ∈ qs, 1 ≤ q) (k : ℕ) :
    unsplitLocalSurvFinset E (Finset.Ico lo hi) qs k =
      (countBoolIco lo hi (unsplitSurvPred E qs k) : ℤ) := by
  unfold unsplitLocalSurvFinset countBoolIco
  congr 1; rw [foldl_countBool_eq_sum, ← Finset.card_filter]
  refine Finset.card_bij (fun a _ => a - lo) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha_ico, ha_all⟩ := Finset.mem_filter.mp ha
    obtain ⟨hlo_a, ha_hi⟩ := Finset.mem_Ico.mp ha_ico
    have ha1 : 1 ≤ a := Nat.le_trans hlo hlo_a
    have hea1 : 1 ≤ E - a := Nat.le_sub_of_add_le (by linarith)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have := Nat.sub_add_cancel hlo_a
      have := Nat.sub_add_cancel (Nat.le_trans hlo_a (Nat.le_of_lt ha_hi)); linarith
    · rw [Nat.add_sub_cancel' hlo_a]
      refine List.all_eq_true.mpr fun q hq => ?_
      have hq1 : 1 ≤ q := hqs q (List.mem_of_mem_take hq)
      obtain ⟨hz1, hz2⟩ := ha_all q hq
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact ⟨fun hm => (b_pulse_z_eq_zero_iff_not_dvd ha1 hq1).mp hz1 (Nat.dvd_of_mod_eq_zero hm),
        fun hm => (b_pulse_z_eq_zero_iff_not_dvd hea1 hq1).mp hz2 (Nat.dvd_of_mod_eq_zero hm)⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha₁).1).1
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha₂).1).1
    rw [← Nat.add_sub_cancel' h1, ← Nat.add_sub_cancel' h2, heq]
  · intro i hi_mem
    obtain ⟨hi_lt, hi_pred⟩ := Finset.mem_filter.mp hi_mem
    have hlo_lt : lo + i < hi := by
      have hi_sub : i < hi - lo := Finset.mem_range.mp hi_lt
      by_cases hle : lo ≤ hi
      · have := Nat.sub_add_cancel hle; linarith
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle)] at hi_sub
        exact False.elim (Nat.not_lt_zero i hi_sub)
    have ha1 : 1 ≤ lo + i := Nat.le_trans hlo (Nat.le_add_right lo i)
    have hea1 : 1 ≤ E - (lo + i) := Nat.le_sub_of_add_le (by linarith)
    refine ⟨lo + i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right lo i, hlo_lt⟩, fun q hq => ?_⟩,
      Nat.add_sub_cancel_left lo i⟩
    have hq1 : 1 ≤ q := hqs q (List.mem_of_mem_take hq)
    have hbq := List.all_eq_true.mp hi_pred q hq
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hbq
    exact ⟨(b_pulse_z_eq_zero_iff_not_dvd ha1 hq1).mpr fun hd => hbq.1 (Nat.mod_eq_zero_of_dvd hd),
      (b_pulse_z_eq_zero_iff_not_dvd hea1 hq1).mpr fun hd => hbq.2 (Nat.mod_eq_zero_of_dvd hd)⟩

theorem r11_guard_gb1_unsplit_delta2_sign_flip :
    let V := unsplitLocalSurvFinset 42 (Finset.Ico 2 21) [2, 3, 5, 7, 11]
    V 2 = 6 ∧ V 3 = 3 ∧ V 4 = 3 ∧ V 5 = 2 ∧
    iterFwdDiff 2 V 2 = 3 ∧ 0 < iterFwdDiff 2 V 2 ∧
    iterFwdDiff 2 V 3 = -1 ∧ iterFwdDiff 2 V 3 < 0 := by
  intro V
  have hqs : ∀ q ∈ ([2, 3, 5, 7, 11] : List ℕ), 1 ≤ q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hbridge := fun k => unsplitLocalSurvFinset_Ico_eq_count (E := 42) (lo := 2) (hi := 21)
    (by norm_num) (by norm_num) hqs k
  have hV2 : V 2 = 6 := (hbridge 2).trans rfl
  have hV3 : V 3 = 3 := (hbridge 3).trans rfl
  have hV4 : V 4 = 3 := (hbridge 4).trans rfl
  have hV5 : V 5 = 2 := (hbridge 5).trans rfl
  have hd2 : iterFwdDiff 2 V 2 = 3 := by change (V 4 - V 3) - (V 3 - V 2) = 3; rw [hV2, hV3, hV4]; norm_num
  have hd3 : iterFwdDiff 2 V 3 = -1 := by change (V 5 - V 4) - (V 4 - V 3) = -1; rw [hV3, hV4, hV5]; norm_num
  exact ⟨hV2, hV3, hV4, hV5, hd2, by linarith, hd3, by linarith⟩

-- Section 4: K-orial / `Flog` Discrete Calculus

def korial (a L : ℕ) : ℕ := ∏ j ∈ Finset.range L, (a + j)

private theorem korial_mul_factorial_pred {a : ℕ} (ha : 1 ≤ a) (L : ℕ) :
    korial a L * Nat.factorial (a - 1) = Nat.factorial (a + L - 1) := by
  induction L with
  | zero => simp [korial]
  | succ L ih =>
      unfold korial at ih ⊢
      rw [Finset.prod_range_succ, mul_assoc, mul_comm (a + L), ← mul_assoc, ih]
      have h1 : 1 ≤ a + L := Nat.le_trans ha (Nat.le_add_right a L)
      have hpred : (a + L - 1) + 1 = a + L := Nat.sub_add_cancel h1
      have hsucc : a + (L + 1) - 1 = (a + L - 1) + 1 := by
        rw [← add_assoc, Nat.add_sub_cancel, hpred]
      rw [hsucc, Nat.factorial_succ, hpred]
      ring

theorem korial_eq_factorial_mul_choose {a : ℕ} (ha : 1 ≤ a) (L : ℕ) :
    korial a L = Nat.factorial L * Nat.choose (a + L - 1) L := by
  have hcomm : a + L - 1 = (a - 1) + L := by rw [← Nat.sub_add_comm ha]
  have hle : L ≤ a + L - 1 := by rw [hcomm]; exact Nat.le_add_left L (a - 1)
  have hsub : (a + L - 1) - L = a - 1 := by rw [hcomm, Nat.add_sub_cancel]
  have hch := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub, ← korial_mul_factorial_pred ha L] at hch
  rw [Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (a - 1)) hch.symm, mul_comm]

theorem factorial_dvd_korial (a L : ℕ) : Nat.factorial L ∣ korial a L := by
  cases a with
  | zero =>
      cases L with
      | zero => simp [korial]
      | succ k =>
          have h0 : korial 0 (k + 1) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
          rw [h0]; exact dvd_zero _
  | succ a' => rw [korial_eq_factorial_mul_choose (Nat.succ_pos a') L]; exact dvd_mul_right _ _

private theorem korial_succ_len_front (a k : ℕ) : korial a (k + 1) = a * korial (a + 1) k := by
  unfold korial; rw [Finset.prod_range_succ', Nat.add_zero, mul_comm _ a]
  congr 1; exact Finset.prod_congr rfl fun j _ => by ring

theorem korial_newtonian_diff {a L : ℕ} (hL : 1 ≤ L) :
    korial (a + 1) L = korial a L + L * korial (a + 1) (L - 1) := by
  rcases L with _ | k
  · exact False.elim (Nat.not_lt_zero 0 hL)
  · rw [Nat.succ_sub_one, korial_succ_len_front a k]
    have hback : korial (a + 1) (k + 1) = korial (a + 1) k * (a + 1 + k) :=
      Finset.prod_range_succ (fun j => a + 1 + j) k
    rw [hback]; ring

private theorem prod_Ico_add_eq_korial (a L : ℕ) :
    ∀ j < L, (∏ i ∈ Finset.Ico (j + 1) L, (a + i)) = korial (a + j + 1) (L - 1 - j) := by
  induction L with
  | zero => intro j hj; exact False.elim (Nat.not_lt_zero j hj)
  | succ L ih =>
      intro j hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjL | rfl
      · have hj1 : j + 1 ≤ L := hjL
        rw [Finset.prod_Ico_succ_top hj1, ih j hjL]
        have hlen : L + 1 - 1 - j = (L - 1 - j) + 1 := by
          rw [Nat.add_sub_cancel, ← Nat.sub_add_cancel (Nat.sub_pos_of_lt hjL), Nat.sub_right_comm L j 1]
        have hlast : a + j + 1 + (L - 1 - j) = a + L := by
          rw [Nat.sub_sub, add_comm 1 j, add_assoc a j 1, add_assoc a (j + 1), Nat.add_sub_cancel' hj1]
        rw [hlen]; unfold korial; rw [Finset.prod_range_succ, hlast]
      · simp [korial]

theorem korial_corner_swap {a b : ℕ} (hab : a ≤ b) (L : ℕ) :
    korial b L - korial a L =
      (b - a) * ∑ m ∈ Finset.range L, korial b m * korial (a + m + 1) (L - 1 - m) := by
  have hswap := multilinear_corner_swap_nat L (fun i => a + i) (fun i => b + i)
    (fun i _ => Nat.add_le_add_right hab i)
  change korial b L - korial a L = _ at hswap
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Nat.add_sub_add_right b m a, prod_Ico_add_eq_korial a L m (Finset.mem_range.mp hm)]
  change (b - a) * korial b m * korial (a + m + 1) (L - 1 - m) = _
  ring

theorem korial_corner_swap_add {a b : ℕ} (hab : a ≤ b) (L : ℕ) :
    korial b L = korial a L +
      (b - a) * ∑ m ∈ Finset.range L, korial b m * korial (a + m + 1) (L - 1 - m) := by
  have hle : korial a L ≤ korial b L :=
    Finset.prod_le_prod fun j _ => Nat.add_le_add_right hab j
  rw [← korial_corner_swap hab L, Nat.add_sub_cancel' hle]

theorem korial_shifted_zero_block {a L j : ℕ} (hj : j < L) :
    (a + j) ∣ korial a L ∧ (a + j) ∣ (korial a L + (a + j)) ∧
    (a + j ≤ korial a L → (a + j) ∣ (korial a L - (a + j))) := by
  have hdvd : (a + j) ∣ korial a L :=
    Finset.dvd_prod_of_mem (fun i => a + i) (Finset.mem_range.mpr hj)
  exact ⟨hdvd, Nat.dvd_add hdvd (dvd_refl _), fun hle => dvd_sub_of_le hle hdvd (dvd_refl _)⟩

-- Section 5: Mod-12 4-Rail Finite-Harmonic Non-Obstruction (`R5 ↔ R7` & `R11 ↔ R1`)
theorem sq_mod12_immune_R5_R7_R11 (n : ℕ) :
    n * n % 12 ≠ 5 ∧ n * n % 12 ≠ 7 ∧ n * n % 12 ≠ 11 ∧
    n * n % 12 ∉ ({5, 7, 11} : Finset ℕ) := by
  have hlt : n % 12 < 12 := Nat.mod_lt n (Nat.succ_pos 11)
  have hsq : (n * n) % 12 = ((n % 12) * (n % 12)) % 12 := Nat.mul_mod n n 12
  have hcases : ∀ r : ℕ, r < 12 → (r * r) % 12 ≠ 5 ∧ (r * r) % 12 ≠ 7 ∧ (r * r) % 12 ≠ 11 := by
    intro r hr
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | exact False.elim (by linarith) | exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hne : n * n % 12 ≠ 5 ∧ n * n % 12 ≠ 7 ∧ n * n % 12 ≠ 11 := by
    rw [hsq]; exact hcases (n % 12) hlt
  refine ⟨hne.1, hne.2.1, hne.2.2, fun hmem => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h <;> [exact hne.1 h; exact hne.2.1 h; exact hne.2.2 h]

def openResiduesMod12Pair (c₁ c₂ p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun r => ¬ (p ∣ 12 * r + c₁) ∧ ¬ (p ∣ 12 * r + c₂))

def mod12PairOpenClasses (c₁ c₂ : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ p ∈ Q, p)).filter (fun m => ∀ p ∈ Q, ¬ (p ∣ 12 * m + c₁) ∧ ¬ (p ∣ 12 * m + c₂))

private theorem eq_of_mod12_dvd_le {p c r₁ r₂ : ℕ} (hcop : Nat.Coprime p 12)
    (h12 : r₁ ≤ r₂) (hr₂_lt : r₂ < p) (hd1 : p ∣ 12 * r₁ + c) (hd2 : p ∣ 12 * r₂ + c) : r₁ = r₂ := by
  have hdvd_sub := dvd_sub_of_le (by linarith : 12 * r₁ + c ≤ 12 * r₂ + c) hd2 hd1
  rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] at hdvd_sub
  have hzero := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdvd_sub)
    (Nat.lt_of_le_of_lt (Nat.sub_le r₂ r₁) hr₂_lt)
  linarith [Nat.sub_add_cancel h12]

private theorem card_bad_mod12_residue_le_one {p c : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ((Finset.range p).filter (fun r => p ∣ 12 * r + c)).card ≤ 1 := by
  have hp2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr fun h => by rw [h] at hp5; linarith
  have hp3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr fun h => by rw [h] at hp5; linarith
  have hcop : Nat.Coprime p 12 := by
    simpa only [show 2 * (2 * 3) = 12 by norm_num] using
      Nat.coprime_mul_iff_right.mpr ⟨hp2, Nat.coprime_mul_iff_right.mpr ⟨hp2, hp3⟩⟩
  refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
  obtain ⟨hr₁_lt, hr₁_dvd⟩ := Finset.mem_filter.mp hr₁
  obtain ⟨hr₂_lt, hr₂_dvd⟩ := Finset.mem_filter.mp hr₂
  rcases le_total r₁ r₂ with h12 | h21
  · exact eq_of_mod12_dvd_le hcop h12 (Finset.mem_range.mp hr₂_lt) hr₁_dvd hr₂_dvd
  · exact (eq_of_mod12_dvd_le hcop h21 (Finset.mem_range.mp hr₁_lt) hr₂_dvd hr₁_dvd).symm

theorem card_openResiduesMod12Pair_ge (c₁ c₂ : ℕ) {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p - 2 ≤ (openResiduesMod12Pair c₁ c₂ p).card := by
  let bad₁ := (Finset.range p).filter (fun r => p ∣ 12 * r + c₁)
  let bad₂ := (Finset.range p).filter (fun r => p ∣ 12 * r + c₂)
  have hcov : Finset.range p ⊆ openResiduesMod12Pair c₁ c₂ p ∪ (bad₁ ∪ bad₂) := fun r hr => by
    by_cases h1 : p ∣ 12 * r + c₁
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h1⟩))
    · by_cases h2 : p ∣ 12 * r + c₂
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, h1, h2⟩)
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le bad₁ bad₂
  rw [Finset.card_range] at h1
  have hb1 : bad₁.card ≤ 1 := card_bad_mod12_residue_le_one (c := c₁) hp hp5
  have hb2 : bad₂.card ≤ 1 := card_bad_mod12_residue_le_one (c := c₂) hp hp5
  exact Nat.sub_le_of_le_add (by linarith)

private theorem crt_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cop : a.Coprime b)
    (X Y : Finset ℕ) (xb : ∀ x ∈ X, x < a) (yb : ∀ y ∈ Y, y < b) :
    ((Finset.range (a * b)).filter fun n => n % a ∈ X ∧ n % b ∈ Y).card = X.card * Y.card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun n _ => (n % a, n % b)) (fun _ hn => Finset.mem_product.mpr (Finset.mem_filter.mp hn).2)
    (fun x hx y hy h => ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      (show x ≡ y [MOD a] ∧ x ≡ y [MOD b] from Prod.mk.inj h)).eq_of_lt_of_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp hx).1) (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)) ?_
  rintro ⟨x, y⟩ h; obtain ⟨hx, hy⟩ := Finset.mem_product.mp h; let c := Nat.chineseRemainder cop x y
  have h1 : (c.val % (a * b)) % a = x := by rw [Nat.mod_mul_right_mod, c.property.1, Nat.mod_eq_of_lt (xb x hx)]
  have h2 : (c.val % (a * b)) % b = y := by rw [Nat.mod_mul_left_mod, c.property.2, Nat.mod_eq_of_lt (yb y hy)]
  exact ⟨c.val % (a * b), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb)),
    by rwa [h1], by rwa [h2]⟩, Prod.ext h1 h2⟩

private theorem dvd_mod12_linear_iff (p m c : ℕ) : p ∣ 12 * m + c ↔ p ∣ 12 * (m % p) + c := by
  have hdecomp : 12 * m + c = (12 * (m % p) + c) + p * (12 * (m / p)) := by
    calc 12 * m + c = 12 * (p * (m / p) + m % p) + c := by rw [Nat.div_add_mod]
      _ = (12 * (m % p) + c) + p * (12 * (m / p)) := by ring
  rw [hdecomp]
  exact ⟨fun h => (Nat.dvd_add_left (dvd_mul_right p _)).mp h, fun h => Nat.dvd_add h (dvd_mul_right p _)⟩

theorem card_mod12PairOpenClasses_eq_prod (c₁ c₂ : ℕ) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ 5 ≤ p) :
    (mod12PairOpenClasses c₁ c₂ Q).card = ∏ p ∈ Q, (openResiduesMod12Pair c₁ c₂ p).card := by
  induction Q using Finset.induction_on with
  | empty =>
      have heq : mod12PairOpenClasses c₁ c₂ ∅ = {0} := by
        ext m; simp only [mod12PairOpenClasses, Finset.prod_empty, Finset.mem_filter, Finset.mem_range,
          Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, Finset.mem_singleton]
        exact ⟨Nat.lt_one_iff.mp, fun h => h ▸ Nat.zero_lt_one⟩
      rw [heq, Finset.card_singleton, Finset.prod_empty]
  | @insert p S hpS ih =>
      have hp := hQ p (Finset.mem_insert_self p S)
      have hS : ∀ q ∈ S, Nat.Prime q ∧ 5 ≤ q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
      let M := ∏ q ∈ S, q
      have hM_pos : 0 < M := Finset.prod_pos fun q hq => (hS q hq).1.pos
      have hcop : p.Coprime M :=
        Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp.1 (hS q hq).1).mpr fun heq => hpS (heq ▸ hq)
      have hfilt : mod12PairOpenClasses c₁ c₂ (insert p S) = (Finset.range (p * M)).filter
          (fun m => m % p ∈ openResiduesMod12Pair c₁ c₂ p ∧ m % M ∈ mod12PairOpenClasses c₁ c₂ S) := by
        ext m; simp only [mod12PairOpenClasses, openResiduesMod12Pair, Finset.prod_insert hpS,
          Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hm_lt, hm_all⟩
          refine ⟨hm_lt, ⟨Nat.mod_lt m hp.1.pos, ?_⟩, Nat.mod_lt m hM_pos, fun q hq => ?_⟩
          · obtain ⟨h1, h2⟩ := hm_all p (Or.inl rfl)
            exact ⟨fun hd => h1 ((dvd_mod12_linear_iff p m c₁).mpr hd),
              fun hd => h2 ((dvd_mod12_linear_iff p m c₂).mpr hd)⟩
          · have hqm := Nat.mod_mod_of_dvd m (Finset.dvd_prod_of_mem (fun q => q) hq)
            obtain ⟨h1, h2⟩ := hm_all q (Or.inr hq)
            rw [dvd_mod12_linear_iff q (m % M) c₁, dvd_mod12_linear_iff q (m % M) c₂, hqm,
              ← dvd_mod12_linear_iff q m c₁, ← dvd_mod12_linear_iff q m c₂]; exact ⟨h1, h2⟩
        · rintro ⟨hm_lt, ⟨_, hp_ok⟩, ⟨_, hS_ok⟩⟩; refine ⟨hm_lt, fun q hq => ?_⟩
          rcases hq with rfl | hqS
          · rw [dvd_mod12_linear_iff q m c₁, dvd_mod12_linear_iff q m c₂]; exact hp_ok
          · have hqm := Nat.mod_mod_of_dvd m (Finset.dvd_prod_of_mem (fun q => q) hqS)
            obtain ⟨h1, h2⟩ := hS_ok q hqS
            rw [dvd_mod12_linear_iff q m c₁, dvd_mod12_linear_iff q m c₂, ← hqm,
              ← dvd_mod12_linear_iff q (m % M) c₁, ← dvd_mod12_linear_iff q (m % M) c₂]; exact ⟨h1, h2⟩
      rw [hfilt]
      refine (crt_card hp.1.pos hM_pos hcop (openResiduesMod12Pair c₁ c₂ p)
        (mod12PairOpenClasses c₁ c₂ S)
        (fun _ hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
        (fun _ hy => Finset.mem_range.mp (Finset.mem_filter.mp hy).1)).trans ?_
      rw [ih hS, Finset.prod_insert hpS]

theorem mod12_4rail_finite_harmonic_nonobstruction (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ 5 ≤ p) :
    1 ≤ (∏ p ∈ Q, (p - 2)) ∧
    (∏ p ∈ Q, (p - 2)) ≤ (mod12PairOpenClasses 5 7 Q).card ∧
    (∏ p ∈ Q, (p - 2)) ≤ (mod12PairOpenClasses 11 13 Q).card ∧
    (∀ m n : ℕ, 12 * m + 5 ≠ n * n ∧ 12 * m + 7 ≠ n * n ∧ 12 * m + 11 ≠ n * n) := by
  have hbounds : 1 ≤ (∏ p ∈ Q, (p - 2)) ∧
      (∏ p ∈ Q, (p - 2)) ≤ (∏ p ∈ Q, (openResiduesMod12Pair 5 7 p).card) ∧
      (∏ p ∈ Q, (p - 2)) ≤ (∏ p ∈ Q, (openResiduesMod12Pair 11 13 p).card) := by
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
        have hp := hQ p (Finset.mem_insert_self p S)
        have hS : ∀ q ∈ S, Nat.Prime q ∧ 5 ≤ q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
        obtain ⟨ih1, ih57, ih1113⟩ := ih hS
        rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Finset.prod_insert hpS]
        exact ⟨Nat.mul_pos (Nat.le_sub_of_add_le (by linarith [hp.2])) ih1,
          Nat.mul_le_mul (card_openResiduesMod12Pair_ge 5 7 hp.1 hp.2) ih57,
          Nat.mul_le_mul (card_openResiduesMod12Pair_ge 11 13 hp.1 hp.2) ih1113⟩
  have hsq : ∀ m n : ℕ, 12 * m + 5 ≠ n * n ∧ 12 * m + 7 ≠ n * n ∧ 12 * m + 11 ≠ n * n := by
    intro m n
    have himm := sq_mod12_immune_R5_R7_R11 n
    refine ⟨fun h => himm.1 ?_, fun h => himm.2.1 ?_, fun h => himm.2.2.1 ?_⟩
    · rw [← h, Nat.mul_add_mod]
    · rw [← h, Nat.mul_add_mod]
    · rw [← h, Nat.mul_add_mod]
  exact ⟨hbounds.1,
    (card_mod12PairOpenClasses_eq_prod 5 7 Q hQ) ▸ hbounds.2.1,
    (card_mod12PairOpenClasses_eq_prod 11 13 Q hQ) ▸ hbounds.2.2, hsq⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
