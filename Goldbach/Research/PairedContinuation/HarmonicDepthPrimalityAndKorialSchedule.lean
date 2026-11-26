import FlickerWaveform.EuclideanAnchorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HarmonicDepthPrimalityAndKorialSchedule

open Topologies
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (FractionPair AnchorSeq mixedRadixPlaceExec euclideanFractionSigExec terminalConvergent
   kempnerDepthExec factorialAnchor factorialAnchor_prod
   ef02_euclidean_scaleGcd_eq_gcd ef07_convergent_terminal_scale_preservation
   ef18_anchor_terminates_iff_dvd ef19_factorial_always_terminates_at_kempner)

/-!
# `#151b` — Lossless Harmonic-Depth Primality Law (`K(d) = b ↔ b.Prime`),
  Exact 4-Case Reciprocal-Denominator Valuation, Half-Factorial K-orial `AnchorSeq`
  & Gaussian Mirror Pole Dichotomy (`B2-T3`)

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`/`ℚ`, zero forbidden tokens or overrides):
1. **Exact 4-Case Reciprocal-Denominator Valuation Law (`B2-T3`):**
   For prime `a` and `b ≥ a` (`b = a^e * u`, `¬ a ∣ u`), let `d = (a * b) / Nat.gcd (a + b) (a * b)`.
   Proves `d` equals `#150`'s `terminalConvergent.cDen` of `(a + b) / (a * b)`, `Nat.gcd (a + b) (a * b) ∣ a^2`,
   and the exact 4-case formula:
   - `e = 0`: `gcd = 1`, `d = a * b`;
   - `e = 1, ¬ a ∣ (1 + u)`: `gcd = a`, `d = b`;
   - `e = 1, a ∣ (1 + u)`: `gcd = a^2`, `d = u` (exact double cancellation, e.g. `(5, 45) ↦ d = 9`!);
   - `2 ≤ e`: `gcd = a`, `d = b`.
2. **Lossless Harmonic-Depth Primality Theorem (`B2-T3`):**
   Proves `kempnerDepthExec p = p` for every prime `p`, `kempnerDepthExec b < b` for every odd
   composite `b`, and unconditionally for every odd prime `a` and odd `b ≥ a`:
   `kempnerDepthExec d = b ↔ b.Prime`!
3. **Half-Factorial K-orial `AnchorSeq` (`N!/3!`, `4·5·6·7 = 840`) & Termination Law:**
   Constructs `shiftedKorialAnchor s` (`prod m = (s + m)! / s!`), proves `(prod m) * s! = (s + m)!`,
   exact termination `cDen * s! ∣ (s + m)!`, and `(shiftedKorialAnchor 3).prod 4 = 840`.
4. **Gaussian Mirror Pole Dichotomy (`B2-T3`):**
   For `M^2 - r^2 = a * b` and odd prime `q ∣ (M^2 + r^2)`, proves `q ∣ a * b ↔ q ∣ M ∧ q ∣ r`.
-/

-- ============================================================================
-- Section 1: Exact 4-Case Reciprocal-Denominator Reduction Law (`B2-T3`)
-- ============================================================================

/-- Reduced denominator `d = (a * b) / gcd(a + b, a * b)` of the harmonic sum `1/a + 1/b = (a+b)/(ab)`. -/
def harmonicDen (a b : ℕ) : ℕ :=
  (a * b) / Nat.gcd (a + b) (a * b)

/-- Canonical `#150` `FractionPair` for `(a + b) / (a * b)`. -/
def harmonicPair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : FractionPair :=
  { u := ((a + b : ℕ) : ℤ), v := a * b, hv := Nat.mul_pos ha hb }

/-- Exact equality between `harmonicDen a b` and `#150`'s `terminalConvergent.cDen`. -/
theorem harmonicDen_eq_efs_cDen {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    harmonicDen a b =
      (terminalConvergent (euclideanFractionSigExec (harmonicPair ha hb))).cDen := by
  have hgcd : (euclideanFractionSigExec (harmonicPair ha hb)).scaleGcd = Nat.gcd (a + b) (a * b) := by
    rw [ef02_euclidean_scaleGcd_eq_gcd]
    unfold harmonicPair Int.gcd
    rfl
  have hprod := (ef07_convergent_terminal_scale_preservation (harmonicPair ha hb)).2
  change (euclideanFractionSigExec (harmonicPair ha hb)).scaleGcd *
    (terminalConvergent (euclideanFractionSigExec (harmonicPair ha hb))).cDen = a * b at hprod
  rw [hgcd] at hprod
  have hgPos : 0 < Nat.gcd (a + b) (a * b) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ha hb)
  unfold harmonicDen
  exact (congrArg (· / Nat.gcd (a + b) (a * b)) hprod.symm).trans
    (Nat.mul_div_cancel_left _ hgPos)

private theorem gcd_add_mul_coprime_prime {a b q : ℕ} (ha : a.Prime) (hq : q.Prime) (hne : q ≠ a) :
    ¬ (q ∣ Nat.gcd (a + b) (a * b)) := by
  intro hd
  have h1 : q ∣ a + b := Nat.dvd_trans hd (Nat.gcd_dvd_left _ _)
  have h2 : q ∣ a * b := Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)
  rcases hq.dvd_mul.mp h2 with hqa | hqb
  · exact hne ((ha.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one)
  · have hqa : q ∣ a := (Nat.dvd_add_left hqb).mp h1
    exact hne ((ha.eq_one_or_self_of_dvd q hqa).resolve_left hq.ne_one)

private theorem dvd_prime_pow_of_only_prime {a n : ℕ} (ha : a.Prime) (hn : 0 < n)
    (honly : ∀ q : ℕ, q.Prime → q ∣ n → q = a) : ∃ k : ℕ, n = a ^ k := by
  refine Nat.strongRecOn n ?_ hn honly
  intro m ih hm honly_m
  by_cases hm1 : m = 1
  · exact ⟨0, by rw [hm1, Nat.pow_zero]⟩
  · have hp : m.minFac.Prime := Nat.minFac_prime hm1
    have hd : m.minFac ∣ m := Nat.minFac_dvd m
    have heq : m.minFac = a := honly_m m.minFac hp hd
    have ha_dvd : a ∣ m := heq ▸ hd
    have hdiv_lt : m / a < m := Nat.div_lt_self hm ha.one_lt
    have hdiv_pos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm ha_dvd) ha.pos
    have honly_div : ∀ q : ℕ, q.Prime → q ∣ m / a → q = a :=
      fun q hq hqd => honly_m q hq (Nat.dvd_trans hqd (Nat.div_dvd_of_dvd ha_dvd))
    obtain ⟨k, hk⟩ := ih (m / a) hdiv_lt hdiv_pos honly_div
    refine ⟨k + 1, ?_⟩
    calc m = a * (m / a) := (Nat.mul_div_cancel' ha_dvd).symm
      _ = a * a ^ k := by rw [hk]
      _ = a ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **Exact 4-Case Reciprocal-Denominator Reduction Law (`B2-T3`):**
    For prime `a` and `b = a^e * u` (`0 < u`, `¬ a ∣ u`):
    1. `e = 0` (`¬ a ∣ b`): `gcd(a + b, a * b) = 1` and `harmonicDen a b = a * b`;
    2. `e = 1, ¬ a ∣ (1 + u)`: `gcd(a + b, a * b) = a` and `harmonicDen a b = b`;
    3. `e = 1, a ∣ (1 + u)`: `gcd(a + b, a * b) = a ^ 2` and `harmonicDen a b = u` (`¬ a ∣ u`);
    4. `2 ≤ e`: `gcd(a + b, a * b) = a` and `harmonicDen a b = b`. -/
theorem harmonicDen_four_case_reduction {a e u : ℕ} (ha : a.Prime) (hu : 0 < u) (hnd : ¬ a ∣ u) :
    let b := a ^ e * u
    (e = 0 → Nat.gcd (a + b) (a * b) = 1 ∧ harmonicDen a b = a * b) ∧
    (e = 1 → ¬ a ∣ (1 + u) → Nat.gcd (a + b) (a * b) = a ∧ harmonicDen a b = b) ∧
    (e = 1 → a ∣ (1 + u) → Nat.gcd (a + b) (a * b) = a ^ 2 ∧ harmonicDen a b = u) ∧
    (2 ≤ e → Nat.gcd (a + b) (a * b) = a ∧ harmonicDen a b = b) := by
  intro b
  have hb_pos : 0 < b := Nat.mul_pos (Nat.pow_pos ha.pos) hu
  have hg_pos : 0 < Nat.gcd (a + b) (a * b) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ha.pos hb_pos)
  have hg_pow : ∃ k : ℕ, Nat.gcd (a + b) (a * b) = a ^ k := by
    refine dvd_prime_pow_of_only_prime ha hg_pos fun q hq hqd => ?_
    by_contra hne
    exact gcd_add_mul_coprime_prime ha hq hne hqd
  obtain ⟨k, hk⟩ := hg_pow
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Case 1: e = 0
    intro he0
    have hb_eq : b = u := by dsimp only [b]; rw [he0, Nat.pow_zero, Nat.one_mul]
    have hna : ¬ a ∣ Nat.gcd (a + b) (a * b) := by
      intro hd
      have h1 : a ∣ a + u := hb_eq ▸ Nat.dvd_trans hd (Nat.gcd_dvd_left _ _)
      exact hnd ((Nat.dvd_add_right (dvd_refl a)).mp h1)
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k' =>
        exfalso
        exact hna (hk ▸ dvd_pow_self a (Nat.succ_ne_zero k'))
    have hg1 : Nat.gcd (a + b) (a * b) = 1 := by rw [hk, hk0, Nat.pow_zero]
    exact ⟨hg1, by unfold harmonicDen; rw [hg1, Nat.div_one]⟩
  · -- Case 2: e = 1, ¬ a ∣ (1 + u)
    intro he1 hnd1u
    have hb_eq : b = a * u := by dsimp only [b]; rw [he1, Nat.pow_one]
    have ha_dvd_g : a ∣ Nat.gcd (a + b) (a * b) := by
      refine Nat.dvd_gcd ?_ (dvd_mul_right a b)
      rw [hb_eq]; exact ⟨1 + u, by ring⟩
    have hna2_dvd_g : ¬ a ^ 2 ∣ Nat.gcd (a + b) (a * b) := by
      intro hd2
      have h1 : a ^ 2 ∣ a + a * u := hb_eq ▸ Nat.dvd_trans hd2 (Nat.gcd_dvd_left _ _)
      have h2 : a * a ∣ a * (1 + u) := by
        have : a + a * u = a * (1 + u) := by ring
        rw [sq] at h1; rwa [this] at h1
      exact hnd1u ((Nat.mul_dvd_mul_iff_left ha.pos).mp h2)
    have hk1 : k = 1 := by
      cases k with
      | zero =>
        rw [hk, Nat.pow_zero] at ha_dvd_g
        exact False.elim (ha.not_dvd_one ha_dvd_g)
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' =>
          exfalso
          have : a ^ 2 ∣ a ^ (k'' + 2) := Nat.pow_dvd_pow a (by lia)
          exact hna2_dvd_g (hk ▸ this)
    have hga : Nat.gcd (a + b) (a * b) = a := by rw [hk, hk1, Nat.pow_one]
    exact ⟨hga, by unfold harmonicDen; rw [hga, Nat.mul_div_cancel_left _ ha.pos]⟩
  · -- Case 3: e = 1, a ∣ (1 + u)
    intro he1 hd1u
    have hb_eq : b = a * u := by dsimp only [b]; rw [he1, Nat.pow_one]
    have ha2_dvd_g : a ^ 2 ∣ Nat.gcd (a + b) (a * b) := by
      refine Nat.dvd_gcd ?_ ?_
      · rcases hd1u with ⟨m, hm⟩
        exact ⟨m, by rw [hb_eq]; calc a + a * u = a * (1 + u) := by ring
          _ = a * (a * m) := by rw [hm]
          _ = a ^ 2 * m := by ring⟩
      · exact ⟨u, by rw [hb_eq]; ring⟩
    have hna3_dvd_g : ¬ a ^ 3 ∣ Nat.gcd (a + b) (a * b) := by
      intro hd3
      have h2 : a ^ 3 ∣ a * (a * u) := hb_eq ▸ Nat.dvd_trans hd3 (Nat.gcd_dvd_right _ _)
      have h3 : a ^ 2 * a ∣ a ^ 2 * u := by
        have hL : a ^ 3 = a ^ 2 * a := by ring
        have hR : a * (a * u) = a ^ 2 * u := by ring
        rwa [hL, hR] at h2
      exact hnd ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos ha.pos)).mp h3)
    have hk2 : k = 2 := by
      rcases le_or_gt k 1 with hle | hgt
      · exfalso
        have hdiv : a ^ 2 ∣ a ^ k := hk ▸ ha2_dvd_g
        have hle_val : a ^ 2 ≤ a ^ k := Nat.le_of_dvd (Nat.pow_pos ha.pos) hdiv
        have hlt_val : a ^ k < a ^ 2 := Nat.pow_lt_pow_right ha.one_lt (by lia)
        lia
      · rcases le_or_gt k 2 with hle2 | hgt2
        · lia
        · exfalso
          exact hna3_dvd_g (hk ▸ Nat.pow_dvd_pow a hgt2)
    have hga2 : Nat.gcd (a + b) (a * b) = a ^ 2 := by rw [hk, hk2]
    refine ⟨hga2, ?_⟩
    unfold harmonicDen
    rw [hga2, hb_eq, show a * (a * u) = a ^ 2 * u by ring,
      Nat.mul_div_cancel_left _ (Nat.pow_pos ha.pos)]
  · -- Case 4: 2 ≤ e
    intro he2
    have ha_dvd_b : a ∣ b := by
      dsimp only [b]
      exact Nat.dvd_mul_right_of_dvd (dvd_pow_self a (by lia)) u
    have ha_dvd_g : a ∣ Nat.gcd (a + b) (a * b) :=
      Nat.dvd_gcd (Nat.dvd_add (dvd_refl a) ha_dvd_b) (dvd_mul_right a b)
    have hna2_dvd_g : ¬ a ^ 2 ∣ Nat.gcd (a + b) (a * b) := by
      intro hd2
      have h1 : a ^ 2 ∣ a + b := Nat.dvd_trans hd2 (Nat.gcd_dvd_left _ _)
      have ha2_dvd_b : a ^ 2 ∣ b := by
        dsimp only [b]
        exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow a he2) u
      have ha2_dvd_a : a ^ 2 ∣ a := (Nat.dvd_add_left ha2_dvd_b).mp h1
      have hle : a ^ 2 ≤ a := Nat.le_of_dvd ha.pos ha2_dvd_a
      nlinarith [ha.two_le]
    have hk1 : k = 1 := by
      cases k with
      | zero =>
        rw [hk, Nat.pow_zero] at ha_dvd_g
        exact False.elim (ha.not_dvd_one ha_dvd_g)
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' =>
          exfalso
          exact hna2_dvd_g (hk ▸ Nat.pow_dvd_pow a (by lia))
    have hga : Nat.gcd (a + b) (a * b) = a := by rw [hk, hk1, Nat.pow_one]
    exact ⟨hga, by unfold harmonicDen; rw [hga, Nat.mul_div_cancel_left _ ha.pos]⟩

-- ============================================================================
-- Section 2: Lossless Harmonic-Depth Primality Theorem (`K(d) = b ↔ b.Prime`)
-- ============================================================================

private theorem kempnerDepthExec_spec_nat {v : ℕ} (hv : 0 < v) :
    v ∣ (kempnerDepthExec v).factorial ∧
    ∀ m : ℕ, m < kempnerDepthExec v → ¬ (v ∣ m.factorial) := by
  let x : FractionPair := { u := 1, v := v, hv := hv }
  have hgcd : (euclideanFractionSigExec x).scaleGcd = 1 := by
    rw [ef02_euclidean_scaleGcd_eq_gcd]
    unfold x Int.gcd; exact Nat.gcd_one_left v
  have hcDen : (terminalConvergent (euclideanFractionSigExec x)).cDen = v := by
    have hprod := (ef07_convergent_terminal_scale_preservation x).2
    change (euclideanFractionSigExec x).scaleGcd *
      (terminalConvergent (euclideanFractionSigExec x)).cDen = v at hprod
    rw [hgcd, Nat.one_mul] at hprod; exact hprod
  have h19 := ef19_factorial_always_terminates_at_kempner x
  dsimp only at h19
  rw [hcDen] at h19
  rcases h19 with ⟨hzero, hmin, _⟩
  refine ⟨?_, ?_⟩
  · rw [ef18_anchor_terminates_iff_dvd, hcDen, factorialAnchor_prod] at hzero
    exact hzero
  · intro m hm hdvd
    apply hmin m hm
    rw [ef18_anchor_terminates_iff_dvd, hcDen, factorialAnchor_prod]
    exact hdvd

/-- Exact Kempner depth characterization: `kempnerDepthExec v ≤ m ↔ v ∣ m!`. -/
theorem kempnerDepthExec_le_iff_dvd_factorial {v m : ℕ} (hv : 0 < v) :
    kempnerDepthExec v ≤ m ↔ v ∣ m.factorial := by
  obtain ⟨hdvdK, hminK⟩ := kempnerDepthExec_spec_nat hv
  constructor
  · intro hle
    exact Nat.dvd_trans hdvdK (Nat.factorial_dvd_factorial hle)
  · intro hdvd
    by_contra hlt
    exact hminK m (lt_of_not_ge hlt) hdvd

private theorem prime_le_of_dvd_factorial {p n : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n.factorial) : p ≤ n := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one hdvd)
  | succ k ih =>
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact Nat.le_succ_of_le (ih h2)

/-- Every prime `p` achieves exact full Kempner depth `K(p) = p`. -/
theorem kempnerDepthExec_prime_eq {p : ℕ} (hp : p.Prime) :
    kempnerDepthExec p = p := by
  have hle : kempnerDepthExec p ≤ p :=
    (kempnerDepthExec_le_iff_dvd_factorial hp.pos).mpr (Nat.dvd_factorial hp.pos (le_refl p))
  have hge : p ≤ kempnerDepthExec p :=
    prime_le_of_dvd_factorial hp (kempnerDepthExec_spec_nat hp.pos).1
  exact le_antisymm hle hge

private theorem prime_pow_dvd_mul_factorial (p : ℕ) (hp : p.Prime) :
    ∀ e : ℕ, p ^ e ∣ (p * e).factorial
  | 0 => Nat.one_dvd _
  | e + 1 => by
    have ih := prime_pow_dvd_mul_factorial p hp e
    have hstep : p * (e + 1) = p * e + p := by ring
    have hle : p * e + 1 ≤ p * (e + 1) := by have := hp.pos; lia
    have hfac_dvd : (p * e).factorial * (p * (e + 1)) ∣ (p * (e + 1)).factorial := by
      have h1 : (p * e).factorial ∣ (p * (e + 1) - 1).factorial :=
        Nat.factorial_dvd_factorial (by lia)
      have h2 : (p * (e + 1) - 1).factorial * (p * (e + 1)) = (p * (e + 1)).factorial := by
        have hpos : 1 ≤ p * (e + 1) := by have := hp.pos; nlinarith
        rw [Nat.mul_comm]
        exact Nat.mul_factorial_pred (by lia)
      rw [← h2]
      exact Nat.mul_dvd_mul_right h1 _
    have hp_dvd : p ^ (e + 1) ∣ (p * e).factorial * (p * (e + 1)) := by
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul ih (dvd_mul_right p (e + 1))
    exact Nat.dvd_trans hp_dvd hfac_dvd

private theorem odd_prime_mul_lt_pow {p : ℕ} (hp3 : 3 ≤ p) :
    ∀ e : ℕ, 2 ≤ e → p * e < p ^ e := by
  intro e he
  induction e with
  | zero => lia
  | succ k ih =>
    rcases eq_or_lt_of_le he with h2 | hgt
    · have hk : k = 1 := by lia
      subst hk
      rw [show 1 + 1 = 2 by norm_num, sq]
      nlinarith
    · have hk2 : 2 ≤ k := by lia
      have ihk := ih hk2
      have hstep : k + 1 < p * k := by nlinarith
      have hp_pos : 0 < p := by lia
      calc p * (k + 1) < p * (p * k) := Nat.mul_lt_mul_of_pos_left hstep hp_pos
        _ < p * p ^ k := Nat.mul_lt_mul_of_pos_left ihk hp_pos
        _ = p ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem split_minFac_power (n : ℕ) (hn : 2 ≤ n) :
    ∃ (p e u : ℕ), p.Prime ∧ 1 ≤ e ∧ 0 < u ∧ ¬ p ∣ u ∧ n = p ^ e * u := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by lia)
  have hstrip : ∀ m : ℕ, 0 < m → ∃ e u : ℕ, 0 < u ∧ ¬ p ∣ u ∧ m = p ^ e * u := by
    intro m
    refine Nat.strongRecOn m ?_
    intro m ih hm
    by_cases hd : p ∣ m
    · have hdiv_lt : m / p < m := Nat.div_lt_self hm hp.one_lt
      have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
      obtain ⟨e', u', hu', hnd', heq'⟩ := ih (m / p) hdiv_lt hdiv_pos
      refine ⟨e' + 1, u', hu', hnd', ?_⟩
      calc m = p * (m / p) := (Nat.mul_div_cancel' hd).symm
        _ = p * (p ^ e' * u') := by rw [heq']
        _ = p ^ (e' + 1) * u' := by rw [Nat.pow_succ]; ring
    · exact ⟨0, m, hm, hd, by rw [Nat.pow_zero, Nat.one_mul]⟩
  obtain ⟨e, u, hu, hnd, heq⟩ := hstrip n (by lia)
  have he1 : 1 ≤ e := by
    cases e with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at heq
      exact False.elim (hnd (heq ▸ Nat.minFac_dvd n))
    | succ _ => exact Nat.succ_pos _
  exact ⟨p, e, u, hp, he1, hu, hnd, heq⟩

/-- **Odd Composite Strict Depth Drop:**
    Every odd composite `b` satisfies `kempnerDepthExec b < b` (in fact `b ∣ (b - 1)!`). -/
theorem kempnerDepthExec_lt_self_of_odd_composite {b : ℕ} (hb2 : 2 ≤ b)
    (hodd : b % 2 = 1) (hcomp : ¬ b.Prime) :
    kempnerDepthExec b < b := by
  obtain ⟨p, e, u, hp, he1, hu, hnd, heq⟩ := split_minFac_power b hb2
  have hp3 : 3 ≤ p := by
    rcases eq_or_lt_of_le hp.two_le with rfl | hgt
    · exfalso
      have h2b : 2 ∣ b := heq ▸ Nat.dvd_mul_right_of_dvd (dvd_pow_self 2 (by lia)) u
      have := Nat.mod_eq_zero_of_dvd h2b; lia
    · exact hgt
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hu) with rfl | hu_gt1
  · -- Pure odd prime power `b = p^e` with `e ≥ 2`
    have he2 : 2 ≤ e := by
      rcases eq_or_lt_of_le he1 with rfl | hgt
      · rw [Nat.pow_one, Nat.mul_one] at heq
        exact False.elim (hcomp (heq ▸ hp))
      · exact hgt
    have hlt : p * e < b := by rw [heq, Nat.mul_one]; exact odd_prime_mul_lt_pow hp3 e he2
    have hle : kempnerDepthExec b ≤ p * e := by
      rw [kempnerDepthExec_le_iff_dvd_factorial (by lia), heq, Nat.mul_one]
      exact prime_pow_dvd_mul_factorial p hp e
    exact lt_of_le_of_lt hle hlt
  · -- Distinct-coprime split `b = p^e * u` with `1 < p^e < b` and `1 < u < b`
    have hpe_gt1 : 1 < p ^ e := by
      have : p ≤ p ^ e := Nat.le_self_pow (by lia) p
      lia
    have hpe_lt : p ^ e < b := by
      rw [heq]
      calc p ^ e = p ^ e * 1 := (Nat.mul_one _).symm
        _ < p ^ e * u := Nat.mul_lt_mul_of_pos_left hu_gt1 (Nat.pow_pos hp.pos)
    have hu_lt : u < b := by
      rw [heq]
      calc u = 1 * u := (Nat.one_mul u).symm
        _ < p ^ e * u := Nat.mul_lt_mul_of_pos_right hpe_gt1 hu
    have hcop : Nat.Coprime (p ^ e) u := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
    have hdvd1 : p ^ e ∣ (b - 1).factorial := Nat.dvd_factorial (Nat.pow_pos hp.pos) (by lia)
    have hdvd2 : u ∣ (b - 1).factorial := Nat.dvd_factorial hu (by lia)
    have hdvd_peu : p ^ e * u ∣ (b - 1).factorial := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
    have hdvdB : b ∣ (b - 1).factorial := by rwa [← heq] at hdvd_peu
    have hle : kempnerDepthExec b ≤ b - 1 :=
      (kempnerDepthExec_le_iff_dvd_factorial (by lia)).mpr hdvdB
    lia

/-- **Lossless Harmonic-Depth Primality Law (`B2-T3` Headline Theorem):**
    For EVERY odd prime `a` and EVERY odd integer `b ≥ a`, the `#150` Kempner depth of the
    reduced denominator `d = den((a + b)/(ab))` equals `b` **if and only if** `b` is prime! -/
theorem harmonic_depth_eq_upper_iff_prime {a b : ℕ}
    (ha : a.Prime) (hodd_b : b % 2 = 1) (hle : a ≤ b) :
    kempnerDepthExec (harmonicDen a b) = b ↔ b.Prime := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha.pos hle
  have hb2 : 2 ≤ b := le_trans ha.two_le hle
  have hd_pos : 0 < harmonicDen a b := by
    unfold harmonicDen
    exact Nat.div_pos
      (Nat.le_of_dvd (Nat.mul_pos ha.pos hb_pos) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ha.pos hb_pos))
  constructor
  · -- Forward: K(d) = b ⇒ b.Prime
    intro hK
    by_contra hcomp
    have halt : a < b := lt_of_le_of_ne hle (fun heq => hcomp (heq ▸ ha))
    have hKb_lt : kempnerDepthExec b < b := kempnerDepthExec_lt_self_of_odd_composite hb2 hodd_b hcomp
    have hbdvd : b ∣ (b - 1).factorial :=
      (kempnerDepthExec_le_iff_dvd_factorial hb_pos).mp (by lia)
    by_cases hadvd : a ∣ b
    · -- Since `a ∣ b`, `a ∣ gcd(a+b, ab)`, hence `harmonicDen a b ∣ b`
      have hg_dvd : a ∣ Nat.gcd (a + b) (a * b) :=
        Nat.dvd_gcd (Nat.dvd_add (dvd_refl a) hadvd) (dvd_mul_right a b)
      have hd_dvd_b : harmonicDen a b ∣ b := by
        unfold harmonicDen
        rcases hg_dvd with ⟨t, ht⟩
        have hgt_dvd : a * t ∣ a * b := ht ▸ Nat.gcd_dvd_right (a + b) (a * b)
        have ht_dvd_b : t ∣ b := (Nat.mul_dvd_mul_iff_left ha.pos).mp hgt_dvd
        rw [ht, Nat.mul_div_mul_left b t ha.pos]
        exact Nat.div_dvd_of_dvd ht_dvd_b
      have hleK : kempnerDepthExec (harmonicDen a b) ≤ b - 1 :=
        (kempnerDepthExec_le_iff_dvd_factorial hd_pos).mpr (Nat.dvd_trans hd_dvd_b hbdvd)
      lia
    · -- `¬ a ∣ b` ⇒ `harmonicDen a b = a * b`, and `a * b ∣ (b - 1)!` since `a < b` & coprime!
      have hd_eq : harmonicDen a b = a * b := by
        simpa [Nat.pow_zero, Nat.one_mul] using
          ((harmonicDen_four_case_reduction ha hb_pos hadvd).1 rfl).2
      have hcop : Nat.Coprime a b := ha.coprime_iff_not_dvd.mpr hadvd
      have hadvd_fac : a ∣ (b - 1).factorial := Nat.dvd_factorial ha.pos (by lia)
      have hab_fac : a * b ∣ (b - 1).factorial := hcop.mul_dvd_of_dvd_of_dvd hadvd_fac hbdvd
      have hleK : kempnerDepthExec (harmonicDen a b) ≤ b - 1 :=
        (kempnerDepthExec_le_iff_dvd_factorial hd_pos).mpr (hd_eq ▸ hab_fac)
      lia
  · -- Backward: b.Prime ⇒ K(d) = b
    intro hb
    rcases eq_or_lt_of_le hle with rfl | hlt
    · -- Diagonal `b = a`: `gcd(2a, a^2) = a` (since `a` is odd prime!) so `d = a`
      have ha_odd : a % 2 = 1 := hodd_b
      have hnd2 : ¬ a ∣ 2 := by
        intro hd
        have : a ≤ 2 := Nat.le_of_dvd (by norm_num) hd
        have := ha.two_le; lia
      have hred := (harmonicDen_four_case_reduction ha Nat.zero_lt_one (ha.not_dvd_one)).2.1 rfl
        (by simpa [show 1 + 1 = 2 from rfl] using hnd2)
      have hd_eq : harmonicDen a a = a := by
        simpa [Nat.pow_one, Nat.mul_one] using hred.2
      rw [hd_eq]
      exact kempnerDepthExec_prime_eq ha
    · -- Off-diagonal primes `a < b`: `¬ a ∣ b`, so `d = a * b`, hence `K(a * b) = b`
      have hnd : ¬ a ∣ b := fun hd =>
        (ne_of_lt hlt) ((hb.eq_one_or_self_of_dvd a hd).resolve_left ha.ne_one)
      have hd_eq : harmonicDen a b = a * b := by
        simpa [Nat.pow_zero, Nat.one_mul] using
          ((harmonicDen_four_case_reduction ha hb.pos hnd).1 rfl).2
      rw [hd_eq]
      have hcop : Nat.Coprime a b := ha.coprime_iff_not_dvd.mpr hnd
      have hle_b : kempnerDepthExec (a * b) ≤ b := by
        rw [kempnerDepthExec_le_iff_dvd_factorial (Nat.mul_pos ha.pos hb.pos)]
        exact hcop.mul_dvd_of_dvd_of_dvd
          (Nat.dvd_factorial ha.pos (le_of_lt hlt))
          (Nat.dvd_factorial hb.pos (le_refl b))
      have hge_b : b ≤ kempnerDepthExec (a * b) := by
        have hdvd := (kempnerDepthExec_spec_nat (Nat.mul_pos ha.pos hb.pos)).1
        exact prime_le_of_dvd_factorial hb (Nat.dvd_trans (dvd_mul_left b a) hdvd)
      exact le_antisymm hle_b hge_b

-- ============================================================================
-- Section 3: Half-Factorial K-orial `AnchorSeq` (`N!/3!`) & Gaussian Pole Law
-- ============================================================================

/-- Shifted K-orial `AnchorSeq` (`factor (m + 1) = shift + m + 1`, so `prod m = (shift + m)! / shift!`).
    Setting `shift = 3` gives the canonical Half-Factorial schedule `N!/3!` (`4·5·6·7 = 840`). -/
def shiftedKorialAnchor (shift : ℕ) : AnchorSeq where
  factor
    | 0 => 1
    | m + 1 => shift + m + 1
  hpos
    | 0 => Nat.le_refl 1
    | m + 1 => by lia

/-- Exact telescoping identity `(shiftedKorialAnchor s).prod m * s! = (s + m)!`. -/
theorem shiftedKorialAnchor_prod_mul_factorial (shift m : ℕ) :
    (shiftedKorialAnchor shift).prod m * shift.factorial = (shift + m).factorial := by
  induction m with
  | zero => simp [AnchorSeq.prod]
  | succ k ih =>
    change (shiftedKorialAnchor shift).prod k * (shift + k + 1) * shift.factorial =
      (shift + (k + 1)).factorial
    have hcomm : (shiftedKorialAnchor shift).prod k * (shift + k + 1) * shift.factorial =
        (shift + k + 1) * ((shiftedKorialAnchor shift).prod k * shift.factorial) := by ring
    rw [hcomm, ih, show shift + (k + 1) = (shift + k) + 1 by ring, Nat.factorial_succ]

/-- Exact termination criterion for `shiftedKorialAnchor s`:
    terminates at `m` iff `cDen * s! ∣ (s + m)!` (exact valuation offset `+ v_p(s!)`). -/
theorem shiftedKorialAnchor_terminates_iff (shift m : ℕ) (x : FractionPair) :
    (mixedRadixPlaceExec (shiftedKorialAnchor shift) x m).rem = 0 ↔
      (terminalConvergent (euclideanFractionSigExec x)).cDen * shift.factorial ∣
        (shift + m).factorial := by
  rw [ef18_anchor_terminates_iff_dvd, ← shiftedKorialAnchor_prod_mul_factorial shift m]
  exact (Nat.mul_dvd_mul_iff_right (Nat.factorial_pos shift)).symm

/-- Canonical Half-Factorial `7!/3! = 840` checkpoint (`shift = 3, m = 4`). -/
theorem halfFactorial_korial_checkpoint_840 :
    (shiftedKorialAnchor 3).prod 4 = 840 := rfl

/-- **Gaussian Mirror Pole Dichotomy (`B2-T3`):**
    For `M^2 - r^2 = a * b` (with `r ≤ M`) and any odd prime `q ∣ (M^2 + r^2)`,
    `q` divides the mirror `a * b` **if and only if** `q` divides both `M` and `r`! -/
theorem gaussian_mirror_pole_dvd_mirror_iff_dvd_both {M r a b q : ℕ}
    (hrM : r ≤ M) (hmir : M ^ 2 - r ^ 2 = a * b)
    (hq : q.Prime) (hq_odd : q ≠ 2) (hpole : q ∣ M ^ 2 + r ^ 2) :
    q ∣ a * b ↔ q ∣ M ∧ q ∣ r := by
  constructor
  · intro hab
    have hsub : q ∣ M ^ 2 - r ^ 2 := hmir ▸ hab
    have hr2_le : r ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hrM 2
    have hsum : (M ^ 2 + r ^ 2) + (M ^ 2 - r ^ 2) = 2 * M ^ 2 := by lia
    have hdiff : (M ^ 2 + r ^ 2) - (M ^ 2 - r ^ 2) = 2 * r ^ 2 := by lia
    have h2M : q ∣ 2 * M ^ 2 := hsum ▸ Nat.dvd_add hpole hsub
    have h2r : q ∣ 2 * r ^ 2 := hdiff ▸ Nat.dvd_sub hpole hsub
    have hqM2 : q ∣ M ^ 2 := (hq.dvd_mul.mp h2M).resolve_left fun h2 =>
      hq_odd ((Nat.prime_two.eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one)
    have hqr2 : q ∣ r ^ 2 := (hq.dvd_mul.mp h2r).resolve_left fun h2 =>
      hq_odd ((Nat.prime_two.eq_one_or_self_of_dvd q h2).resolve_left hq.ne_one)
    exact ⟨hq.dvd_of_dvd_pow hqM2, hq.dvd_of_dvd_pow hqr2⟩
  · rintro ⟨hqM, hqr⟩
    rw [← hmir]
    exact Nat.dvd_sub (dvd_pow hqM (by norm_num)) (dvd_pow hqr (by norm_num))

-- ============================================================================
-- Section 4: Maximal Valuation Preservation & Joint Depth-Primorial Selector
-- ============================================================================

/-- Every prime `q ≠ a` retains its exact prime-power divisibility in `harmonicDen a b` (`B3-T3`). -/
theorem harmonicDen_prime_pow_dvd_iff_of_ne {a b q k : ℕ}
    (ha : a.Prime) (hb : 0 < b) (hq : q.Prime) (hne : q ≠ a) :
    q ^ k ∣ harmonicDen a b ↔ q ^ k ∣ b := by
  have hg_pos : 0 < Nat.gcd (a + b) (a * b) := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos ha.pos hb)
  obtain ⟨m, hm⟩ := dvd_prime_pow_of_only_prime ha hg_pos fun r hr hd => by
    by_contra hne_r; exact gcd_add_mul_coprime_prime ha hr hne_r hd
  have hcop_qa : Nat.Coprime (q ^ k) a := ((Nat.coprime_primes hq ha).mpr hne).pow_left k
  have hcop_qg : Nat.Coprime (q ^ k) (Nat.gcd (a + b) (a * b)) := by
    rw [hm]; exact hcop_qa.pow_right m
  have hmul : Nat.gcd (a + b) (a * b) * harmonicDen a b = a * b := by
    unfold harmonicDen
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right (a + b) (a * b))
  constructor
  · intro hd
    have h1 : q ^ k ∣ a * b := hmul ▸ dvd_mul_of_dvd_right hd _
    exact (hcop_qa.dvd_of_dvd_mul_left h1)
  · intro hb_dvd
    have h1 : q ^ k ∣ Nat.gcd (a + b) (a * b) * harmonicDen a b :=
      hmul.symm ▸ dvd_mul_of_dvd_right hb_dvd a
    exact hcop_qg.dvd_of_dvd_mul_left h1

private theorem strip_prime_factor {a : ℕ} (ha : a.Prime) :
    ∀ b : ℕ, 0 < b → ∃ e u : ℕ, 0 < u ∧ ¬ a ∣ u ∧ b = a ^ e * u := by
  intro b
  refine Nat.strongRecOn b ?_
  intro m ih hm
  by_cases hd : a ∣ m
  · have hlt : m / a < m := Nat.div_lt_self hm ha.one_lt
    have hpos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm hd) ha.pos
    obtain ⟨e, u, hu, hnd, heq⟩ := ih (m / a) hlt hpos
    refine ⟨e + 1, u, hu, hnd, ?_⟩
    calc m = a * (m / a) := (Nat.mul_div_cancel' hd).symm
      _ = a * (a ^ e * u) := by rw [heq]
      _ = a ^ (e + 1) * u := by rw [Nat.pow_succ]; ring
  · exact ⟨0, m, hm, hd, by rw [Nat.pow_zero, Nat.one_mul]⟩

/-- **Exact Maximal-Exponent Preservation Across All Prime-Power Schedules (`B3-T3`):**
    For prime `a`, `0 < b`, and any schedule exponent cap `E_cap ≥ 1` (`1` = primorial/squarefree,
    `2` = squarorial/cubefree, `3` = cuborial/4th-power-free):
    `harmonicDen a b` clears all `(E_cap + 1)`-th prime powers **if and only if** `b` does! -/
theorem harmonicDen_exp_cap_iff {a b E_cap : ℕ}
    (ha : a.Prime) (hb : 0 < b) (hE : 1 ≤ E_cap) :
    (∀ q : ℕ, q.Prime → ¬ q ^ (E_cap + 1) ∣ harmonicDen a b) ↔
    (∀ q : ℕ, q.Prime → ¬ q ^ (E_cap + 1) ∣ b) := by
  obtain ⟨e, u, hu, hnd, heq⟩ := strip_prime_factor ha b hb
  have h4 := harmonicDen_four_case_reduction (e := e) ha hu hnd
  have ha_iff : (¬ a ^ (E_cap + 1) ∣ harmonicDen a b) ↔ (¬ a ^ (E_cap + 1) ∣ b) := by
    have ha2_dvd : a ^ 2 ∣ a ^ (E_cap + 1) := Nat.pow_dvd_pow a (by lia)
    have hnot_au : ¬ a ^ 2 ∣ a * u := by
      intro hd
      have : a * a ∣ a * u := by rw [sq] at hd; exact hd
      exact hnd ((Nat.mul_dvd_mul_iff_left ha.pos).mp this)
    cases e with
    | zero =>
      have hd_eq : harmonicDen a b = a * u := by
        have h0 := (h4.1 rfl).2
        simpa [heq, Nat.pow_zero, Nat.one_mul] using h0
      have hb_eq : b = u := by simpa [Nat.pow_zero, Nat.one_mul] using heq
      have hL : ¬ a ^ (E_cap + 1) ∣ harmonicDen a b := fun hd => hnot_au (hd_eq ▸ Nat.dvd_trans ha2_dvd hd)
      have hR : ¬ a ^ (E_cap + 1) ∣ b := fun hd =>
        hnd (hb_eq ▸ Nat.dvd_trans (dvd_pow_self a (by lia)) hd)
      exact ⟨fun _ => hR, fun _ => hL⟩
    | succ e' =>
      cases e' with
      | zero =>
        by_cases h1u : a ∣ 1 + u
        · have hd_eq : harmonicDen a b = u := by
            have h3 := (h4.2.2.1 rfl h1u).2
            simpa [heq] using h3
          have hb_eq : b = a * u := by simpa [Nat.pow_one] using heq
          have hL : ¬ a ^ (E_cap + 1) ∣ harmonicDen a b := fun hd =>
            hnd (hd_eq ▸ Nat.dvd_trans (dvd_pow_self a (by lia)) hd)
          have hR : ¬ a ^ (E_cap + 1) ∣ b := fun hd =>
            hnot_au (hb_eq ▸ Nat.dvd_trans ha2_dvd hd)
          exact ⟨fun _ => hR, fun _ => hL⟩
        · have hd_eq : harmonicDen a b = b := by
            have h2 := (h4.2.1 rfl h1u).2
            simpa [heq] using h2
          rw [hd_eq]
      | succ e'' =>
        have hd_eq : harmonicDen a b = b := by
          have h2 := (h4.2.2.2 (by lia)).2
          simpa [heq] using h2
        rw [hd_eq]
  constructor
  · intro h q hq
    by_cases hqa : q = a
    · exact hqa ▸ ha_iff.mp (h a ha)
    · exact fun hd => h q hq ((harmonicDen_prime_pow_dvd_iff_of_ne ha hb hq hqa).mpr hd)
  · intro h q hq
    by_cases hqa : q = a
    · exact hqa ▸ ha_iff.mpr (h a ha)
    · exact fun hd => h q hq ((harmonicDen_prime_pow_dvd_iff_of_ne ha hb hq hqa).mp hd)

/-- **Joint Factorial-Depth & Squarefree (Primorial) Selector Theorem (`B3-T3`):**
    For every odd prime `a` and odd `b ≥ a`, requiring BOTH `K(d) = b` and squarefree `d`
    (primorial termination) has the exact same truth set as `b.Prime`! -/
theorem joint_harmonic_depth_and_squarefree_iff_prime {a b : ℕ}
    (ha : a.Prime) (hodd_b : b % 2 = 1) (hle : a ≤ b) :
    (kempnerDepthExec (harmonicDen a b) = b ∧
      ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ harmonicDen a b) ↔ b.Prime := by
  constructor
  · exact fun h => (harmonic_depth_eq_upper_iff_prime ha hodd_b hle).mp h.1
  · intro hb
    refine ⟨(harmonic_depth_eq_upper_iff_prime ha hodd_b hle).mpr hb, ?_⟩
    rw [harmonicDen_exp_cap_iff ha hb.pos (le_refl 1)]
    intro q hq hq2
    have hq_dvd_b : q ∣ b := Nat.dvd_trans (dvd_pow_self q (by norm_num)) hq2
    have hqb : q = b := (hb.eq_one_or_self_of_dvd q hq_dvd_b).resolve_left hq.ne_one
    subst hqb
    have hle_sq : q ^ 2 ≤ q := Nat.le_of_dvd hb.pos hq2
    nlinarith [hb.two_le]

#print axioms harmonicDen_eq_efs_cDen
#print axioms harmonicDen_four_case_reduction
#print axioms kempnerDepthExec_le_iff_dvd_factorial
#print axioms kempnerDepthExec_prime_eq
#print axioms kempnerDepthExec_lt_self_of_odd_composite
#print axioms harmonic_depth_eq_upper_iff_prime
#print axioms shiftedKorialAnchor_prod_mul_factorial
#print axioms shiftedKorialAnchor_terminates_iff
#print axioms halfFactorial_korial_checkpoint_840
#print axioms gaussian_mirror_pole_dvd_mirror_iff_dvd_both
#print axioms harmonicDen_prime_pow_dvd_iff_of_ne
#print axioms harmonicDen_exp_cap_iff
#print axioms joint_harmonic_depth_and_squarefree_iff_prime

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HarmonicDepthPrimalityAndKorialSchedule
