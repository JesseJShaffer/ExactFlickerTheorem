module

public import Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
public import Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
public import Goldbach.Research.PairedContinuation.Batch18PredictiveLPFCapAndAnchorSwitching
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachReflectedFourthRootShadowBridge

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch18PredictiveLPFCapAndAnchorSwitching
open FlickerWaveform.PrimeFlicker_Definitions
  (clockPeriod clockPhaseInt clockPhaseNat clockPhaseNat_lt_period clockPhaseInt_bounds dvd_wave_iff_clock)

@[expose] public section

/-!
# Reflected Fourth-Root Shadow Floor (`#128`), Signed Mirror Borrow, `G2.56` `F37` & `R5-GUARD-GB1`

Pure discrete `ℕ`/`ℤ` (`LAW-4` & `LAW-5` clean: `module` line 1, `public import` only,
zero `ℝ`/`ℂ`/analytic imports, zero `RH` imports):
1. Pure `PA-PA` reflected fourth-root shell carrier `T_E := reflectedFourthRootCarrier S E`,
   `m = -2` quadratic shadow floor, and `HasGoldbachPair E` transfer (`0` `P-2`/`SQ-A` leakage).
2. Pure-`ℤ` signed mirror borrow `goldbachMirrorBorrow` (`divmod` identity + `mkReflectedWaveAddress`
   link), `G2.56` reduced `F37` shift congruence on `E ↦ E + Δ`, and `F37` upper-arm phase shift.
3. Formal `R5-GUARD-GB1` (`E02 → E04` / `E08 → E10` `+2` mod-3 rail-flip `q = 3` blocking) vs.
   `+6` same-rail mod-3 retention (`3 ∣ (E + 6 - p) ↔ 3 ∣ (E - p)`).
-/

-- ============================================================================
-- SECTION 1: STRICTLY PURE `PA-PA` REFLECTED SHELL CARRIER `T_E` & GOLDBACH FLOOR
-- ============================================================================

/-- Reflected fourth-root shell carrier `T_E = {n ∈ fourthRootCarrier S : n < E ∧ Nat.Prime (E - n)}`
    (strictly pure `PA-PA` complement filter, `0` `P-2`/`SQ-A` leakage). -/
def reflectedFourthRootCarrier (S E : ℕ) : Finset ℕ :=
  (fourthRootCarrier S).filter (fun n => n < E ∧ Nat.Prime (E - n))

theorem reflectedFourthRootCarrier_subset (S E : ℕ) :
    reflectedFourthRootCarrier S E ⊆ fourthRootCarrier S :=
  Finset.filter_subset _ _

/-- Every prime element `n ∈ reflectedFourthRootCarrier S E` (`1 ≤ S`) forms a strictly pure
    `PA-PA` `UnifiedPrimeCarrier` pair `(n, E - n)` (`2 ≤ n`, `2 ≤ E - n`). -/
theorem reflectedFourthRootCarrier_prime_iff_pa_pa {S E n : ℕ} (hS : 1 ≤ S)
    (hn : n ∈ reflectedFourthRootCarrier S E) :
    Nat.Prime n ↔ (2 ≤ n ∧ 2 ≤ E - n ∧ n < E ∧ IsCarrierPrime n ∧ IsCarrierPrime (E - n)) := by
  obtain ⟨hn_T, hn_lt, hEn_pr⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn_lo, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn_T).1
  have hn2 : 2 ≤ n := by nlinarith
  exact ⟨fun hpr => ⟨hn2, hEn_pr.two_le, hn_lt, hpr, hEn_pr⟩, fun h => h.2.2.2.1⟩

/-- Pure-`ℤ` `m = -2` triple-annihilating quadratic shadow floor on `reflectedFourthRootCarrier S E`. -/
theorem reflected_quadratic_shadow_floor {S E : ℕ} (hS : 1 ≤ S) :
    3 * ((reflectedFourthRootCarrier S E).card : ℤ) -
        3 * (shadowS1 (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ) +
        2 * (shadowEPairs (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ) ≤
      3 * (((reflectedFourthRootCarrier S E).filter Nat.Prime).card : ℤ) := by
  have h := quadratic_shadow_floor_le_three_mul_primes hS (reflectedFourthRootCarrier_subset S E)
  linarith

/-- Positive reflected `m = -2` quadratic shadow floor certifies `HasGoldbachPair E`
    strictly via pure `PA-PA` pairs inside `reflectedFourthRootCarrier S E`. -/
theorem hasGoldbachPair_of_pos_reflected_quadratic_shadow_floor {S E : ℕ} (hS : 1 ≤ S)
    (hpos : 0 < 3 * ((reflectedFourthRootCarrier S E).card : ℤ) -
        3 * (shadowS1 (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ) +
        2 * (shadowEPairs (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ)) :
    HasGoldbachPair E := by
  obtain ⟨n, hn_mem, hn_pr⟩ := exists_prime_of_pos_quadratic_shadow_floor
    hS (reflectedFourthRootCarrier_subset S E) (by linarith)
  obtain ⟨hn2, hEn2, hn_lt, hn_ca, hEn_ca⟩ :=
    (reflectedFourthRootCarrier_prime_iff_pa_pa hS hn_mem).mp hn_pr
  have hn_le : n ≤ E := Nat.le_of_lt hn_lt
  by_cases hle : n ≤ E - n
  · have hadd := Nat.add_le_add_left hle n; rw [Nat.add_sub_of_le hn_le] at hadd
    exact ⟨n, hn2, (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr (by linarith), hn_ca, hEn_ca⟩
  · have hadd := Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge hle)) (E - n)
    rw [Nat.add_sub_of_le hn_le] at hadd
    exact ⟨E - n, hEn2, (Nat.le_div_iff_mul_le (Nat.succ_pos 1)).mpr (by linarith),
      hEn_ca, (Nat.sub_sub_self hn_le).symm ▸ hn_ca⟩

/-- Stage 8 `GoldbachPrimePair E` transfer from positive reflected quadratic shadow floor. -/
theorem goldbachPrimePair_of_pos_reflected_quadratic_shadow_floor {S E : ℕ} (hS : 1 ≤ S)
    (hpos : 0 < 3 * ((reflectedFourthRootCarrier S E).card : ℤ) -
        3 * (shadowS1 (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ) +
        2 * (shadowEPairs (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ)) :
    Nonempty (Goldbach.limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) :=
  hasGoldbachPair_iff_goldbachPrimePair.mp (hasGoldbachPair_of_pos_reflected_quadratic_shadow_floor hS hpos)

-- ============================================================================
-- SECTION 2: PURE-`ℤ` SIGNED MIRROR BORROW & `G2.56` REDUCED `F37` BRIDGE
-- ============================================================================

/-- Pure-`ℤ` signed mirror borrow indicator for `(E - x) / d` and `(E - x) % d`. -/
def goldbachMirrorBorrow (E x d : ℤ) : ℤ :=
  if d ≤ 0 then 0 else if x % d > E % d then 1 else 0

private theorem int_div_mod_unique {a d q r : ℤ} (hd : 0 < d)
    (heq : d * q + r = a) (hr0 : 0 ≤ r) (hrd : r < d) : (a / d, a % d) = (q, r) := by
  have hdm := Int.mul_ediv_add_emod a d
  have ha0 := Int.emod_nonneg a hd.ne'; have had := Int.emod_lt_of_pos a hd
  have hq : a / d = q := by
    rcases lt_trichotomy (a / d) q with hlt | heq_q | hgt
    · have h1 := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt) (le_of_lt hd)
      have hmul : d * (a / d + 1) = d * (a / d) + d := by ring
      linarith
    · exact heq_q
    · have h1 := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hgt) (le_of_lt hd)
      have hmul : d * (q + 1) = d * q + d := by ring
      linarith
  exact Prod.ext hq (by rw [hq] at hdm; linarith)

/-- Exact pure-`ℤ` signed mirror borrow `(div, mod)` identity for all `E x d : ℤ` with `0 < d`. -/
theorem goldbachMirrorBorrow_divmod (E x d : ℤ) (hd : 0 < d) :
    ((E - x) / d, (E - x) % d) =
      (E / d - x / d - goldbachMirrorBorrow E x d, E % d - x % d + d * goldbachMirrorBorrow E x d) := by
  have hE := Int.mul_ediv_add_emod E d; have hx := Int.mul_ediv_add_emod x d
  have hE0 := Int.emod_nonneg E hd.ne'; have hEd := Int.emod_lt_of_pos E hd
  have hx0 := Int.emod_nonneg x hd.ne'; have hxd := Int.emod_lt_of_pos x hd
  set b := goldbachMirrorBorrow E x d
  have heq : d * (E / d - x / d - b) + (E % d - x % d + d * b) = E - x := by
    calc d * (E / d - x / d - b) + (E % d - x % d + d * b)
        = (d * (E / d) + E % d) - (d * (x / d) + x % d) := by ring
      _ = E - x := by rw [hE, hx]
  have hr_bounds : 0 ≤ E % d - x % d + d * b ∧ E % d - x % d + d * b < d := by
    by_cases hgt : x % d > E % d
    · have hb : b = 1 := by
        dsimp only [b, goldbachMirrorBorrow]
        simp only [not_le.mpr hd, hgt, ite_false, ite_true]
      rw [hb]; exact ⟨by linarith, by linarith⟩
    · have hb : b = 0 := by
        dsimp only [b, goldbachMirrorBorrow]
        simp only [not_le.mpr hd, hgt, ite_false]
      rw [hb]; exact ⟨by linarith, by linarith⟩
  exact int_div_mod_unique hd heq hr_bounds.1 hr_bounds.2

/-- Exact match between `(mkReflectedWaveAddress hA haE)` (`borrow`, `tU`, `rU`) and
    `goldbachMirrorBorrow (E : ℤ) (a : ℤ) (A : ℤ)`. -/
theorem mkReflectedWaveAddress_borrow_eq_goldbachMirrorBorrow {A E a : ℕ}
    (hA : 1 ≤ A) (haE : a ≤ E) :
    (((mkReflectedWaveAddress hA haE).borrow : ℕ) : ℤ) =
      goldbachMirrorBorrow (E : ℤ) (a : ℤ) (A : ℤ) ∧
    (((mkReflectedWaveAddress hA haE).tU : ℕ) : ℤ) =
      (E : ℤ) / (A : ℤ) - (a : ℤ) / (A : ℤ) - goldbachMirrorBorrow (E : ℤ) (a : ℤ) (A : ℤ) ∧
    (((mkReflectedWaveAddress hA haE).rU : ℕ) : ℤ) =
      (E : ℤ) % (A : ℤ) - (a : ℤ) % (A : ℤ) + (A : ℤ) * goldbachMirrorBorrow (E : ℤ) (a : ℤ) (A : ℤ) := by
  have hAZ : (0 : ℤ) < (A : ℤ) := Int.natCast_pos.mpr hA
  have hmodE : ((E % A : ℕ) : ℤ) = (E : ℤ) % (A : ℤ) := Int.natCast_emod E A
  have hmoda : ((a % A : ℕ) : ℤ) = (a : ℤ) % (A : ℤ) := Int.natCast_emod a A
  have hborrow : (((mkReflectedWaveAddress hA haE).borrow : ℕ) : ℤ) =
      goldbachMirrorBorrow (E : ℤ) (a : ℤ) (A : ℤ) := by
    by_cases hlt : E % A < a % A
    · have hltZ : (a : ℤ) % (A : ℤ) > (E : ℤ) % (A : ℤ) := by
        rw [← hmodE, ← hmoda]; exact Int.ofNat_lt.mpr hlt
      have hL : (((mkReflectedWaveAddress hA haE).borrow : ℕ) : ℤ) = 1 := by
        dsimp only [mkReflectedWaveAddress]; simp only [hlt, ite_true]; norm_num
      have hR : goldbachMirrorBorrow (E : ℤ) (a : ℤ) (A : ℤ) = 1 := by
        dsimp only [goldbachMirrorBorrow]
        simp only [not_le.mpr hAZ, hltZ, ite_false, ite_true]
      exact hL.trans hR.symm
    · have hleZ : ¬ ((a : ℤ) % (A : ℤ) > (E : ℤ) % (A : ℤ)) := by
        rw [← hmodE, ← hmoda]; exact fun h => hlt (Int.ofNat_lt.mp h)
      have hL : (((mkReflectedWaveAddress hA haE).borrow : ℕ) : ℤ) = 0 := by
        dsimp only [mkReflectedWaveAddress]; simp only [hlt, ite_false]; norm_num
      have hR : goldbachMirrorBorrow (E : ℤ) (a : ℤ) (A : ℤ) = 0 := by
        dsimp only [goldbachMirrorBorrow]
        simp only [not_le.mpr hAZ, hleZ, ite_false]
      exact hL.trans hR.symm
  have hdm := goldbachMirrorBorrow_divmod (E : ℤ) (a : ℤ) (A : ℤ) hAZ
  have hsubZ : ((E - a : ℕ) : ℤ) = (E : ℤ) - (a : ℤ) := Int.ofNat_sub haE
  refine ⟨hborrow, ?_, ?_⟩
  · change (((E - a) / A : ℕ) : ℤ) = _; rw [Int.natCast_ediv, hsubZ]; exact congrArg Prod.fst hdm
  · change (((E - a) % A : ℕ) : ℤ) = _; rw [Int.natCast_emod, hsubZ]; exact congrArg Prod.snd hdm

private theorem dvd_sub_iff_mod_eq {X M v : ℕ} (hXM : X ≤ M) :
    v ∣ M - X ↔ X % v = M % v := by
  constructor
  · rintro ⟨k, hk⟩
    have hM : M = X + v * k := by rw [← hk, Nat.add_sub_of_le hXM]
    rw [hM, Nat.add_mul_mod_self_left]
  · intro hmod
    have hMZ : ((v * (M / v) + M % v : ℕ) : ℤ) = (M : ℤ) :=
      congrArg (fun n : ℕ => (n : ℤ)) (Nat.div_add_mod M v)
    have hXZ : ((v * (X / v) + X % v : ℕ) : ℤ) = (X : ℤ) :=
      congrArg (fun n : ℕ => (n : ℤ)) (Nat.div_add_mod X v)
    simp only [Nat.cast_add, Nat.cast_mul] at hMZ hXZ
    have hZ : ((M - X : ℕ) : ℤ) = (v : ℤ) * ((M / v - X / v : ℕ) : ℤ) := by
      rw [hmod] at hXZ
      rw [Int.ofNat_sub hXM, Int.ofNat_sub (Nat.div_le_div_right hXM)]
      linarith
    exact Int.natCast_dvd_natCast.mp ⟨((M / v - X / v : ℕ) : ℤ), hZ⟩

/-- **`G2.56` Reduced `F37` Bridge Under Reflected Carrier Shifts `E ↦ E + Δ`:**
    Wires `goldbach_reduced_f37_shift_congruence_exact` directly to upper-arm divisibility
    `v ∣ (E + Δ - (A * tStep + r))` and `k`-step lifting without large modular inverses. -/
theorem reflected_shift_reduced_f37_bridge
    (A E Δ v tStep r : ℕ) (hv : 0 < v) (_hr : r ≤ E + Δ) (hgs : Nat.gcd A v ∣ (E + Δ - r)) :
    let g := Nat.gcd A v; let A' := A / g; let s' := (E + Δ - r) / g; let T := v / g
    (0 < g ∧ g * A' = A ∧ g * s' = E + Δ - r ∧ g * T = v ∧ Nat.Coprime A' T) ∧
    ((A' * tStep) % T = s' % T ↔ (A * tStep) % v = (E + Δ - r) % v) ∧
    (A * tStep + r ≤ E + Δ → (v ∣ (E + Δ - (A * tStep + r)) ↔ (A' * tStep) % T = s' % T)) ∧
    (∀ k : ℕ, A' ∣ s' + k * T → (A * ((s' + k * T) / A')) % v = (E + Δ - r) % v) := by
  intro g A' s' T
  have hG256 := goldbach_reduced_f37_shift_congruence_exact A (E + Δ - r) v tStep hv hgs
  refine ⟨hG256.1, hG256.2.1, ?_, hG256.2.2⟩
  intro hfit
  have hsub : E + Δ - (A * tStep + r) = (E + Δ - r) - A * tStep := by
    rw [Nat.add_comm (A * tStep) r, ← Nat.sub_sub]
  rw [hsub, dvd_sub_iff_mod_eq (Nat.le_sub_of_add_le hfit), hG256.2.1]

private theorem nat_eq_of_modEq_lt {a b m : ℕ} (ha : a < m) (hb : b < m)
    (hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (m : ℤ)]) : a = b := by
  apply Int.ofNat.inj
  have haE : (a : ℤ) % (m : ℤ) = (a : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg a) (Int.ofNat_lt.mpr ha)
  have hbE : (b : ℤ) % (m : ℤ) = (b : ℤ) := Int.emod_eq_of_lt (Int.natCast_nonneg b) (Int.ofNat_lt.mpr hb)
  have hm : (a : ℤ) % (m : ℤ) = (b : ℤ) % (m : ℤ) := hmod
  exact haE.symm.trans (hm.trans hbE)

/-- **`F37` Upper-Arm Phase Transport Under Target Shift `E ↦ E + Δ`:**
    Shifting `E ↦ E + Δ` advances `upperWavePhaseInverted` by `targetPhaseShift A p e Δ`,
    collapsing identically when `p ^ e ∣ Δ`. -/
theorem upperWavePhaseInverted_target_shift {A p e E Δ r : ℕ}
    (hp : Nat.Prime p) (hcop : Nat.Coprime A (p ^ e)) :
    upperWavePhaseInverted A p e (E + Δ) r =
      (upperWavePhaseInverted A p e E r + targetPhaseShift A p e Δ) % (p ^ e) ∧
    (p ^ e ∣ Δ → upperWavePhaseInverted A p e (E + Δ) r = upperWavePhaseInverted A p e E r) := by
  set m := p ^ e
  have hm_pos : 0 < m := Nat.pow_pos hp.pos
  have hg1 : A.gcd m = 1 := hcop
  have hT_eq : clockPeriod A m = m := by unfold clockPeriod; rw [hg1, Nat.div_one]
  have hT_ne0 : (clockPeriod A m == 0) = false := by rw [hT_eq]; exact beq_false_of_ne (Nat.ne_of_gt hm_pos)
  have hprop : ∀ u : ℤ, clockPhaseNat A m u < m ∧ (clockPhaseNat A m u : ℤ) = clockPhaseInt A m u ∧
      (m : ℤ) ∣ (A : ℤ) * (clockPhaseNat A m u : ℤ) + u := fun u =>
    let hint : (clockPhaseNat A m u : ℤ) = clockPhaseInt A m u :=
      Int.toNat_of_nonneg (clockPhaseInt_bounds (A := A) (m := m) u hm_pos).1
    ⟨by simpa [hT_eq] using clockPhaseNat_lt_period (A := A) (m := m) u hm_pos, hint, by
      rw [dvd_wave_iff_clock (A := A) (m := m) (clockPhaseNat A m u : ℤ) u hm_pos]
      exact ⟨by rw [hg1]; exact Int.one_dvd _, by rw [hT_eq, ← hint]⟩⟩
  set bU := upperWavePhaseInverted A p e E r
  set bNew := upperWavePhaseInverted A p e (E + Δ) r
  set bΔ := clockPhaseNat A m (Δ : ℤ)
  have hbU_eq : bU = clockPhaseNat A m ((r : ℤ) - (E : ℤ)) :=
    (upperWavePhase_eq_lower_add_targetShift (A := A) (e := e) (E := E) (r := r) hp hcop).1
  have hbNew_eq : bNew = clockPhaseNat A m ((r : ℤ) - ((E + Δ : ℕ) : ℤ)) :=
    (upperWavePhase_eq_lower_add_targetShift (A := A) (e := e) (E := E + Δ) (r := r) hp hcop).1
  have hU := hprop ((r : ℤ) - (E : ℤ)); rw [← hbU_eq] at hU
  have hNew := hprop ((r : ℤ) - ((E + Δ : ℕ) : ℤ)); rw [← hbNew_eq] at hNew
  have hΔ := hprop (Δ : ℤ)
  have htShift_eq : targetPhaseShift A p e Δ = (m - bΔ) % m := by
    dsimp only [targetPhaseShift]
    have hT_ne0' : (clockPeriod A (p ^ e) == 0) = false := hT_ne0
    have hT_eq' : clockPeriod A (p ^ e) = m := hT_eq
    rw [hT_ne0', hT_eq']; simp only [Bool.false_eq_true, ite_false]; rfl
  set lhs := (bU + targetPhaseShift A p e Δ) % m
  have hlhs_lt : lhs < m := Nat.mod_lt _ hm_pos
  have hlhs_nat : lhs = (bU + (m - bΔ)) % m := by
    dsimp only [lhs]; rw [htShift_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hlhs_mod : (lhs : ℤ) ≡ (bU : ℤ) - (bΔ : ℤ) [ZMOD (m : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hq := Nat.div_add_mod (bU + (m - bΔ)) m; rw [← hlhs_nat] at hq
    have hqZ := congrArg (fun x : ℕ => (x : ℤ)) hq
    have hsubZ : ((m - bΔ : ℕ) : ℤ) = (m : ℤ) - (bΔ : ℤ) := Int.ofNat_sub (Nat.le_of_lt hΔ.1)
    simp only [Nat.cast_add, Nat.cast_mul] at hqZ
    rw [hsubZ] at hqZ
    exact ⟨(((bU + (m - bΔ)) / m : ℕ) : ℤ) - 1, by linarith⟩
  have hdvd_lhs : (m : ℤ) ∣ (A : ℤ) * (lhs : ℤ) + ((r : ℤ) - ((E + Δ : ℕ) : ℤ)) := by
    have hrew : ((A : ℤ) * (bU : ℤ) + ((r : ℤ) - (E : ℤ))) - ((A : ℤ) * (bΔ : ℤ) + (Δ : ℤ)) =
        (A : ℤ) * ((bU : ℤ) - (bΔ : ℤ)) + ((r : ℤ) - ((E + Δ : ℕ) : ℤ)) := by rw [Nat.cast_add]; ring
    have hdvd_diff : (m : ℤ) ∣ (A : ℤ) * ((bU : ℤ) - (bΔ : ℤ)) + ((r : ℤ) - ((E + Δ : ℕ) : ℤ)) :=
      hrew ▸ Int.dvd_sub hU.2.2 hΔ.2.2
    rcases Int.modEq_iff_dvd.mp hlhs_mod with ⟨k, hk⟩
    have hAk := congrArg ((A : ℤ) * ·) hk
    have hstep : (A : ℤ) * (lhs : ℤ) + ((r : ℤ) - ((E + Δ : ℕ) : ℤ)) =
        ((A : ℤ) * ((bU : ℤ) - (bΔ : ℤ)) + ((r : ℤ) - ((E + Δ : ℕ) : ℤ))) - (A : ℤ) * ((m : ℤ) * k) := by linarith
    rw [hstep]; exact Int.dvd_sub hdvd_diff ⟨(A : ℤ) * k, by ring⟩
  have hlhs_mod_bNew : (lhs : ℤ) ≡ (bNew : ℤ) [ZMOD (m : ℤ)] := by
    have hclk := (dvd_wave_iff_clock (A := A) (m := m) (lhs : ℤ) ((r : ℤ) - ((E + Δ : ℕ) : ℤ)) hm_pos).mp hdvd_lhs
    rw [hT_eq, ← hNew.2.1] at hclk; exact hclk.2
  have hmain : bNew = lhs := (nat_eq_of_modEq_lt hlhs_lt hNew.1 hlhs_mod_bNew).symm
  refine ⟨hmain, fun hmΔ => ?_⟩
  have h0mod := (dvd_wave_iff_clock (A := A) (m := m) 0 (Δ : ℤ) hm_pos).mp
    (by rw [Int.mul_zero, Int.zero_add]; exact Int.natCast_dvd_natCast.mpr hmΔ)
  rw [hT_eq, ← hΔ.2.1] at h0mod
  have hbΔ0 : bΔ = 0 := (nat_eq_of_modEq_lt hm_pos hΔ.1 h0mod.2).symm
  rw [hmain]; dsimp only [lhs]; rw [htShift_eq, hbΔ0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
  exact Nat.mod_eq_of_lt hU.1

-- ============================================================================
-- SECTION 3: FORMAL `R5-GUARD-GB1` (MOD-3 RAIL FLIP) VS. `+6` RETENTION
-- ============================================================================

theorem classifyEvenMod12_eq_E02_or_E08_iff (E : ℕ) :
    (classifyEvenMod12 E = .E02 ∨ classifyEvenMod12 E = .E08) ↔ (E % 12 = 2 ∨ E % 12 = 8) := by
  have hlt : E % 12 < 12 := Nat.mod_lt E (Nat.succ_pos 11)
  unfold classifyEvenMod12
  match hr : E % 12 with
  | 2 => exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  | 8 => exact ⟨fun _ => Or.inr rfl, fun _ => Or.inr rfl⟩
  | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 11 =>
    exact ⟨(fun h => by rcases h with hc | hc <;> cases hc),
      (fun h => by rcases h with hc | hc <;> cases hc)⟩
  | n + 12 => exact False.elim (by rw [hr] at hlt; linarith)

theorem classifyEvenMod12_plus2_of_E02_or_E08 {E : ℕ}
    (hRail : classifyEvenMod12 E = .E02 ∨ classifyEvenMod12 E = .E08) :
    (E % 12 = 2 ∨ E % 12 = 8) ∧ E % 3 = 2 ∧
    (classifyEvenMod12 (E + 2) = .E04 ∨ classifyEvenMod12 (E + 2) = .E10) := by
  have h12 := (classifyEvenMod12_eq_E02_or_E08_iff E).mp hRail
  have h3 : E % 3 = 2 := by
    rw [(Nat.mod_mod_of_dvd E ⟨4, rfl⟩).symm]
    rcases h12 with h2 | h8 <;> [rw [h2]; rw [h8]]
  have hnext : classifyEvenMod12 (E + 2) = .E04 ∨ classifyEvenMod12 (E + 2) = .E10 := by
    have hadd : (E + 2) % 12 = (E % 12 + 2) % 12 := by rw [Nat.add_mod, show 2 % 12 = 2 from rfl]
    unfold classifyEvenMod12
    rcases h12 with h2 | h8 <;> [ (rw [hadd, h2]; exact Or.inl rfl); (rw [hadd, h8]; exact Or.inr rfl) ]
  exact ⟨h12, h3, hnext⟩

/-- **`R5-GUARD-GB1` (Mod-3 Rail Flip Blocking on `E02 → E04` & `E08 → E10`):**
    On `E02` and `E08`, every Goldbach prime pair `(p, E - p)` with `3 < p` and `3 < E - p`
    satisfies `p % 3 = 1 ∧ (E - p) % 3 = 1`; thus `E ↦ E + 2` (`E02 → E04` / `E08 → E10`)
    forces `3 ∣ (E + 2 - p)` and blocks `100%` of old `W0` primes `p > 3` via `q = 3`. -/
theorem r5_guard_gb1_mod3_rail_flip_blocking {E p : ℕ}
    (hRail : classifyEvenMod12 E = .E02 ∨ classifyEvenMod12 E = .E08)
    (hp3 : 3 < p) (hEp3 : 3 < E - p) (hp_pr : Nat.Prime p) (hEp_pr : Nat.Prime (E - p)) :
    (E % 12 = 2 ∨ E % 12 = 8) ∧ (classifyEvenMod12 (E + 2) = .E04 ∨ classifyEvenMod12 (E + 2) = .E10) ∧
    p % 3 = 1 ∧ (E - p) % 3 = 1 ∧ (E + 2 - p) % 3 = 0 ∧ 3 ∣ (E + 2 - p) ∧ ¬ Nat.Prime (E + 2 - p) := by
  obtain ⟨h12, hE3, hnext⟩ := classifyEvenMod12_plus2_of_E02_or_E08 hRail
  have hpE : p ≤ E := by by_contra hlt; rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hlt)] at hEp3; linarith
  have hp_ne0 : p % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).mp (Nat.dvd_of_mod_eq_zero h); linarith
  have hEp_ne0 : (E - p) % 3 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hEp_pr).mp (Nat.dvd_of_mod_eq_zero h); linarith
  have hsum : ((E - p) % 3 + p % 3) % 3 = 2 := by have hm := mod_add_sub_eq (m := 3) hpE; rwa [hE3] at hm
  have hltp : p % 3 < 3 := Nat.mod_lt p (Nat.succ_pos 2)
  have hltu : (E - p) % 3 < 3 := Nat.mod_lt (E - p) (Nat.succ_pos 2)
  have hmod1 : p % 3 = 1 ∧ (E - p) % 3 = 1 := by
    match hrp : p % 3 with
    | 0 => exact False.elim (hp_ne0 hrp)
    | 2 =>
      rw [hrp] at hsum
      match hru : (E - p) % 3 with
      | 0 => exact False.elim (hEp_ne0 hru)
      | 1 | 2 => rw [hru] at hsum; cases hsum
      | n + 3 => exact False.elim (by rw [hru] at hltu; linarith)
    | 1 =>
      rw [hrp] at hsum
      match hru : (E - p) % 3 with
      | 0 => exact False.elim (hEp_ne0 hru)
      | 1 => exact ⟨rfl, rfl⟩
      | 2 => rw [hru] at hsum; cases hsum
      | n + 3 => exact False.elim (by rw [hru] at hltu; linarith)
    | n + 3 => exact False.elim (by rw [hrp] at hltp; linarith)
  have hmod0 : (E + 2 - p) % 3 = 0 := by rw [Nat.sub_add_comm hpE, Nat.add_mod, hmod1.2]
  have hdvd3 : 3 ∣ (E + 2 - p) := Nat.dvd_of_mod_eq_zero hmod0
  have hnot_pr : ¬ Nat.Prime (E + 2 - p) := fun hpr => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hdvd3
    rw [Nat.sub_add_comm hpE] at this; linarith
  exact ⟨h12, hnext, hmod1.1, hmod1.2, hmod0, hdvd3, hnot_pr⟩

/-- **`+6` Same-Rail Mod-3 Retention (Contrast to `R5-GUARD-GB1`):**
    Shifting `E ↦ E + 6` preserves `E % 6` and `E % 3` identically, and for every `p ≤ E`,
    preserves `(E - p) % 3` and `3 ∣ (E - p)` (`3 ∣ (E + 6 - p) ↔ 3 ∣ (E - p)`). -/
theorem plus6_same_rail_mod3_retention (E p : ℕ) :
    (E + 6) % 6 = E % 6 ∧ (E + 6) % 3 = E % 3 ∧
    (p ≤ E → (E + 6 - p) % 3 = (E - p) % 3 ∧ (3 ∣ (E + 6 - p) ↔ 3 ∣ (E - p))) := by
  have h6 : (E + 6) % 6 = E % 6 := by rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  have h3 : (E + 6) % 3 = E % 3 := by rw [Nat.add_mod, show 6 % 3 = 0 from rfl, Nat.add_zero, Nat.mod_mod]
  refine ⟨h6, h3, fun hpE => ?_⟩
  have hsub : E + 6 - p = (E - p) + 6 := Nat.sub_add_comm hpE
  exact ⟨by rw [hsub, Nat.add_mod, show 6 % 3 = 0 from rfl, Nat.add_zero, Nat.mod_mod],
    by rw [hsub]; exact Nat.dvd_add_left ⟨2, rfl⟩⟩

/-- Any prime Goldbach complement `E - p > 3` retains `{2, 3}`-roughness under `E ↦ E + 6`. -/
theorem plus6_goldbach_pair_roughness_retention {E p : ℕ}
    (hEp3 : 3 < E - p) (hEp_pr : Nat.Prime (E - p)) :
    ¬ (2 ∣ (E + 6 - p)) ∧ ¬ (3 ∣ (E + 6 - p)) := by
  have hpE : p ≤ E := by
    by_contra hlt; rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hlt)] at hEp3; linarith
  have hsub : E + 6 - p = (E - p) + 6 := Nat.sub_add_comm hpE
  have h2 : ¬ (2 ∣ (E - p)) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hEp_pr).mp h; linarith
  have h3 : ¬ (3 ∣ (E - p)) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hEp_pr).mp h; linarith
  exact ⟨by rw [hsub, Nat.dvd_add_left ⟨3, rfl⟩]; exact h2,
    fun hd => h3 (((plus6_same_rail_mod3_retention E p).2.2 hpE).2.mp hd)⟩

-- ============================================================================
-- SECTION 4: MASTER SUMMARY
-- ============================================================================

/-- **Master Summary: Reflected Fourth-Root `PA-PA` Shadow Floor, Signed Mirror Borrow,
    `G2.56` Reduced `F37` `E ↦ E + Δ` Bridge & `R5-GUARD-GB1`:** -/
theorem goldbach_reflected_fourthRoot_shadow_summary :
    (∀ S E : ℕ, reflectedFourthRootCarrier S E ⊆ fourthRootCarrier S) ∧
    (∀ S E : ℕ, 1 ≤ S →
      3 * ((reflectedFourthRootCarrier S E).card : ℤ) -
          3 * (shadowS1 (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ) +
          2 * (shadowEPairs (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ) ≤
        3 * (((reflectedFourthRootCarrier S E).filter Nat.Prime).card : ℤ)) ∧
    (∀ S E : ℕ, 1 ≤ S →
      0 < 3 * ((reflectedFourthRootCarrier S E).card : ℤ) -
          3 * (shadowS1 (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ) +
          2 * (shadowEPairs (reflectedFourthRootCarrier S E) (sqCutoffPrimeBand S) : ℤ) →
      HasGoldbachPair E) ∧
    (∀ E x d : ℤ, 0 < d →
      ((E - x) / d, (E - x) % d) =
        (E / d - x / d - goldbachMirrorBorrow E x d, E % d - x % d + d * goldbachMirrorBorrow E x d)) ∧
    (∀ (A E a : ℕ) (hA : 1 ≤ A) (haE : a ≤ E),
      (((mkReflectedWaveAddress hA haE).borrow : ℕ) : ℤ) = goldbachMirrorBorrow (E : ℤ) (a : ℤ) (A : ℤ)) ∧
    (∀ (A E Δ v tStep r : ℕ), 0 < v → r ≤ E + Δ → Nat.gcd A v ∣ (E + Δ - r) →
      let g := Nat.gcd A v; let A' := A / g; let s' := (E + Δ - r) / g; let T := v / g
      ((A' * tStep) % T = s' % T ↔ (A * tStep) % v = (E + Δ - r) % v) ∧
      (∀ k : ℕ, A' ∣ s' + k * T → (A * ((s' + k * T) / A')) % v = (E + Δ - r) % v)) ∧
    (∀ (A p e E Δ r : ℕ), Nat.Prime p → Nat.Coprime A (p ^ e) →
      upperWavePhaseInverted A p e (E + Δ) r =
        (upperWavePhaseInverted A p e E r + targetPhaseShift A p e Δ) % (p ^ e) ∧
      (p ^ e ∣ Δ → upperWavePhaseInverted A p e (E + Δ) r = upperWavePhaseInverted A p e E r)) ∧
    (∀ E p : ℕ, (classifyEvenMod12 E = .E02 ∨ classifyEvenMod12 E = .E08) →
      3 < p → 3 < E - p → Nat.Prime p → Nat.Prime (E - p) →
      (classifyEvenMod12 (E + 2) = .E04 ∨ classifyEvenMod12 (E + 2) = .E10) ∧
      p % 3 = 1 ∧ (E - p) % 3 = 1 ∧ 3 ∣ (E + 2 - p) ∧ ¬ Nat.Prime (E + 2 - p)) ∧
    (∀ E p : ℕ, (E + 6) % 6 = E % 6 ∧ (E + 6) % 3 = E % 3 ∧
      (p ≤ E → (E + 6 - p) % 3 = (E - p) % 3 ∧ (3 ∣ (E + 6 - p) ↔ 3 ∣ (E - p)))) :=
  ⟨reflectedFourthRootCarrier_subset, fun _ _ hS => reflected_quadratic_shadow_floor hS,
    fun _ _ hS hpos => hasGoldbachPair_of_pos_reflected_quadratic_shadow_floor hS hpos,
    goldbachMirrorBorrow_divmod,
    fun _ _ _ hA haE => (mkReflectedWaveAddress_borrow_eq_goldbachMirrorBorrow hA haE).1,
    fun A E Δ v tStep r hv hr hgs =>
      let h := reflected_shift_reduced_f37_bridge A E Δ v tStep r hv hr hgs; ⟨h.2.1, h.2.2.2⟩,
    fun _ _ _ _ _ _ hp hcop => upperWavePhaseInverted_target_shift hp hcop,
    fun _ _ hRail hp3 hEp3 hp hEp =>
      let h := r5_guard_gb1_mod3_rail_flip_blocking hRail hp3 hEp3 hp hEp
      ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
    plus6_same_rail_mod3_retention⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachReflectedFourthRootShadowBridge
