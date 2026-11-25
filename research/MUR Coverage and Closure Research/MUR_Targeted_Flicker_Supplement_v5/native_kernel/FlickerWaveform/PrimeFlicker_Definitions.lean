module

public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
public import ExactSpecies.PvenDefinitions
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions

@[expose] public section

/-- Quotient-carry tower `Q_i(X, p) = ⌊X / p^i⌋` and digit `d_i(X, p) = Q_i mod p` (`F2`). -/
def quotientTowerQ (X p i : ℕ) : ℕ := X / (p ^ i)
def quotientTowerDigit (X p i : ℕ) : ℕ := (quotientTowerQ X p i) % p

/-- Reduced clock period `T_m = m / gcd(A, m)` after removing anchor `A`'s gcd share `g_m = gcd(A, m)`. -/
def clockPeriod (A m : ℕ) : ℕ := m / A.gcd m

/-- Canonical nonnegative phase `β_m(A, u) ∈ [0, T_m)` over `ℤ` (`Step225.clockPhase`), cast safely to `ℕ` (`F3`). -/
def clockPhaseInt (A m : ℕ) (u : ℤ) : ℤ :=
  let g := A.gcd m
  let T := clockPeriod A m
  (-(u / (g : ℤ)) * Nat.gcdA (A / g) T) % (T : ℤ)

def clockPhaseNat (A m : ℕ) (u : ℤ) : ℕ :=
  (clockPhaseInt A m u).toNat

/-- **Guarded WaveSet Depth Pulse `D_{p,e}(A, t, r)` (`IdeasConvoContinued.pdf` p. 9 §1 & `F1`, `F3`):** -/
def wavesetDepthPulse (A p e t r : ℕ) : ℤ :=
  if e == 0 then 1
  else
    let pe := p ^ e
    let g := A.gcd pe
    let T := clockPeriod A pe
    if r % g == 0 ∧ t % T == clockPhaseNat A pe (r : ℤ) then 1 else 0

/-- **Disjoint Exact-Valuation Selector `V_{p,e}(A, t, r) = D_{p,e} - D_{p,e+1} = [v_p(At + r) = e]` (`F1`):** -/
def wavesetExactSelector (A p e t r : ℕ) : ℤ :=
  wavesetDepthPulse A p e t r - wavesetDepthPulse A p (e + 1) t r

/-- **`+T_{p,e}`-Shifted `ℕ`-Safe Window Hit Count `C_{A,m}(t_0, J, u)` (`IdeasConvoContinued.pdf` p. 9 §1):** -/
def shiftedClockCountNat (A m t_0 J : ℕ) (u : ℤ) : ℕ :=
  let g := A.gcd m
  let T := clockPeriod A m
  let tau := clockPhaseNat A m u
  if (g : ℤ) ∣ u then
    (t_0 + J + T - 1 - tau) / T - (t_0 + T - 1 - tau) / T
  else 0

/-- Signed `ℤ`-floor window hit count `F5` (`⌊(t_0 + J - 1 - β)/T⌋ - ⌊(t_0 - 1 - β)/T⌋`), proved equal to `shiftedClockCountNat`. -/
def intFloorClockCount (A m t_0 J : ℕ) (u : ℤ) : ℤ :=
  let g := A.gcd m
  let T : ℤ := clockPeriod A m
  let beta := clockPhaseInt A m u
  if (g : ℤ) ∣ u then
    ((t_0 : ℤ) + (J : ℤ) - 1 - beta) / T - ((t_0 : ℤ) - 1 - beta) / T
  else 0

/-- Exact-depth PrimeEX flicker count `F_{p,e}(A, t_0, J, u) = C_{A, p^e} - C_{A, p^{e+1}}` in `ℕ` (`F6`). -/
def exactDepthFlickerCount (A p e t_0 J : ℕ) (u : ℤ) : ℕ :=
  shiftedClockCountNat A (p ^ e) t_0 J u - shiftedClockCountNat A (p ^ (e + 1)) t_0 J u

theorem f2_quotient_digit_tower_valuation {X p e : ℕ} (hX : 1 ≤ X) (hp : 2 ≤ p) :
    (p ^ e ∣ X ↔ ∀ i < e, quotientTowerDigit X p i = 0) ∧
    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = e ↔
      (∀ i < e, quotientTowerDigit X p i = 0) ∧ quotientTowerDigit X p e ≠ 0) ∧
    X = p ^ e * quotientTowerQ X p e + ∑ i ∈ Finset.range e, p ^ i * quotientTowerDigit X p i := by
  have hp_pos : 0 < p := by linarith
  have h_part3 : ∀ k : ℕ,
      X = p ^ k * quotientTowerQ X p k + ∑ i ∈ Finset.range k, p ^ i * quotientTowerDigit X p i := by
    intro k
    induction k with
    | zero => simp [quotientTowerQ]
    | succ k ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_range_succ]
      simp only [quotientTowerDigit, quotientTowerQ]
      have hdiv_step : X / p ^ (k + 1) = (X / p ^ k) / p := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have hdm : p * ((X / p ^ k) / p) + (X / p ^ k) % p = X / p ^ k :=
        Nat.div_add_mod (X / p ^ k) p
      rw [hdiv_step]
      conv_lhs => rw [← hdm]
      rw [pow_succ]; ring
  have h_part1 : ∀ k : ℕ, p ^ k ∣ X ↔ ∀ i < k, quotientTowerDigit X p i = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : (∀ i < k + 1, quotientTowerDigit X p i = 0) ↔
          (∀ i < k, quotientTowerDigit X p i = 0) ∧ quotientTowerDigit X p k = 0 := by
        constructor
        · intro hall
          exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hall k (Nat.lt_succ_self k)⟩
        · rintro ⟨hprev, hlast⟩ i hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
          · exact hprev i hlt
          · exact hlast
      rw [hsplit, ← ih]
      constructor
      · intro hdvd
        have hpk_dvd : p ^ k ∣ X := dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hdvd
        refine ⟨hpk_dvd, ?_⟩
        obtain ⟨q, hq⟩ := hdvd
        unfold quotientTowerDigit quotientTowerQ
        have hdiv : X / p ^ k = p * q := by
          have hrew : X = (p * q) * p ^ k := by rw [hq, pow_succ]; ring
          rw [hrew, Nat.mul_div_cancel _ (pow_pos hp_pos k)]
        rw [hdiv, Nat.mul_mod_right]
      · rintro ⟨hpk_dvd, hdig0⟩
        unfold quotientTowerDigit quotientTowerQ at hdig0
        obtain ⟨q, hq⟩ : p ∣ X / p ^ k := Nat.dvd_of_mod_eq_zero hdig0
        have hmul_eq : p ^ k * (X / p ^ k) = X := Nat.mul_div_cancel' hpk_dvd
        refine ⟨q, ?_⟩
        rw [← hmul_eq, hq, pow_succ]
        ring
  have h_part2 :
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = e ↔
        (∀ i < e, quotientTowerDigit X p i = 0) ∧ quotientTowerDigit X p e ≠ 0 := by
    have hspec := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hX hp
    have hdvd_iff : ∀ k : ℕ, p ^ k ∣ X ↔
        k ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p := by
      intro k
      exact ⟨fun hd => by
          by_contra hgt
          exact hspec.2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd),
        fun hle => dvd_trans (pow_dvd_pow p hle) hspec.1⟩
    have he_iff : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec X p = e ↔
        p ^ e ∣ X ∧ ¬ (p ^ (e + 1) ∣ X) := by
      rw [hdvd_iff e, hdvd_iff (e + 1)]
      exact ⟨fun h => ⟨h ▸ le_rfl, by linarith⟩, fun ⟨h1, h2⟩ => le_antisymm (by linarith) h1⟩
    rw [he_iff, h_part1 e, h_part1 (e + 1)]
    constructor
    · rintro ⟨hprev, hnot_all⟩
      refine ⟨hprev, fun h0 => hnot_all fun i hi => ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact hprev i hlt
      · exact h0
    · rintro ⟨hprev, hne0⟩
      exact ⟨hprev, fun hall => hne0 (hall e (Nat.lt_succ_self e))⟩
  exact ⟨h_part1 e, h_part2, h_part3 e⟩

theorem clockPeriod_pos {A m : ℕ} (hm : 0 < m) : 0 < clockPeriod A m :=
  Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right A m)) (Nat.gcd_pos_of_pos_right _ hm)

theorem clockPhaseInt_bounds {A m : ℕ} (u : ℤ) (hm : 0 < m) :
    0 ≤ clockPhaseInt A m u ∧ clockPhaseInt A m u < (clockPeriod A m : ℤ) := by
  have hT : 0 < (clockPeriod A m : ℤ) := by exact_mod_cast clockPeriod_pos (A := A) hm
  exact ⟨Int.emod_nonneg _ hT.ne', Int.emod_lt_of_pos _ hT⟩

theorem clockPhaseNat_lt_period {A m : ℕ} (u : ℤ) (hm : 0 < m) :
    clockPhaseNat A m u < clockPeriod A m := by
  obtain ⟨hlo, hhi⟩ := clockPhaseInt_bounds (A := A) u hm
  have hcast : (clockPhaseNat A m u : ℤ) = clockPhaseInt A m u := Int.toNat_of_nonneg hlo
  exact_mod_cast (hcast.symm ▸ hhi)

theorem dvd_wave_iff_clock {A m : ℕ} (j u : ℤ) (hm : 0 < m) :
    (m : ℤ) ∣ (A : ℤ) * j + u ↔
      (A.gcd m : ℤ) ∣ u ∧ j ≡ clockPhaseInt A m u [ZMOD (clockPeriod A m : ℤ)] := by
  let g := A.gcd m
  let a := A / g
  let T := clockPeriod A m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have hga : (g : ℤ) * a = A := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left A m)
  have hgm : (g : ℤ) * T = m := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right A m)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hCop : a.Coprime T := Nat.coprime_div_gcd_div_gcd hg
  let inv := Nat.gcdA a T
  have hInv : (a : ℤ) * inv ≡ 1 [ZMOD (T : ℤ)] := by
    simpa [inv, hCop.gcd_eq_one] using Int.gcd_a_modEq a T
  have hReduce (hu : (g : ℤ) ∣ u) :
      ((m : ℤ) ∣ (A : ℤ) * j + u) ↔ (a : ℤ) * j ≡ -(u / (g : ℤ)) [ZMOD (T : ℤ)] := by
    have hFactor : (A : ℤ) * j + u = (g : ℤ) * ((a : ℤ) * j + u / (g : ℤ)) := by
      rw [mul_add, ← mul_assoc, hga, mul_comm (g : ℤ), Int.ediv_mul_cancel hu]
    rw [hFactor, ← hgm, ← Int.modEq_zero_iff_dvd, ← mul_zero (g : ℤ),
      Int.ModEq.mul_left_cancel_iff' hg0]
    exact ⟨fun h => Int.ModEq.add_right_cancel' (u / (g : ℤ)) (by simpa using h),
      fun h => by simpa using h.add_right (u / (g : ℤ))⟩
  have hPhase : clockPhaseInt A m u ≡ -(u / (g : ℤ)) * inv [ZMOD (T : ℤ)] := Int.mod_modEq _ _
  constructor
  · intro h
    have hgu : (g : ℤ) ∣ u := by
      have hgd : (g : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_right A m
      have hAj : (g : ℤ) ∣ (A : ℤ) * j := by rw [← hga, mul_assoc]; exact dvd_mul_right _ _
      simpa using Int.dvd_sub (hgd.trans h) hAj
    refine ⟨hgu, ?_⟩
    have h2 := ((hReduce hgu).mp h).mul_right inv
    have h3 := hInv.mul_right j
    rw [one_mul] at h3
    calc
      j ≡ ((a : ℤ) * inv) * j [ZMOD (T : ℤ)] := h3.symm
      _ ≡ -(u / (g : ℤ)) * inv [ZMOD (T : ℤ)] := by convert h2 using 1; ring
      _ ≡ clockPhaseInt A m u [ZMOD (T : ℤ)] := hPhase.symm
  · rintro ⟨hgu, h⟩
    apply (hReduce hgu).mpr
    calc
      (a : ℤ) * j ≡ (a : ℤ) * clockPhaseInt A m u [ZMOD (T : ℤ)] := h.mul_left _
      _ ≡ (a : ℤ) * (-(u / (g : ℤ)) * inv) [ZMOD (T : ℤ)] := hPhase.mul_left _
      _ ≡ -(u / (g : ℤ)) [ZMOD (T : ℤ)] := by
        have h' := hInv.mul_left (-(u / (g : ℤ)))
        rw [mul_one] at h'
        convert h' using 1; ring

theorem wavesetDepthPulse_eq_dvd_indicator {A p e t r : ℕ} (hp : 1 ≤ p) :
    wavesetDepthPulse A p e t r = if p ^ e ∣ A * t + r then 1 else 0 := by
  unfold wavesetDepthPulse
  by_cases he0 : e = 0
  · subst he0; simp
  · have he_f : (e == 0) = false := beq_false_of_ne he0
    rw [he_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpe_pos : 0 < p ^ e := pow_pos hp e
    obtain ⟨hph_lo, hph_hi⟩ := clockPhaseInt_bounds (A := A) (r : ℤ) hpe_pos
    have hph_cast : (clockPhaseNat A (p ^ e) (r : ℤ) : ℤ) = clockPhaseInt A (p ^ e) (r : ℤ) :=
      Int.toNat_of_nonneg hph_lo
    have hiff :
        (r % A.gcd (p ^ e) == 0 ∧ t % clockPeriod A (p ^ e) == clockPhaseNat A (p ^ e) (r : ℤ)) ↔
          p ^ e ∣ A * t + r := by
      have hrew : ((A * t + r : ℕ) : ℤ) = (A : ℤ) * (t : ℤ) + (r : ℤ) := by push_cast; rfl
      rw [← Int.natCast_dvd_natCast, hrew, dvd_wave_iff_clock (t : ℤ) (r : ℤ) hpe_pos,
        Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero, beq_iff_eq, beq_iff_eq]
      refine and_congr_right fun _ => ?_
      change t % clockPeriod A (p ^ e) = clockPhaseNat A (p ^ e) (r : ℤ) ↔
        (t : ℤ) % (clockPeriod A (p ^ e) : ℤ) = clockPhaseInt A (p ^ e) (r : ℤ) % (clockPeriod A (p ^ e) : ℤ)
      rw [Int.emod_eq_of_lt hph_lo hph_hi, ← hph_cast]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    by_cases hdvd : p ^ e ∣ A * t + r
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hdvd) h),
        ite_eq_left_iff.mpr (fun h => absurd hdvd h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hdvd),
        ite_eq_right_iff.mpr (fun h => absurd h hdvd)]

/-- `F1` & `F4`: `wavesetDepthPulse` matches `[p^e ∣ At + r]`, `wavesetExactSelector` is pairwise orthogonal across `e ≠ f`,
    and for external primes `p ∤ A`, higher phases project onto lower phases `β_{p,e+1}(r) % p^e = β_{p,e}(r)`. -/
theorem wavesetExactSelector_orthogonality_and_projection {A p e f t r : ℕ}
    (_hA : 1 ≤ A) (hp : Nat.Prime p) (hpos : 1 ≤ A * t + r) :
    (wavesetExactSelector A p e t r =
      if Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p = e then 1 else 0) ∧
    (e ≠ f → wavesetExactSelector A p e t r * wavesetExactSelector A p f t r = 0) ∧
    (¬ (p ∣ A) → clockPhaseNat A (p ^ (e + 1)) (r : ℤ) % (p ^ e) = clockPhaseNat A (p ^ e) (r : ℤ)) := by
  have hsel : ∀ k : ℕ, wavesetExactSelector A p k t r =
      if Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p = k then 1 else 0 := by
    intro k
    unfold wavesetExactSelector
    rw [wavesetDepthPulse_eq_dvd_indicator hp.pos, wavesetDepthPulse_eq_dvd_indicator hp.pos]
    have hspec := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hpos hp.two_le
    have hdvd_le : ∀ m : ℕ, p ^ m ∣ A * t + r ↔
        m ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p := by
      intro m
      exact ⟨fun hd => by
          by_contra hgt
          exact hspec.2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd),
        fun hle => dvd_trans (pow_dvd_pow p hle) hspec.1⟩
    set v := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p
    by_cases hk : v = k
    · have hd1 : p ^ k ∣ A * t + r := (hdvd_le k).mpr (hk ▸ le_rfl)
      have hd2 : ¬ (p ^ (k + 1) ∣ A * t + r) := fun h => by linarith [(hdvd_le (k + 1)).mp h]
      simp [hk, hd1, hd2]
    · rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hd1 : ¬ (p ^ k ∣ A * t + r) := fun h => by linarith [(hdvd_le k).mp h]
        have hd2 : ¬ (p ^ (k + 1) ∣ A * t + r) := fun h => by linarith [(hdvd_le (k + 1)).mp h]
        simp [hk, hd1, hd2]
      · have hd1 : p ^ k ∣ A * t + r := (hdvd_le k).mpr (le_of_lt hgt)
        have hd2 : p ^ (k + 1) ∣ A * t + r := (hdvd_le (k + 1)).mpr (Nat.succ_le_of_lt hgt)
        simp [hk, hd1, hd2]
  refine ⟨hsel e, ?_, ?_⟩
  · intro hne
    rw [hsel e, hsel f]
    by_cases he : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p = e
    · simp [he, hne]
    · simp [he]
  · intro hpA
    have hcop1 : Nat.Coprime A (p ^ e) := ((hp.coprime_iff_not_dvd.mpr hpA).symm).pow_right e
    have hcop2 : Nat.Coprime A (p ^ (e + 1)) := ((hp.coprime_iff_not_dvd.mpr hpA).symm).pow_right (e + 1)
    have hT1 : clockPeriod A (p ^ e) = p ^ e := by unfold clockPeriod; rw [hcop1.gcd_eq_one, Nat.div_one]
    let beta_hi := clockPhaseNat A (p ^ (e + 1)) (r : ℤ)
    have hb_cast : (beta_hi : ℤ) = clockPhaseInt A (p ^ (e + 1)) (r : ℤ) :=
      Int.toNat_of_nonneg (clockPhaseInt_bounds (A := A) (r : ℤ) (pow_pos hp.pos (e + 1))).1
    have hdvd_hi : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (A : ℤ) * (beta_hi : ℤ) + (r : ℤ) := by
      apply (dvd_wave_iff_clock (beta_hi : ℤ) (r : ℤ) (pow_pos hp.pos (e + 1))).mpr
      rw [hcop2.gcd_eq_one, hb_cast]
      exact ⟨one_dvd _, Int.ModEq.refl _⟩
    have hdvd_lo : ((p ^ e : ℕ) : ℤ) ∣ (A : ℤ) * (beta_hi : ℤ) + (r : ℤ) := by
      apply dvd_trans _ hdvd_hi
      exact_mod_cast pow_dvd_pow p (Nat.le_succ e)
    have hmod_lo := ((dvd_wave_iff_clock (beta_hi : ℤ) (r : ℤ) (pow_pos hp.pos e)).mp hdvd_lo).2
    obtain ⟨hlo_0, hlo_lt⟩ := clockPhaseInt_bounds (A := A) (r : ℤ) (pow_pos hp.pos e)
    have hlo_cast : (clockPhaseNat A (p ^ e) (r : ℤ) : ℤ) = clockPhaseInt A (p ^ e) (r : ℤ) :=
      Int.toNat_of_nonneg hlo_0
    rw [hT1] at hmod_lo hlo_lt
    change (beta_hi : ℤ) % ((p ^ e : ℕ) : ℤ) = clockPhaseInt A (p ^ e) (r : ℤ) % ((p ^ e : ℕ) : ℤ) at hmod_lo
    rw [Int.emod_eq_of_lt hlo_0 hlo_lt, ← hlo_cast] at hmod_lo
    exact_mod_cast hmod_lo

private theorem congruenceWindow_card_int (T b lo hi : ℤ) (hT : 0 < T) :
    ((Finset.Icc lo hi).filter (fun j => j ≡ b [ZMOD T])).card =
      ((hi - b) / T - (lo - 1 - b) / T).toNat := by
  rw [← Int.card_Ioc]
  symm
  apply Finset.card_bij (fun k _ => b + k * T)
  · intro k hk
    obtain ⟨hkLo, hkHi⟩ := Finset.mem_Ioc.mp hk
    have hLo := (Int.ediv_lt_iff_lt_mul hT).mp hkLo
    have hHi := (Int.le_ediv_iff_mul_le hT).mp hkHi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-k, by ring⟩
  · intro k₁ _ k₂ _ hEq
    exact mul_right_cancel₀ hT.ne' (add_left_cancel hEq)
  · intro j hj
    obtain ⟨hjI, hjPhase⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjLo, hjHi⟩ := Finset.mem_Icc.mp hjI
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hjPhase.symm
    refine ⟨k, Finset.mem_Ioc.mpr ⟨(Int.ediv_lt_iff_lt_mul hT).mpr (by linarith [mul_comm k T]),
      (Int.le_ediv_iff_mul_le hT).mpr (by linarith [mul_comm k T])⟩, by linarith [mul_comm k T]⟩

private theorem nat_div_cast_int (a T : ℕ) : ((a / T : ℕ) : ℤ) = (a : ℤ) / (T : ℤ) := by
  rcases eq_or_lt_of_le (Nat.zero_le T) with rfl | hT
  · simp
  · have hT_Z : (T : ℤ) ≠ 0 := by exact_mod_cast hT.ne'
    have hdm : ((a % T : ℕ) : ℤ) + (T : ℤ) * ((a / T : ℕ) : ℤ) = (a : ℤ) := by
      exact_mod_cast (Nat.add_comm _ _ ▸ Nat.div_add_mod a T)
    rw [← hdm, Int.add_mul_ediv_left _ _ hT_Z,
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast Nat.mod_lt a hT), zero_add]

theorem shiftedClockCountNat_eq_intFloor_and_card {A m t_0 J : ℕ} (u : ℤ) (hm : 0 < m) :
    (shiftedClockCountNat A m t_0 J u : ℤ) = intFloorClockCount A m t_0 J u ∧
    shiftedClockCountNat A m t_0 J u =
      ((Finset.Ico t_0 (t_0 + J)).filter (fun (t : ℕ) => (m : ℤ) ∣ (A : ℤ) * (t : ℤ) + u)).card := by
  unfold shiftedClockCountNat intFloorClockCount
  set g := A.gcd m
  set T := clockPeriod A m
  set tau := clockPhaseNat A m u
  set beta := clockPhaseInt A m u
  have hT_pos : 0 < T := clockPeriod_pos hm
  have hT_Z : (0 : ℤ) < (T : ℤ) := by exact_mod_cast hT_pos
  have htau_lt : tau < T := clockPhaseNat_lt_period u hm
  obtain ⟨hb_lo, _⟩ := clockPhaseInt_bounds (A := A) u hm
  have htau_cast : (tau : ℤ) = beta := Int.toNat_of_nonneg hb_lo
  by_cases hgu : (g : ℤ) ∣ u
  · simp only [hgu, ↓reduceIte]
    have hnum_le : t_0 + T - 1 - tau ≤ t_0 + J + T - 1 - tau :=
      Nat.sub_le_sub_right (Nat.sub_le_sub_right (by linarith) 1) tau
    have hdiv_le : (t_0 + T - 1 - tau) / T ≤ (t_0 + J + T - 1 - tau) / T :=
      Nat.div_le_div_right hnum_le
    have hcast_n2 : ((t_0 + T - 1 - tau : ℕ) : ℤ) = ((t_0 : ℤ) - 1 - beta) + (T : ℤ) := by
      have h1 : 1 ≤ t_0 + T := by linarith
      have h2 : tau ≤ t_0 + T - 1 := by linarith [Nat.sub_add_cancel h1]
      rw [Nat.cast_sub h2, Nat.cast_sub h1, htau_cast]
      push_cast; ring
    have hcast_n1 : ((t_0 + J + T - 1 - tau : ℕ) : ℤ) = ((t_0 : ℤ) + (J : ℤ) - 1 - beta) + (T : ℤ) := by
      have h1 : 1 ≤ t_0 + J + T := by linarith
      have h2 : tau ≤ t_0 + J + T - 1 := by linarith [Nat.sub_add_cancel h1]
      rw [Nat.cast_sub h2, Nat.cast_sub h1, htau_cast]
      push_cast; ring
    have heq_Z :
        (((t_0 + J + T - 1 - tau) / T - (t_0 + T - 1 - tau) / T : ℕ) : ℤ) =
          ((t_0 : ℤ) + (J : ℤ) - 1 - beta) / (T : ℤ) - ((t_0 : ℤ) - 1 - beta) / (T : ℤ) := by
      rw [Nat.cast_sub hdiv_le, nat_div_cast_int, nat_div_cast_int, hcast_n1, hcast_n2,
        Int.add_ediv_of_dvd_right (dvd_refl (T : ℤ)),
        Int.add_ediv_of_dvd_right (dvd_refl (T : ℤ)), Int.ediv_self hT_Z.ne']
      ring
    refine ⟨heq_Z, ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le J) with rfl | hJ_pos
    · simp
    · have hbij_card :
          ((Finset.Ico t_0 (t_0 + J)).filter (fun (t : ℕ) => (m : ℤ) ∣ (A : ℤ) * (t : ℤ) + u)).card =
            ((Finset.Icc (t_0 : ℤ) ((t_0 : ℤ) + (J : ℤ) - 1)).filter
              (fun j => j ≡ beta [ZMOD (T : ℤ)])).card := by
        apply Finset.card_bij (fun (t : ℕ) _ => (t : ℤ))
        · intro t ht
          obtain ⟨ht_ico, ht_dvd⟩ := Finset.mem_filter.mp ht
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht_ico
          have hhi_le : t ≤ t_0 + J - 1 := Nat.le_sub_one_of_lt hhi
          have hhi_Z : (t : ℤ) ≤ (t_0 : ℤ) + (J : ℤ) - 1 := by
            have h1 : 1 ≤ t_0 + J := by linarith
            have hcs : ((t_0 + J - 1 : ℕ) : ℤ) = (t_0 : ℤ) + (J : ℤ) - 1 := by
              rw [Nat.cast_sub h1]; push_cast; rfl
            exact hcs ▸ (show (t : ℤ) ≤ ((t_0 + J - 1 : ℕ) : ℤ) by exact_mod_cast hhi_le)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo, hhi_Z⟩,
             ((dvd_wave_iff_clock (t : ℤ) u hm).mp ht_dvd).2⟩
        · intro t₁ _ t₂ _ h; exact Nat.cast_injective h
        · intro j hj
          obtain ⟨hj_icc, hj_mod⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj_icc
          have hj_nonneg : 0 ≤ j := le_trans (Nat.cast_nonneg t_0) hj_lo
          have hcast_j : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj_nonneg
          refine ⟨j.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩, hcast_j⟩
          · exact_mod_cast (hcast_j.symm ▸ hj_lo)
          · have hlt_Z : (j.toNat : ℤ) < ((t_0 + J : ℕ) : ℤ) := by
              rw [hcast_j]; push_cast; linarith
            exact_mod_cast hlt_Z
          · rw [hcast_j]
            exact (dvd_wave_iff_clock j u hm).mpr ⟨hgu, hj_mod⟩
      rw [hbij_card, congruenceWindow_card_int (T : ℤ) beta (t_0 : ℤ) ((t_0 : ℤ) + (J : ℤ) - 1) hT_Z]
      rw [← heq_Z, Int.toNat_natCast]
  · simp only [hgu, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ hdvd
    exact hgu ((dvd_wave_iff_clock (t : ℤ) u hm).mp hdvd).1

theorem exactDepthFlickerCount_eq_card_exactDepth {A p e t_0 J r : ℕ}
    (_hA : 1 ≤ A) (hp : 2 ≤ p) (hr : 1 ≤ A * t_0 + r) :
    exactDepthFlickerCount A p e t_0 J (r : ℤ) =
      ((Finset.Ico t_0 (t_0 + J)).filter
        (fun t => Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (A * t + r) p = e)).card := by
  have hp_pos : 0 < p := by linarith
  unfold exactDepthFlickerCount
  rw [(shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) (pow_pos hp_pos e)).2,
      (shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) (pow_pos hp_pos (e + 1))).2]
  set S_e := (Finset.Ico t_0 (t_0 + J)).filter
    (fun (t : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ (A : ℤ) * (t : ℤ) + (r : ℤ))
  set S_e1 := (Finset.Ico t_0 (t_0 + J)).filter
    (fun (t : ℕ) => ((p ^ (e + 1) : ℕ) : ℤ) ∣ (A : ℤ) * (t : ℤ) + (r : ℤ))
  have hsub : S_e1 ⊆ S_e := by
    intro t ht
    obtain ⟨ht_ico, hdvd1⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨ht_ico, dvd_trans ?_ hdvd1⟩
    exact_mod_cast pow_dvd_pow p (Nat.le_succ e)
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext t
  simp only [S_e, S_e1, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨⟨ht_ico, hd1⟩, hnot2⟩
    refine ⟨ht_ico, ?_⟩
    have ht_lo : t_0 ≤ t := (Finset.mem_Ico.mp ht_ico).1
    have hpos_t : 1 ≤ A * t + r := le_trans hr (Nat.add_le_add_right (Nat.mul_le_mul_left A ht_lo) r)
    have hspec := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hpos_t hp
    have hd1_nat : p ^ e ∣ A * t + r := by exact_mod_cast hd1
    have hnot2_nat : ¬ (p ^ (e + 1) ∣ A * t + r) := fun h => hnot2 ⟨ht_ico, by exact_mod_cast h⟩
    apply le_antisymm
    · by_contra hlt
      exact hnot2_nat (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))) hspec.1)
    · by_contra hgt
      exact hspec.2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd1_nat)
  · rintro ⟨ht_ico, he_eq⟩
    have ht_lo : t_0 ≤ t := (Finset.mem_Ico.mp ht_ico).1
    have hpos_t : 1 ≤ A * t + r := le_trans hr (Nat.add_le_add_right (Nat.mul_le_mul_left A ht_lo) r)
    obtain ⟨hd1, hnot2⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hpos_t hp
    rw [he_eq] at hd1 hnot2
    exact ⟨⟨ht_ico, by exact_mod_cast hd1⟩, fun ⟨_, hd2⟩ => hnot2 (by exact_mod_cast hd2)⟩

end

end ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions
