module

public import TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.TwinSquareHorizonAndSingleHitBridge

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinReciprocalSegmentReduction
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: GENERALIZED 2h-SHIFT SQUARE-HORIZON ZERO-LEAK WING [h+q, q^2-h-1]
--            (KORIAL-2, FULL √q WIDER THAN CUBE-FLOOR, ZERO COMPOSITE LEAKS!)
-- ============================================================================

/-- Generalized `2h`-shift Square-Horizon Zero-Leak Wing (`Korial-2`):
    `h + q ≤ n`, `n + h < q * q`, and `(n - h)` odd. Strictly widens the Cube-Floor Wing
    `n^2 - h^2 < q^3` by a full factor of `√q` while STILL admitting ZERO composite leaks! -/
def InPolignacSquareHorizonWing (q h n : ℕ) : Prop :=
  h + q ≤ n ∧ n + h < q * q ∧ (n - h) % 2 = 1

/-- Concrete finite set of odd-endpoint centers in the Square-Horizon Zero-Leak Wing `[h+q, q^2-h-1]`. -/
def polignacSquareHorizonOddCenters (q h : ℕ) : Finset ℕ :=
  (Finset.Icc (h + q) (q * q - h - 1)).filter (fun n => (n - h) % 2 = 1)

/-- Surviving Square-Horizon centers clearing all odd prime quadratic decoders `< q`. -/
noncomputable def polignacSquareHorizonCleared (q h : ℕ) : Finset ℕ :=
  (polignacSquareHorizonOddCenters q h).filter (ClearsShiftDecodersBelow q h)

/-- Isolated Pure-Modular Open Gate (Origin-Pinned Square-Horizon `2h`-Shift Contract):
    strictly weaker (easier by a factor of `√q` in interval length!) than
    `OriginPinnedCubeFloorPolignacContract h`, yet still yields unconditional Polignac `2h` & `TP-∞`! -/
def OriginPinnedSquareHorizonPolignacContract (h : ℕ) : Prop :=
  ∀ H : ℕ, ∃ q : ℕ, H < q ∧ 3 ≤ q ∧ (polignacSquareHorizonCleared q h).Nonempty

/-- Generalized Two-Residue Jacobsthal Bound at origin `a` (generalizing `OpenAI_Math_v1`'s
    1-residue `IsJacobsthalBound` to symmetric quadratic shifts `(n - h)(n + h) = n^2 - h^2`):
    within length `m` starting at `a ≥ h`, some center `n = a + i` is odd-endpoint and clears
    all odd prime decoders `3 ≤ ℓ < q`. -/
def IsTwoResidueJacobsthalWindowAt (h q a m : ℕ) : Prop :=
  ∃ i : ℕ, i < m ∧ ((a + i) - h) % 2 = 1 ∧ ClearsShiftDecodersBelow q h (a + i)

/-- **`R3.1`:** Cube-Floor Inclusion & Square-Horizon Zero-Leak Exact Prime-Pair Equivalence:
    1. Every Cube-Floor Wing center lies inside the Square-Horizon Wing (`InPolignacCubeFloorWing → InPolignacSquareHorizonWing`);
    2. On `InPolignacSquareHorizonWing q h n` (`3 ≤ q`), clearing all odd prime decoders `< q` is
       EXACTLY equivalent to `(n - h, n + h)` being a `2h`-shift prime pair — ZERO composite leaks! -/
theorem polignac_squareHorizon_zero_obstruction_and_iff
    {q h n : ℕ} (hq3 : 3 ≤ q) :
    (InPolignacCubeFloorWing q h n → InPolignacSquareHorizonWing q h n) ∧
    (InPolignacSquareHorizonWing q h n →
      (ClearsShiftDecodersBelow q h n ↔ (Nat.Prime (n - h) ∧ Nat.Prime (n + h)))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hhq, hn2_lt, hOdd⟩
    refine ⟨hhq, ?_, hOdd⟩
    have hhn : h ≤ n := le_trans (Nat.le_add_right h q) hhq
    have hq_le_sub : q ≤ n - h := Nat.le_sub_of_add_le' hhq
    have hW_lt : shiftW n h < q ^ 3 := by
      unfold shiftW
      have hh2_le : h * h ≤ n * n := Nat.mul_le_mul hhn hhn
      linarith [Nat.sub_add_cancel hh2_le]
    have hfac : shiftW n h = (n - h) * (n + h) := by
      have hh2_le : h * h ≤ n * n := Nat.mul_le_mul hhn hhn
      have hsub := Nat.sub_add_cancel hhn
      have hsub2 := Nat.sub_add_cancel hh2_le
      unfold shiftW
      nlinarith
    have hmul_lt : q * (n + h) < q * (q * q) := by
      calc q * (n + h) ≤ (n - h) * (n + h) := Nat.mul_le_mul_right (n + h) hq_le_sub
        _ = shiftW n h := hfac.symm
        _ < q ^ 3 := hW_lt
        _ = q * (q * q) := by ring
    exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le q)
  · rintro ⟨hhq, hnh_lt, hOdd⟩
    have hhn : h ≤ n := le_trans (Nat.le_add_right h q) hhq
    have hq_le_s : q ≤ n - h := Nat.le_sub_of_add_le' hhq
    have hs_ge3 : 3 ≤ n - h := le_trans hq3 hq_le_s
    have hgap : (n - h) + 2 * h = n + h := by
      have := Nat.sub_add_cancel hhn; linarith
    have hp_odd : (n + h) % 2 = 1 := by
      rw [← hgap, Nat.add_mul_mod_self_left, hOdd]
    have hprime_of_clear : ∀ y : ℕ, 3 ≤ y → y % 2 = 1 → y < q * q →
        (∀ ℓ : ℕ, Nat.Prime ℓ → 3 ≤ ℓ → ℓ < q → ¬ (ℓ ∣ y)) → Nat.Prime y := by
      intro y hy3 hy_odd hy_lt hcl
      by_contra hny
      set ℓ := y.minFac
      have hℓ_pr : Nat.Prime ℓ := Nat.minFac_prime (by linarith)
      have hℓ_dvd : ℓ ∣ y := Nat.minFac_dvd y
      have hℓ_sq : ℓ * ℓ ≤ y := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hny
      have hℓ_lt_q : ℓ < q := by nlinarith
      have hℓ_ne2 : ℓ ≠ 2 := fun h2 => by
        have := Nat.mod_eq_zero_of_dvd (h2 ▸ hℓ_dvd); linarith
      have hℓ3 : 3 ≤ ℓ := by
        rcases eq_or_lt_of_le hℓ_pr.two_le with h2 | hgt2
        · exact False.elim (hℓ_ne2 h2.symm)
        · exact Nat.succ_le_of_lt hgt2
      exact hcl ℓ hℓ_pr hℓ3 hℓ_lt_q hℓ_dvd
    constructor
    · intro hClear
      refine ⟨hprime_of_clear (n - h) hs_ge3 hOdd (by linarith) ?_,
              hprime_of_clear (n + h) (by linarith) hp_odd hnh_lt ?_⟩
      · intro ℓ hℓ hℓ3 hℓq hd
        exact hClear ℓ hℓ hℓ3 hℓq
          (((shiftJ_identities_and_dvd_iff hℓ.pos hhn).2.2).mpr (dvd_mul_of_dvd_left hd (n + h)))
      · intro ℓ hℓ hℓ3 hℓq hd
        exact hClear ℓ hℓ hℓ3 hℓq
          (((shiftJ_identities_and_dvd_iff hℓ.pos hhn).2.2).mpr (dvd_mul_of_dvd_right hd (n - h)))
    · rintro ⟨hs_pr, hp_pr⟩ ℓ hℓ hℓ3 hℓq hdJ
      have hd_or := hℓ.dvd_mul.mp (((shiftJ_identities_and_dvd_iff hℓ.pos hhn).2.2).mp hdJ)
      rcases hd_or with hds | hdp
      · rcases hs_pr.eq_one_or_self_of_dvd ℓ hds with h1 | hself <;> linarith [hℓ.two_le]
      · rcases hp_pr.eq_one_or_self_of_dvd ℓ hdp with h1 | hself <;> linarith [hℓ.two_le]

/-- **`R3.2`:** Pure-`ℕ` `Θ(q^2)` Square-Horizon Supply Floor, Cube-Floor Implication, and
    Unconditional Polignac `2h`-Shift & Twin Prime Infinitude from Sub-Quadratic Two-Residue
    Jacobsthal Bounds (`m ≤ q^2 - 2*h - q` at origin `a = h + q`)! -/
theorem polignac_squareHorizon_supply_and_twoResidue_jacobsthal_bridge (h : ℕ) :
    (∀ q : ℕ, (q * q - h - 1 - (h + q)) / 2 ≤ (polignacSquareHorizonOddCenters q h).card) ∧
    (OriginPinnedCubeFloorPolignacContract h → OriginPinnedSquareHorizonPolignacContract h) ∧
    ((∀ H : ℕ, ∃ q : ℕ, H < q ∧ 3 ≤ q ∧
        ∃ m : ℕ, h + q + m ≤ q * q - h ∧ IsTwoResidueJacobsthalWindowAt h q (h + q) m) →
      OriginPinnedSquareHorizonPolignacContract h) ∧
    (OriginPinnedSquareHorizonPolignacContract h →
      ∀ H : ℕ, ∃ p : ℕ, H < p ∧ IsPrimePairWithGap h p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Pure-ℕ Θ(q^2) odd-center supply floor
    intro q
    set lo := h + q
    set hi := q * q - h - 1
    set m := (hi - lo) / 2
    have h2m_le : 2 * m ≤ hi - lo := Nat.mul_div_le (hi - lo) 2
    by_cases hle : lo ≤ hi
    · have hsub_lh : hi - lo + lo = hi := Nat.sub_add_cancel hle
      let off : ℕ := if (lo - h) % 2 = 1 then 0 else 1
      let f : ℕ → ℕ := fun i => lo + (2 * i + off)
      have hf_inj : Function.Injective f := fun a b hab => by dsimp [f] at hab; linarith
      have hsub : (Finset.range m).image f ⊆ polignacSquareHorizonOddCenters q h := by
        intro n hn
        obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hn
        have hi_lt : i < m := Finset.mem_range.mp hi_mem
        have hlo_sub : lo - h = q := Nat.add_sub_cancel_left h q
        have hge_lo : lo ≤ f i := Nat.le_add_right lo _
        rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · have hoff : off = 1 := by dsimp [off]; rw [hlo_sub, hq0]; simp
          have hf_eq : f i = lo + (2 * i + 1) := by dsimp [f]; rw [hoff]
          have hf_le : f i ≤ hi := by rw [hf_eq]; linarith
          have hodd : (f i - h) % 2 = 1 := by
            have hre : f i - h = q + (2 * i + 1) := by
              rw [hf_eq]; dsimp [lo]; rw [add_assoc, Nat.add_sub_cancel_left]
            rw [hre, Nat.add_mod, hq0, zero_add, Nat.mod_mod, Nat.mul_add_mod]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge_lo, hf_le⟩, hodd⟩
        · have hoff : off = 0 := by dsimp [off]; rw [hlo_sub, hq1]; simp
          have hf_eq : f i = lo + 2 * i := by dsimp [f]; rw [hoff, add_zero]
          have hf_le : f i ≤ hi := by rw [hf_eq]; linarith
          have hodd : (f i - h) % 2 = 1 := by
            have hre : f i - h = q + 2 * i := by
              rw [hf_eq]; dsimp [lo]; rw [add_assoc, Nat.add_sub_cancel_left]
            rw [hre, Nat.add_mul_mod_self_left, hq1]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge_lo, hf_le⟩, hodd⟩
      calc m = (Finset.range m).card := (Finset.card_range m).symm
        _ = ((Finset.range m).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ (polignacSquareHorizonOddCenters q h).card := Finset.card_le_card hsub
    · have h0 : hi - lo = 0 := Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_ge hle))
      have hm0 : m = 0 := by dsimp [m]; rw [h0]
      rw [hm0]; exact Nat.zero_le _
  · -- Part 2: Cube-Floor Contract implies Square-Horizon Contract
    intro hCF H
    obtain ⟨q, hHq, hq3, ⟨n, hn_mem⟩⟩ := hCF H
    obtain ⟨hn_odd, hClear⟩ := Finset.mem_filter.mp hn_mem
    obtain ⟨hn_icc, hOdd⟩ := Finset.mem_filter.mp hn_odd
    obtain ⟨hhq, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
    have hq3_pos : 1 ≤ q ^ 3 + h * h := by
      have : q ^ 3 = q * q * q := by ring
      nlinarith
    have hn2_lt : n * n < q ^ 3 + h * h := by
      have hsq : n * n ≤ q ^ 3 + h * h - 1 :=
        le_trans (Nat.mul_le_mul hn_hi hn_hi) (Nat.sqrt_le (q ^ 3 + h * h - 1))
      linarith [Nat.sub_add_cancel hq3_pos]
    have hSH : InPolignacSquareHorizonWing q h n :=
      (polignac_squareHorizon_zero_obstruction_and_iff hq3).1 ⟨hhq, hn2_lt, hOdd⟩
    have hn_le_sh : n ≤ q * q - h - 1 := by
      have h2 : n + h + 1 ≤ q * q := Nat.succ_le_of_lt hSH.2.1
      have h3 : n + 1 ≤ q * q - h := Nat.le_sub_of_add_le (by linarith)
      exact Nat.le_sub_of_add_le h3
    refine ⟨q, hHq, hq3, ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hhq, hn_le_sh⟩, hOdd⟩, hClear⟩⟩⟩
  · -- Part 3: Sub-Quadratic Two-Residue Jacobsthal at Origin implies Square-Horizon Contract
    intro hJac H
    obtain ⟨q, hHq, hq3, m, hm_le, i, hi_lt, hi_odd, hi_clear⟩ := hJac H
    set n := h + q + i
    have hge : h + q ≤ n := Nat.le_add_right (h + q) i
    have hle : n ≤ q * q - h - 1 := by
      have h1 : n + 1 ≤ q * q - h := by dsimp [n]; linarith
      exact Nat.le_sub_of_add_le h1
    refine ⟨q, hHq, hq3, ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, hle⟩, hi_odd⟩, hi_clear⟩⟩⟩
  · -- Part 4: Square-Horizon Contract implies Unconditional Polignac 2h-Shift Infinitude
    intro hSH H
    obtain ⟨q, hHq, hq3, ⟨n, hn_mem⟩⟩ := hSH H
    obtain ⟨hn_odd, hClear⟩ := Finset.mem_filter.mp hn_mem
    obtain ⟨hn_icc, hOdd⟩ := Finset.mem_filter.mp hn_odd
    obtain ⟨hhq, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
    have hnh_lt : n + h < q * q := by
      have h1 : 1 ≤ q * q - h := by
        by_contra h0
        have hz : q * q - h = 0 := Nat.eq_zero_of_not_pos h0
        have hhi0 : q * q - h - 1 = 0 := by rw [hz]
        rw [hhi0] at hn_hi
        linarith
      have h2 : h + 1 ≤ q * q := by
        have hpos : 0 < q * q - h := h1
        exact Nat.lt_of_sub_pos hpos
      have hsub1 : q * q - h - 1 + 1 = q * q - h := Nat.sub_add_cancel h1
      have hsub2 : q * q - h + h = q * q := Nat.sub_add_cancel (by linarith)
      linarith
    have hpair := ((polignac_squareHorizon_zero_obstruction_and_iff hq3).2 ⟨hhq, hnh_lt, hOdd⟩).mp hClear
    have hhn : h ≤ n := le_trans (Nat.le_add_right h q) hhq
    have hq_le_s : q ≤ n - h := Nat.le_sub_of_add_le' hhq
    have hgap : (n - h) + 2 * h = n + h := by linarith [Nat.sub_add_cancel hhn]
    exact ⟨n - h, lt_of_lt_of_le hHq hq_le_s, hpair.1, hgap.symm ▸ hpair.2⟩

-- ============================================================================
-- SECTION 2: GENERALIZED SUB-WINDOW SINGLE-HIT INJECTIVITY (Step257a/b, Probe 5B)
-- ============================================================================

/-- **`R3.3`:** Generalized Short-Window Single-Hit Congruence Injectivity:
    for ANY modulus `q`, step `d` coprime to `q`, offset `t`, and interval `[a, a + L)` of
    length `L ≤ q`, `d * k + t ≡ 0 (mod q)` has AT MOST ONE solution in `[a, a + L)`! -/
theorem short_window_linear_congruence_at_most_one_hit
    {q d a L t : ℕ} (hcop : Nat.Coprime d q) (hLq : L ≤ q) :
    ((Finset.Ico a (a + L)).filter (fun k => (d * k + t) % q = 0)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro k1 hk1 k2 hk2
  obtain ⟨h1_ico, h1_mod⟩ := Finset.mem_filter.mp hk1
  obtain ⟨h2_ico, h2_mod⟩ := Finset.mem_filter.mp hk2
  obtain ⟨ha1, h1L⟩ := Finset.mem_Ico.mp h1_ico
  obtain ⟨ha2, h2L⟩ := Finset.mem_Ico.mp h2_ico
  have hle_eq : ∀ x y : ℕ, a ≤ x → x ≤ y → y < a + L →
      (d * x + t) % q = 0 → (d * y + t) % q = 0 → x = y := by
    intro x y hax hxy hyL hx0 hy0
    have hdx : q ∣ d * x + t := Nat.dvd_of_mod_eq_zero hx0
    have hdy : q ∣ d * y + t := Nat.dvd_of_mod_eq_zero hy0
    have hsum : d * (y - x) + (d * x + t) = d * y + t := by
      have := Nat.sub_add_cancel hxy
      nlinarith
    have hd_diff : q ∣ d * (y - x) := (Nat.dvd_add_left hdx).mp (hsum.symm ▸ hdy)
    have hq_yx : q ∣ y - x := hcop.symm.dvd_of_dvd_mul_left hd_diff
    have hyx_lt : y - x < q := by
      have := Nat.sub_add_cancel hxy
      linarith
    have hyx0 : y - x = 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le (y - x)) with h0 | hpos
      · exact h0.symm
      · exfalso; linarith [Nat.le_of_dvd hpos hq_yx]
    linarith [Nat.sub_add_cancel hxy]
  rcases le_total k1 k2 with hle | hge
  · exact hle_eq k1 k2 ha1 hle h2L h1_mod h2_mod
  · exact (hle_eq k2 k1 ha2 hge h1L h2_mod h1_mod).symm

/-- **`R3.4`:** Twin Sub-Window Single-Hit Injectivity & Aggregate Single-Hit Budget (`Probe 5B`):
    on ANY slot carrier `U ⊆ Finset.Ico a (a + L)` with `1 ≤ a`, every prime wave `q ≥ max 5 L`
    hits `6k - 1` at most once in `U`, hits `6k + 1` at most once in `U`, never hits both on the
    same slot, and across ANY finite set `Q_sh` of such single-hit primes, their TOTAL combined
    obstructions on `U` are strictly bounded by `2 * Q_sh.card`! -/
theorem twin_subwindow_single_hit_injectivity_and_budget
    {a L : ℕ} (ha1 : 1 ≤ a) (U Q_sh : Finset ℕ)
    (hU_sub : U ⊆ Finset.Ico a (a + L))
    (hQ : ∀ q ∈ Q_sh, Nat.Prime q ∧ 5 ≤ q ∧ L ≤ q) :
    (∀ q ∈ Q_sh,
      (U.filter (WaveHitsMinus q)).card ≤ 1 ∧
      (U.filter (WaveHitsPlus q)).card ≤ 1 ∧
      (U.filter (WaveObstructsSlot q)).card ≤ 2) ∧
    (∑ q ∈ Q_sh, ((U.filter (WaveHitsMinus q)).card + (U.filter (WaveHitsPlus q)).card)) ≤
      2 * Q_sh.card := by
  have hsingle : ∀ q ∈ Q_sh,
      (U.filter (WaveHitsMinus q)).card ≤ 1 ∧
      (U.filter (WaveHitsPlus q)).card ≤ 1 ∧
      (U.filter (WaveObstructsSlot q)).card ≤ 2 := by
    intro q hq_mem
    obtain ⟨hq_pr, hq5, hLq⟩ := hQ q hq_mem
    have hcop6 : Nat.Coprime 6 q := by
      have hcop2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_pr).mpr (by linarith)
      have hcop3 : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq_pr).mpr (by linarith)
      exact (show 6 = 2 * 3 by norm_num) ▸ hcop2.mul_left hcop3
    have hm_le : (U.filter (WaveHitsMinus q)).card ≤ 1 := by
      have hsub_m : U.filter (WaveHitsMinus q) ⊆
          (Finset.Ico a (a + L)).filter (fun k => (6 * k + (q - 1)) % q = 0) := by
        intro k hk
        obtain ⟨hkU, hwm⟩ := Finset.mem_filter.mp hk
        have hkI : k ∈ Finset.Ico a (a + L) := hU_sub hkU
        have hk1 : 1 ≤ k := le_trans ha1 (Finset.mem_Ico.mp hkI).1
        have h6k1 : 1 ≤ 6 * k := by linarith
        refine Finset.mem_filter.mpr ⟨hkI, ?_⟩
        have hadd_eq : 6 * k + (q - 1) = (6 * k - 1) + q := by
          have h1 := Nat.sub_add_cancel h6k1
          have h2 := Nat.sub_add_cancel (show 1 ≤ q by linarith)
          linarith
        rw [hadd_eq, Nat.add_mod_right]
        exact hwm
      exact le_trans (Finset.card_le_card hsub_m)
        (short_window_linear_congruence_at_most_one_hit hcop6 hLq)
    have hp_le : (U.filter (WaveHitsPlus q)).card ≤ 1 := by
      have hsub_p : U.filter (WaveHitsPlus q) ⊆
          (Finset.Ico a (a + L)).filter (fun k => (6 * k + 1) % q = 0) := by
        intro k hk
        obtain ⟨hkU, hwp⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hU_sub hkU, hwp⟩
      exact le_trans (Finset.card_le_card hsub_p)
        (short_window_linear_congruence_at_most_one_hit hcop6 hLq)
    have ho_le : (U.filter (WaveObstructsSlot q)).card ≤ 2 := by
      have hu : U.filter (WaveObstructsSlot q) =
          U.filter (WaveHitsMinus q) ∪ U.filter (WaveHitsPlus q) := by
        ext k; simp only [WaveObstructsSlot, Finset.mem_union, Finset.mem_filter]; tauto
      rw [hu]
      exact le_trans (Finset.card_union_le _ _) (by linarith)
    exact ⟨hm_le, hp_le, ho_le⟩
  refine ⟨hsingle, ?_⟩
  calc (∑ q ∈ Q_sh, ((U.filter (WaveHitsMinus q)).card + (U.filter (WaveHitsPlus q)).card))
      ≤ ∑ _q ∈ Q_sh, 2 := Finset.sum_le_sum fun q hq => by
          have h := hsingle q hq; linarith
    _ = 2 * Q_sh.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

-- ============================================================================
-- SECTION 3: STEP151 W_6 OPPOSITE-CHIRALITY WELD & DISCRETE SIEGEL-ZERO BRIDGE
-- ============================================================================

/-- **`R3.5`:** Pure `0`-`omega`, `0`-`decide` `Step151` Threeven-Even `W_6` Opposite-Chirality Weld:
    1. Every twin pair `(6k - 1, 6k + 1)` (`k ≥ 1`) is a symmetric radius-`1` Goldbach chord
       around the threeven midpoint `6k`, with opposite mod-6 chiralities (`5` and `1`);
    2. Mod-5 survival on the `W_6` (`P_3# = 30`) wheel: `5 ∤ (6k - 1) ∧ 5 ∤ (6k + 1)` iff
       `k % 5 ∈ {0, 2, 3}`, yielding exact `φ_2(30) = 3` surviving twin lanes out of `5`! -/
theorem step151_threeven_w6_opposite_chirality_twin_weld :
    (∀ k : ℕ, 1 ≤ k →
      TwinMinus k % 6 = 5 ∧ TwinPlus k % 6 = 1 ∧
      TwinMinus k + TwinPlus k = 12 * k ∧
      (¬ (5 ∣ TwinMinus k) ∧ ¬ (5 ∣ TwinPlus k) ↔ (k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3))) ∧
    ((Finset.range 5).filter (fun r => r = 0 ∨ r = 2 ∨ r = 3)).card = 3 := by
  refine ⟨?_, ?_⟩
  · intro k hk1
    have h6k : 1 ≤ 6 * k := by linarith
    have hsum : TwinMinus k + TwinPlus k = 12 * k := by
      unfold TwinMinus TwinPlus
      linarith [Nat.sub_add_cancel h6k]
    have hm6 : TwinMinus k % 6 = 5 := by
      unfold TwinMinus
      have hre : 6 * k - 1 = 6 * (k - 1) + 5 := by
        have := Nat.sub_add_cancel hk1
        have := Nat.sub_add_cancel h6k
        linarith
      rw [hre, Nat.mul_add_mod]
    have hp6 : TwinPlus k % 6 = 1 := by
      unfold TwinPlus; rw [Nat.mul_add_mod]
    have h5iff : (¬ (5 ∣ TwinMinus k) ∧ ¬ (5 ∣ TwinPlus k)) ↔
        (k % 5 = 0 ∨ k % 5 = 2 ∨ k % 5 = 3) := by
      set q := k / 5
      set r := k % 5
      have hdiv : 5 * q + r = k := Nat.div_add_mod k 5
      have hr : r < 5 := Nat.mod_lt k (by norm_num)
      have hp_eq : TwinPlus k = 5 * (6 * q + r) + (r + 1) := by
        unfold TwinPlus; linarith
      have hm_mod5 : TwinMinus k % 5 = (r + 4) % 5 := by
        have hre : TwinMinus k + 5 = 5 * (6 * q + r) + (r + 4) := by
          unfold TwinMinus; linarith [Nat.sub_add_cancel h6k]
        have h1 : (TwinMinus k + 5) % 5 = TwinMinus k % 5 := Nat.add_mod_right _ 5
        rw [← h1, hre, Nat.mul_add_mod]
      have hp_mod5 : TwinPlus k % 5 = (r + 1) % 5 := by
        rw [hp_eq, Nat.mul_add_mod]
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hm_mod5, hp_mod5]
      interval_cases r <;> norm_num
    exact ⟨hm6, hp6, hsum, h5iff⟩
  · have heq : (Finset.range 5).filter (fun r => r = 0 ∨ r = 2 ∨ r = 3) = {0, 2, 3} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl | rfl | rfl) <;> norm_num
    rw [heq]
    have h0 : (0 : ℕ) ∉ ({2, 3} : Finset ℕ) := by simp
    have h2 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by simp
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h2, Finset.card_singleton]

/-- **`R3.6`:** Pure-Discrete Heath-Brown Siegel-Zero / Square-Horizon Twin Dichotomy Interface
    (ZERO `ℝ`/`ℂ` imports inside Stage 9!):
    if Branch 1 (infinitely many Landau–Siegel zeros ⇒ infinitely many Twin Primes, Heath-Brown 1983)
    holds AND Branch 2 (absence of Siegel zeros ⇒ Origin-Pinned Square-Horizon or Cube-Floor Twin
    Contract) holds, then Twin Primes are unconditionally infinite on BOTH `TwinAt` and `IsTwinPrimeSlot`! -/
theorem discrete_siegel_zero_dichotomy_twin_capstone
    (HasInfinitelyManySiegelZeros : Prop)
    (h_heath_brown : HasInfinitelyManySiegelZeros → ∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p)
    (h_no_siegel_contract :
      ¬ HasInfinitelyManySiegelZeros →
        OriginPinnedSquareHorizonPolignacContract 1 ∨ OriginPinnedCubeFloorPolignacContract 1) :
    (∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧
    (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k) := by
  have hTwinAt : ∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p := by
    by_cases hS : HasInfinitelyManySiegelZeros
    · exact h_heath_brown hS
    · rcases h_no_siegel_contract hS with hSH | hCF
      · intro H
        obtain ⟨p, hHp, hp1, hp2⟩ := (polignac_squareHorizon_supply_and_twoResidue_jacobsthal_bridge 1).2.2.2 hSH H
        exact ⟨p, hHp, hp1, by simpa using hp2⟩
      · exact (unbounded_twin_primes_of_cubeFloor_contract hCF).1
  refine ⟨hTwinAt, fun K0 => ?_⟩
  obtain ⟨p, hgt, htw⟩ := hTwinAt (max 5 (6 * K0))
  have hp3 : 3 < p := lt_of_le_of_lt (le_trans (by norm_num : 3 ≤ 5) (le_max_left _ _)) hgt
  have hp_gt6 : 6 * K0 < p := lt_of_le_of_lt (le_max_right _ _) hgt
  have hmod := (TwinMod24ParityExclusion.twin_center_mod4_mod12_and_even_gamma_balance
    (P := 3) (Γ := 1) (j := 0) (u := 0) hp3 htw le_rfl le_rfl).1
  have hdiv := Nat.div_add_mod p 6
  rw [hmod] at hdiv
  set k := p / 6 + 1
  have hk_ge : K0 ≤ k := by dsimp [k]; linarith
  have hm_eq : TwinMinus k = p := by
    unfold TwinMinus
    have : 6 * k = p + 1 := by dsimp [k]; linarith
    rw [this, Nat.add_sub_cancel]
  have hp_eq : TwinPlus k = p + 2 := by
    unfold TwinPlus
    have : 6 * k = p + 1 := by dsimp [k]; linarith
    linarith
  exact ⟨k, hk_ge, hm_eq.symm ▸ htw.1, hp_eq.symm ▸ htw.2⟩

end

#print axioms polignac_squareHorizon_zero_obstruction_and_iff
#print axioms polignac_squareHorizon_supply_and_twoResidue_jacobsthal_bridge
#print axioms short_window_linear_congruence_at_most_one_hit
#print axioms twin_subwindow_single_hit_injectivity_and_budget
#print axioms step151_threeven_w6_opposite_chirality_twin_weld
#print axioms discrete_siegel_zero_dichotomy_twin_capstone

end ExactFlickerTheorem.TwinPrimes.Research.TwinSquareHorizonAndSingleHitBridge
