module

public import FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
public import Topologies.PrimeModularSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- Lower and upper rails `(6k - 1, 6k + 1)` of the `5UP` (`P_2# = 6`) twin slot `k ≥ 1`. -/
def TwinMinus (k : ℕ) : ℕ := 6 * k - 1
def TwinPlus  (k : ℕ) : ℕ := 6 * k + 1

def IsTwinPrimeSlot (k : ℕ) : Prop :=
  TwinMinus k ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
  TwinPlus  k ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier

/-- General `+2` twin predicate `TwinAt p` & `W`-structural admissibility `StructuralAt W p` (`R8_FormalBridge` Fix2 / `L1`). -/
def TwinAt (p : ℕ) : Prop :=
  p ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier ∧
  (p + 2) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier

def StructuralAt (W p : ℕ) : Prop :=
  Nat.Coprime p W ∧ Nat.Coprime (p + 2) W

/-- Paired `+2` Wave endpoints `L_j(r) = jB + r`, `U_j(r) = jB + r + 2`, Prefix slot set `A_W^(2)`, & canonical `q`-rough window `S_q(B_lo, X_hi)`. -/
def twinWaveLower (B j r : ℕ) : ℕ := j * B + r
def twinWaveUpper (B j r : ℕ) : ℕ := j * B + r + 2

def pairedPrefixAdmissibleSlots (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun p => Nat.Coprime p W ∧ Nat.Coprime (p + 2) W)

noncomputable def canonicalQRoughPairWindow (B_lo X_hi q : ℕ) : Finset ℕ :=
  (Finset.Icc B_lo (X_hi - 2)).filter (fun x =>
    ∀ ℓ ∈ (Finset.Ico 2 q).filter Nat.Prime, ¬ (ℓ ∣ x * (x + 2)))

/-- `T2` local stage gain `G_q = 2S - q R_q` and integer phase-capacity discrepancy `Δ = Q S - L A_q` (`Twin-Flicker` §5). -/
def t2StageGainInt (S R_q q : ℕ) : ℤ := 2 * (S : ℤ) - (q : ℤ) * (R_q : ℤ)
def t2DiscrepancyInt (Q S L A_q : ℕ) : ℤ := (Q : ℤ) * (S : ℤ) - (L : ℤ) * (A_q : ℤ)

/-- Pure-`ℚ` finite twin-density lower model `L_twin(N) = N * (∏_{p ∈ P_N} (1 - 1/p))^2` (`P_N = {2 ≤ p ≤ ⌊√(2N)⌋ prime}`, `K09-008` `TwinPrime.lean` / `CS8.1`, `0` `ℝ`!). -/
noncomputable def twinFiniteDensityModelQ (N_max : ℕ) : ℚ :=
  let P_N := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * N_max))).filter Nat.Prime
  (N_max : ℚ) * (∏ p ∈ P_N, (1 - (1 : ℚ) / (p : ℚ))) ^ 2

def WaveHitsMinus (q k : ℕ) : Prop := TwinMinus k % q = 0
def WaveHitsPlus  (q k : ℕ) : Prop := TwinPlus  k % q = 0
def WaveObstructsSlot (q k : ℕ) : Prop := WaveHitsMinus q k ∨ WaveHitsPlus q k

def ObstructedByActiveWave (p_curr k : ℕ) : Prop :=
  ∃ q : ℕ, 5 ≤ q ∧ q ≤ p_curr ∧ Nat.Prime q ∧ WaveObstructsSlot q k

/-- First wave-segment window `(p_curr^2, p_next^2)` of `6k ± 1` indices anchored by `ConsecutivePrimeSegmentAnchor`. -/
def InFirstWaveSegment (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) (k : ℕ) : Prop :=
  1 ≤ k ∧ A.p_curr * A.p_curr < TwinMinus k ∧ TwinPlus k < A.p_next * A.p_next

/-- **FTDM-Modulated Twin-Pair Carrier (`PREF-1` Quotients + `PREF-2` Untrimmed Window + `PREF-4` RSC Identities):**
    Consumes `#064`'s `buildFTDMLocalWindowSet A lo (hi + 2)` directly so every candidate `x ∈ [lo, hi]` carries
    paired `(sampleAt x, sampleAt (x + 2))` with `(waveQuot, waveSlot)` quotients and band-decoded `IndexedRSC5Tuple`! -/
structure TwinModulatedPairSample (A : ℕ) where
  lower : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A
  upper : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.FTDMCodedSample A
  deriving DecidableEq, Repr

def buildTwinModulatedWindow (A lo hi : ℕ) (hlo : 2 ≤ lo) :
    Finset (TwinModulatedPairSample A) :=
  let L := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.buildFTDMLocalWindowSet A lo (hi + 2) hlo
  (Finset.Icc lo hi).image (fun x => { lower := L.sampleAt x, upper := L.sampleAt (x + 2) })

theorem wheel_6k_pm1_coprime_2_3 {k : ℕ} (hk : 1 ≤ k) :
    TwinMinus k % 2 = 1 ∧ TwinPlus k % 2 = 1 ∧
    TwinMinus k % 3 = 2 ∧ TwinPlus k % 3 = 1 := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  have hm : TwinMinus k = 6 * (k - 1) + 5 := by
    unfold TwinMinus
    have : 6 * k = (6 * (k - 1) + 5) + 1 := by linarith
    exact Nat.sub_eq_of_eq_add this
  have hp : TwinPlus k = 6 * k + 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm, show 6 * (k - 1) + 5 = 2 * (3 * (k - 1) + 2) + 1 by ring, Nat.mul_add_mod]
  · rw [hp, show 6 * k + 1 = 2 * (3 * k) + 1 by ring, Nat.mul_add_mod]
  · rw [hm, show 6 * (k - 1) + 5 = 3 * (2 * (k - 1) + 1) + 2 by ring, Nat.mul_add_mod]
  · rw [hp, show 6 * k + 1 = 3 * (2 * k) + 1 by ring, Nat.mul_add_mod]

theorem single_wave_never_hits_both {q k : ℕ} (hq : 5 ≤ q) (hk : 1 ≤ k)
    (h_minus : WaveHitsMinus q k) (h_plus : WaveHitsPlus q k) : False := by
  have hd_m : q ∣ TwinMinus k := Nat.dvd_of_mod_eq_zero h_minus
  have hd_p : q ∣ TwinPlus k := Nat.dvd_of_mod_eq_zero h_plus
  have hadd : TwinMinus k + 2 = TwinPlus k := by
    unfold TwinMinus TwinPlus
    have h6 : 1 ≤ 6 * k := by linarith
    linarith [Nat.sub_add_cancel h6]
  have hd2 : q ∣ 2 := (Nat.dvd_add_right hd_m).mp (hadd.symm ▸ hd_p)
  linarith [Nat.le_of_dvd (by norm_num : 0 < 2) hd2]

theorem flicker_open_states_ge_three {q : ℕ} (hq : 5 ≤ q) :
    3 ≤ q - 2 := by
  have h2 : 2 ≤ q := by linarith
  linarith [Nat.sub_add_cancel h2]

private theorem coprime_add_mul_left_iff {a b W : ℕ} (hW : W ∣ b) :
    Nat.Coprime (b + a) W ↔ Nat.Coprime a W := by
  obtain ⟨t, rfl⟩ := hW
  rw [Nat.Coprime, Nat.Coprime, mul_comm W t, add_comm, Nat.gcd_comm,
    Nat.gcd_add_mul_right_right, Nat.gcd_comm]

private theorem external_prime_two_phases_card {B q r : ℕ}
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hcop : Nat.Coprime B q) :
    ((Finset.range q).filter (fun j =>
      ¬ (q ∣ twinWaveLower B j r) ∧ ¬ (q ∣ twinWaveUpper B j r))).card = q - 2 := by
  set S_open := (Finset.range q).filter (fun j =>
    ¬ (q ∣ twinWaveLower B j r) ∧ ¬ (q ∣ twinWaveUpper B j r))
  set T_open := ((Finset.range q).erase 0).erase (q - 2)
  have h0_mem : 0 ∈ Finset.range q := Finset.mem_range.mpr hq.pos
  have hq2_lt : q - 2 < q := Nat.sub_lt hq.pos (by norm_num)
  have hq2_ne0 : q - 2 ≠ 0 := by linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]
  have hq2_mem : q - 2 ∈ (Finset.range q).erase 0 :=
    Finset.mem_erase.mpr ⟨hq2_ne0, Finset.mem_range.mpr hq2_lt⟩
  have hT_card : T_open.card = q - 2 := by
    rw [Finset.card_erase_of_mem hq2_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range,
      Nat.sub_sub]
  rw [← hT_card]
  have hmap_inj : ∀ j₁ ∈ Finset.range q, ∀ j₂ ∈ Finset.range q,
      (j₁ * B + r) % q = (j₂ * B + r) % q → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ hmod
    have hj1_lt : j₁ < q := Finset.mem_range.mp hj₁
    have hj2_lt : j₂ < q := Finset.mem_range.mp hj₂
    have hdiff_dvd : ∀ a b : ℕ, a ≤ b → b < q →
        (a * B + r) % q = (b * B + r) % q → a = b := by
      intro a b hab hbq hm
      have hsub : (b - a) * B + (a * B + r) = b * B + r := by
        rw [← add_assoc, ← add_mul, Nat.sub_add_cancel hab]
      have hd_prod : q ∣ (b - a) * B := by
        have h1 : (a * B + r) % q = ((b - a) * B + (a * B + r)) % q := by rw [hsub, hm]
        have h2 : (((b - a) * B) % q + (a * B + r) % q) % q = (a * B + r) % q := by
          rw [← Nat.add_mod, ← h1]
        have hmod_lt : (a * B + r) % q < q := Nat.mod_lt _ hq.pos
        have hrem_lt : ((b - a) * B) % q < q := Nat.mod_lt _ hq.pos
        by_cases hsum_lt : ((b - a) * B) % q + (a * B + r) % q < q
        · rw [Nat.mod_eq_of_lt hsum_lt] at h2
          exact Nat.dvd_of_mod_eq_zero (by linarith)
        · have hge : q ≤ ((b - a) * B) % q + (a * B + r) % q := Nat.le_of_not_gt hsum_lt
          have hsub_lt : ((b - a) * B) % q + (a * B + r) % q - q < q := by
            linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2
          linarith [Nat.sub_add_cancel hge]
      have hd_ba : q ∣ b - a := hcop.symm.dvd_of_dvd_mul_right hd_prod
      have hba_lt : b - a < q := lt_of_le_of_lt (Nat.sub_le b a) hbq
      have hba0 : b - a = 0 := by
        rcases eq_or_lt_of_le (Nat.zero_le (b - a)) with h0 | hpos
        · exact h0.symm
        · exfalso; linarith [Nat.le_of_dvd hpos hd_ba]
      linarith [Nat.sub_add_cancel hab]
    rcases le_total j₁ j₂ with hle | hge
    · exact hdiff_dvd j₁ j₂ hle hj2_lt hmod
    · exact (hdiff_dvd j₂ j₁ hge hj1_lt hmod.symm).symm
  have himg_eq : (Finset.range q).image (fun j => (j * B + r) % q) = Finset.range q := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)
    · rw [Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h =>
        hmap_inj j₁ (Finset.mem_coe.mp hj₁) j₂ (Finset.mem_coe.mp hj₂) h)]
  refine Finset.card_bij (fun j _ => (j * B + r) % q) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hj_rng, hnd1, hnd2⟩ := Finset.mem_filter.mp hj
    have hlt : (j * B + r) % q < q := Nat.mod_lt _ hq.pos
    have hne0 : (j * B + r) % q ≠ 0 := fun h0 => hnd1 (Nat.dvd_of_mod_eq_zero h0)
    have hneq2 : (j * B + r) % q ≠ q - 2 := by
      intro heq
      apply hnd2
      unfold twinWaveUpper
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, heq, Nat.mod_eq_of_lt (by linarith : 2 < q),
        Nat.sub_add_cancel (by linarith : 2 ≤ q), Nat.mod_self]
    exact Finset.mem_erase.mpr ⟨hneq2, Finset.mem_erase.mpr ⟨hne0, Finset.mem_range.mpr hlt⟩⟩
  · intro j₁ hj₁ j₂ hj₂ hmod
    exact hmap_inj j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hmod
  · intro y hy
    have hy_neq2 : y ≠ q - 2 := (Finset.mem_erase.mp hy).1
    have hy_er0 := (Finset.mem_erase.mp hy).2
    have hy_ne0 : y ≠ 0 := (Finset.mem_erase.mp hy_er0).1
    have hy_rng : y ∈ Finset.range q := (Finset.mem_erase.mp hy_er0).2
    have hy_lt : y < q := Finset.mem_range.mp hy_rng
    rw [← himg_eq] at hy_rng
    obtain ⟨j, hj_rng, hj_eq⟩ := Finset.mem_image.mp hy_rng
    refine ⟨j, Finset.mem_filter.mpr ⟨hj_rng, ?_, ?_⟩, hj_eq⟩
    · intro hd1
      exact hy_ne0 (hj_eq.symm.trans (Nat.mod_eq_zero_of_dvd hd1))
    · intro hd2
      unfold twinWaveUpper at hd2
      have hm0 : ((j * B + r) % q + 2 % q) % q = 0 := by
        rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd hd2
      rw [hj_eq, Nat.mod_eq_of_lt (by linarith : 2 < q)] at hm0
      by_cases hltq : y + 2 < q
      · rw [Nat.mod_eq_of_lt hltq] at hm0; linarith
      · have hge : q ≤ y + 2 := Nat.le_of_not_gt hltq
        have hsub_lt : y + 2 - q < q := by linarith [Nat.sub_add_cancel hge]
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hm0
        have hyq : y + 2 = q := by linarith [Nat.sub_add_cancel hge]
        exact hy_neq2 (Nat.sub_eq_of_eq_add hyq.symm).symm

private theorem primorialUpTo_three_eq :
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo 3 = 6 := by
  have hset : PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset 3 = {2, 3} := by
    ext d
    rw [PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd3, hp⟩
      rcases eq_or_lt_of_le hp.two_le with h2 | hgt2
      · exact Or.inl h2.symm
      · exact Or.inr (le_antisymm hd3 (Nat.succ_le_of_lt hgt2))
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, Nat.prime_two⟩
      · exact ⟨le_rfl, Nat.prime_three⟩
  unfold PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
  rw [hset]
  norm_num

private theorem pairedPrefixAdmissibleSlots_six_card :
    (pairedPrefixAdmissibleSlots 6).card = 1 := by
  have hset : pairedPrefixAdmissibleSlots 6 = {5} := by
    ext x
    unfold pairedPrefixAdmissibleSlots
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx6, hc1, hc2⟩
      unfold Nat.Coprime at hc1 hc2
      interval_cases x
      · norm_num at hc1
      · norm_num at hc2
      · norm_num at hc1
      · norm_num at hc1
      · norm_num at hc1
      · rfl
    · rintro rfl
      exact ⟨by norm_num, by unfold Nat.Coprime; norm_num, by unfold Nat.Coprime; norm_num⟩
  rw [hset, Finset.card_singleton]

private theorem pairedPrefixAdmissibleSlots_primorial_card (P : ℕ) (hP3 : 3 ≤ P) :
    (pairedPrefixAdmissibleSlots (PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P)).card =
      ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (p - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, P = 3 + d := ⟨P - 3, (Nat.add_sub_of_le hP3).symm⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, primorialUpTo_three_eq, pairedPrefixAdmissibleSlots_six_card]
    have hfilt : (Finset.Icc 3 3).filter Nat.Prime = {3} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => le_antisymm h2 h1, fun hx => by subst hx; exact ⟨⟨le_rfl, le_rfl⟩, Nat.prime_three⟩⟩
    rw [hfilt, Finset.prod_singleton]
  | succ m ih =>
    set n := 3 + m with hn_def
    have hn3 : 3 ≤ n := by linarith
    have hsucc_eq : 3 + (m + 1) = n + 1 := by linarith
    rw [hsucc_eq]
    by_cases hnp : Nat.Prime (n + 1)
    · set q := n + 1 with hq_def
      set W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo n
      have hW_pos : 1 ≤ W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo_pos n
      have hq3 : 3 ≤ q := by linarith
      have hnot_in_dg : q ∉ PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset n := fun h => by
        have := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp h).1
        linarith
      have hdg_eq : PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset q =
          insert q (PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset n) := by
        ext x
        simp only [Finset.mem_insert,
          PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime]
        constructor
        · rintro ⟨hxq, hxp⟩
          rcases eq_or_lt_of_le hxq with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨by linarith, hxp⟩
        · rintro (rfl | ⟨hxn, hxp⟩)
          · exact ⟨le_rfl, hnp⟩
          · exact ⟨by linarith, hxp⟩
      have hW_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo q = q * W := by
        unfold PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
        rw [hdg_eq, Finset.prod_insert hnot_in_dg]
        rfl
      have hcop_Wq : Nat.Coprime W q := by
        refine (hnp.coprime_iff_not_dvd.mpr ?_).symm
        intro hd
        have := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hnp).mp hd
        linarith
      have hfilt_not : q ∉ (Finset.Icc 3 n).filter Nat.Prime := fun h => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; linarith
      have hfilt_eq : (Finset.Icc 3 q).filter Nat.Prime = insert q ((Finset.Icc 3 n).filter Nat.Prime) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hx3, hxq⟩, hxp⟩
          rcases eq_or_lt_of_le hxq with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hx3, by linarith⟩, hxp⟩
        · rintro (rfl | ⟨⟨hx3, hxn⟩, hxp⟩)
          · exact ⟨⟨hq3, le_rfl⟩, hnp⟩
          · exact ⟨⟨hx3, by linarith⟩, hxp⟩
      rw [hW_next, hfilt_eq, Finset.prod_insert hfilt_not, ← ih hn3]
      set P_W := pairedPrefixAdmissibleSlots W
      set S_fib := fun r : ℕ =>
        (Finset.range q).filter (fun j => ¬ (q ∣ twinWaveLower W j r) ∧ ¬ (q ∣ twinWaveUpper W j r))
      have hcard_bij : (pairedPrefixAdmissibleSlots (q * W)).card =
          (P_W.sigma S_fib).card := by
        refine Finset.card_bij (fun x _ => ⟨x % W, x / W⟩) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hx_rng, hc1, hc2⟩ := Finset.mem_filter.mp hx
          have hx_lt : x < q * W := Finset.mem_range.mp hx_rng
          have hdiv_lt : x / W < q := (Nat.div_lt_iff_lt_mul hW_pos).mpr hx_lt
          have hmod_lt : x % W < W := Nat.mod_lt x hW_pos
          have hx_eq : x / W * W + x % W = x := by rw [mul_comm]; exact Nat.div_add_mod x W
          have hc1_W : Nat.Coprime x W := (Nat.coprime_mul_iff_right.mp hc1).2
          have hc2_W : Nat.Coprime (x + 2) W := (Nat.coprime_mul_iff_right.mp hc2).2
          have hc1_q : Nat.Coprime x q := (Nat.coprime_mul_iff_right.mp hc1).1
          have hc2_q : Nat.Coprime (x + 2) q := (Nat.coprime_mul_iff_right.mp hc2).1
          have hr_mem : x % W ∈ P_W := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmod_lt, ?_, ?_⟩
            · exact (coprime_add_mul_left_iff (dvd_mul_left W (x / W))).mp (hx_eq.symm ▸ hc1_W)
            · have hx2 : x / W * W + (x % W + 2) = x + 2 := by linarith
              exact (coprime_add_mul_left_iff (dvd_mul_left W (x / W))).mp (hx2.symm ▸ hc2_W)
          refine Finset.mem_sigma.mpr ⟨hr_mem, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdiv_lt, ?_, ?_⟩⟩
          · unfold twinWaveLower; rw [hx_eq]; exact hnp.coprime_iff_not_dvd.mp hc1_q.symm
          · unfold twinWaveUpper; rw [hx_eq]; exact hnp.coprime_iff_not_dvd.mp hc2_q.symm
        · intro x₁ _ x₂ _ heq
          have h1 : x₁ % W = x₂ % W := congrArg Sigma.fst heq
          have h2 : x₁ / W = x₂ / W := congrArg Sigma.snd heq
          have hx1 := Nat.div_add_mod x₁ W
          have hx2 := Nat.div_add_mod x₂ W
          rw [h1, h2] at hx1; linarith
        · rintro ⟨r, j⟩ hmem
          obtain ⟨hr_mem, hj_mem⟩ := Finset.mem_sigma.mp hmem
          obtain ⟨hr_rng, hrc1, hrc2⟩ := Finset.mem_filter.mp hr_mem
          obtain ⟨hj_rng, hnd1, hnd2⟩ := Finset.mem_filter.mp hj_mem
          have hr_lt : r < W := Finset.mem_range.mp hr_rng
          have hj_lt : j < q := Finset.mem_range.mp hj_rng
          set x := j * W + r with hx_def
          have hx_lt : x < q * W := by
            have h1 : (j + 1) * W ≤ q * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hj_lt)
            linarith [show (j + 1) * W = j * W + W by ring]
          have hxc1_W : Nat.Coprime x W :=
            (coprime_add_mul_left_iff (dvd_mul_left W j)).mpr hrc1
          have hxc2_W : Nat.Coprime (x + 2) W := by
            have hre : j * W + (r + 2) = x + 2 := by ring
            rw [← hre]
            exact (coprime_add_mul_left_iff (dvd_mul_left W j)).mpr hrc2
          have hxc1_q : Nat.Coprime x q := (hnp.coprime_iff_not_dvd.mpr hnd1).symm
          have hxc2_q : Nat.Coprime (x + 2) q := (hnp.coprime_iff_not_dvd.mpr hnd2).symm
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt,
            Nat.coprime_mul_iff_right.mpr ⟨hxc1_q, hxc1_W⟩,
            Nat.coprime_mul_iff_right.mpr ⟨hxc2_q, hxc2_W⟩⟩, ?_⟩
          have hx_mod : x % W = r := by
            rw [show x = r + W * j by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
          have hx_div : x / W = j := by
            rw [show x = r + W * j by ring, Nat.add_mul_div_left _ _ hW_pos,
              Nat.div_eq_of_lt hr_lt, zero_add]
          exact Sigma.ext hx_mod (heq_of_eq hx_div)
      rw [hcard_bij, Finset.card_sigma]
      have hsum : ∑ r ∈ P_W, (S_fib r).card = ∑ _r ∈ P_W, (q - 2) :=
        Finset.sum_congr rfl fun r _ => external_prime_two_phases_card hnp hq3 hcop_Wq
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    · have hdg_eq : PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset (n + 1) =
          PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset n := by
        ext x
        simp only [PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime]
        constructor
        · rintro ⟨hxle, hxp⟩
          rcases eq_or_lt_of_le hxle with rfl | hlt
          · exact False.elim (hnp hxp)
          · exact ⟨Nat.le_of_lt_succ hlt, hxp⟩
        · rintro ⟨hxn, hxp⟩
          exact ⟨Nat.le_succ_of_le hxn, hxp⟩
      have hW_eq : PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo (n + 1) =
          PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo n := by
        unfold PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
        rw [hdg_eq]
      have hfilt_eq : (Finset.Icc 3 (n + 1)).filter Nat.Prime = (Finset.Icc 3 n).filter Nat.Prime := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hx3, hxle⟩, hxp⟩
          rcases eq_or_lt_of_le hxle with rfl | hlt
          · exact False.elim (hnp hxp)
          · exact ⟨⟨hx3, Nat.le_of_lt_succ hlt⟩, hxp⟩
        · rintro ⟨⟨hx3, hxn⟩, hxp⟩
          exact ⟨⟨hx3, Nat.le_succ_of_le hxn⟩, hxp⟩
      rw [hW_eq, hfilt_eq]
      exact ih hn3

/-- **`U1`–`U3` (`L1`, `L3`): Wave Invariance, Exact Paired Prefix Capacity `∏_{3 ≤ p ≤ P}(p - 2)`, `STRUCT-∞` & `(119, 121)` CRT Separation:** -/
theorem primorial_paired_capacity_and_unbounded_structural_starts
    {P B j r H : ℕ} (hP3 : 3 ≤ P) :
    let W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P
    (W ∣ B → (StructuralAt W (twinWaveLower B j r) ↔ StructuralAt W r)) ∧
    (pairedPrefixAdmissibleSlots W).card =
      (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (p - 2)) ∧
    (∃ x : ℕ, H < x ∧ StructuralAt W x) ∧
    (StructuralAt 30 119 ∧ ¬ TwinAt 119) := by
  dsimp only
  set W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo P
  have hW_pos : 1 ≤ W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo_pos P
  have hW_ge2 : 2 ≤ W := Nat.le_of_dvd hW_pos
    ((PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff Nat.prime_two).mpr
      (by linarith))
  refine ⟨?_, pairedPrefixAdmissibleSlots_primorial_card P hP3, ?_, ?_⟩
  · intro hWB
    unfold StructuralAt twinWaveLower
    have hjb : W ∣ j * B := dvd_mul_of_dvd_right hWB j
    have h1 := coprime_add_mul_left_iff (a := r) hjb
    have h2 : Nat.Coprime (j * B + r + 2) W ↔ Nat.Coprime (r + 2) W := by
      rw [add_assoc]
      exact coprime_add_mul_left_iff (a := r + 2) hjb
    exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
  · refine ⟨(H + 2) * W - 1, ?_, ?_⟩
    · have hmul : (H + 2) * 2 ≤ (H + 2) * W := Nat.mul_le_mul_left (H + 2) hW_ge2
      have h1 : 1 ≤ (H + 2) * W := by linarith
      linarith [Nat.sub_add_cancel h1]
    · have h1 : 1 ≤ (H + 2) * W := by nlinarith
      have hsub : (H + 2) * W - 1 + 1 = (H + 2) * W := Nat.sub_add_cancel h1
      have hcop1 : Nat.Coprime ((H + 2) * W - 1) W := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hp : Nat.Prime (Nat.gcd ((H + 2) * W - 1) W).minFac := Nat.minFac_prime hne
        have hd_g := Nat.minFac_dvd (Nat.gcd ((H + 2) * W - 1) W)
        have hd_x : (Nat.gcd ((H + 2) * W - 1) W).minFac ∣ (H + 2) * W - 1 :=
          dvd_trans hd_g (Nat.gcd_dvd_left _ _)
        have hd_W : (Nat.gcd ((H + 2) * W - 1) W).minFac ∣ W :=
          dvd_trans hd_g (Nat.gcd_dvd_right _ _)
        have hd_prod : (Nat.gcd ((H + 2) * W - 1) W).minFac ∣ (H + 2) * W :=
          dvd_mul_of_dvd_right hd_W (H + 2)
        exact hp.not_dvd_one ((Nat.dvd_add_right hd_x).mp (hsub.symm ▸ hd_prod))
      have hcop2 : Nat.Coprime ((H + 2) * W - 1 + 2) W := by
        have hre : (H + 2) * W - 1 + 2 = (H + 2) * W + 1 := by linarith
        rw [hre]
        exact (coprime_add_mul_left_iff (a := 1) (dvd_mul_left W (H + 2))).mpr (Nat.coprime_one_left W)
      exact ⟨hcop1, hcop2⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rintro ⟨hp119, _⟩
    have h7 : 7 ∣ 119 := ⟨17, by norm_num⟩
    rcases (Nat.dvd_prime hp119).mp h7 with h1 | h2
    · norm_num at h1
    · norm_num at h2

/-- **`U4` & `T2` (`L2`, `Twin-Flicker` §§2, 5): External-Prime Two-Phase Capacity `q - 2` & Exact `T2` Discrepancy Recurrence:** -/
theorem external_prime_two_phases_and_t2_recurrence
    {B q r Q_old S_before S_after R_q L A_old : ℕ}
    (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hcop : Nat.Coprime B q)
    (h_step : S_after + R_q = S_before) :
    (((Finset.range q).filter (fun j =>
        ¬ (q ∣ twinWaveLower B j r) ∧ ¬ (q ∣ twinWaveUpper B j r))).card = q - 2) ∧
    t2DiscrepancyInt (q * Q_old) S_after L ((q - 2) * A_old) =
      ((q - 2 : ℕ) : ℤ) * t2DiscrepancyInt Q_old S_before L A_old +
      (Q_old : ℤ) * t2StageGainInt S_before R_q q := by
  refine ⟨external_prime_two_phases_card hq hq3 hcop, ?_⟩
  unfold t2DiscrepancyInt t2StageGainInt
  have hstep_z : (S_after : ℤ) + (R_q : ℤ) = (S_before : ℤ) := by exact_mod_cast h_step
  have hq2_z : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub (by linarith)
  push_cast
  rw [hq2_z, ← hstep_z]
  ring

/-- **`K09-008` `TwinPrime.lean` Conditional Finite Positivity Bridge (Pure `ℚ`, `0` `ℝ`):** -/
theorem k09_008_finite_twin_positivity_bridge_rat {N_max : ℕ} (hN : 2 ≤ N_max)
    (h_bridge : twinFiniteDensityModelQ N_max ≤
      (((Finset.Icc 2 N_max).filter (fun x => Nat.Prime x ∧ Nat.Prime (x + 2))).card : ℚ)) :
    0 < twinFiniteDensityModelQ N_max ∧
    ∃ x ∈ Finset.Icc 2 N_max, TwinAt x := by
  have hpos : 0 < twinFiniteDensityModelQ N_max := by
    unfold twinFiniteDensityModelQ
    dsimp only
    apply mul_pos (by exact_mod_cast (show 0 < N_max by linarith))
    apply sq_pos_of_pos
    apply Finset.prod_pos
    intro p hp
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pr.pos
    have h1_lt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_pr.one_lt
    have hdiv_lt : (1 : ℚ) / (p : ℚ) < 1 := (div_lt_one hp_pos).mpr h1_lt
    linarith
  have hcard_q : (0 : ℚ) <
      (((Finset.Icc 2 N_max).filter (fun x => Nat.Prime x ∧ Nat.Prime (x + 2))).card : ℚ) :=
    lt_of_lt_of_le hpos h_bridge
  have hcard_pos : 0 < ((Finset.Icc 2 N_max).filter (fun x => Nat.Prime x ∧ Nat.Prime (x + 2))).card := by
    exact_mod_cast hcard_q
  obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hx_icc, hp1, hp2⟩ := Finset.mem_filter.mp hx_mem
  exact ⟨hpos, x, hx_icc, hp1, hp2⟩

/-- **Track C Distinct-Prime Strike vs. Exponent Multiplicity Invariance (`27 = 3^3` has `1` distinct strike, `bigOmega = 3`):** -/
theorem distinct_strike_iff_pos_eDepth_and_cube_witness {p x : ℕ}
    (hp : Nat.Prime p) (hx1 : 1 ≤ x) :
    (p ∣ x ↔ 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p) ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega 27 = 1 ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega 27 = 3 := by
  refine ⟨?_, rfl, rfl⟩
  obtain ⟨hdvd_e, hnot_e⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hx1 hp.two_le
  constructor
  · intro hpx
    by_contra h0
    have he0 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x p = 0 :=
      Nat.eq_zero_of_not_pos h0
    rw [he0, zero_add, pow_one] at hnot_e
    exact hnot_e hpx
  · intro h1
    exact dvd_trans (pow_dvd_pow p h1 |> fun h => by simpa [pow_one] using h) hdvd_e

/-- **`v1.5.5` Carrier Continuity: `buildTwinModulatedWindow` Quotient Reconstruction & `.P_A × .P_A ↔ TwinAt` Soundness:** -/
theorem twinModulatedWindow_sound_and_PA_PA_iff_twinAt
    {A lo hi : ℕ} (hA : 1 ≤ A) (hlo : 2 ≤ lo) :
    ∀ P ∈ buildTwinModulatedWindow A lo hi hlo,
      P.upper.n = P.lower.n + 2 ∧
      A * P.lower.waveQuot + P.lower.waveSlot = P.lower.n ∧
      A * P.upper.waveQuot + P.upper.waveSlot = P.upper.n ∧
      ((P.lower.species14 = .P_A ∧ P.upper.species14 = .P_A) ↔ TwinAt P.lower.n) := by
  intro P hP
  unfold buildTwinModulatedWindow at hP
  obtain ⟨x, hx_icc, rfl⟩ := Finset.mem_image.mp hP
  have hx2 : 2 ≤ x := le_trans hlo (Finset.mem_Icc.mp hx_icc).1
  have hx2_2 : 2 ≤ x + 2 := by linarith
  have hs_lo := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := A) hA hx2
  have hs_hi := FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    (A := A) hA hx2_2
  refine ⟨rfl, hs_lo.1, hs_hi.1, ?_⟩
  have hpa_lo := hs_lo.2.2.2.2.2.2.2.2.2.1.1
  have hpa_hi := hs_hi.2.2.2.2.2.2.2.2.2.1.1
  unfold TwinAt
  exact ⟨fun ⟨h1, h2⟩ => ⟨hpa_lo.mp h1, hpa_hi.mp h2⟩,
    fun ⟨h1, h2⟩ => ⟨hpa_lo.mpr h1, hpa_hi.mpr h2⟩⟩

end
end ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
