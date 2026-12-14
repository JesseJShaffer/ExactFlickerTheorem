module

public import FlickerWaveform.EuclideanAnchorBridge
public import LimitsAndBounds.LPFownershipRules
public import LimitsAndBounds.PseudoLPFownershipRules
public import LimitsAndBounds.GPFownershipRules
public import LimitsAndBounds.PseudoGPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec bigOmega smallOmega mem_primeDivisorSupport_iff eDepthExec_spec)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (sqExp)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (ExactSpecies14 exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions
  (PseudoSpecies9 pseudoSpeciesOf)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (nativePrimeAt nativePrimeAt_prime nativePrimeAt_strictMono primorialAnchor)
open ExactFlickerTheorem.LimitsAndBounds.CompositeKnowledgeRules
  (IsProperComposite prod_primePower_eq_self)
open ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules
  (lpfOf lpfCofactor lpfSignature lpfOf_mul_lpfCofactor)
open ExactFlickerTheorem.LimitsAndBounds.PseudoLPFownershipRules
  (lpf_cofactor_chain2PseudoSquare_imp_even_power)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (gpfOf gpfCofactor gpfShellPrecursor gpfSignature gpfOf_prime_and_dvd mem_primeSupport_le_gpfOf)
open ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules
  (isSinglePrimePowerTower historyMultiplicity historySurplus localHistoryCount partAux partExec
   altHistoryMinOnset isSinglePrimePowerTower_iff_omega_eq_one
   gpfSignature_eq_reverse_lpfSignature_and_joint_partition
   historySurplus_telescoping_and_altHistory_onsets)

/-!
# Module `#155` — `LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds`

Stage 6 pure discrete (`ℕ`, `0 ℝ/ℂ`, `0 Classical`) canonical synthesis of:
1. Constructive primorial and `k`-orial bounds on distinct prime support depth `smallOmega n`
   (`n < primorialProdNat (k + 1) → smallOmega n ≤ k`);
2. Unified LPF/GPF first-ownership accounting (`lpfOf * lpfCofactor = n`, `gpfOf * gpfCofactor = n`,
   signature reversal, single-tower characterization, `PS_SQ` even-depth lock);
3. Constructive no-alternate-histories characterization (`historySurplus n = 0 ↔` 4th-power-free)
   and exact `altHistoryMinOnset` domination.
-/

-- ============================================================================
-- SECTION 1: CONSTRUCTIVE PRIMORIAL & K-ORIAL LITTLE-OMEGA DEPTH BOUNDS
-- ============================================================================

/-- Product of `k` consecutive native primes starting at index `m`: `∏_{i < k} nativePrimeAt (m + i)`. -/
def korialPrimeProdNat (m k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, nativePrimeAt (m + i)

/-- Canonical primorial product `P_k# = ∏_{i < k} nativePrimeAt i`. -/
def primorialProdNat (k : ℕ) : ℕ :=
  korialPrimeProdNat 0 k

theorem primorialProdNat_eq_primorialAnchor_prod (k : ℕ) :
    primorialProdNat k = primorialAnchor.prod k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    unfold primorialProdNat korialPrimeProdNat at ih ⊢
    rw [Finset.prod_range_succ, ih, zero_add]
    simp [primorialAnchor, FlickerWaveform.EuclideanAnchorBridge.primorialAnchorOf,
      FlickerWaveform.EuclideanAnchorBridge.korialAnchorOf,
      Topologies.EuclideanFractionSignatures.AnchorSeq.prod]

theorem nativePrimeAt_zero_eq_two : nativePrimeAt 0 = 2 := rfl

private theorem stageMaxPrime_eq_nativePrimeAt_pred (k : ℕ) :
    FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageMaxPrime (k + 1) =
      nativePrimeAt k := rfl

private theorem stageNextPrime_eq_nativePrimeAt_succ (k : ℕ) :
    FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime (k + 1) =
      nativePrimeAt (k + 1) := rfl

/-- Constructive trichotomy: every prime `p` either appears in `{nativePrimeAt j | j < k}`
    or satisfies `nativePrimeAt k ≤ p` (zero classical choice). -/
theorem prime_mem_nativePrimeAt_range_or_ge :
    ∀ (k : ℕ) {p : ℕ}, Nat.Prime p →
      (∃ j < k, p = nativePrimeAt j) ∨ nativePrimeAt k ≤ p
  | 0, p, hp => Or.inr hp.two_le
  | k + 1, p, hp => by
    rcases prime_mem_nativePrimeAt_range_or_ge k hp with ⟨j, hjk, hpeq⟩ | hge
    · exact Or.inl ⟨j, Nat.lt_succ_of_lt hjk, hpeq⟩
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact Or.inl ⟨k, Nat.lt_succ_self k, rfl⟩
      · right
        have hin :=
          (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
            (s := k + 1) (n := p) (Nat.succ_pos k)).2.2.1 hp
        rcases hin with ⟨hle, _⟩ | ⟨_, hcop⟩
        · rw [stageMaxPrime_eq_nativePrimeAt_pred] at hle
          exact False.elim (Nat.not_lt_of_ge hle hgt)
        · rw [← stageNextPrime_eq_nativePrimeAt_succ k]
          exact FlickerWaveform.NumberLine_ObstructionDensity_Bisection.rough_prime_divisor_ge_q1
            (Nat.succ_pos k) hcop hp (dvd_refl p)

private theorem korialPrimeProdNat_succ (m k : ℕ) :
    korialPrimeProdNat m (k + 1) = korialPrimeProdNat m k * nativePrimeAt (m + k) := by
  unfold korialPrimeProdNat
  exact Finset.prod_range_succ (fun i => nativePrimeAt (m + i)) k

private theorem nativePrimeAt_lt_of_lt {i j : ℕ} (h : i < j) :
    nativePrimeAt i < nativePrimeAt j :=
  nativePrimeAt_strictMono h

/-- Constructive product domination for any `k`-element prime finset bounded below by `nativePrimeAt m`. -/
theorem korialPrimeProdNat_le_prod_primes (m : ℕ) :
    ∀ (k : ℕ) (S : Finset ℕ),
      (∀ p ∈ S, Nat.Prime p ∧ nativePrimeAt m ≤ p) →
      S.card = k →
      korialPrimeProdNat m k ≤ ∏ p ∈ S, p
  | 0, S, _, hcard => by
    rw [Finset.card_eq_zero.mp hcard]
    simp [korialPrimeProdNat]
  | k + 1, S, hS, hcard => by
    have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
    set q_max := S.max' hne
    have hq_mem : q_max ∈ S := Finset.max'_mem S hne
    have hq_pr : Nat.Prime q_max := (hS q_max hq_mem).1
    have hq_m : nativePrimeAt m ≤ q_max := (hS q_max hq_mem).2
    set S' := S.erase q_max
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hq_mem, hcard, Nat.add_sub_cancel]
    have ih := korialPrimeProdNat_le_prod_primes m k S'
      (fun p hp => hS p (Finset.erase_subset q_max S hp)) hS'_card
    have hq_ge_mk : nativePrimeAt (m + k) ≤ q_max := by
      rcases prime_mem_nativePrimeAt_range_or_ge (m + k) hq_pr with ⟨j, hj, hq_eq⟩ | hge
      · exfalso
        have hm_le_j : m ≤ j := by
          by_contra hlt
          have hjm := nativePrimeAt_lt_of_lt (Nat.lt_of_not_ge hlt)
          rw [hq_eq] at hq_m
          exact Nat.not_lt_of_ge hq_m hjm
        set PrefixSet : Finset ℕ := (Finset.range (j - m)).image (fun i => nativePrimeAt (m + i))
        have hSub : S' ⊆ PrefixSet := by
          intro p hpS'
          have hp_mem : p ∈ S := Finset.erase_subset q_max S hpS'
          have hp_lt_q : p < nativePrimeAt j := by
            rw [← hq_eq]
            exact lt_of_le_of_ne (Finset.le_max' S p hp_mem) (Finset.ne_of_mem_erase hpS')
          have hp_pr := (hS p hp_mem).1
          have hp_m := (hS p hp_mem).2
          rcases prime_mem_nativePrimeAt_range_or_ge j hp_pr with ⟨r, hr, hp_eq⟩ | hge_j
          · have hm_le_r : m ≤ r := by
              by_contra hlt
              rw [hp_eq] at hp_m
              exact Nat.not_lt_of_ge hp_m (nativePrimeAt_lt_of_lt (Nat.lt_of_not_ge hlt))
            refine Finset.mem_image.mpr ⟨r - m, Finset.mem_range.mpr ?_, ?_⟩
            · have := Nat.sub_add_cancel hm_le_r
              have := Nat.sub_add_cancel hm_le_j
              linarith
            · rw [hp_eq]; congr 1
              exact Nat.add_sub_cancel' hm_le_r
          · exact False.elim (Nat.not_lt_of_ge hge_j hp_lt_q)
        have hcard_le : S'.card ≤ PrefixSet.card := Finset.card_le_card hSub
        have hpre_le : PrefixSet.card ≤ j - m :=
          (Finset.card_image_le).trans (by rw [Finset.card_range])
        have hj_sub_lt : j - m < k := by
          have := Nat.sub_add_cancel hm_le_j
          linarith
        linarith
      · exact hge
    rw [korialPrimeProdNat_succ, ← Finset.mul_prod_erase S (fun x => x) hq_mem,
      mul_comm q_max]
    exact Nat.mul_le_mul ih hq_ge_mk

/-- Squarefree core of `n` is bounded by `n`: `∏_{p | n} p ≤ n`. -/
theorem prod_primeSupportFinset_le_self {n : ℕ} (hn : 1 ≤ n) :
    (∏ p ∈ primeSupportFinset n, p) ≤ n := by
  conv_rhs => rw [← prod_primePower_eq_self hn]
  refine Finset.prod_le_prod fun p hp => ?_
  obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeDivisorSupport_iff hn).mp hp
  obtain ⟨_, hnot⟩ := eDepthExec_spec hn hp_pr.two_le
  have he1 : 1 ≤ eDepthExec n p := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot
    exact hnot hp_dvd
  exact Nat.le_self_pow (by linarith) p

/-- **Canonical Primorial Depth Lower Bound:** `k ≤ smallOmega n → primorialProdNat k ≤ n`. -/
theorem primorialProdNat_le_of_le_smallOmega {k n : ℕ} (hn : 1 ≤ n) (hle : k ≤ smallOmega n) :
    primorialProdNat k ≤ n := by
  unfold smallOmega at hle
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
  have hS_spec : ∀ p ∈ S, Nat.Prime p ∧ nativePrimeAt 0 ≤ p := by
    intro p hp
    have hmem := hS_sub hp
    have hpr := ((mem_primeDivisorSupport_iff hn).mp hmem).1
    exact ⟨hpr, hpr.two_le⟩
  have hprod_le := korialPrimeProdNat_le_prod_primes 0 k S hS_spec hS_card
  have hS_prod_le : (∏ p ∈ S, p) ≤ ∏ p ∈ primeSupportFinset n, p :=
    Finset.prod_le_prod_of_subset_of_one_le hS_sub fun p hp _ =>
      (((mem_primeDivisorSupport_iff hn).mp hp).1).pos
  exact hprod_le.trans (hS_prod_le.trans (prod_primeSupportFinset_le_self hn))

/-- **Canonical Primorial Little-Omega Depth Bound (`G2.49`):**
    `n < primorialProdNat (k + 1) → smallOmega n ≤ k`. -/
theorem smallOmega_le_of_lt_primorial_succ {k n : ℕ} (hn : 1 ≤ n)
    (hlt : n < primorialProdNat (k + 1)) :
    smallOmega n ≤ k := by
  by_contra hgt
  have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  exact Nat.not_lt_of_ge (primorialProdNat_le_of_le_smallOmega hn hle) hlt

/-- **K-orial Rough Little-Omega Depth Bound:**
    If every prime dividing `n` is `≥ nativePrimeAt m` and `n < korialPrimeProdNat m (k + 1)`,
    then `smallOmega n ≤ k`. -/
theorem korial_rough_smallOmega_le {m k n : ℕ} (hn : 1 ≤ n)
    (hrough : ∀ p ∈ primeSupportFinset n, nativePrimeAt m ≤ p)
    (hlt : n < korialPrimeProdNat m (k + 1)) :
    smallOmega n ≤ k := by
  by_contra hgt
  have hle : k + 1 ≤ smallOmega n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  unfold smallOmega at hle
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
  have hS_spec : ∀ p ∈ S, Nat.Prime p ∧ nativePrimeAt m ≤ p := fun p hp =>
    ⟨((mem_primeDivisorSupport_iff hn).mp (hS_sub hp)).1, hrough p (hS_sub hp)⟩
  have hk_le := korialPrimeProdNat_le_prod_primes m (k + 1) S hS_spec hS_card
  have hS_prod_le : (∏ p ∈ S, p) ≤ ∏ p ∈ primeSupportFinset n, p :=
    Finset.prod_le_prod_of_subset_of_one_le hS_sub fun p hp _ =>
      (((mem_primeDivisorSupport_iff hn).mp hp).1).pos
  exact Nat.not_lt_of_ge (hk_le.trans (hS_prod_le.trans (prod_primeSupportFinset_le_self hn))) hlt

-- ============================================================================
-- SECTION 2: UNIFIED LPF/GPF & NO-ALTERNATE-HISTORIES ACCOUNTING
-- ============================================================================

/-- Complete LPF/GPF first-ownership, depth, species, and no-alternate-history profile of `n : ℕ`. -/
structure LPFGPFHistoryAccounting (n : ℕ) where
  lpf : ℕ
  lpfCof : ℕ
  gpf : ℕ
  gpfCof : ℕ
  gpfPrecursor : ℕ
  omegaCount : ℕ
  bigOmegaCount : ℕ
  histMult : ℕ
  histSurplus : ℕ
  lpfSig : List (ℕ × ℕ)
  gpfSig : List (ℕ × ℕ)
  species14 : ExactSpecies14
  pseudo9 : PseudoSpecies9
  deriving DecidableEq, Repr

/-- Constructive reader for `LPFGPFHistoryAccounting n`. -/
def readLPFGPFHistoryAccounting (n : ℕ) : LPFGPFHistoryAccounting n :=
  { lpf := lpfOf n
    lpfCof := lpfCofactor n
    gpf := gpfOf n
    gpfCof := gpfCofactor n
    gpfPrecursor := gpfShellPrecursor n
    omegaCount := smallOmega n
    bigOmegaCount := bigOmega n
    histMult := historyMultiplicity n
    histSurplus := historySurplus n
    lpfSig := lpfSignature n
    gpfSig := gpfSignature n
    species14 := exactSpeciesOf n
    pseudo9 := pseudoSpeciesOf n }

/-- **Unified LPF/GPF First-Ownership & Tower Conservation Laws (`#066`–`#069`):** -/
theorem lpfGPFHistoryAccounting_conservation {n : ℕ} (hn : 2 ≤ n) :
    let A := readLPFGPFHistoryAccounting n
    A.lpf * A.lpfCof = n ∧
    A.gpf * A.gpfCof = n ∧
    A.gpfSig = A.lpfSig.reverse ∧
    (A.lpfSig.map (fun pe => pe.1 ^ pe.2)).prod = n ∧
    (isSinglePrimePowerTower n ↔ A.omegaCount = 1) ∧
    (IsProperComposite n → A.pseudo9 = .PS_SQ →
      2 ≤ eDepthExec n A.lpf ∧ eDepthExec n A.lpf % 2 = 0) := by
  dsimp only [readLPFGPFHistoryAccounting]
  have hn1 : 1 ≤ n := by linarith
  have hrev := gpfSignature_eq_reverse_lpfSignature_and_joint_partition (H := n) hn1
  have hgpf_dvd := (gpfOf_prime_and_dvd hn).2.1
  have htower := isSinglePrimePowerTower_iff_omega_eq_one hn
  have hcons := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.1
  refine ⟨lpfOf_mul_lpfCofactor n, Nat.mul_div_cancel' hgpf_dvd, hrev.1, hrev.2.1, ?_, ?_⟩
  · dsimp only at htower
    rw [htower, hcons]
  · intro hc hpsq
    exact lpf_cofactor_chain2PseudoSquare_imp_even_power hc hpsq

private theorem partAux_one_pos_local : ∀ m : ℕ, 1 ≤ partAux m 1
  | 0 => by rw [partAux]
  | m + 1 => by
    rw [partAux, ite_eq_left (Nat.ble_eq.mpr (Nat.zero_le m)), Nat.sub_zero]
    have := partAux_one_pos_local m
    linarith

private theorem partAux_one_le : ∀ (n k : ℕ), 1 ≤ k → 1 ≤ partAux n k
  | 0, k, _ => by rw [partAux]
  | n + 1, k + 1, _ => by
    have hmono : ∀ u : ℕ, partAux (n + 1) 1 ≤ partAux (n + 1) (u + 1) := by
      intro u
      induction u with
      | zero => exact le_rfl
      | succ j ih =>
        have hstep : partAux (n + 1) (j + 2) =
            partAux (n + 1) (j + 1) +
              (if Nat.ble (j + 1) n then partAux (n - (j + 1)) (j + 2) else 0) := by
          rw [partAux]
        rw [hstep]
        exact ih.trans (Nat.le_add_right _ _)
    exact (partAux_one_pos_local (n + 1)).trans (hmono k)

/-- Exact partition count characterization: `1 ≤ partExec b`, and `partExec b = 1 ↔ b ≤ 1`. -/
theorem one_le_partExec_and_eq_one_iff (b : ℕ) :
    1 ≤ partExec b ∧ (partExec b = 1 ↔ b ≤ 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le b) with hb0 | hb_pos
  · rw [← hb0]
    have hp0 : partExec 0 = 1 := by unfold partExec; rw [partAux]
    rw [hp0]; exact ⟨le_rfl, ⟨fun _ => by norm_num, fun _ => rfl⟩⟩
  · have hb1_le : 1 ≤ b := hb_pos
    rcases eq_or_lt_of_le hb1_le with hb1 | hb2
    · rw [← hb1]
      have hp1 : partExec 1 = 1 := by
        unfold partExec
        rw [partAux, ite_eq_left (Nat.ble_eq.mpr le_rfl), Nat.sub_zero, partAux, partAux, zero_add]
      rw [hp1]; exact ⟨le_rfl, ⟨fun _ => by norm_num, fun _ => rfl⟩⟩
    · have hp_gt1 : 1 < partExec b := by
        rcases b with _ | _ | k
        · linarith
        · linarith
        · unfold partExec
          rw [partAux, ite_eq_left (Nat.ble_eq.mpr le_rfl), Nat.sub_self]
          have h0 : partAux 0 (k + 2) = 1 := by rw [partAux]
          have h1 : 1 ≤ partAux (k + 2) (k + 1) := partAux_one_le (k + 2) (k + 1) (Nat.succ_pos k)
          linarith
      exact ⟨le_of_lt hp_gt1, ⟨fun h => by linarith, fun h => by linarith⟩⟩

private theorem prod_eq_one_of_one_le {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ S, 1 ≤ f p) :
    (∏ p ∈ S, f p = 1) ↔ ∀ p ∈ S, f p = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_eq_one]
    have ihs := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    constructor
    · rintro ⟨ha1, hs1⟩ p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact ha1
      · exact ihs.mp hs1 p hps
    · intro hall
      exact ⟨hall a (Finset.mem_insert_self a s),
        ihs.mpr fun p hp => hall p (Finset.mem_insert_of_mem hp)⟩

/-- Exact `sqExp e ≤ 1` characterization (`e ≠ 4 ∧ e ≤ 5`, matching `#069` `1 < localHistoryCount e ↔ e = 4 ∨ 6 ≤ e`). -/
theorem sqExp_le_one_iff_no_alt_history (e : ℕ) :
    sqExp e ≤ 1 ↔ e ≠ 4 ∧ e ≤ 5 := by
  have hcons := (historySurplus_telescoping_and_altHistory_onsets (n := 2) (H := 2)
    (r := 2) (p := 2) (g := 2) (e := e) le_rfl).1
  unfold localHistoryCount at hcons
  have hiff : 1 < partExec (sqExp e) ↔ 2 ≤ sqExp e := by
    have hp := one_le_partExec_and_eq_one_iff (sqExp e)
    exact ⟨fun hlt => by by_contra h; have := hp.2.mpr (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h)); linarith,
           fun h2 => by by_contra hle; have := hp.2.mp (le_antisymm (Nat.le_of_not_lt hle) hp.1); linarith⟩
  have hgt1_iff : 2 ≤ sqExp e ↔ e = 4 ∨ 6 ≤ e := hiff.symm.trans hcons
  constructor
  · intro hle
    by_contra hbad
    have hcase : e = 4 ∨ 6 ≤ e := by
      rcases eq_or_ne e 4 with rfl | hne
      · exact Or.inl rfl
      · right; by_contra hlt6; exact hbad ⟨hne, Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt6)⟩
    have := hgt1_iff.mpr hcase
    linarith
  · rintro ⟨hne4, hle5⟩
    by_contra hgt1
    have hcase := hgt1_iff.mp (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1))
    rcases hcase with rfl | h6
    · exact hne4 rfl
    · linarith

/-- **Exact No-Alternate-Histories Equivalence (`#069`):**
    `historySurplus n = 0` holds iff every prime factor has square-amplitude depth `sqExp (eDepthExec n p) ≤ 1`
    (equivalently `e ≠ 4 ∧ e ≤ 5` for every `p ∈ primeSupportFinset n`). -/
theorem historySurplus_eq_zero_iff_no_alt_history {n : ℕ} (_hn : 1 ≤ n) :
    historySurplus n = 0 ↔
      ∀ p ∈ primeSupportFinset n,
        sqExp (eDepthExec n p) ≤ 1 := by
  have hmult_ge1 : 1 ≤ historyMultiplicity n := by
    unfold historyMultiplicity
    exact Finset.one_le_prod fun p _ => (one_le_partExec_and_eq_one_iff _).1
  unfold historySurplus
  have hzero_iff : historyMultiplicity n - 1 = 0 ↔ historyMultiplicity n = 1 :=
    ⟨fun h => le_antisymm (by have := Nat.sub_add_cancel hmult_ge1; linarith) hmult_ge1,
     fun h => by rw [h]⟩
  rw [hzero_iff]
  unfold historyMultiplicity localHistoryCount
  rw [prod_eq_one_of_one_le fun p _ => (one_le_partExec_and_eq_one_iff _).1]
  refine forall₂_congr fun p _ => ?_
  exact (one_le_partExec_and_eq_one_iff _).2

/-- **Positive Surplus Forces Alternate-History Onset Domination:**
    If `1 ≤ historySurplus n` (`2 ≤ n`), some prime `p ∈ primeSupportFinset n` satisfies
    `4 ≤ eDepthExec n p`, `p ^ 4 ∣ n`, and `altHistoryMinOnset (lpfOf n) (gpfOf n) p ≤ n`. -/
theorem altHistoryMinOnset_le_of_historySurplus_pos {n : ℕ} (hn : 2 ≤ n)
    (hsurp : 1 ≤ historySurplus n) :
    ∃ p ∈ primeSupportFinset n,
      4 ≤ eDepthExec n p ∧ p ^ 4 ∣ n ∧
      altHistoryMinOnset (lpfOf n) (gpfOf n) p ≤ n := by
  have hn1 : 1 ≤ n := by linarith
  have hex : ∃ p ∈ primeSupportFinset n, ¬ (sqExp (eDepthExec n p) ≤ 1) := by
    by_contra hno
    have hall : ∀ p ∈ primeSupportFinset n, sqExp (eDepthExec n p) ≤ 1 := fun p hp => by
      by_contra hbad; exact hno ⟨p, hp, hbad⟩
    have hz := (historySurplus_eq_zero_iff_no_alt_history hn1).mpr hall
    linarith
  obtain ⟨p, hp_mem, hnot_sq⟩ := hex
  have he_gt1 : 2 ≤ sqExp (eDepthExec n p) := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot_sq)
  have hloc1 : 1 < localHistoryCount (eDepthExec n p) := by
    unfold localHistoryCount
    have hp_e := (one_le_partExec_and_eq_one_iff (sqExp (eDepthExec n p)))
    by_contra hle
    have := hp_e.2.mp (le_antisymm (Nat.le_of_not_lt hle) hp_e.1)
    linarith
  have he_case := ((historySurplus_telescoping_and_altHistory_onsets (n := n) (H := n)
    (r := lpfOf n) (p := p) (g := gpfOf n) (e := eDepthExec n p) hn).1).mp hloc1
  have he4 : 4 ≤ eDepthExec n p := by rcases he_case with h4 | h6 <;> linarith
  obtain ⟨hp_pr, _⟩ := (mem_primeDivisorSupport_iff hn1).mp hp_mem
  have hpd4 : p ^ 4 ∣ n :=
    (Nat.pow_dvd_pow p he4).trans (eDepthExec_spec hn1 hp_pr.two_le).1
  have hlpf_le_p : lpfOf n ≤ p := by
    exact Nat.minFac_le_of_dvd hp_pr.two_le ((mem_primeDivisorSupport_iff hn1).mp hp_mem).2
  have hp_le_gpf : p ≤ gpfOf n := mem_primeSupport_le_gpfOf hp_mem
  have hin_shell : n ∈ PseudoGPFownershipRules.jointOwnerShellFinset (lpfOf n) (gpfOf n) n :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl, rfl⟩
  have honset := ((historySurplus_telescoping_and_altHistory_onsets (n := n) (H := n)
    (r := lpfOf n) (p := p) (g := gpfOf n) (e := eDepthExec n p) hn).2.2.2.1)
      hp_pr hlpf_le_p hp_le_gpf hin_shell hloc1
  exact ⟨p, hp_mem, he4, hpd4, honset⟩

end

end ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
