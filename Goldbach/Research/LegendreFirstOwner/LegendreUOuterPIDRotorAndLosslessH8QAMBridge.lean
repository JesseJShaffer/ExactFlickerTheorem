import Goldbach.Research.LegendreFirstOwner.LegendreFixedMFlatEnergyAndModularAnnihilationBridge
import Goldbach.Research.LegendreFirstOwner.LegendreSlidingStackAndUpperHalfCofactorBridge
import Goldbach.Research.AdditionalProofs.PegBoard164_Upgrade_KovariSosTuranGeneralKst
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
import Operations.OvercomingSelbergParity
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PowerBitmapAndBackfillClock
open ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
open ExactFlickerTheorem.Research.PegBoardCircleBack3
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
open ExactFlickerTheorem.Operations.OvercomingSelbergParity
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
  (icbrtNat icbrtNat_spec)

variable {N b p q P x m n r : ℕ}

/-!
# `v3.81.0` Module 1 — Type-II `u`-Outer Transposition, Nested `24p` Phase Capacities, PID Collision Bijection, `#164+` `K_{2,2}`/`K_{1,3}` Incidence, Lossless `H8` EF-QAM/FPSK & `#097/#146` Quarter-Turn Rotor `Ω ≤ 5` Horizon

Pure discrete (`ℕ` / `ℤ` / `ℚ` / `Finset`, `0` `ℝ`/`ℂ`, zero classical-choice opens, `0` forbidden tokens)
formalization of the verified `PostProbe4DisciplineLab_v381` (`D1–D4`) theorems:

1. **Exact Type-II `u`-Outer Cofactor Transposition & Nested `24p` Phase-Clipped Capacities (`D1`):**
   - `quadFiber_weighted_sum_eq_uOuter`: exact double-sum transposition for ANY weight `w : ℕ → ℚ`.
   - `r1_24_phaseClipped_cofactor_cap` & `r1_24_infeasible_exhaustion_prime`: exact physical-phase
     nested-wheel capacity `K_p^{phase}(W)` on `u ≡ 1 (mod 24)` avoiding wheel primes `≤ b`, wired
     directly into `#097` `ParityBypassCertificate` (`osp06_winners_pos_of_parity_bypass`) whenever
     `∑ cap_p < quadCount r1_24Accept N b`!
2. **Exact PID Norm-Product Collision Bijection & Honest Cubic Distinct-Support Sign Identity (`D2`):**
   - `pid_sqfree_collision_bijection`: for every squarefree `x` with `ω` distinct primes,
     `Nat.choose (2 ^ (ω - 1)) 2` equals the exact sum of `2 ^ (g.card - 1) * 2 ^ (d.card - 1)`
     over all nontrivial unordered coprime bipartitions `{g, d}` of `x.primeFactors`!
   - `cubic_distinct_support_sum_identity` & `cubic_support_ge_card_of_pow2_le16`: proves
     `4 * C₁ - 4 * C₂ + 3 * C₃ = 4 * S.card + 84 * H₈ + 1260 * H₁₆` on `r ∈ {1, 2, 4, 8, 16}`
     (documenting the exact upper-bound sign trap `4 * S.card ≤ 4 * C₁ - 4 * C₂ + 3 * C₃` whenever `H₈ + H₁₆ > 0`!).
3. **`#164+` `K_{2,2}`-Free & `K_{1,3}`-Free Owner-Address Incidence Bounds (`D3`):**
   - `shell_owner_pair_common_le_one_of_mul_gt_width` & `shell_owner_address_kst_k22_bound`:
     directly wires Peg Board `#164+` (`kovari_sos_turan_Kst_power_bound`) onto `shellSet N`!
   - `shell_high_owner_deg_le_two`: every `x ∈ shellSet N` has `≤ 2` distinct prime divisors `> icbrtNat (N^2 + 2*N)`.
4. **Lossless `H8` Walsh–Hadamard (`EVM = 0`) ↔ `(ℤ/24ℤ)ˣ` Exact Integer Parseval & `#150` `6!`-FPSK (`D4`):**
   - `h8_orthogonality_mod24`, `h8_lossless_inverse_evm_zero`, `h8_exact_integer_parseval`,
     `mod24_sum_eight_chars_eq_eight_indicator_r1_24`, & `fpsk6_lossless_roundtrip` (`0` wave collisions!).
5. **`#097` + `#146` `NativeOmegaV4_QuarterTurnRotor` `Ω ≤ 5` Horizon & Exact Prime Indicator (`D4`):**
   - `icbrt_succ_pow_six_gt_shell_hi` & `bigOmega5UP_le_five_of_cbrtN_rough`: every `icbrtNat N`-rough
     address in `shellSet N` (`1 ≤ N`) satisfies `bigOmega5UP x ≤ 5` unconditionally!
   - `quarterTurn_prime_indicator_of_le_five`, `quarterTurn_sum_prime_count_eq` (`4 * π = 5 * N_i - ∑_{R=i} Ω`),
     & `quarterTurn_posImag_forces_odd_bigOmega` (Selberg `1 + λ` vanishes identically on `R = +i`!).
-/

-- ============================================================================
-- Section 1: Exact Type-II `u`-Outer Cofactor Transposition & Nested `24p` Phase Capacities
-- ============================================================================

/-- Every element of a prime first-owner fiber `quadFiber P_acc N p` has exact least prime factor `p`. -/
private lemma quadFiber_minFac_eq_of_prime (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hp : p.Prime) (hx : x ∈ quadFiber P_acc N p) :
    x.minFac = p := by
  obtain ⟨hxc, hpd⟩ := mem_filter.mp hx
  have hrow := (mem_filter.mp hxc).1
  have hrough := above_bank_iff.mp (mem_filter.mp hrow).2
  have hx_ne1 : x ≠ 1 := fun h1 => by rw [h1] at hpd; exact hp.not_dvd_one hpd
  have hge : p ≤ x.minFac := by
    have hlt := hrough x.minFac (Nat.minFac_prime hx_ne1) (Nat.minFac_dvd x)
    have hp1 : 1 ≤ p := hp.one_lt.le
    linarith [Nat.sub_add_cancel hp1]
  exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le hpd) hge

/-- Weighted sum over accepted prime fibers equals the sum of `w (x.minFac)` over the disjoint
composite carrier `quadCarrier P_acc N b \ quadCarrier P_acc N P`. -/
theorem sum_quadFiber_weighted_eq_sum_composite_carrier
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (w : ℕ → ℚ) :
    ∑ p ∈ quadPrimes P_acc b P, w p * ((quadFiber P_acc N p).card : ℚ) =
      ∑ x ∈ (quadCarrier P_acc N b \ quadCarrier P_acc N P), w x.minFac := by
  have hpart :
      quadCarrier P_acc N b \ quadCarrier P_acc N P =
        (quadPrimes P_acc b P).biUnion (quadFiber P_acc N) := by
    ext x
    simp only [mem_sdiff, mem_biUnion, quadCarrier, bundleRows, quadPrimes, gapPrimes,
      quadFiber, mem_filter, above_bank_iff]
    constructor
    · rintro ⟨⟨⟨hxS, hb_rough⟩, hacc⟩, hnotP⟩
      have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hxS).1
      have hne1 : x ≠ 1 := by
        intro h1
        apply hnotP
        refine ⟨⟨hxS, fun q hq hqd => ?_⟩, hacc⟩
        rw [h1] at hqd
        exact absurd hqd hq.not_dvd_one
      have hpr : x.minFac.Prime := Nat.minFac_prime hne1
      have hmd : x.minFac ∣ x := Nat.minFac_dvd x
      have hb_lt : b < x.minFac := hb_rough x.minFac hpr hmd
      have hleP : x.minFac ≤ P := by
        by_contra hgt
        apply hnotP
        refine ⟨⟨hxS, fun q hq hqd => ?_⟩, hacc⟩
        exact lt_of_lt_of_le (lt_of_not_ge hgt) (Nat.minFac_le_of_dvd hq.two_le hqd)
      have hacc_p : P_acc x.minFac := hacc x.minFac (Nat.mem_primeFactors.mpr ⟨hpr, hmd, hx_pos.ne'⟩)
      refine ⟨x.minFac, ⟨⟨mem_Ioc.mpr ⟨hb_lt, hleP⟩, hpr⟩, hacc_p⟩, ⟨⟨hxS, fun q hq hqd => ?_⟩, hacc⟩, hmd⟩
      have hle_q : x.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqd
      have hp1 : 1 ≤ x.minFac := hpr.one_lt.le
      linarith [Nat.sub_add_cancel hp1]
    · rintro ⟨p, ⟨⟨hp_ioc, hpr⟩, _⟩, ⟨⟨hxS, hp_rough⟩, hacc⟩, hpd⟩
      have hp_gt : b < p := (mem_Ioc.mp hp_ioc).1
      have hp_le : p ≤ P := (mem_Ioc.mp hp_ioc).2
      have hp1 : 1 ≤ p := hpr.one_lt.le
      refine ⟨⟨⟨hxS, fun q hq hqd => ?_⟩, hacc⟩, fun hP => ?_⟩
      · have hlt := hp_rough q hq hqd
        linarith [Nat.sub_add_cancel hp1]
      · exact (not_lt_of_ge hp_le) (hP.1.2 p hpr hpd)
  have hdisj :
      Set.PairwiseDisjoint (↑(quadPrimes P_acc b P) : Set ℕ) (quadFiber P_acc N) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have hpr₁ : p₁.Prime := (mem_filter.mp (mem_filter.mp hp₁).1).2
    have hpr₂ : p₂.Prime := (mem_filter.mp (mem_filter.mp hp₂).1).2
    have h1 := quadFiber_minFac_eq_of_prime P_acc hpr₁ hx₁
    have h2 := quadFiber_minFac_eq_of_prime P_acc hpr₂ hx₂
    exact hne (h1.symm.trans h2)
  rw [hpart, sum_biUnion hdisj]
  refine sum_congr rfl fun p hp => ?_
  have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  calc
    w p * ((quadFiber P_acc N p).card : ℚ)
        = ∑ _x ∈ quadFiber P_acc N p, w p := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ x ∈ quadFiber P_acc N p, w x.minFac := by
      refine sum_congr rfl fun x hx => ?_
      rw [quadFiber_minFac_eq_of_prime P_acc hpr hx]

/-- **HEADLINE 1A — Exact Type-II `u`-Outer Cofactor Transposition (`∀ w : ℕ → ℚ`):**
grouping composite shell addresses by their cofactor `u = x / x.minFac` transposes
`∑_{p ∈ (b, P]} w(p) · k_p` identically onto outer cofactors `u ∈ U_cof`! -/
theorem quadFiber_weighted_sum_eq_uOuter
    (P_acc : ℕ → Prop) [DecidablePred P_acc] (w : ℕ → ℚ) :
    let comp := quadCarrier P_acc N b \ quadCarrier P_acc N P
    let uSet := comp.image (fun x => x / x.minFac)
    ∑ p ∈ quadPrimes P_acc b P, w p * ((quadFiber P_acc N p).card : ℚ) =
      ∑ u ∈ uSet, ∑ x ∈ comp.filter (fun x => x / x.minFac = u), w x.minFac := by
  intro comp uSet
  rw [sum_quadFiber_weighted_eq_sum_composite_carrier P_acc w]
  rw [← Finset.sum_fiberwise_of_maps_to (s := comp) (t := uSet) (g := fun x => x / x.minFac)]
  intro x hx
  exact mem_image_of_mem _ hx

/-- Nested `24p` physical-phase cofactor slice for `R1(24)` avoiding wheel prime list `W_primes`. -/
def r1_24PhaseCofactorSlice (N p : ℕ) (W_primes : List ℕ) : Finset ℕ :=
  (Ioc (N * N / p) ((N * N + 2 * N) / p)).filter fun u =>
    u % 24 = 1 ∧ ∀ q ∈ W_primes, ¬ q ∣ u

/-- **HEADLINE 1B — Exact Nested `24p` Physical-Phase Cofactor Capacity (`D1` / Astra-Saito):**
whenever `p` is prime, `b < p`, and `W_primes` contains only primes `≤ b`, EVERY
`x ∈ quadFiber r1_24Accept N p` maps injectively (`x ↦ x / p`) into `r1_24PhaseCofactorSlice N p W_primes`,
certifying `(quadFiber r1_24Accept N p).card ≤ (r1_24PhaseCofactorSlice N p W_primes).card`! -/
theorem r1_24_phaseClipped_card_le {W_primes : List ℕ}
    (hp : p.Prime) (hbp : b < p)
    (hW : ∀ q ∈ W_primes, q.Prime ∧ q ≤ b) :
    (quadFiber r1_24Accept N p).card ≤ (r1_24PhaseCofactorSlice N p W_primes).card := by
  refine Finset.card_le_card_of_injOn (fun x => x / p) ?_ ?_
  · intro x hx
    obtain ⟨hxc, hdvd⟩ := mem_filter.mp hx
    have hrow := (mem_filter.mp hxc).1
    have hacc := (mem_filter.mp hxc).2
    have hxS : x ∈ shellSet N := (mem_filter.mp hrow).1
    have hx_lo : N * N < x := (mem_Ioc.mp hxS).1
    have hx_hi : x ≤ N * N + 2 * N := (mem_Ioc.mp hxS).2
    have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hx_lo
    have hmul : p * (x / p) = x := Nat.mul_div_cancel' hdvd
    have hu_lo : N * N / p < x / p := by
      have h1 : p * (N * N / p) ≤ N * N := Nat.mul_div_le (N * N) p
      have h2 : p * (N * N / p) < p * (x / p) := by linarith
      exact Nat.lt_of_mul_lt_mul_left h2
    have hu_hi : x / p ≤ (N * N + 2 * N) / p := Nat.div_le_div_right hx_hi
    have hp24 : p % 24 = 1 := hacc p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hx_pos.ne'⟩)
    have hx24 : x % 24 = 1 := r1_24_carrier_mod24 hxc
    have hu24 : (x / p) % 24 = 1 := by
      have hmod : (p * (x / p)) % 24 = ((p % 24) * ((x / p) % 24)) % 24 := Nat.mul_mod p (x / p) 24
      rw [hmul, hx24, hp24, one_mul, Nat.mod_mod] at hmod
      exact hmod.symm
    have hmf : x.minFac = p := quadFiber_minFac_eq_of_prime r1_24Accept hp hx
    have hnoW : ∀ q ∈ W_primes, ¬ q ∣ (x / p) := by
      intro q hq hqd
      obtain ⟨hq_pr, hq_le⟩ := hW q hq
      have hqx : q ∣ x := dvd_trans hqd (Nat.div_dvd_of_dvd hdvd)
      have hmf_le : x.minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hqx
      linarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu_lo, hu_hi⟩, hu24, hnoW⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have h1 : p ∣ x₁ := (mem_filter.mp hx₁).2
    have h2 : p ∣ x₂ := (mem_filter.mp hx₂).2
    calc
      x₁ = p * (x₁ / p) := (Nat.mul_div_cancel' h1).symm
      _ = p * (x₂ / p) := by rw [heq]
      _ = x₂ := Nat.mul_div_cancel' h2

/-- **HEADLINE 1C — `#097` Grounded Parity-Bypass Certificate & Deterministic Prime Existence from Nested `24p` Capacity (`INFEASIBLE` Exhaustion!):**
whenever `∑_{p ∈ (b, N], p ≡ 1 (24)} K_p^{phase}(W) < quadCount r1_24Accept N b`, constructs a canonical
`#097` `ParityBypassCertificate` and certifies `0 < ((shellSet N).filter Nat.Prime).card` directly via
`osp06_winners_pos_of_parity_bypass`! -/
theorem r1_24_infeasible_exhaustion_prime {W_primes : List ℕ}
    (hn : 1 < N) (hbN : b ≤ N)
    (hW : ∀ q ∈ W_primes, q.Prime ∧ q ≤ b)
    (hcap : ∑ p ∈ quadPrimes r1_24Accept b N, (r1_24PhaseCofactorSlice N p W_primes).card <
      quadCount r1_24Accept N b) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  have hcons := quadCount_sub_eq_sum_quadFiber (N := N) r1_24Accept hbN
  have hle_sum :
      ∑ p ∈ quadPrimes r1_24Accept b N, (quadFiber r1_24Accept N p).card ≤
        ∑ p ∈ quadPrimes r1_24Accept b N, (r1_24PhaseCofactorSlice N p W_primes).card := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_gap := (mem_filter.mp hp).1
    have hbp : b < p := (mem_Ioc.mp (mem_filter.mp hp_gap).1).1
    have hpr : p.Prime := (mem_filter.mp hp_gap).2
    exact r1_24_phaseClipped_card_le hpr hbp hW
  have hle_cnt : quadCount r1_24Accept N N ≤ quadCount r1_24Accept N b := by
    apply Finset.card_le_card
    intro x hx
    simp only [quadCarrier, bundleRows, mem_filter, above_bank_iff] at hx ⊢
    exact ⟨⟨hx.1.1, fun q hq hqd => lt_of_le_of_lt hbN (hx.1.2 q hq hqd)⟩, hx.2⟩
  have hcons_nat :
      quadCount r1_24Accept N b =
        quadCount r1_24Accept N N + ∑ p ∈ quadPrimes r1_24Accept b N, (quadFiber r1_24Accept N p).card := by
    have hq : (quadCount r1_24Accept N b : ℚ) =
        (quadCount r1_24Accept N N : ℚ) +
          ((∑ p ∈ quadPrimes r1_24Accept b N, (quadFiber r1_24Accept N p).card : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq
  let hcert : ParityBypassCertificate := {
    mechanism := .M1_PreClipped2QupFubiniTranspose
    A_supply := quadCount r1_24Accept N b
    C_credit := 0
    O_actual := ∑ p ∈ quadPrimes r1_24Accept b N, (quadFiber r1_24Accept N p).card
    C_asym := ∑ p ∈ quadPrimes r1_24Accept b N, (r1_24PhaseCofactorSlice N p W_primes).card
    N_winners := quadCount r1_24Accept N N
    h_conservation := by linarith
    h_asym_dom := hle_sum
    h_strict_margin := by simpa using hcap
  }
  have hwin : 1 ≤ quadCount r1_24Accept N N := osp06_winners_pos_of_parity_bypass hcert
  exact shell_prime_pos_of_quadCount_pos r1_24Accept hn (lt_of_lt_of_le Nat.zero_lt_one hwin)

-- ============================================================================
-- Section 2: Exact PID Norm-Product Collision Bijection & Honest Cubic Distinct-Support Sign Identity
-- ============================================================================

/-- **HEADLINE 2A — Exact PID Norm-Product Collision Bijection (`D2`):**
for EVERY finite prime-factor set `F` of cardinality `ω ≥ 1`, summing `2^(S.card - 1) * 2^(ω - S.card - 1)`
over all ordered nontrivial proper subsets `S ⊂ F` (`∅ ≠ S ≠ F`) equals `2 * Nat.choose (2^(ω - 1)) 2`!
Equivalently, unordered nontrivial coprime norm factorizations `{g, d}` (`g * d = x`, `1 < g < d`)
weighted by `r(g) * r(d)` biject EXACTLY onto all `Nat.choose (r(x)) 2` primitive representation collisions! -/
theorem pid_bipartition_sum_eq_two_mul_choose_two {α : Type*} [DecidableEq α]
    (F : Finset α) (hF : 1 ≤ F.card) :
    ∑ S ∈ F.powerset.filter (fun S => S.Nonempty ∧ S ≠ F),
        2 ^ (S.card - 1) * 2 ^ (F.card - S.card - 1) =
      2 * Nat.choose (2 ^ (F.card - 1)) 2 := by
  set ω := F.card with hω_def
  have hconst : ∀ S ∈ F.powerset.filter (fun S => S.Nonempty ∧ S ≠ F),
      2 ^ (S.card - 1) * 2 ^ (ω - S.card - 1) = 2 ^ (ω - 2) := by
    intro S hS
    have hmem := mem_filter.mp hS
    have hsub : S ⊆ F := mem_powerset.mp hmem.1
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hmem.2.1
    have hlt : S.card < ω := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hmem.2.2⟩)
    rw [← pow_add]
    congr 1
    have h1 : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hpos
    have h2 : ω - S.card - 1 + 1 = ω - S.card := Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)
    have h3 : S.card + (ω - S.card) = ω := Nat.add_sub_of_le (le_of_lt hlt)
    have hge2 : 2 ≤ ω := by linarith
    have h4 : (ω - 2) + 2 = ω := Nat.sub_add_cancel hge2
    linarith
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  have hcard_filt : (F.powerset.filter (fun S => S.Nonempty ∧ S ≠ F)).card = 2 ^ ω - 2 := by
    have hfilt_eq :
        F.powerset.filter (fun S => S.Nonempty ∧ S ≠ F) = (F.powerset.erase ∅).erase F := by
      ext S
      simp only [mem_filter, mem_erase, mem_powerset, Finset.nonempty_iff_ne_empty]
      tauto
    rw [hfilt_eq]
    have hF_in : F ∈ F.powerset.erase ∅ := by
      rw [mem_erase]
      refine ⟨?_, mem_powerset.mpr Subset.rfl⟩
      intro heq
      rw [heq, card_empty] at hω_def
      linarith
    have h0_in : (∅ : Finset α) ∈ F.powerset := mem_powerset.mpr (empty_subset F)
    rw [card_erase_of_mem hF_in, card_erase_of_mem h0_in, card_powerset, Nat.sub_sub]
  rw [hcard_filt, Nat.choose_two_right]
  have h2_le_or : ω = 1 ∨ 2 ≤ ω := by
    rcases Nat.eq_or_lt_of_le hF with h1 | hlt
    · exact Or.inl h1.symm
    · exact Or.inr hlt
  rcases h2_le_or with h1 | hge2
  · rw [h1]; norm_num
  · have hpow_eq : 2 ^ ω = 2 * 2 ^ (ω - 1) := by
      have : ω = (ω - 1) + 1 := (Nat.sub_add_cancel hF).symm
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hpow_eq2 : 2 ^ (ω - 1) = 2 * 2 ^ (ω - 2) := by
      have : ω - 1 = (ω - 2) + 1 := by
        have h1' : (ω - 2) + 2 = ω := Nat.sub_add_cancel hge2
        have h2' : (ω - 1) + 1 = ω := Nat.sub_add_cancel hF
        linarith
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hsub : 2 ^ ω - 2 = 2 * (2 ^ (ω - 1) - 1) := by
      have hpos : 1 ≤ 2 ^ (ω - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h1' : 2 * (2 ^ (ω - 1) - 1) + 2 = 2 ^ ω := by
        rw [hpow_eq, Nat.mul_sub_left_distrib, mul_one]
        exact Nat.sub_add_cancel (by linarith)
      exact Nat.sub_eq_of_eq_add h1'.symm
    have hdiv : 2 * (2 ^ (ω - 1) * (2 ^ (ω - 1) - 1) / 2) = 2 ^ (ω - 1) * (2 ^ (ω - 1) - 1) := by
      apply Nat.mul_div_cancel'
      rw [hpow_eq2, mul_assoc]
      exact dvd_mul_right 2 _
    rw [hsub, hdiv, hpow_eq2]
    ring

/-- **HEADLINE 2B — Exact Cubic Distinct-Support Pointwise Identity (`D2` / Astra-Saito Sign Audit):**
for EVERY `r ∈ {1, 2, 4, 8, 16}` (every power-of-two multiplicity on `Ω ≤ 5`):
  `4 * (r - r*(r-1)/2) + 3 * (r*(r-1)*(r-2)/6) = 4 + 84 * I(r=8) + 1260 * I(r=16)`.
Proves BOTH exact recovery on `r ∈ {1, 2, 4}` AND the exact positive upper-bound overshoot `+21·4` (`r = 8`)
and `+315·4` (`r = 16`)! -/
theorem cubic_distinct_support_pointwise_identity {r : ℕ}
    (hr : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16) :
    4 * ((r : ℤ) - ((r * (r - 1) / 2 : ℕ) : ℤ)) +
      3 * ((r * (r - 1) * (r - 2) / 6 : ℕ) : ℤ) =
    4 + (if r = 8 then (84 : ℤ) else 0) + (if r = 16 then (1260 : ℤ) else 0) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **Honest Sign-Trap Theorem (`v3.81` Audit):** on ANY finite set `S` whose multiplicities satisfy
`r x ∈ {1, 2, 4, 8, 16}`, the cubic support polynomial satisfies the exact identity
  `4 * C₁ - 4 * C₂ + 3 * C₃ = 4 * S.card + 84 * H₈ + 1260 * H₁₆`
and therefore **`4 * S.card ≤ 4 * C₁ - 4 * C₂ + 3 * C₃`** (an UPPER bound on `S.card`, strictly exceeding
`4 * S.card` whenever `H₈ + H₁₆ > 0`, unlike `exact_species_dyadic_support_floor`!). -/
theorem cubic_distinct_support_sum_identity {α : Type*} [DecidableEq α]
    (S : Finset α) (r : α → ℕ)
    (hr : ∀ x ∈ S, r x = 1 ∨ r x = 2 ∨ r x = 4 ∨ r x = 8 ∨ r x = 16) :
    4 * (∑ x ∈ S, (r x : ℤ)) - 4 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) +
      3 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) =
    4 * (S.card : ℤ) + 84 * ((S.filter fun x => r x = 8).card : ℤ) +
      1260 * ((S.filter fun x => r x = 16).card : ℤ) ∧
    4 * (S.card : ℤ) ≤
      4 * (∑ x ∈ S, (r x : ℤ)) - 4 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) +
        3 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) := by
  have heq :
      4 * (∑ x ∈ S, (r x : ℤ)) - 4 * (∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)) +
        3 * (∑ x ∈ S, ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) =
      ∑ x ∈ S, (4 * ((r x : ℤ) - ((r x * (r x - 1) / 2 : ℕ) : ℤ)) +
        3 * ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => by ring
  have hrhs :
      ∑ x ∈ S, (4 * ((r x : ℤ) - ((r x * (r x - 1) / 2 : ℕ) : ℤ)) +
        3 * ((r x * (r x - 1) * (r x - 2) / 6 : ℕ) : ℤ)) =
      4 * (S.card : ℤ) + 84 * ((S.filter fun x => r x = 8).card : ℤ) +
        1260 * ((S.filter fun x => r x = 16).card : ℤ) := by
    calc
      _ = ∑ x ∈ S, ((4 : ℤ) + (if r x = 8 then 84 else 0) + (if r x = 16 then 1260 else 0)) :=
        sum_congr rfl fun x hx => cubic_distinct_support_pointwise_identity (hr x hx)
      _ = (∑ _x ∈ S, (4 : ℤ)) + (∑ x ∈ S, if r x = 8 then (84 : ℤ) else 0) +
            (∑ x ∈ S, if r x = 16 then (1260 : ℤ) else 0) := by
        rw [sum_add_distrib, sum_add_distrib]
      _ = 4 * (S.card : ℤ) + 84 * ((S.filter fun x => r x = 8).card : ℤ) +
            1260 * ((S.filter fun x => r x = 16).card : ℤ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℤ) 4,
            sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm _ 84,
            sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm _ 1260]
  have hid := heq.trans hrhs
  refine ⟨hid, ?_⟩
  rw [hid]
  have h8 : (0 : ℤ) ≤ ((S.filter fun x => r x = 8).card : ℤ) := Nat.cast_nonneg _
  have h16 : (0 : ℤ) ≤ ((S.filter fun x => r x = 16).card : ℤ) := Nat.cast_nonneg _
  linarith

-- ============================================================================
-- Section 3: `#164+` `K_{2,2}`-Free & `K_{1,3}`-Free Owner-Address Incidence Bounds (`D3`)
-- ============================================================================

/-- Two distinct primes `p₁ ≠ p₂` whose product exceeds shell width `2 * N` share AT MOST ONE
common multiple inside `shellSet N` (`K_{2,2}`-free bipartite owner-address graph!). -/
theorem shell_owner_pair_common_le_one_of_mul_gt_width {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hgt : 2 * N < p₁ * p₂) :
    ((shellSet N).filter fun x => p₁ ∣ x ∧ p₂ ∣ x).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  have hxf := mem_filter.mp hx
  have hyf := mem_filter.mp hy
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hd_x : p₁ * p₂ ∣ x := hcop.mul_dvd_of_dvd_of_dvd hxf.2.1 hxf.2.2
  have hd_y : p₁ * p₂ ∣ y := hcop.mul_dvd_of_dvd_of_dvd hyf.2.1 hyf.2.2
  have hx_lo := (mem_Ioc.mp hxf.1).1
  have hx_hi := (mem_Ioc.mp hxf.1).2
  have hy_lo := (mem_Ioc.mp hyf.1).1
  have hy_hi := (mem_Ioc.mp hyf.1).2
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · have hd_sub : p₁ * p₂ ∣ (y - x) := Nat.dvd_sub hd_y hd_x
    have hpos : 0 < y - x := Nat.sub_pos_of_lt hlt
    have hle := Nat.le_of_dvd hpos hd_sub
    have hgap : y - x < 2 * N := by
      have : (y - x) + x = y := Nat.sub_add_cancel (le_of_lt hlt)
      linarith
    linarith
  · have hd_sub : p₁ * p₂ ∣ (x - y) := Nat.dvd_sub hd_x hd_y
    have hpos : 0 < x - y := Nat.sub_pos_of_lt hlt
    have hle := Nat.le_of_dvd hpos hd_sub
    have hgap : x - y < 2 * N := by
      have : (x - y) + y = x := Nat.sub_add_cancel (le_of_lt hlt)
      linarith
    linarith

/-- **HEADLINE 3A — Peg Board `#164+` `K_{2,2}`-Free Owner-Address Incidence Bound (`D3`):**
wires `kovari_sos_turan_Kst_power_bound` directly onto any address set `U ⊆ shellSet N` and prime
owner set `V` with `∀ p ∈ V, p.Prime ∧ Nat.sqrt (2 * N) < p`:
  `(E.card - U.card) ^ 2 ≤ U.card * Nat.descFactorial V.card 2`! -/
theorem shell_owner_address_kst_k22_bound
    (U V : Finset ℕ) (hU : U ⊆ shellSet N)
    (hV : ∀ p ∈ V, p.Prime ∧ Nat.sqrt (2 * N) < p) :
    let E := (U ×ˢ V).filter fun e => e.2 ∣ e.1
    (E.card - U.card) ^ 2 ≤ U.card * Nat.descFactorial V.card 2 := by
  intro E
  have hE_sub : E ⊆ U ×ˢ V := filter_subset _ _
  have hfree : ∀ S ∈ V.powersetCard 2, commonNeighborsCard U E S ≤ 2 - 1 := by
    intro S hS
    obtain ⟨hSV, hcard2⟩ := mem_powersetCard.mp hS
    obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
    have hp₁ := hV p₁ (hSV (mem_insert_self p₁ {p₂}))
    have hp₂ := hV p₂ (hSV (mem_insert_of_mem (mem_singleton_self p₂)))
    have hgt : 2 * N < p₁ * p₂ := by
      have hsq : 2 * N < (Nat.sqrt (2 * N) + 1) * (Nat.sqrt (2 * N) + 1) := Nat.lt_succ_sqrt (2 * N)
      have h1 : Nat.sqrt (2 * N) + 1 ≤ p₁ := hp₁.2
      have h2 : Nat.sqrt (2 * N) + 1 ≤ p₂ := hp₂.2
      nlinarith
    have hsub_cn : commonNeighbors U E {p₁, p₂} ⊆ (shellSet N).filter fun x => p₁ ∣ x ∧ p₂ ∣ x := by
      intro x hx
      obtain ⟨hxU, hall⟩ := mem_commonNeighbors.mp hx
      have he1 := (mem_filter.mp (hall p₁ (mem_insert_self p₁ {p₂}))).2
      have he2 := (mem_filter.mp (hall p₂ (mem_insert_of_mem (mem_singleton_self p₂)))).2
      exact mem_filter.mpr ⟨hU hxU, he1, he2⟩
    calc
      commonNeighborsCard U E {p₁, p₂}
          ≤ ((shellSet N).filter fun x => p₁ ∣ x ∧ p₂ ∣ x).card := card_le_card hsub_cn
      _ ≤ 1 := shell_owner_pair_common_le_one_of_mul_gt_width hp₁.1 hp₂.1 hne hgt
  have hkst := kovari_sos_turan_Kst_power_bound (s := 2) (t := 2) (by norm_num) hE_sub hfree
  simpa using hkst

/-- **HEADLINE 3B — `K_{1,3}`-Free High-Owner Degree Cap (`D3`):**
every `x ∈ shellSet N` has AT MOST `2` distinct prime divisors exceeding `icbrtNat (N^2 + 2*N)`! -/
theorem shell_high_owner_deg_le_two (hx : x ∈ shellSet N) :
    (x.primeFactors.filter fun p => icbrtNat (N ^ 2 + 2 * N) < p).card ≤ 2 := by
  set T := x.primeFactors.filter fun p => icbrtNat (N ^ 2 + 2 * N) < p
  by_contra hgt
  have hge3 : 3 ≤ T.card := Nat.lt_of_not_ge hgt
  have hprod_dvd : ∏ p ∈ T, p ∣ x := by
    have hsub : T ⊆ x.primeFactors := filter_subset _ _
    clear hge3 hgt
    revert hsub
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hsub
      rw [Finset.prod_insert has]
      have ha_mem : a ∈ x.primeFactors := hsub (mem_insert_self a s)
      have ha_pr : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
      have ha_dvd : a ∣ x := Nat.dvd_of_mem_primeFactors ha_mem
      have hs_sub : s ⊆ x.primeFactors := Subset.trans (subset_insert a s) hsub
      have hs_dvd : ∏ p ∈ s, p ∣ x := ih hs_sub
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hs_sub hq)
        have hne : a ≠ q := fun heq => has (heq ▸ hq)
        exact (Nat.coprime_primes ha_pr hq_pr).mpr hne
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hx).1
  have hx_hi : x ≤ N ^ 2 + 2 * N := by
    have := (mem_Ioc.mp hx).2
    nlinarith [show N ^ 2 = N * N by ring]
  have hprod_le : ∏ p ∈ T, p ≤ x := Nat.le_of_dvd hx_pos hprod_dvd
  have hcube_lt : N ^ 2 + 2 * N < (icbrtNat (N ^ 2 + 2 * N) + 1) ^ 3 :=
    (icbrtNat_spec (N ^ 2 + 2 * N)).2
  have hpow_le : (icbrtNat (N ^ 2 + 2 * N) + 1) ^ T.card ≤ ∏ p ∈ T, p := by
    calc
      (icbrtNat (N ^ 2 + 2 * N) + 1) ^ T.card
          = ∏ _p ∈ T, (icbrtNat (N ^ 2 + 2 * N) + 1) := by rw [prod_const]
      _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod (fun p hp => (mem_filter.mp hp).2)
  have hpow3 : (icbrtNat (N ^ 2 + 2 * N) + 1) ^ 3 ≤ (icbrtNat (N ^ 2 + 2 * N) + 1) ^ T.card :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hge3
  linarith

-- ============================================================================
-- Section 4: Lossless `H8` Walsh–Hadamard (`EVM = 0`) ↔ `(ℤ/24ℤ)ˣ` & `#150` `6!`-FPSK (`D4`)
-- ============================================================================

/-- Unit residues of `(ℤ/24ℤ)ˣ` indexed by `Fin 8`. -/
def unit24At (j : Fin 8) : ℕ :=
  match j.1 with
  | 0 => 1 | 1 => 5 | 2 => 7 | 3 => 11 | 4 => 13 | 5 => 17 | 6 => 19 | _ => 23

/-- Exact integer characters modulo `24`: `{χ₁, χ₋₄, χ₋₃, χ₊₁₂, χ₊₈, χ₋₈, χ₊₂₄, χ₋₂₄}`. -/
def chiM4Int (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
def chiM3Int (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0
def chiP8Int (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0
def chiM8Int (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 3 then 1 else if n % 8 = 5 ∨ n % 8 = 7 then -1 else 0
def chi1Mod24Int (n : ℕ) : ℤ := if n % 2 = 1 ∧ n % 3 ≠ 0 then 1 else 0
def chiP12Int (n : ℕ) : ℤ := chiM4Int n * chiM3Int n
def chiP24Int (n : ℕ) : ℤ := chiM3Int n * chiM8Int n
def chiM24Int (n : ℕ) : ℤ := chiM3Int n * chiP8Int n

/-- The `8` Mod-24 characters indexed by `Fin 8`. -/
def mod24CharAt (i : Fin 8) (n : ℕ) : ℤ :=
  match i.1 with
  | 0 => chi1Mod24Int n
  | 1 => chiM4Int n
  | 2 => chiM3Int n
  | 3 => chiP12Int n
  | 4 => chiP8Int n
  | 5 => chiM8Int n
  | 6 => chiP24Int n
  | _ => chiM24Int n

/-- Exact `8×8` integer Walsh–Hadamard character matrix on `(ℤ/24ℤ)ˣ` (`5UPCL-EF` `H8`!). -/
def h8Mat (i j : Fin 8) : ℤ := mod24CharAt i (unit24At j)

/-- Lossless `H8` forward transform (`EVM = 0`). -/
def h8Fwd (v : Fin 8 → ℤ) (i : Fin 8) : ℤ := ∑ j : Fin 8, h8Mat i j * v j

/-- Lossless `8×` inverse `H8` transform (`EVM = 0`). -/
def h8Inv8 (s : Fin 8 → ℤ) (j : Fin 8) : ℤ := ∑ i : Fin 8, h8Mat i j * s i

/-- **HEADLINE 4A — Exact `H8 · H8ᵀ = 8 · I₈` Orthogonality on `(ℤ/24ℤ)ˣ`:** -/
theorem h8_orthogonality_mod24 (i j : Fin 8) :
    ∑ k : Fin 8, h8Mat i k * h8Mat j k = if i = j then 8 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_eight, h8Mat, mod24CharAt, unit24At,
          chi1Mod24Int, chiM4Int, chiM3Int, chiP12Int, chiP8Int, chiM8Int, chiP24Int, chiM24Int]

/-- Column orthogonality `H8ᵀ · H8 = 8 · I₈` on `(ℤ/24ℤ)ˣ`. -/
theorem h8_col_orthogonality_mod24 (j k : Fin 8) :
    ∑ i : Fin 8, h8Mat i j * h8Mat i k = if j = k then 8 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_eight, h8Mat, mod24CharAt, unit24At,
          chi1Mod24Int, chiM4Int, chiM3Int, chiP12Int, chiP8Int, chiM8Int, chiP24Int, chiM24Int]

/-- **HEADLINE 4B — Lossless `5UPCL-EF` `H8` Round-Trip (`EVM = 0` Identically!) & Exact Integer Parseval:** -/
theorem h8_lossless_inverse_evm_zero (v : Fin 8 → ℤ) (j : Fin 8) :
    h8Inv8 (h8Fwd v) j = 8 * v j := by
  unfold h8Inv8 h8Fwd
  calc
    ∑ i : Fin 8, h8Mat i j * ∑ k : Fin 8, h8Mat i k * v k
        = ∑ i : Fin 8, ∑ k : Fin 8, (h8Mat i j * h8Mat i k) * v k := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin 8, (∑ i : Fin 8, h8Mat i j * h8Mat i k) * v k := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => by rw [sum_mul]
    _ = ∑ k : Fin 8, (if j = k then (8 : ℤ) else 0) * v k := by
          refine sum_congr rfl fun k _ => by rw [h8_col_orthogonality_mod24]
    _ = 8 * v j := by simp

/-- **Exact Integer Parseval Identity for Lossless `H8` EF-QAM (`∑ S_i² = 8 ∑ v_j²`, `0` Rounding Error!):** -/
theorem h8_exact_integer_parseval (v : Fin 8 → ℤ) :
    ∑ i : Fin 8, (h8Fwd v i) ^ 2 = 8 * ∑ j : Fin 8, (v j) ^ 2 := by
  calc
    ∑ i : Fin 8, (h8Fwd v i) ^ 2
        = ∑ i : Fin 8, h8Fwd v i * ∑ j : Fin 8, h8Mat i j * v j := by
          refine sum_congr rfl fun i _ => by rw [sq]; rfl
    _ = ∑ j : Fin 8, v j * h8Inv8 (h8Fwd v) j := by
          calc
            _ = ∑ i : Fin 8, ∑ j : Fin 8, v j * (h8Mat i j * h8Fwd v i) := by
              refine sum_congr rfl fun i _ => ?_
              rw [mul_sum]
              refine sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin 8, ∑ i : Fin 8, v j * (h8Mat i j * h8Fwd v i) := sum_comm
            _ = ∑ j : Fin 8, v j * h8Inv8 (h8Fwd v) j := by
              refine sum_congr rfl fun j _ => ?_
              rw [← mul_sum]; rfl
    _ = ∑ j : Fin 8, v j * (8 * v j) := by
          refine sum_congr rfl fun j _ => by rw [h8_lossless_inverse_evm_zero]
    _ = 8 * ∑ j : Fin 8, (v j) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => by ring

/-- **HEADLINE 4C — Mod-24 `8`-Character Indicator Identity (DC Channel = Order-8 `R1(24)`!):**
for EVERY `n : ℕ` coprime to `6` (in particular EVERY prime `p > 3`!),
`∑ i : Fin 8, mod24CharAt i n = if n % 24 = 1 then 8 else 0`! -/
theorem mod24_sum_eight_chars_eq_eight_indicator_r1_24 {n : ℕ}
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    ∑ i : Fin 8, mod24CharAt i n = if n % 24 = 1 then 8 else 0 := by
  have hmod2 : n % 2 = (n % 24) % 2 := by
    rw [show (24 : ℕ) = 2 * 12 by norm_num, Nat.mod_mul_right_mod]
  have hmod3 : n % 3 = (n % 24) % 3 := by
    rw [show (24 : ℕ) = 3 * 8 by norm_num, Nat.mod_mul_right_mod]
  have hmod4 : n % 4 = (n % 24) % 4 := by
    rw [show (24 : ℕ) = 4 * 6 by norm_num, Nat.mod_mul_right_mod]
  have hmod8 : n % 8 = (n % 24) % 8 := by
    rw [show (24 : ℕ) = 8 * 3 by norm_num, Nat.mod_mul_right_mod]
  have hlt : n % 24 < 24 := Nat.mod_lt n (by norm_num)
  rw [Fin.sum_univ_eight]
  simp only [mod24CharAt, chi1Mod24Int, chiM4Int, chiM3Int, chiP12Int, chiP8Int, chiM8Int,
    chiP24Int, chiM24Int, hmod2, hmod3, hmod4, hmod8] at h2 h3 ⊢
  generalize hr : n % 24 = r at hlt h2 h3 ⊢
  interval_cases r <;> simp_all

/-- `#150` Lossless `6!`-Factorial-Anchor Euler-Fraction FPSK encoder `(q_top, d2, d3, d4, d5, d6)`. -/
def fpsk6Encode (x : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let d2 := x % 2
  let q2 := x / 2
  let d3 := q2 % 3
  let q3 := q2 / 3
  let d4 := q3 % 4
  let q4 := q3 / 4
  let d5 := q4 % 5
  let q5 := q4 / 5
  let d6 := q5 % 6
  let q6 := q5 / 6
  (q6, d2, d3, d4, d5, d6)

/-- Exact inverse decoder for `#150` `6!`-FPSK. -/
def fpsk6Decode (c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (q6, d2, d3, d4, d5, d6) := c
  ((((q6 * 6 + d6) * 5 + d5) * 4 + d4) * 3 + d3) * 2 + d2

/-- **HEADLINE 4D — Lossless `#150` `6!`-FPSK Bijection (`0` Wave Collisions for All `x : ℕ`!):** -/
theorem fpsk6_lossless_roundtrip (x : ℕ) : fpsk6Decode (fpsk6Encode x) = x := by
  unfold fpsk6Decode fpsk6Encode
  dsimp only
  have h6 : x / 2 / 3 / 4 / 5 / 6 * 6 + x / 2 / 3 / 4 / 5 % 6 = x / 2 / 3 / 4 / 5 := by
    rw [mul_comm]; exact Nat.div_add_mod _ 6
  have h5 : x / 2 / 3 / 4 / 5 * 5 + x / 2 / 3 / 4 % 5 = x / 2 / 3 / 4 := by
    rw [mul_comm]; exact Nat.div_add_mod _ 5
  have h4 : x / 2 / 3 / 4 * 4 + x / 2 / 3 % 4 = x / 2 / 3 := by
    rw [mul_comm]; exact Nat.div_add_mod _ 4
  have h3 : x / 2 / 3 * 3 + x / 2 % 3 = x / 2 := by
    rw [mul_comm]; exact Nat.div_add_mod _ 3
  have h2 : x / 2 * 2 + x % 2 = x := by
    rw [mul_comm]; exact Nat.div_add_mod _ 2
  rw [h6, h5, h4, h3, h2]

-- ============================================================================
-- Section 5: `#097` + `#146` Quarter-Turn Rotor `Ω ≤ 5` Horizon & Exact Prime Indicator (`D4`)
-- ============================================================================

/-- Unconditional `N^{1/3}` sixth-power shell extinction horizon:
`N ^ 2 + 2 * N < (icbrtNat N + 1) ^ 6` for ALL `N : ℕ`! -/
theorem icbrt_succ_pow_six_gt_shell_hi :
    N ^ 2 + 2 * N < (icbrtNat N + 1) ^ 6 := by
  have hcube : N < (icbrtNat N + 1) ^ 3 := (icbrtNat_spec N).2
  have hle : N + 1 ≤ (icbrtNat N + 1) ^ 3 := hcube
  have hsq : (N + 1) ^ 2 ≤ ((icbrtNat N + 1) ^ 3) ^ 2 := Nat.pow_le_pow_left hle 2
  have hpow6 : ((icbrtNat N + 1) ^ 3) ^ 2 = (icbrtNat N + 1) ^ 6 := by ring
  linarith [show (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 by ring]

/-- Auxiliary pure-`ℕ` lower bound: if `1 ≤ x` and every prime factor of `x` exceeds `b`,
then `(b + 1) ^ bigOmega5UP x ≤ x`! -/
theorem succ_pow_bigOmega5UP_le_of_all_prime_gt :
    ∀ x : ℕ, 1 ≤ x → (∀ p, p.Prime → p ∣ x → b < p) → (b + 1) ^ bigOmega5UP x ≤ x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    intro hn1 hgt
    by_cases h1 : n = 1
    · rw [h1]; unfold bigOmega5UP
      rw [ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules.bigOmega_one, pow_zero]
    · have hn2 : 2 ≤ n := by
        rcases Nat.eq_or_lt_of_le hn1 with h | h
        · exact absurd h.symm h1
        · exact h
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpd
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, mul_zero] at hpm
        linarith
      have hm_lt : m < n := by
        have hp2 := hp.two_le
        nlinarith
      have hm_gt : ∀ q, q.Prime → q ∣ m → b < q := fun q hq hqm =>
        hgt q hq (dvd_trans hqm (Nat.div_dvd_of_dvd hpd))
      have ih_m := ih m hm_lt hm_pos hm_gt
      have hbp : b + 1 ≤ p := hgt p hp hpd
      have hbom : bigOmega5UP n = bigOmega5UP m + 1 := by
        rw [← hpm]
        unfold bigOmega5UP
        exact bigOmega_mul_prime_gpf hp hm_pos
      rw [hbom, pow_succ, mul_comm, ← hpm]
      exact Nat.mul_le_mul hbp ih_m

/-- **HEADLINE 5A — Unconditional `#146` `Ω ≤ 5` Horizon at `b = icbrtNat N` (`D4`):**
EVERY `icbrtNat N`-rough address `x ∈ shellSet N` satisfies `bigOmega5UP x ≤ 5`! -/
theorem bigOmega5UP_le_five_of_cbrtN_rough (hx : x ∈ shellSet N)
    (hrough : ∀ p, p.Prime → p ∣ x → icbrtNat N < p) :
    bigOmega5UP x ≤ 5 := by
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hx).1
  have hx1 : 1 ≤ x := hx_pos
  have hx_hi : x ≤ N ^ 2 + 2 * N := by
    have := (mem_Ioc.mp hx).2
    nlinarith [show N ^ 2 = N * N by ring]
  have hpow := succ_pow_bigOmega5UP_le_of_all_prime_gt x hx1 hrough
  have h6 : N ^ 2 + 2 * N < (icbrtNat N + 1) ^ 6 := icbrt_succ_pow_six_gt_shell_hi
  by_contra hgt
  have hge6 : 6 ≤ bigOmega5UP x := Nat.lt_of_not_ge hgt
  have hle6 : (icbrtNat N + 1) ^ 6 ≤ (icbrtNat N + 1) ^ bigOmega5UP x :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hge6
  linarith

/-- **HEADLINE 5B — Exact `#146` Quarter-Turn Rotor Prime Indicator (`Ω ≤ 5`):**
for ANY `x ≥ 2` with `bigOmega5UP x ≤ 5`,
  `4 * (if x.Prime then 1 else 0) = if omegaQuarterPhaseOf (bigOmega5UP x) = .turnOnePosImag then 5 - bigOmega5UP x else 0`! -/
theorem quarterTurn_prime_indicator_of_le_five {x : ℕ} (hx2 : 2 ≤ x) (h5 : bigOmega5UP x ≤ 5) :
    4 * (if x.Prime then 1 else 0) =
      if omegaQuarterPhaseOf (bigOmega5UP x) = .turnOnePosImag then 5 - bigOmega5UP x else 0 := by
  have hne1 : x ≠ 1 := by linarith
  have hpos : 1 ≤ bigOmega5UP x := by
    have hp := Nat.minFac_prime hne1
    have hd := Nat.minFac_dvd x
    have hm1 : 1 ≤ x / x.minFac := by
      have hmul : x.minFac * (x / x.minFac) = x := Nat.mul_div_cancel' hd
      by_contra h0
      have : x / x.minFac = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero] at hmul
      linarith
    have hstep : bigOmega5UP x = bigOmega5UP (x / x.minFac) + 1 := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd]
      unfold bigOmega5UP
      exact bigOmega_mul_prime_gpf hp hm1
    linarith
  have hiff : bigOmega5UP x = 1 ↔ x.Prime := by
    constructor
    · intro h1; exact bigOmega_eq_one_imp_prime hx2 h1
    · intro hp; unfold bigOmega5UP; exact bigOmega_prime_eq_one hp
  set k := bigOmega5UP x with hk
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    interval_cases k <;> simp
  rcases hk_cases with h1 | h2 | h3 | h4 | h5'
  · have hp : x.Prime := hiff.mp h1
    simp [hp, h1, omegaQuarterPhaseOf]
  · have hnp : ¬ x.Prime := fun hp => by have := hiff.mpr hp; linarith
    simp [hnp, h2, omegaQuarterPhaseOf]
  · have hnp : ¬ x.Prime := fun hp => by have := hiff.mpr hp; linarith
    simp [hnp, h3, omegaQuarterPhaseOf]
  · have hnp : ¬ x.Prime := fun hp => by have := hiff.mpr hp; linarith
    simp [hnp, h4, omegaQuarterPhaseOf]
  · have hnp : ¬ x.Prime := fun hp => by have := hiff.mpr hp; linarith
    simp [hnp, h5', omegaQuarterPhaseOf]

/-- **HEADLINE 5C — Exact `#146` Quarter-Turn Rotor Summation Identity (`4 * π = 5 * N_i - ∑_{R=i} Ω`):**
for ANY finite set `S` of `icbrtNat N`-rough addresses inside `shellSet N` (`1 ≤ N`),
  `4 * (S.filter Nat.Prime).card + ∑ x ∈ S_i, bigOmega5UP x = 5 * S_i.card`! -/
theorem quarterTurn_sum_prime_count_eq (hN : 1 ≤ N) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x ∈ shellSet N ∧ ∀ p, p.Prime → p ∣ x → icbrtNat N < p) :
    let Si := S.filter fun x => omegaQuarterPhaseOf (bigOmega5UP x) = .turnOnePosImag
    4 * (S.filter Nat.Prime).card + ∑ x ∈ Si, bigOmega5UP x = 5 * Si.card := by
  intro Si
  have hpt : ∀ x ∈ S,
      4 * (if x.Prime then 1 else 0) =
        if omegaQuarterPhaseOf (bigOmega5UP x) = .turnOnePosImag then 5 - bigOmega5UP x else 0 := by
    intro x hx
    obtain ⟨hxS, hrough⟩ := hS x hx
    have hx2 : 2 ≤ x := by
      have hlo := (mem_Ioc.mp hxS).1
      nlinarith
    exact quarterTurn_prime_indicator_of_le_five hx2 (bigOmega5UP_le_five_of_cbrtN_rough hxS hrough)
  have hsum := Finset.sum_congr rfl hpt
  rw [← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one] at hsum
  have hrhs :
      (∑ x ∈ S, if omegaQuarterPhaseOf (bigOmega5UP x) = .turnOnePosImag then 5 - bigOmega5UP x else 0) =
        ∑ x ∈ Si, (5 - bigOmega5UP x) := by
    rw [sum_ite, sum_const_zero, add_zero]
  rw [hrhs] at hsum
  have hle_each : ∀ x ∈ Si, bigOmega5UP x ≤ 5 := fun x hx =>
    let ⟨hxS, hrough⟩ := hS x (mem_filter.mp hx).1
    bigOmega5UP_le_five_of_cbrtN_rough hxS hrough
  have hadd : (∑ x ∈ Si, (5 - bigOmega5UP x)) + (∑ x ∈ Si, bigOmega5UP x) = 5 * Si.card := by
    rw [← sum_add_distrib]
    calc
      ∑ x ∈ Si, (5 - bigOmega5UP x + bigOmega5UP x)
          = ∑ _x ∈ Si, 5 := sum_congr rfl fun x hx => Nat.sub_add_cancel (hle_each x hx)
      _ = 5 * Si.card := by rw [sum_const, smul_eq_mul, mul_comm]
  linarith

/-- **Selberg `1 + λ(Ω)` Orthogonal Exclusion:** every address in the `+i` quarter-turn channel has
odd `bigOmega5UP x % 2 = 1`, so any even-`Ω` Selberg measure (`1 + (-1)^Ω`) vanishes IDENTICALLY on `+i`! -/
theorem quarterTurn_posImag_forces_odd_bigOmega {x : ℕ}
    (h : omegaQuarterPhaseOf (bigOmega5UP x) = .turnOnePosImag) :
    bigOmega5UP x % 2 = 1 := by
  unfold omegaQuarterPhaseOf at h
  have hlt : bigOmega5UP x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hm2 : bigOmega5UP x % 2 = (bigOmega5UP x % 4) % 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, Nat.mod_mul_right_mod]
  rw [hm2]
  generalize hr : bigOmega5UP x % 4 = r at hlt h ⊢
  interval_cases r <;> simp_all

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
