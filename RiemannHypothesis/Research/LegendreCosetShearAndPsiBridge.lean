module

public import LegendreClosure.LegendreSingleSquareShellCapstone
public import LegendreClosure.LegendreWaveSumAndPvenFreeWindow
public import ExactSpecies.Catalan.CatalanWeightingFunctions
public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
public import Operations.OMC.QuotientWaveShearCRT
public import RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge

open scoped Classical BigOperators
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions
open ExactFlickerTheorem.FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
open ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection
open ExactFlickerTheorem.Operations.OMC.QuotientWaveShearCRT
open ExactFlickerTheorem.LegendreClosure.TwinLaneBlockageAndDualGears
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
open ExactFlickerTheorem.LegendreClosure.LegendreWaveSumAndPvenFreeWindow
open ExactFlickerTheorem.RiemannHypothesis.Research.FiniteCutoffEvenDepthPsiFolding

@[expose] public section

-- ============================================================================
-- SECTION 1: BIDIRECTIONAL `FirstIncidenceFloor ↔ LegendreConjectureTarget`
--            (CLOSES THE CONVERSE OF CANONICAL `#128.14`)
-- ============================================================================

/-- **`GRH11.1` (Bidirectional First-Incidence-of-a-Gap & No-Straddling-Gap Legendre Equivalence):**
    1. Converse of `#128.14`: if for every `N ≥ 2` and every gap `g ≥ 2 * N + 2`,
       `FirstIncidenceFloor g (N * N + 1)` holds (no shadow run of gap `≥ 2N + 2` starts below `N^2`),
       then `LegendreConjectureTarget` holds unconditionally;
    2. Exact `↔` characterization: `LegendreConjectureTarget` holds iff no prime-free gap `[p₁, p₂]`
       straddles a Legendre shell `(N^2, (N+1)^2)`;
    3. Forward implication (`#128.14`): `LegendreConjectureTarget` implies the sharp quadratic
       first-incidence floor `FirstIncidenceFloor g (((g - 3) / 4 + 1)^2 + 1)` for all `g ≥ 3`
       (hence `FirstIncidenceFloor g (N * N + 1)` for all `g ≥ 4 * N`). -/
theorem legendre_iff_firstIncidenceFloor_twoN :
    ((∀ N : ℕ, 2 ≤ N → ∀ g : ℕ, 2 * N + 2 ≤ g → FirstIncidenceFloor g (N * N + 1)) →
      LegendreConjectureTarget) ∧
    (LegendreConjectureTarget ↔
      ∀ N : ℕ, 1 ≤ N → ∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ →
        p₁ ≤ N * N → (N + 1) * (N + 1) ≤ p₂ → ∃ q : ℕ, p₁ < q ∧ q < p₂ ∧ Nat.Prime q) ∧
    (LegendreConjectureTarget →
      ∀ g : ℕ, 3 ≤ g → FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1)) := by
  refine ⟨?_, ⟨?_, ?_⟩, fun hLeg g hg => firstIncidenceFloor_of_legendre hLeg hg⟩
  · intro hFloor S hS1
    rcases eq_or_lt_of_le hS1 with rfl | hS2
    · exact ⟨2, by norm_num, by norm_num, Nat.prime_two⟩
    · have hS_ge2 : 2 ≤ S := hS2
      let below := (Finset.Icc 2 (S * S)).filter Nat.Prime
      have h2_mem : 2 ∈ below :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by nlinarith⟩, Nat.prime_two⟩
      have hbelow_ne : below.Nonempty := ⟨2, h2_mem⟩
      set p₁ := below.max' hbelow_ne
      have hp₁_mem : p₁ ∈ below := Finset.max'_mem below hbelow_ne
      have hp₁_pr : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁_mem).2
      have hp₁_le : p₁ ≤ S * S := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁_mem).1).2
      have hp₁_lt : p₁ < S * S := by
        rcases eq_or_lt_of_le hp₁_le with heq | hstrict
        · exfalso
          have hS_dvd : S ∣ p₁ := ⟨S, heq⟩
          rcases hp₁_pr.eq_one_or_self_of_dvd S hS_dvd with h1 | hself <;> nlinarith
        · exact hstrict
      obtain ⟨p_hi, hp_hi_ge, hp_hi_pr⟩ := Nat.exists_infinite_primes (S * S + 1)
      let above := (Finset.Icc (S * S + 1) p_hi).filter Nat.Prime
      have habove_ne : above.Nonempty :=
        ⟨p_hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_hi_ge, le_rfl⟩, hp_hi_pr⟩⟩
      set p₂ := above.min' habove_ne
      have hp₂_mem : p₂ ∈ above := Finset.min'_mem above habove_ne
      have hp₂_pr : Nat.Prime p₂ := (Finset.mem_filter.mp hp₂_mem).2
      have hp₂_lo : S * S < p₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂_mem).1).1
      have hp₂_le_hi : p₂ ≤ p_hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂_mem).1).2
      have h12 : p₁ < p₂ := lt_trans hp₁_lt hp₂_lo
      have hfree : ∀ m : ℕ, p₁ < m → m < p₂ → ¬ Nat.Prime m := fun m hm1 hm2 hm_pr => by
        by_cases hm_le : m ≤ S * S
        · have hm_in : m ∈ below :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pr.two_le, hm_le⟩, hm_pr⟩
          exact not_le_of_gt hm1 (Finset.le_max' below m hm_in)
        · have hm_in : m ∈ above :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.lt_of_not_ge hm_le, le_trans hm2.le hp₂_le_hi⟩, hm_pr⟩
          exact not_le_of_gt hm2 (Finset.min'_le above m hm_in)
      refine ⟨p₂, hp₂_lo, ?_, hp₂_pr⟩
      by_contra hge
      have hp₂_ge : (S + 1) * (S + 1) ≤ p₂ := Nat.le_of_not_gt hge
      set g := p₂ - p₁
      have hpg : p₁ + g = p₂ := Nat.add_sub_of_le h12.le
      have hg_ge : 2 * S + 2 ≤ g := by nlinarith
      have hfl := hFloor S hS_ge2 g hg_ge p₁ hp₁_pr (hpg ▸ hp₂_pr) (fun m h1 h2 => hfree m h1 (hpg ▸ h2))
      linarith
  · intro hLeg N hN p₁ p₂ _hp₁ _hp₂ hp₁_le hp₂_ge
    obtain ⟨q, hq_lo, hq_hi, hq_pr⟩ := hLeg N hN
    exact ⟨q, lt_of_le_of_lt hp₁_le hq_lo, lt_of_lt_of_le hq_hi hp₂_ge, hq_pr⟩
  · intro hNoStraddle S hS1
    rcases eq_or_lt_of_le hS1 with rfl | hS2
    · exact ⟨2, by norm_num, by norm_num, Nat.prime_two⟩
    · let below := (Finset.Icc 2 (S * S)).filter Nat.Prime
      have hbelow_ne : below.Nonempty :=
        ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by nlinarith⟩, Nat.prime_two⟩⟩
      set p₁ := below.max' hbelow_ne
      have hp₁_mem : p₁ ∈ below := Finset.max'_mem below hbelow_ne
      have hp₁_pr : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁_mem).2
      have hp₁_le : p₁ ≤ S * S := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁_mem).1).2
      obtain ⟨p_hi, hp_hi_ge, hp_hi_pr⟩ := Nat.exists_infinite_primes (S * S + 1)
      let above := (Finset.Icc (S * S + 1) p_hi).filter Nat.Prime
      have habove_ne : above.Nonempty :=
        ⟨p_hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_hi_ge, le_rfl⟩, hp_hi_pr⟩⟩
      set p₂ := above.min' habove_ne
      have hp₂_mem : p₂ ∈ above := Finset.min'_mem above habove_ne
      have hp₂_pr : Nat.Prime p₂ := (Finset.mem_filter.mp hp₂_mem).2
      have hp₂_lo : S * S < p₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂_mem).1).1
      have hp₂_le_hi : p₂ ≤ p_hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂_mem).1).2
      refine ⟨p₂, hp₂_lo, ?_, hp₂_pr⟩
      by_contra hge
      have hp₂_ge : (S + 1) * (S + 1) ≤ p₂ := Nat.le_of_not_gt hge
      obtain ⟨q, hq1, hq2, hq_pr⟩ := hNoStraddle S hS1 p₁ p₂ hp₁_pr hp₂_pr hp₁_le hp₂_ge
      by_cases hq_le : q ≤ S * S
      · have hq_in : q ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, hq_le⟩, hq_pr⟩
        exact not_le_of_gt hq1 (Finset.le_max' below q hq_in)
      · have hq_in : q ∈ above :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.lt_of_not_ge hq_le, le_trans hq2.le hp₂_le_hi⟩, hq_pr⟩
        exact not_le_of_gt hq2 (Finset.min'_le above q hq_in)

-- ============================================================================
-- SECTION 2: SQUARORIAL `N`-CHANNEL LOCK, EXACT `2 * φ(N)` COSET SURVIVAL,
--            `qrUnitResidues` PHASE COMPRESSION & `#013`/`#088` WAVE-SHEAR
-- ============================================================================

/-- **`GRH11.2a` (Universal Squarorial Dual-Band & Quotient-Carry Lock on Channels of `N`):**
    For EVERY `N ≥ 1`, every divisor `p ∣ N` (in particular every prime channel of `N`), and every
    offset `t : ℕ`, squaring `N` automatically induces a Squarorial `p^2`-lock on `N^2 + t`. -/
theorem legendre_squarorial_N_channel_dual_lock {N p : ℕ} (hp : 1 ≤ p) (hpN : p ∣ N) (t : ℕ) :
    p ^ 2 ∣ N ^ 2 ∧
    (N ^ 2 + t) % p = t % p ∧
    (N ^ 2 + t) % (p ^ 2) = t % (p ^ 2) ∧
    ((N ^ 2 + t) / p) % p = (t / p) % p ∧
    (p ∣ (N ^ 2 + t) ↔ p ∣ t) ∧
    (p ^ 2 ∣ (N ^ 2 + t) ↔ p ^ 2 ∣ t) := by
  rcases hpN with ⟨k, rfl⟩
  have hsq : (p * k) ^ 2 = (k ^ 2) * (p ^ 2) := by ring
  have h1 : (p * k) ^ 2 + t = t + (p * k ^ 2) * p := by ring
  have h2 : (p * k) ^ 2 + t = t + (k ^ 2) * (p ^ 2) := by ring
  refine ⟨⟨k ^ 2, by ring⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, Nat.add_mul_mod_self_right]
  · rw [h2, Nat.add_mul_mod_self_right]
  · rw [h1, Nat.add_mul_div_right t _ hp, show t / p + p * k ^ 2 = t / p + k ^ 2 * p by ring,
      Nat.add_mul_mod_self_right]
  · exact Nat.dvd_add_right ⟨p * k ^ 2, by ring⟩
  · exact Nat.dvd_add_right ⟨k ^ 2, by ring⟩

/-- Exact count of integers coprime to `W` across `k` full consecutive `W`-periods `[x, x + k*W)`. -/
theorem coprime_card_Ico_mul_periods (W x k : ℕ) (_hW : 1 ≤ W) :
    ((Finset.Ico x (x + k * W)).filter (fun a => Nat.Coprime a W)).card = k * W.totient := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico x (x + (m + 1) * W) =
        Finset.Ico x (x + m * W) ∪ Finset.Ico (x + m * W) (x + m * W + W) := by
      rw [show x + (m + 1) * W = x + m * W + W by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right x (m * W)) (Nat.le_add_right _ W)).symm
    have hdisj : Disjoint (Finset.Ico x (x + m * W)) (Finset.Ico (x + m * W) (x + m * W + W)) :=
      Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_Ico.mp ha).2.not_ge (Finset.mem_Ico.mp hb).1
    have hblock : ((Finset.Ico (x + m * W) (x + m * W + W)).filter (fun a => Nat.Coprime a W)).card = W.totient := by
      simpa [Nat.coprime_comm] using Nat.filter_coprime_Ico_eq_totient W (x + m * W)
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, hblock, Nat.succ_mul]

/-- **`GRH11.2b` (Exact `2 * φ(N)` Coset-Survivor Law for Every Legendre Shell `(N^2, (N+1)^2)`):**
    Eliminating all channels dividing `N` leaves EXACTLY `2 * N.totient` survivors in `(N^2, (N+1)^2)`
    for EVERY `N ≥ 1` (zero boundary drift, zero finite search). -/
theorem legendre_N_channel_exact_two_totient_survivors (N : ℕ) (hN : 1 ≤ N) :
    ((Finset.Ioo (N * N) ((N + 1) * (N + 1))).filter (fun n => Nat.Coprime n N)).card =
      2 * N.totient := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hIoo : Finset.Ioo 1 4 = {2, 3} := by
      ext m; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨h1, h4⟩
        rcases m with _ | _ | _ | _ | k
        · linarith
        · linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
        · linarith
      · rintro (rfl | rfl) <;> norm_num
    rw [hIoo]; norm_num
  · have hstep : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by ring
    have hIoo_eq : Finset.Ioo (N * N) ((N + 1) * (N + 1)) =
        Finset.Ico (N * N + 1) (N * N + 1 + 2 * N) := by
      ext m; simp only [Finset.mem_Ioo, Finset.mem_Ico]; rw [hstep]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
    rw [hIoo_eq]
    exact coprime_card_Ico_mul_periods N (N * N + 1) 2 hN

/-- **`GRH11.2c` (Outward `sqStep` Shell Translation & `#037` `qrUnitResidues` Phase Compression):**
    Translating `N ↦ N + m * W` preserves `N^2 mod W`; translating `N ↦ sqStep N m W` preserves
    `N^2 mod W^2`; and whenever `Coprime N W`, `N^2 mod W` lies inside the `2^{-(s-1)}`-compressed
    quadratic residue carrier `qrUnitResidues W`. -/
theorem legendre_sqStep_shell_translation_and_qr_phase_lock (N W m : ℕ) (hW : 1 ≤ W) :
    ((N + m * W) ^ 2) % W = (N ^ 2) % W ∧
    ((sqStep N m W) ^ 2) % (W * W) = (N ^ 2) % (W * W) ∧
    (Nat.Coprime N W → (N ^ 2) % W ∈ qrUnitResidues W) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (N + m * W) ^ 2 = N ^ 2 + (2 * N * m + m ^ 2 * W) * W by ring, Nat.add_mul_mod_self_right]
  · unfold sqStep
    rw [show (N + m * (W * W)) ^ 2 = N ^ 2 + (2 * N * m + m ^ 2 * (W * W)) * (W * W) by ring,
      Nat.add_mul_mod_self_right]
  · intro hcop
    unfold qrUnitResidues Topologies.ModularSignatures.unitQuadraticResidues
    refine Finset.mem_image.mpr ⟨N % W, ?_, ?_⟩
    · unfold Topologies.ModularTopologies.unitResidueFinset
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt N hW), ?_⟩
      rw [Nat.Coprime, ← Nat.gcd_rec W N, Nat.gcd_comm]
      exact hcop
    · rw [sq, ← Nat.mul_mod]

/-- **`GRH11.2d` (`#013`/`#088` Wave-Shear Quotient-Carry & Modular-Collision Mechanics on `(N^2, (N+1)^2)`):**
    1. Every interior shell coordinate `n = N^2 + t` and prime channel `q` carries a `GUARD-44`
       `WaveShearQuotientWitness` whose zero-fiber hit detects `q ∣ N^2 + t`;
    2. Any two `q`-collisions `t₁ < t₂` inside the shell satisfy `q ∣ (t₂ - t₁)` with exact quotient jump;
    3. Every interior coordinate `n ∈ (N^2, (N+1)^2)` has `isqrtExec n = N`, so `#088`'s
       `buildSqrtQuotientShearPeelState` certifies `Nat.Prime n ↔ sqrtPeeledDivisor n = 1`. -/
theorem legendre_waveShear_collision_and_sqrt_peel {N A q t₁ t₂ : ℕ}
    (hN : 1 ≤ N) (hA : 1 ≤ A) (hq : 1 ≤ q) :
    (∃ W : Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.WaveShearQuotientWitness,
      W.A = A ∧ W.d = q ∧ W.cardinal = N * N + t₁ ∧ (W.isZeroFiberHit ↔ q ∣ N * N + t₁)) ∧
    (t₁ < t₂ → q ∣ (N * N + t₁) → q ∣ (N * N + t₂) →
      q ∣ (t₂ - t₁) ∧ (N * N + t₂) / q = (N * N + t₁) / q + (t₂ - t₁) / q) ∧
    (∀ n : ℕ, N * N < n → n < (N + 1) * (N + 1) →
      Topologies.Domains.NaturalNumbers.isqrtExec n = N ∧
      (Nat.Prime n ↔ sqrtPeeledDivisor n = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨W, hWA, hWd, hWcard, _⟩ :=
      Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.mkWaveShearQuotientWitness A hA q hq (N * N + t₁)
    refine ⟨W, hWA, hWd, hWcard, ?_⟩
    rw [Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard.zeroFiberHit_iff_dvd, hWd, hWcard]
  · intro hlt hd1 hd2
    have hsub_eq : (N * N + t₂) - (N * N + t₁) = t₂ - t₁ := Nat.add_sub_add_left (N * N) t₂ t₁
    have hq_diff : q ∣ (t₂ - t₁) := hsub_eq ▸ Nat.dvd_sub hd2 hd1
    have hadd : N * N + t₂ = (N * N + t₁) + (t₂ - t₁) := by
      have := Nat.sub_add_cancel hlt.le; linarith
    refine ⟨hq_diff, ?_⟩
    rcases hd1 with ⟨c₁, hc₁⟩
    rcases hq_diff with ⟨c₂, hc₂⟩
    rw [hadd, hc₁, hc₂, ← mul_add, Nat.mul_div_right _ hq, Nat.mul_div_right _ hq, Nat.mul_div_right _ hq]
  · intro n hlo hhi
    have hsqrt : Nat.sqrt n = N := (Nat.eq_sqrt.mpr ⟨hlo.le, hhi⟩).symm
    have hisqrt : Topologies.Domains.NaturalNumbers.isqrtExec n = N := by
      rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt, hsqrt]
    refine ⟨hisqrt, ?_⟩
    have hn1 : 1 ≤ n := by nlinarith
    have hn2 : 2 ≤ n := by nlinarith
    have hclear := buildSqrtQuotientShearPeelState_sqrt_clear (A := A) (n := n) hA hn1
    have hprod : sqrtPeeledDivisor n * sqrtQuotientShear n = n :=
      Nat.mul_div_cancel' (sqrtPeeledDivisor_dvd_and_pos hn1).1
    constructor
    · intro hpr
      have hdvd := (sqrtPeeledDivisor_dvd_and_pos hn1).1
      rcases hpr.eq_one_or_self_of_dvd _ hdvd with h1 | hself
      · exact h1
      · exfalso
        have hpeel := (buildSqrtQuotientShearPeelState A hA n hn1).h_peeled_le_sqrt
        change ∀ p : ℕ, Nat.Prime p → p ∣ sqrtPeeledDivisor n → sqrtPeeledDivisor n ≠ 0 →
          p ≤ Topologies.Domains.NaturalNumbers.isqrtExec n at hpeel
        have hleN := hpeel n hpr (by rw [hself]) (by linarith)
        rw [hisqrt] at hleN
        nlinarith
    · intro h1
      rw [h1, one_mul] at hprod
      refine gate1_inactive_above_sqrt (B := n) hn2 le_rfl fun p hp hp_le hp_dvd => ?_
      have hcl := hclear.2.2 p hp (by rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]; exact hp_le)
      rw [hclear.2.1, hprod] at hcl
      exact hcl hp_dvd

-- ============================================================================
-- SECTION 3: UNSIGNED & MOD-4 CATALAN CONSERVATION, EVEN-`N` CANCELLATION,
--            ZERO-GHOST 3-BAND COSET BISECTION, MERTENS & PARSEVAL SUPPORT
-- ============================================================================

/-- Odd interior coordinates of the Legendre shell `(N^2, (N+1)^2)`. -/
def legendreShellOdd (N : ℕ) : Finset ℕ :=
  (Finset.Ioo (N * N) ((N + 1) * (N + 1))).filter (fun n => n % 2 = 1)

/-- Canonical unsigned Catalan mass weight `a(n) = 1_{n odd} / n^2` (`|catalanWeightQ n|`). -/
def catalanAbsWeightQ (n : ℕ) : ℚ :=
  if n % 2 = 1 then 1 / ((n : ℚ) ^ 2) else 0

/-- Positive (`n ≡ 1 mod 4`) and negative (`n ≡ 3 mod 4`) unsigned Catalan rail weights. -/
def catalanPosRailQ (n : ℕ) : ℚ :=
  if n % 4 = 1 then 1 / ((n : ℚ) ^ 2) else 0

def catalanNegRailQ (n : ℕ) : ℚ :=
  if n % 4 = 3 then 1 / ((n : ℚ) ^ 2) else 0

theorem legendreShellOdd_card (N : ℕ) (_hN : 1 ≤ N) :
    (legendreShellOdd N).card = N := by
  have hodd_cop : ∀ n : ℕ, n % 2 = 1 ↔ Nat.Coprime n 2 := fun n => by
    constructor
    · intro h1
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 2 n, h1]; rfl
    · intro hcop
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exfalso
        have h2 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
        norm_num at h2
      · exact h1
  unfold legendreShellOdd
  have hstep : (N + 1) * (N + 1) = N * N + 1 + N * 2 := by ring
  have hIoo_eq : Finset.Ioo (N * N) ((N + 1) * (N + 1)) = Finset.Ico (N * N + 1) (N * N + 1 + N * 2) := by
    ext m; simp only [Finset.mem_Ioo, Finset.mem_Ico]; rw [hstep]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩
  rw [hIoo_eq]
  have hcongr : (Finset.Ico (N * N + 1) (N * N + 1 + N * 2)).filter (fun n => n % 2 = 1) =
      (Finset.Ico (N * N + 1) (N * N + 1 + N * 2)).filter (fun n => Nat.Coprime n 2) :=
    Finset.filter_congr fun n _ => hodd_cop n
  rw [hcongr, coprime_card_Ico_mul_periods 2 (N * N + 1) N (by norm_num)]
  have hphi2 : Nat.totient 2 = 1 := rfl
  rw [hphi2, mul_one]

private theorem odd_mod4_cases {n : ℕ} (hodd : n % 2 = 1) : n % 4 = 1 ∨ n % 4 = 3 := by
  have hdm := Nat.div_add_mod n 4
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  have hm2 : (n % 4) % 2 = 1 := by
    have heq : n = n % 4 + (2 * (n / 4)) * 2 := by linarith
    calc (n % 4) % 2 = (n % 4 + (2 * (n / 4)) * 2) % 2 := (Nat.add_mul_mod_self_right _ _ _).symm
      _ = n % 2 := by rw [← heq]
      _ = 1 := hodd
  rcases h4 : n % 4 with _ | _ | _ | _ | k
  · rw [h4] at hm2; norm_num at hm2
  · exact Or.inl rfl
  · rw [h4] at hm2; norm_num at hm2
  · exact Or.inr rfl
  · linarith

/-- **`GRH11.3a` (Exact Unsigned & Mod-4 Catalan Legendre Conservation, Envelope & Even-`N` Signed Cancellation):**
    For every `N ≥ 2`:
    1. `A_all(N) = A_comp(N) + A_prime(N)` and `A_comp(N) < A_all(N) ↔ ∃ p ∈ (N^2, (N+1)^2), Prime p`;
    2. Exact Mod-4 rail decomposition `A = W^+ + W^-` and `W = W^+ - W^-`;
    3. Exact shell envelope `N / ((N+1)^2 - 1)^2 ≤ A_all(N) ≤ N / (N^2 + 1)^2` (`N^3 A_all(N) → 1`);
    4. Exact even-`N` signed cancellation (`N = 2k ≥ 2`): `0 < W_all(N) ≤ 4 N / (N^2 + 1)^3`! -/
theorem legendre_unsigned_catalan_conservation_and_even_cancellation {N : ℕ} (hN : 2 ≤ N) :
    let S := legendreShellOdd N
    let A_all := ∑ n ∈ S, catalanAbsWeightQ n
    let A_comp := ∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), catalanAbsWeightQ n
    let A_pr := ∑ n ∈ S.filter Nat.Prime, catalanAbsWeightQ n
    let W_all := ∑ n ∈ S, catalanWeightQ n
    A_all = A_comp + A_pr ∧
    (A_comp < A_all ↔ ∃ p : ℕ, N * N < p ∧ p < (N + 1) * (N + 1) ∧ Nat.Prime p) ∧
    (A_all = (∑ n ∈ S, catalanPosRailQ n) + (∑ n ∈ S, catalanNegRailQ n) ∧
     W_all = (∑ n ∈ S, catalanPosRailQ n) - (∑ n ∈ S, catalanNegRailQ n)) ∧
    ((N : ℚ) / (((N + 1) * (N + 1) - 1 : ℕ) : ℚ) ^ 2 ≤ A_all ∧
     A_all ≤ (N : ℚ) / ((N * N + 1 : ℕ) : ℚ) ^ 2) ∧
    (N % 2 = 0 →
      0 < W_all ∧ W_all ≤ 4 * (N : ℚ) / ((N * N + 1 : ℕ) : ℚ) ^ 3) := by
  dsimp only
  set S := legendreShellOdd N
  have hpart : ∑ n ∈ S, catalanAbsWeightQ n =
      (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), catalanAbsWeightQ n) +
      (∑ n ∈ S.filter Nat.Prime, catalanAbsWeightQ n) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not S Nat.Prime catalanAbsWeightQ).symm
  have hpos_term : ∀ n ∈ S, 0 < catalanAbsWeightQ n := fun n hn => by
    have hmem := Finset.mem_filter.mp hn
    have hn_pos : 0 < n := by have := (Finset.mem_Ioo.mp hmem.1).1; nlinarith
    unfold catalanAbsWeightQ; simp only [hmem.2, ↓reduceIte]
    exact div_pos zero_lt_one (sq_pos_of_pos (by exact_mod_cast hn_pos))
  have hequiv : (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), catalanAbsWeightQ n) <
      ∑ n ∈ S, catalanAbsWeightQ n ↔
      ∃ p : ℕ, N * N < p ∧ p < (N + 1) * (N + 1) ∧ Nat.Prime p := by
    rw [hpart, lt_add_iff_pos_right]
    constructor
    · intro hpos
      have hne : (S.filter Nat.Prime).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨p, hp⟩ := hne
      obtain ⟨hpS, hp_pr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hpS).1
      exact ⟨p, hlo, hhi, hp_pr⟩
    · rintro ⟨p, hlo, hhi, hp_pr⟩
      have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by nlinarith)
      have hp_in : p ∈ S.filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hhi⟩, hp_odd⟩, hp_pr⟩
      exact Finset.sum_pos' (fun n hn => (hpos_term n (Finset.mem_filter.mp hn).1).le)
        ⟨p, hp_in, hpos_term p (Finset.mem_filter.mp hp_in).1⟩
  have hrails : (∑ n ∈ S, catalanAbsWeightQ n) =
        (∑ n ∈ S, catalanPosRailQ n) + (∑ n ∈ S, catalanNegRailQ n) ∧
      (∑ n ∈ S, catalanWeightQ n) =
        (∑ n ∈ S, catalanPosRailQ n) - (∑ n ∈ S, catalanNegRailQ n) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    constructor <;> refine Finset.sum_congr rfl fun n hn => ?_
    · have hodd := (Finset.mem_filter.mp hn).2
      rcases odd_mod4_cases hodd with h1 | h3
      · simp [catalanAbsWeightQ, catalanPosRailQ, catalanNegRailQ, hodd, h1]
      · simp [catalanAbsWeightQ, catalanPosRailQ, catalanNegRailQ, hodd, h3]
    · have hodd := (Finset.mem_filter.mp hn).2
      rcases odd_mod4_cases hodd with h1 | h3
      · simp [catalanWeightQ, Topologies.ModularSignatures.chi4Nat, catalanPosRailQ, catalanNegRailQ, hodd, h1]
      · simp [catalanWeightQ, Topologies.ModularSignatures.chi4Nat, catalanPosRailQ, catalanNegRailQ, hodd, h3]; ring
  have henv : (N : ℚ) / (((N + 1) * (N + 1) - 1 : ℕ) : ℚ) ^ 2 ≤ ∑ n ∈ S, catalanAbsWeightQ n ∧
      ∑ n ∈ S, catalanAbsWeightQ n ≤ (N : ℚ) / ((N * N + 1 : ℕ) : ℚ) ^ 2 := by
    have hcard : S.card = N := legendreShellOdd_card N (by linarith)
    have hlo_b : ∀ n ∈ S, 1 / (((N + 1) * (N + 1) - 1 : ℕ) : ℚ) ^ 2 ≤ catalanAbsWeightQ n := fun n hn => by
      have hm := Finset.mem_filter.mp hn
      have hio := Finset.mem_Ioo.mp hm.1
      unfold catalanAbsWeightQ; simp only [hm.2, ↓reduceIte]
      have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by nlinarith [hio.1])
      have hn_le : (n : ℚ) ≤ (((N + 1) * (N + 1) - 1 : ℕ) : ℚ) := by
        exact_mod_cast (show n ≤ (N + 1) * (N + 1) - 1 by
          have := Nat.sub_add_cancel (show 1 ≤ (N + 1) * (N + 1) by nlinarith); linarith [hio.2])
      exact one_div_le_one_div_of_le (sq_pos_of_pos hn_pos) (sq_le_sq' (by linarith) hn_le)
    have hhi_b : ∀ n ∈ S, catalanAbsWeightQ n ≤ 1 / ((N * N + 1 : ℕ) : ℚ) ^ 2 := fun n hn => by
      have hm := Finset.mem_filter.mp hn
      have hio := Finset.mem_Ioo.mp hm.1
      unfold catalanAbsWeightQ; simp only [hm.2, ↓reduceIte]
      have h0_pos : (0 : ℚ) < ((N * N + 1 : ℕ) : ℚ) := by positivity
      have hn_ge : ((N * N + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show N * N + 1 ≤ n by linarith [hio.1])
      exact one_div_le_one_div_of_le (sq_pos_of_pos h0_pos) (sq_le_sq' (by linarith) hn_ge)
    have hs1 := Finset.sum_le_sum hlo_b
    have hs2 := Finset.sum_le_sum hhi_b
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hs1 hs2
    exact ⟨by simpa [div_eq_mul_inv] using hs1, by simpa [div_eq_mul_inv] using hs2⟩
  refine ⟨hpart, hequiv, hrails, henv, fun hev => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N = 2 * k := ⟨N / 2, by have := Nat.div_add_mod N 2; rw [hev, add_zero] at this; exact this.symm⟩
  have hk1 : 1 ≤ k := by linarith
  have hpair_bij : ∑ n ∈ S, catalanWeightQ n =
      ∑ j ∈ Finset.range k, (1 / ((N * N + 4 * j + 1 : ℕ) : ℚ) ^ 2 - 1 / ((N * N + 4 * j + 3 : ℕ) : ℚ) ^ 2) := by
    have hS_eq : S = (Finset.range k).image (fun j => N * N + 4 * j + 1) ∪
        (Finset.range k).image (fun j => N * N + 4 * j + 3) := by
      ext m
      simp only [S, legendreShellOdd, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_union,
        Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hodd⟩
        set d := m - N * N
        have hm_eq : N * N + d = m := Nat.add_sub_of_le hlo.le
        have hd_pos : 1 ≤ d := by linarith
        have hd_le : d ≤ 2 * N := by nlinarith
        have hN2_4 : (N * N) % 4 = 0 := by rw [hk, show 2 * k * (2 * k) = 4 * (k * k) by ring, Nat.mul_mod_right]
        have hd_odd : d % 2 = 1 := by
          have hm2 : (N * N + d) % 2 = 1 := hm_eq.symm ▸ hodd
          rw [Nat.add_mod, show (N * N) % 2 = 0 by rw [hk, show 2 * k * (2 * k) = 2 * (2 * k * k) by ring, Nat.mul_mod_right],
            zero_add, Nat.mod_mod] at hm2
          exact hm2
        rcases odd_mod4_cases hd_odd with hd1 | hd3
        · left
          refine ⟨d / 4, ?_, ?_⟩
          · have hdm := Nat.div_add_mod d 4; linarith
          · have hdm := Nat.div_add_mod d 4; linarith
        · right
          refine ⟨d / 4, ?_, ?_⟩
          · have hdm := Nat.div_add_mod d 4; linarith
          · have hdm := Nat.div_add_mod d 4; linarith
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · refine ⟨⟨by linarith, by nlinarith⟩, ?_⟩
          rw [hk, show 2 * k * (2 * k) + 4 * j + 1 = 1 + (2 * k * k + 2 * j) * 2 by ring, Nat.add_mul_mod_self_right]
        · refine ⟨⟨by linarith, by nlinarith⟩, ?_⟩
          rw [hk, show 2 * k * (2 * k) + 4 * j + 3 = 1 + (2 * k * k + 2 * j + 1) * 2 by ring, Nat.add_mul_mod_self_right]
    have hdisj : Disjoint ((Finset.range k).image (fun j => N * N + 4 * j + 1))
        ((Finset.range k).image (fun j => N * N + 4 * j + 3)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
      have hmod := congrArg (· % 4) heq
      rw [hk, show 2 * k * (2 * k) + 4 * j₂ + 3 = 3 + (k * k + j₂) * 4 by ring,
        show 2 * k * (2 * k) + 4 * j₁ + 1 = 1 + (k * k + j₁) * 4 by ring,
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hmod
      norm_num at hmod
    have hinj1 : Function.Injective (fun j : ℕ => N * N + 4 * j + 1) := fun a b h => by linarith
    have hinj3 : Function.Injective (fun j : ℕ => N * N + 4 * j + 3) := fun a b h => by linarith
    rw [hS_eq, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj1 h),
      Finset.sum_image (fun a _ b _ h => hinj3 h), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm1_2 : (N * N + 4 * j + 1) % 2 = 1 := by
      rw [hk, show 2 * k * (2 * k) + 4 * j + 1 = 1 + (2 * k * k + 2 * j) * 2 by ring, Nat.add_mul_mod_self_right]
    have hm1_4 : (N * N + 4 * j + 1) % 4 = 1 := by
      rw [hk, show 2 * k * (2 * k) + 4 * j + 1 = 1 + (k * k + j) * 4 by ring, Nat.add_mul_mod_self_right]
    have hm3_2 : (N * N + 4 * j + 3) % 2 = 1 := by
      rw [hk, show 2 * k * (2 * k) + 4 * j + 3 = 1 + (2 * k * k + 2 * j + 1) * 2 by ring, Nat.add_mul_mod_self_right]
    have hm3_4 : (N * N + 4 * j + 3) % 4 = 3 := by
      rw [hk, show 2 * k * (2 * k) + 4 * j + 3 = 3 + (k * k + j) * 4 by ring, Nat.add_mul_mod_self_right]
    simp only [catalanWeightQ, Topologies.ModularSignatures.chi4Nat, hm1_2, hm1_4, hm3_2, hm3_4]
    norm_num; ring
  rw [hpair_bij]
  have hterm_pos : ∀ j ∈ Finset.range k,
      0 < 1 / ((N * N + 4 * j + 1 : ℕ) : ℚ) ^ 2 - 1 / ((N * N + 4 * j + 3 : ℕ) : ℚ) ^ 2 := fun j _ => by
    have ha : (0 : ℚ) < ((N * N + 4 * j + 1 : ℕ) : ℚ) := by positivity
    have hab : ((N * N + 4 * j + 1 : ℕ) : ℚ) < ((N * N + 4 * j + 3 : ℕ) : ℚ) := by exact_mod_cast (by linarith : N * N + 4 * j + 1 < N * N + 4 * j + 3)
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos ha) (by nlinarith))
  have hterm_le : ∀ j ∈ Finset.range k,
      1 / ((N * N + 4 * j + 1 : ℕ) : ℚ) ^ 2 - 1 / ((N * N + 4 * j + 3 : ℕ) : ℚ) ^ 2 ≤
        8 / ((N * N + 1 : ℕ) : ℚ) ^ 3 := fun j _ => by
    set a : ℚ := ((N * N + 4 * j + 1 : ℕ) : ℚ)
    set b : ℚ := ((N * N + 4 * j + 3 : ℕ) : ℚ)
    set a₀ : ℚ := ((N * N + 1 : ℕ) : ℚ)
    have ha0_ge1 : 1 ≤ a₀ := by dsimp only [a₀]; exact_mod_cast (by nlinarith : 1 ≤ N * N + 1)
    have ha_ge : a₀ ≤ a := by dsimp only [a₀, a]; exact_mod_cast (by linarith : N * N + 1 ≤ N * N + 4 * j + 1)
    have hb_eq : b = a + 2 := by dsimp only [a, b]; push_cast; ring
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have ha0_pos : 0 < a₀ := by linarith
    have h1 : 1 / a ^ 2 - 1 / b ^ 2 = (4 * a + 4) / (a ^ 2 * b ^ 2) := by
      rw [hb_eq]; field_simp [ha_pos.ne', (show a + 2 ≠ 0 by linarith)]; ring
    rw [h1, div_le_div_iff₀ (mul_pos (sq_pos_of_pos ha_pos) (sq_pos_of_pos hb_pos)) (pow_pos ha0_pos 3)]
    have hstep1 : (4 * a + 4) * a₀ ^ 3 ≤ 8 * a * a ^ 3 := by
      have ha3 : a₀ ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ ha0_pos.le ha_ge 3
      exact mul_le_mul (by linarith) ha3 (pow_nonneg ha0_pos.le 3) (by linarith)
    have hstep2 : 8 * a ^ 4 ≤ 8 * (a ^ 2 * b ^ 2) := by rw [hb_eq]; nlinarith
    linarith
  refine ⟨Finset.sum_pos hterm_pos (Finset.nonempty_range_iff.mpr (by linarith)), ?_⟩
  have hsum_le := Finset.sum_le_sum hterm_le
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  have hk_eq : (k : ℚ) * (8 / ((N * N + 1 : ℕ) : ℚ) ^ 3) = 4 * (N : ℚ) / ((N * N + 1 : ℕ) : ℚ) ^ 3 := by
    have hNk : (N : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk
    rw [hNk]; ring
  linarith

/-- **`GRH11.3b` (Zero-Ghost 3-Band Coset Bisection, Square Extinction, Mertens Telescoping & Discrete Parseval):**
    1. Exact disjoint 3-band Catalan partition on `legendreShellOdd N` (Band 1 `¬ Coprime n W`,
       Mid `Coprime n W ∧ ¬ Prime n ∧ minFac ≤ z3`, `BP2` `Coprime n W ∧ ¬ Prime n ∧ z3 < minFac`,
       and Primes), with exact zero mass on pure-square species `SQ_A / SQ_B / SQ_SQ`;
    2. Exact pure-`ℚ` zero-ghost Mertens 1st-owner telescoping identity (proving deduplicated first-owner
       capacity stays strictly below the Stage-`s` survival fraction for every finite prime list);
    3. Clean discrete Parseval support-line inequality tightening `#128.9`. -/
theorem legendre_three_band_catalan_mertens_and_parseval
    {N W z₃ : ℕ} (hN : 2 ≤ N) (qs : List ℕ) (hqs : ∀ q ∈ qs, 2 ≤ q) (S₀ : ℚ) (hS₀ : 0 < S₀) :
    let S := legendreShellOdd N
    let B1 := S.filter (fun n => ¬ Nat.Coprime n W)
    let Mid := S.filter (fun n => Nat.Coprime n W ∧ ¬ Nat.Prime n ∧ n.minFac ≤ z₃)
    let BP2 := S.filter (fun n => Nat.Coprime n W ∧ ¬ Nat.Prime n ∧ z₃ < n.minFac)
    let Pr := S.filter (fun n => Nat.Coprime n W ∧ Nat.Prime n)
    (∑ n ∈ S, catalanAbsWeightQ n) =
      (∑ n ∈ B1, catalanAbsWeightQ n) + (∑ n ∈ Mid, catalanAbsWeightQ n) +
      (∑ n ∈ BP2, catalanAbsWeightQ n) + (∑ n ∈ Pr, catalanAbsWeightQ n) ∧
    (∀ n ∈ S,
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .SQ_A ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .SQ_B ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .SQ_SQ) ∧
    (let prodSurv : List ℕ → ℚ := fun l => (l.map (fun (q : ℕ) => (1 : ℚ) - 1 / (q : ℚ))).prod
     let mertSum : List ℕ → ℚ → ℚ := fun l s =>
       (l.foldl (fun acc (q : ℕ) => (acc.1 + acc.2 / (q : ℚ), acc.2 * (1 - 1 / (q : ℚ)))) (0, s)).1
     mertSum qs S₀ = S₀ - S₀ * prodSurv qs ∧ mertSum qs S₀ < S₀) ∧
    (∀ (h k : ℕ) (mean slope : ℚ),
      2 * (k : ℚ) - 1 ≤ 2 * mean + slope → 2 * mean + slope ≤ 2 * (k : ℚ) + 1 →
      ((k : ℚ) - mean) ^ 2 + slope * ((h : ℚ) - k) ≤ ((h : ℚ) - mean) ^ 2) := by
  dsimp only
  set S := legendreShellOdd N
  have h3band : (∑ n ∈ S, catalanAbsWeightQ n) =
      (∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n W), catalanAbsWeightQ n) +
      (∑ n ∈ S.filter (fun n => Nat.Coprime n W ∧ ¬ Nat.Prime n ∧ n.minFac ≤ z₃), catalanAbsWeightQ n) +
      (∑ n ∈ S.filter (fun n => Nat.Coprime n W ∧ ¬ Nat.Prime n ∧ z₃ < n.minFac), catalanAbsWeightQ n) +
      (∑ n ∈ S.filter (fun n => Nat.Coprime n W ∧ Nat.Prime n), catalanAbsWeightQ n) := by
    have hs1 := (Finset.sum_filter_add_sum_filter_not S (fun n => Nat.Coprime n W) catalanAbsWeightQ).symm
    have hs2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun n => Nat.Coprime n W)) Nat.Prime catalanAbsWeightQ).symm
    have hs3 := (Finset.sum_filter_add_sum_filter_not
      ((S.filter (fun n => Nat.Coprime n W)).filter (fun n => ¬ Nat.Prime n))
      (fun n => n.minFac ≤ z₃) catalanAbsWeightQ).symm
    simp only [Finset.filter_filter, not_le, and_assoc] at hs2 hs3
    rw [hs1, hs2, hs3]; ring
  have hno_sq : ∀ n ∈ S,
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .SQ_A ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .SQ_B ∧
      ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n ≠ .SQ_SQ := fun n hn => by
    have hio := Finset.mem_Ioo.mp (Finset.mem_filter.mp hn).1
    have hn2 : 2 ≤ n := by nlinarith [hio.1]
    have hnot_ps : ¬ isPseudoSquare n := fun hps => by
      have hn1 : 1 ≤ n := by linarith
      obtain ⟨_, hk0, hell0, _⟩ := hps
      -- Every pseudo-square is an exact square T^2 (all prime exponents are even), contradicting (N^2, (N+1)^2)
      have h_om := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1
      set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
      have hs0 : I.s = 0 := by linarith [h_om.2.1]
      have hT : ∃ T : ℕ, n = T * T := by
        have hreh := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn1
        set d := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n
        have hR1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR d = 1 := by
          unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
          refine Finset.prod_eq_one fun p hp => ?_
          have hk_def : I.k = ∑ r ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
              ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
                (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n r) := rfl
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (hk_def ▸ hk0) p hp
          change p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = 1
          rw [h0, pow_zero]
        have hC1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC d = 1 := by
          unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC
          refine Finset.prod_eq_one fun p hp => ?_
          have hl_def : I.ell = ∑ r ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
              ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
                (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n r) := rfl
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (hl_def ▸ hell0) p hp
          change p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
              (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = 1
          rw [h0, pow_zero]
        refine ⟨ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS d, ?_⟩
        unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue at hreh
        rw [hR1, hC1, one_mul, one_pow, mul_one, sq] at hreh
        exact hreh.symm
      obtain ⟨T, hT_eq⟩ := hT
      exact legendre_open_window_zero_squares N T ⟨hT_eq ▸ hio.1, hT_eq ▸ hio.2⟩
    have hdich := (modelB_rank_one_dichotomy_and_cube_split hn2).2.1
    refine ⟨fun h => hnot_ps (hdich.mpr (Or.inl h)),
      fun h => hnot_ps (hdich.mpr (Or.inr (Or.inl h))),
      fun h => hnot_ps (hdich.mpr (Or.inr (Or.inr h)))⟩
  have hmert :
      (qs.foldl (fun acc (q : ℕ) => (acc.1 + acc.2 / (q : ℚ), acc.2 * (1 - 1 / (q : ℚ)))) (0, S₀)).1 =
        S₀ - S₀ * (qs.map (fun (q : ℕ) => (1 : ℚ) - 1 / (q : ℚ))).prod ∧
      (qs.foldl (fun acc (q : ℕ) => (acc.1 + acc.2 / (q : ℚ), acc.2 * (1 - 1 / (q : ℚ)))) (0, S₀)).1 < S₀ := by
    have hfold : ∀ (l : List ℕ) (a s : ℚ),
        let res := l.foldl (fun acc (q : ℕ) => (acc.1 + acc.2 / (q : ℚ), acc.2 * (1 - 1 / (q : ℚ)))) (a, s)
        res.1 = a + s - s * (l.map (fun (q : ℕ) => (1 : ℚ) - 1 / (q : ℚ))).prod ∧
        res.2 = s * (l.map (fun (q : ℕ) => (1 : ℚ) - 1 / (q : ℚ))).prod := by
      intro l
      induction l with
      | nil => intro a s; simp
      | cons q tl ih =>
        intro a s
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        have hrec := ih (a + s / (q : ℚ)) (s * (1 - 1 / (q : ℚ)))
        refine ⟨?_, ?_⟩
        · rw [hrec.1]; ring
        · rw [hrec.2]; ring
    have hprod_pos : 0 < (qs.map (fun (q : ℕ) => (1 : ℚ) - 1 / (q : ℚ))).prod := by
      refine List.prod_pos fun x hx => ?_
      obtain ⟨q, hq_in, rfl⟩ := List.mem_map.mp hx
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hqs q hq_in
      have hinv_lt : 1 / (q : ℚ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have h0 := (hfold qs 0 S₀).1
    rw [zero_add] at h0
    exact ⟨h0, by nlinarith⟩
  refine ⟨h3band, hno_sq, hmert, fun h k mean slope hlo hhi => ?_⟩
  rcases lt_trichotomy h k with hlt | rfl | hgt
  · have hgap : (h : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ (k : ℚ) - (h : ℚ) by linarith)
      (show (0 : ℚ) ≤ 2 * mean + slope - (k : ℚ) - (h : ℚ) by linarith)]
  · simp
  · have hgap : (k : ℚ) + 1 ≤ (h : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ (h : ℚ) - (k : ℚ) by linarith)
      (show (0 : ℚ) ≤ (h : ℚ) + (k : ℚ) - (2 * mean + slope) by linarith)]

-- ============================================================================
-- SECTION 4: `GRH8` × LEGENDRE EXACT SHELL EVEN-DEPTH EXTINCTION,
--            AT-MOST-ONE ODD-POWER CAP & `ψ_χ`-MARGIN PRIME WITNESS
-- ============================================================================

/-- **`GRH11.4` (`GRH8` × Legendre Shell Even-Depth Extinction, At-Most-1 Odd-Power Cap & `ψ_χ` Prime Witness):**
    For EVERY `N ≥ 1` and EVERY Dirichlet character `χ (mod q)`:
    1. `Nat.sqrt ((N + 1)^2 - 1) = N = Nat.sqrt (N^2)`, so `GRH8`'s exact 3-way `ψ_χ` folding cancels
       the entire even-depth square term `ψ_{χ^2}(⌊√·⌋)` identically to `0` on `(N^2, (N+1)^2)`;
    2. For EVERY exponent `e ≥ 3`, AT MOST ONE `e`-th power `m^e` can lie inside `(N^2, (N+1)^2)`;
    3. Any strict margin `‖Δ R_{χ, odd ≥ 3}‖ < ‖Δ ψ_χ‖` on `(N^2, (N+1)^2)` unconditionally produces a
       prime `p ∈ (N^2, (N+1)^2)` with `χ(p) ≠ 0`! -/
theorem legendre_grh8_evenDepth_extinction_and_oddPower_cap {q : ℕ}
    (χ : DirichletCharacter ℂ q) {N : ℕ} (hN : 1 ≤ N) :
    let hi := (N + 1) * (N + 1) - 1
    Nat.sqrt hi = N ∧
    Nat.sqrt (N * N) = N ∧
    psiChi χ hi - psiChi χ (N * N) =
      (thetaDepthOneChi χ hi - thetaDepthOneChi χ (N * N)) +
      (oddDepthGeThreeChi χ hi - oddDepthGeThreeChi χ (N * N)) ∧
    (∀ e m₁ m₂ : ℕ, 3 ≤ e →
      N * N < m₁ ^ e → m₁ ^ e < (N + 1) * (N + 1) →
      N * N < m₂ ^ e → m₂ ^ e < (N + 1) * (N + 1) → m₁ = m₂) ∧
    (‖oddDepthGeThreeChi χ hi - oddDepthGeThreeChi χ (N * N)‖ < ‖psiChi χ hi - psiChi χ (N * N)‖ →
      ∃ p : ℕ, N * N < p ∧ p < (N + 1) * (N + 1) ∧ Nat.Prime p ∧ χ (p : ZMod q) ≠ 0) := by
  dsimp only
  set hi := (N + 1) * (N + 1) - 1
  have hhi_sub : hi + 1 = (N + 1) * (N + 1) := Nat.sub_add_cancel (by nlinarith)
  have hsq_hi : Nat.sqrt hi = N := (Nat.eq_sqrt.mpr ⟨by nlinarith, by linarith⟩).symm
  have hsq_lo : Nat.sqrt (N * N) = N := Nat.sqrt_eq N
  have hfold_hi := (psiChi_exact_three_way_even_depth_split χ hi).1
  have hfold_lo := (psiChi_exact_three_way_even_depth_split χ (N * N)).1
  rw [hsq_hi] at hfold_hi
  rw [hsq_lo] at hfold_lo
  have hdiff : psiChi χ hi - psiChi χ (N * N) =
      (thetaDepthOneChi χ hi - thetaDepthOneChi χ (N * N)) +
      (oddDepthGeThreeChi χ hi - oddDepthGeThreeChi χ (N * N)) := by
    rw [hfold_hi, hfold_lo]; ring
  have hatmost1 : ∀ e m₁ m₂ : ℕ, 3 ≤ e →
      N * N < m₁ ^ e → m₁ ^ e < (N + 1) * (N + 1) →
      N * N < m₂ ^ e → m₂ ^ e < (N + 1) * (N + 1) → m₁ = m₂ := by
    intro e m₁ m₂ he h1lo h1hi h2lo h2hi
    suffices hstep : ∀ a b : ℕ, a < b → N * N < a ^ e → b ^ e < (N + 1) * (N + 1) → False by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact False.elim (hstep m₁ m₂ hlt h1lo h2hi)
      · rfl
      · exact False.elim (hstep m₂ m₁ hgt h2lo h1hi)
    intro a b hab halo hbhi
    have hab1 : a + 1 ≤ b := Nat.succ_le_of_lt hab
    have hpow_ge : (a + 1) ^ e ≤ b ^ e := Nat.pow_le_pow_left hab1 e
    -- Elementary binomial step: (a + 1)^e ≥ a^e + e * a^(e - 1) + 1
    have hbin : a ^ e + e * a ^ (e - 1) + 1 ≤ (a + 1) ^ e := by
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, e = d + 2 := ⟨e - 2, (Nat.sub_add_cancel (by linarith)).symm⟩
      have hsub1 : d + 2 - 1 = d + 1 := Nat.sub_eq_of_eq_add (by ring)
      rw [hsub1]
      clear he h1lo h1hi h2lo h2hi hpow_ge halo hbhi hsub1
      induction d with
      | zero =>
        simp only [zero_add, pow_one]
        have hsq : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
        rw [hsq]
      | succ k ih =>
        have hstep1 : (a + 1) ^ (k + 3) = (a + 1) ^ (k + 2) * (a + 1) := pow_succ (a + 1) (k + 2)
        have hmul := Nat.mul_le_mul_right (a + 1) ih
        have hpow_a : a ^ (k + 3) = a ^ (k + 2) * a := pow_succ a (k + 2)
        have hpow_k : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
        change a ^ (k + 3) + (k + 3) * a ^ (k + 2) + 1 ≤ (a + 1) ^ (k + 3)
        calc a ^ (k + 3) + (k + 3) * a ^ (k + 2) + 1
            ≤ a ^ (k + 3) + (k + 3) * a ^ (k + 2) + 1 + ((k + 2) * a ^ (k + 1) + a) := Nat.le_add_right _ _
          _ = (a ^ (k + 2) + (k + 2) * a ^ (k + 1) + 1) * (a + 1) := by rw [hpow_a, hpow_k]; ring
          _ ≤ (a + 1) ^ (k + 2) * (a + 1) := hmul
          _ = (a + 1) ^ (k + 3) := hstep1.symm
    have hgap_lt : e * a ^ (e - 1) < 2 * N := by nlinarith
    -- Since e ≥ 3, 3 * (e - 1) ≥ 2 * e, so (e * a^(e - 1))^3 ≥ 27 * (a^e)^2 > 27 * N^4 > 8 * N^3 = (2N)^3!
    have hexp_ge : 2 * e ≤ 3 * (e - 1) := by
      have := Nat.sub_add_cancel (by linarith : 1 ≤ e); linarith
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := Nat.eq_zero_of_not_pos h0
      rw [ha0, zero_pow (by linarith)] at halo
      nlinarith
    have hpow_cmp : (a ^ e) ^ 2 ≤ (a ^ (e - 1)) ^ 3 := by
      rw [← pow_mul, ← pow_mul, mul_comm e 2, mul_comm (e - 1) 3]
      exact Nat.pow_le_pow_right ha1 hexp_ge
    have hN4 : N ^ 4 ≤ (a ^ e) ^ 2 := by
      have : N ^ 2 ≤ a ^ e := by nlinarith
      calc N ^ 4 = (N ^ 2) ^ 2 := by ring
        _ ≤ (a ^ e) ^ 2 := Nat.pow_le_pow_left this 2
    have hcube_lo : 27 * N ^ 4 ≤ (e * a ^ (e - 1)) ^ 3 := by
      calc 27 * N ^ 4 ≤ 27 * (a ^ (e - 1)) ^ 3 := Nat.mul_le_mul_left 27 (hN4.trans hpow_cmp)
        _ = 3 ^ 3 * (a ^ (e - 1)) ^ 3 := by ring
        _ ≤ e ^ 3 * (a ^ (e - 1)) ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 3)
        _ = (e * a ^ (e - 1)) ^ 3 := by rw [mul_pow]
    have hcube_hi : (e * a ^ (e - 1)) ^ 3 < (2 * N) ^ 3 := Nat.pow_lt_pow_left hgap_lt (by norm_num)
    have hN3_le_N4 : N ^ 3 ≤ N ^ 4 := by
      calc N ^ 3 = N ^ 3 * 1 := (mul_one _).symm
        _ ≤ N ^ 3 * N := Nat.mul_le_mul_left _ hN
        _ = N ^ 4 := by ring
    have h8 : (2 * N) ^ 3 = 8 * N ^ 3 := by ring
    rw [h8] at hcube_hi
    linarith [Nat.zero_le (N ^ 3)]
  refine ⟨hsq_hi, hsq_lo, hdiff, hatmost1, fun hmargin => ?_⟩
  have htheta_ne : thetaDepthOneChi χ hi - thetaDepthOneChi χ (N * N) ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hdiff
    rw [hdiff] at hmargin
    exact lt_irrefl _ hmargin
  have hsplit : Finset.Icc 1 hi = Finset.Icc 1 (N * N) ∪ Finset.Ioo (N * N) ((N + 1) * (N + 1)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : m ≤ N * N
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨Nat.lt_of_not_ge hle, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by nlinarith⟩
      · exact ⟨by nlinarith, by linarith⟩
  have hdisj : Disjoint (Finset.Icc 1 (N * N)) (Finset.Ioo (N * N) ((N + 1) * (N + 1))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt (Finset.mem_Ioo.mp h2).1 (Finset.mem_Icc.mp h1).2
  have htheta_eq : thetaDepthOneChi χ hi - thetaDepthOneChi χ (N * N) =
      ∑ p ∈ (Finset.Ioo (N * N) ((N + 1) * (N + 1))).filter Nat.Prime,
        χ (p : ZMod q) * (Real.log (p : ℝ) : ℂ) := by
    unfold thetaDepthOneChi
    rw [hsplit, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdisj), add_sub_cancel_left]
  rw [htheta_eq] at htheta_ne
  obtain ⟨p, hp_mem, hp_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero htheta_ne
  obtain ⟨hp_ioo, hp_pr⟩ := Finset.mem_filter.mp hp_mem
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hp_ioo
  refine ⟨p, hlo, hhi, hp_pr, fun hχ0 => hp_nz (by simp [hχ0])⟩

end

#print axioms legendre_iff_firstIncidenceFloor_twoN
#print axioms legendre_squarorial_N_channel_dual_lock
#print axioms coprime_card_Ico_mul_periods
#print axioms legendre_N_channel_exact_two_totient_survivors
#print axioms legendre_sqStep_shell_translation_and_qr_phase_lock
#print axioms legendre_waveShear_collision_and_sqrt_peel
#print axioms legendreShellOdd_card
#print axioms legendre_unsigned_catalan_conservation_and_even_cancellation
#print axioms legendre_three_band_catalan_mertens_and_parseval
#print axioms legendre_grh8_evenDepth_extinction_and_oddPower_cap

end ExactFlickerTheorem.RiemannHypothesis.Research.LegendreCosetShearAndPsiBridge
