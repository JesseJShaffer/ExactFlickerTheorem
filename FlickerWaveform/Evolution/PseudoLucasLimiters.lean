module

public import FlickerWaveform.Evolution.PseudoFibonacciGearTransitions
public import FlickerWaveform.Evolution.LucasLimiters

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoLucasLimiters

@[expose] public section

/-- Maximum Chain-2 PseudoSquare hits `⌊√hi⌋ - ⌊√(lo - 1)⌋` on any positive interval `[lo, hi]`. -/
def pseudoSquareIntervalCap (lo hi : ℕ) : ℕ :=
  Topologies.Domains.NaturalNumbers.isqrtExec hi -
    Topologies.Domains.NaturalNumbers.isqrtExec (lo - 1)

/-- Minimum odd-prime power spacing `Δ_e(q_min) = (q_min + 2)^e - q_min^e` and `F32` spacing cap `1 + (U - L) / Δ_e`. -/
def minOddPrimePowerStep (q_min e : ℕ) : ℕ := (q_min + 2) ^ e - q_min ^ e
def purePowerSpacingCap (L U q_min e : ℕ) : ℕ := 1 + (U - L) / minOddPrimePowerStep q_min e

private theorem presenceCoarse9_eq_PS_SQ_imp (J : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple)
    (h : ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of J = .PS_SQ) :
    J.k = 0 ∧ J.ell = 0 := by
  unfold ExactSpecies.PseudoExactSpeciesDefinitions.presenceCoarse9Of at h
  by_cases hk : J.k = 0 <;> by_cases hj : J.j = 0 <;> by_cases hl : J.ell = 0
  · simp [hk, hj, hl] at h
  · simp [hk, hj, hl] at h
  · exact ⟨hk, hl⟩
  · simp [hk, hj, hl] at h
  · by_cases hk1 : J.k = 1 <;> simp [hk, hj, hl, hk1] at h
  · simp [hk, hj, hl] at h
  · simp [hk, hj, hl] at h
  · simp [hk, hj, hl] at h

theorem chain2PseudoSquare_card_le_pseudoSquareIntervalCap {lo hi : ℕ} (hlo : 2 ≤ lo) :
    ((Finset.Icc lo hi).filter
      (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)).card ≤
    pseudoSquareIntervalCap lo hi := by
  set S := (Finset.Icc lo hi).filter
      (fun n => ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ)
  set r_lo := Topologies.Domains.NaturalNumbers.isqrtExec (lo - 1)
  set r_hi := Topologies.Domains.NaturalNumbers.isqrtExec hi
  have hsq_self : ∀ n ∈ S,
      Topologies.Domains.NaturalNumbers.isqrtExec n *
        Topologies.Domains.NaturalNumbers.isqrtExec n = n := by
    intro n hn_mem
    obtain ⟨hn_icc, hn_ps⟩ := Finset.mem_filter.mp hn_mem
    obtain ⟨hn_lo, _⟩ := Finset.mem_Icc.mp hn_icc
    have hn1 : 1 ≤ n := by linarith [hlo, hn_lo]
    obtain ⟨hk0, hell0⟩ := presenceCoarse9_eq_PS_SQ_imp _ hn_ps
    set D := ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n
    have hR1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR D = 1 := by
      unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
      have h0_all : ∀ p ∈ D.support, D.linMap p = 0 := Finset.sum_eq_zero_iff.mp hk0
      calc
        ∏ p ∈ D.support, p ^ D.linMap p = ∏ _p ∈ D.support, 1 := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [h0_all p hp, pow_zero]
        _ = 1 := Finset.prod_const_one
    have hC1 : ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC D = 1 := by
      unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC
      have h0_all : ∀ p ∈ D.support, D.cbMap p = 0 := Finset.sum_eq_zero_iff.mp hell0
      calc
        ∏ p ∈ D.support, p ^ D.cbMap p = ∏ _p ∈ D.support, 1 := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [h0_all p hp, pow_zero]
        _ = 1 := Finset.prod_const_one
    have hreh := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn1
    unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue at hreh
    rw [hR1, hC1] at hreh
    set m := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS D
    have hn_mm : m * m = n := by linarith [hreh, show 1 * m ^ 2 * 1 ^ 3 = m * m by ring]
    have hsqrt : Topologies.Domains.NaturalNumbers.isqrtExec n = m := by
      rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt, ← hn_mm, Nat.sqrt_eq]
    rw [hsqrt, hn_mm]
  have hbounds : ∀ n ∈ S, r_lo + 1 ≤ Topologies.Domains.NaturalNumbers.isqrtExec n ∧
      Topologies.Domains.NaturalNumbers.isqrtExec n ≤ r_hi := by
    intro n hn_mem
    obtain ⟨hn_icc, _⟩ := Finset.mem_filter.mp hn_mem
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
    have h_eq := hsq_self n hn_mem
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have hle : Topologies.Domains.NaturalNumbers.isqrtExec n ≤ r_lo :=
        Nat.le_of_not_lt hnot
      have hsq_le : Topologies.Domains.NaturalNumbers.isqrtExec n *
          Topologies.Domains.NaturalNumbers.isqrtExec n ≤ r_lo * r_lo :=
        Nat.mul_le_mul hle hle
      have hrlo_sq : r_lo * r_lo ≤ lo - 1 :=
        (Topologies.Domains.NaturalNumbers.isqrtExec_spec (lo - 1)).1
      have hsub : lo - 1 + 1 = lo := Nat.sub_add_cancel (by linarith [hlo])
      linarith [hn_lo, h_eq, hsq_le, hrlo_sq, hsub]
    · rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt n,
        show r_hi = Nat.sqrt hi from Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt hi]
      exact Nat.sqrt_le_sqrt hn_hi
  calc
    S.card ≤ (Finset.range (pseudoSquareIntervalCap lo hi)).card := by
      apply Finset.card_le_card_of_injOn (fun n => Topologies.Domains.NaturalNumbers.isqrtExec n - (r_lo + 1))
      · intro n hn_mem
        obtain ⟨h1, h2⟩ := hbounds n (Finset.mem_coe.mp hn_mem)
        unfold pseudoSquareIntervalCap
        dsimp only
        rw [Finset.mem_coe, Finset.mem_range]
        have hsub1 := Nat.sub_add_cancel h1
        have hcap : r_hi - r_lo + r_lo = r_hi := Nat.sub_add_cancel (by linarith [h1, h2])
        have hlt_add :
            Topologies.Domains.NaturalNumbers.isqrtExec n - (r_lo + 1) + (r_lo + 1) <
              (r_hi - r_lo) + (r_lo + 1) := by
          linarith [h2, hsub1, hcap]
        exact Nat.lt_of_add_lt_add_right hlt_add
      · intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨h1₁, _⟩ := hbounds n₁ hn₁
        obtain ⟨h1₂, _⟩ := hbounds n₂ hn₂
        have hr_eq : Topologies.Domains.NaturalNumbers.isqrtExec n₁ =
            Topologies.Domains.NaturalNumbers.isqrtExec n₂ := by
          have := congrArg (· + (r_lo + 1)) heq
          dsimp only at this
          rw [Nat.sub_add_cancel h1₁, Nat.sub_add_cancel h1₂] at this
          exact this
        rw [← hsq_self n₁ hn₁, ← hsq_self n₂ hn₂, hr_eq]
    _ = pseudoSquareIntervalCap lo hi := Finset.card_range _

theorem adjacent_square_gap_lucas_floor {m : ℕ} (_hm : 1 ≤ m) :
    (m + 1) * (m + 1) - m * m = 2 * m + 1 := by
  apply Nat.sub_eq_of_eq_add
  ring

theorem adjacent_cube_gap_floor {m : ℕ} (_hm : 1 ≤ m) :
    (m + 1) ^ 3 - m ^ 3 = 3 * m ^ 2 + 3 * m + 1 := by
  apply Nat.sub_eq_of_eq_add
  ring

private theorem pow_add_two_sub_mono {q_min x : ℕ} (hle : q_min ≤ x) :
    ∀ k : ℕ, (q_min + 2) ^ k - q_min ^ k ≤ (x + 2) ^ k - x ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : ∀ y : ℕ, (y + 2) ^ (m + 1) - y ^ (m + 1) =
        (y + 2) * ((y + 2) ^ m - y ^ m) + 2 * y ^ m := by
      intro y
      have hpow_le : y ^ m ≤ (y + 2) ^ m := Nat.pow_le_pow_left (by linarith) m
      apply Nat.sub_eq_of_eq_add
      symm
      calc
        (y + 2) * ((y + 2) ^ m - y ^ m) + 2 * y ^ m + y ^ (m + 1)
            = (y + 2) * ((y + 2) ^ m - y ^ m + y ^ m) := by rw [pow_succ']; ring
        _ = (y + 2) ^ (m + 1) := by rw [Nat.sub_add_cancel hpow_le, pow_succ']
    rw [hstep q_min, hstep x]
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.add_le_add_right hle 2) ih)
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle m))

/-- `F32`: For odd primes `p ≥ q_min ≥ 3` and `e ≥ 2`, `Δ_2(q_min) = 4 * q_min + 4`, and at most `purePowerSpacingCap L U q_min e`
    pure `p^e` values (`q_min ≤ p` odd prime) lie in `[L, U]`. -/
theorem f32_odd_prime_power_spacing_cap {L U q_min e : ℕ}
    (_hq3 : 3 ≤ q_min) (he2 : 2 ≤ e) (_hLU : L ≤ U) :
    minOddPrimePowerStep q_min 2 = 4 * q_min + 4 ∧
    (((Finset.Icc q_min U).filter (fun p => Nat.Prime p ∧ p % 2 = 1 ∧ L ≤ p ^ e ∧ p ^ e ≤ U)).card ≤
      purePowerSpacingCap L U q_min e) := by
  have hstep2 : minOddPrimePowerStep q_min 2 = 4 * q_min + 4 := by
    unfold minOddPrimePowerStep
    apply Nat.sub_eq_of_eq_add
    ring
  refine ⟨hstep2, ?_⟩
  set P := (Finset.Icc q_min U).filter (fun p => Nat.Prime p ∧ p % 2 = 1 ∧ L ≤ p ^ e ∧ p ^ e ≤ U)
  set Δ := minOddPrimePowerStep q_min e
  have hΔ_pos : 0 < Δ := by
    unfold Δ minOddPrimePowerStep
    have hlt : q_min ^ e < (q_min + 2) ^ e :=
      Nat.pow_lt_pow_left (by linarith) (by linarith [he2])
    exact Nat.sub_pos_of_lt hlt
  have hdiv_sep : ∀ {p₁ p₂ : ℕ}, p₁ ∈ P → p₂ ∈ P → p₁ < p₂ →
      (p₁ ^ e - L) / Δ < (p₂ ^ e - L) / Δ := by
    intro p₁ p₂ hp₁ hp₂ hlt
    obtain ⟨hp₁_icc, _, hp₁_odd, hp₁_L, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, _, hp₂_odd, _, _⟩ := Finset.mem_filter.mp hp₂
    have hq_le : q_min ≤ p₁ := (Finset.mem_Icc.mp hp₁_icc).1
    have hp_gap2 : p₁ + 2 ≤ p₂ := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq1 | hgt1
      · exfalso
        change p₁ + 1 = p₂ at heq1
        have hm : (p₁ + 1) % 2 = 0 := by rw [Nat.add_mod, hp₁_odd]
        rw [heq1] at hm
        linarith [hm, hp₂_odd]
      · exact Nat.succ_le_of_lt hgt1
    have hΔ_le : Δ ≤ (p₁ + 2) ^ e - p₁ ^ e := pow_add_two_sub_mono hq_le e
    have hpow_le1 : p₁ ^ e ≤ (p₁ + 2) ^ e := Nat.pow_le_pow_left (by linarith) e
    have hpow_le2 : (p₁ + 2) ^ e ≤ p₂ ^ e := Nat.pow_le_pow_left hp_gap2 e
    have hp_sep : p₁ ^ e + Δ ≤ p₂ ^ e := by
      linarith [hΔ_le, hpow_le2, Nat.sub_add_cancel hpow_le1]
    have hsub_sep : (p₁ ^ e - L) + 1 * Δ ≤ p₂ ^ e - L := by
      have hs1 := Nat.sub_add_cancel hp₁_L
      have hs2 := Nat.sub_add_cancel (hp₁_L.trans (by linarith [hp_sep, hΔ_pos] : p₁ ^ e ≤ p₂ ^ e))
      linarith [hp_sep, hs1, hs2]
    have hdiv_le := Nat.div_le_div_right (c := Δ) hsub_sep
    rw [Nat.add_mul_div_right _ _ hΔ_pos] at hdiv_le
    exact Nat.lt_of_succ_le hdiv_le
  calc
    P.card ≤ (Finset.range (purePowerSpacingCap L U q_min e)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p ^ e - L) / Δ)
      · intro p hp
        obtain ⟨_, _, _, _, hp_U⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        unfold purePowerSpacingCap
        dsimp only
        rw [Finset.mem_coe, Finset.mem_range]
        have hle_div : (p ^ e - L) / Δ ≤ (U - L) / Δ :=
          Nat.div_le_div_right (Nat.sub_le_sub_right hp_U L)
        linarith [hle_div]
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
        · exact absurd heq (ne_of_lt (hdiv_sep hp₁ hp₂ hlt))
        · rfl
        · exact absurd heq.symm (ne_of_lt (hdiv_sep hp₂ hp₁ hgt))
    _ = purePowerSpacingCap L U q_min e := Finset.card_range _

end

end ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoLucasLimiters
