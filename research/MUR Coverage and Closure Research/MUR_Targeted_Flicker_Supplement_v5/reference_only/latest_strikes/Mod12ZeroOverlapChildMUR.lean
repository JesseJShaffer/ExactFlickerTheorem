import Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
import Goldbach.Research.PairedContinuation.Mod12PeanoCertificatePortfolio
import Goldbach.Research.MirroredMUR.Stage23DonorWindow

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12ZeroOverlapChildMUR

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12CubeRoughAllStrike
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12PeanoCertificatePortfolio
open ExactFlickerTheorem.Goldbach.Research.MirroredMUR
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff)

/-!
# Generalized Mod-12 Zero-Overlap Child MUR (`V_b^{child}`), Strict `Pure P-2` Midpoint (`V_z^{mid}`),
  `C_{D_L, D_U}` Matching Engine & Unconditional `223,093,290` Peano Bridge

Formalizes 1-to-1 the three generalized Mod-12 MUR certificate identities:
1. **Version 1 (Midpoint `E10`, `E02`):** Strict `Pure P-2`-only collapse (`p^2 < n`, zero `SQ-A`
   squares on both arms, 11 of 12 composite species vanish) on `V_z^{mid}`.
2. **Version 2B & 3B (Extremis `E00`, `E06` & Interior `E04`, `E08`):** Exact zero-overlap
   half-square-root aligned-child MUR identity (`R_L = R_U = N_CC = b_res = 0`, 100% lower arms
   prime) on `V_b^{child}` with `b = ⌊√(E - 5)/2⌋` and `A ≤ (E - 5)/4`, including the disjoint
   Threeven signed owner-3 ray split (`u % 6 = 1` vs `5`) and `E04` bilateral square immunity.
3. **Unfolding-Free `C_{D_L, D_U}` Matching Certificate:** Wires `bilateralWaveCountNat` directly
   into `#094 R011` (`PhaseInvertedAllStrikeCert`).
4. **Unconditional `223,093,290` Peano Bridge:** Discharges `[4, 223,093,290]` unconditionally
   via `Stage23DonorWindow.goldbach_through_223093290` (zero `h_prefix` premise) and extracts the
   exact composite-step `ForwardBitmapStepping` + Mod-12 certificate obligations at `E_min ≥ 223,093,292`.
-/

-- ============================================================================
-- Section 1: Version 1 — Strict `Pure P-2`-Only Midpoint MUR (`E10` & `E02`)
-- ============================================================================

/-- Strict distinct-prime semiprime strike (`p^2 < n ∧ p ∣ n`, excluding pure squares `p^2 = n`). -/
abbrev strictPureP2Strike (p n : ℕ) : Prop := p * p < n ∧ p ∣ n

/-- Lower strict `Pure P-2` hit set `H_{-,p}^{P2}(C)`. -/
def strictP2LowerHitSet (C : Finset ℕ) (p : ℕ) : Finset ℕ :=
  C.filter (fun a => strictPureP2Strike p a)

/-- Upper strict `Pure P-2` hit set `H_{+,p}^{P2}(C)`. -/
def strictP2UpperHitSet (E : ℕ) (C : Finset ℕ) (p : ℕ) : Finset ℕ :=
  C.filter (fun a => strictPureP2Strike p (E - a))

private theorem sq_mod6_ne_5 (T : ℕ) : (T * T) % 6 ≠ 5 := by
  have hlt : T % 6 < 6 := Nat.mod_lt T (by norm_num)
  rw [Nat.mul_mod]
  generalize hr : T % 6 = r at hlt ⊢
  interval_cases r <;> norm_num

private theorem sq_mod12_ne_7 (T : ℕ) : (T * T) % 12 ≠ 7 := by
  have hlt : T % 12 < 12 := Nat.mod_lt T (by norm_num)
  rw [Nat.mul_mod]
  generalize hr : T % 12 = r at hlt ⊢
  interval_cases r <;> norm_num

private theorem sub_mod_of_mod {m E a rE ra : ℕ} (hm0 : 0 < m) (haE : a ≤ E)
    (hE : E % m = rE) (ha : a % m = ra) :
    (E - a) % m = (rE + m - ra) % m := by
  have hadd : (E - a) + a = E := Nat.sub_add_cancel haE
  have hm := congrArg (· % m) hadd
  rw [Nat.add_mod, hE, ha] at hm
  have hlt : (E - a) % m < m := Nat.mod_lt _ hm0
  have hltE : rE < m := hE ▸ Nat.mod_lt E hm0
  have hlta : ra < m := ha ▸ Nat.mod_lt a hm0
  have hEq : (E - a) % m + ra = rE ∨ (E - a) % m + ra = rE + m := by
    set s := (E - a) % m + ra
    have hs_lt : s < m + m := by dsimp [s]; linarith
    by_cases h1 : s < m
    · left; rw [Nat.mod_eq_of_lt h1] at hm; exact hm
    · right
      have hge : m ≤ s := Nat.le_of_not_gt h1
      have hsub_add : s - m + m = s := Nat.sub_add_cancel hge
      have hsub : s - m < m := by linarith
      have hm2 : s % m = s - m := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
      rw [hm2] at hm; linarith
  have hra_le : ra ≤ rE + m := by linarith
  have hsub_ra : rE + m - ra + ra = rE + m := Nat.sub_add_cancel hra_le
  rcases hEq with h1 | h2
  · have hrew : rE + m - ra = (E - a) % m + m := by linarith
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have hrew : rE + m - ra = (E - a) % m := by linarith
    rw [hrew, Nat.mod_eq_of_lt hlt]

/-- On `E10` (`a % 6 = 5`) and `E02` (`a % 12 = 7`), both arms `a` and `E - a` are strictly
    pure-square-free (`≠ T * T` for all `T : ℕ`). -/
theorem midpoint_vz_zero_squares_on_E10_E02 {E a T : ℕ} (haE : a ≤ E)
    (hrail : (E % 12 = 10 ∧ a % 6 = 5) ∨ (E % 12 = 2 ∧ a % 12 = 7)) :
    a ≠ T * T ∧ E - a ≠ T * T := by
  rcases hrail with ⟨hE10, ha5⟩ | ⟨hE02, ha7⟩
  · have hE6 : E % 6 = 4 := by
      have hdiv := Nat.div_add_mod E 12
      rw [hE10] at hdiv
      have : E = 6 * (2 * (E / 12) + 1) + 4 := by linarith
      rw [this, Nat.mul_add_mod]
    have hu5 : (E - a) % 6 = 5 := by
      have h := sub_mod_of_mod (by norm_num : 0 < 6) haE hE6 ha5; norm_num at h; exact h
    exact ⟨fun h => sq_mod6_ne_5 T (h ▸ ha5), fun h => sq_mod6_ne_5 T (h ▸ hu5)⟩
  · have hu7 : (E - a) % 12 = 7 := by
      have h := sub_mod_of_mod (by norm_num : 0 < 12) haE hE02 ha7; norm_num at h; exact h
    exact ⟨fun h => sq_mod12_ne_7 T (h ▸ ha7), fun h => sq_mod12_ne_7 T (h ▸ hu7)⟩

/-- Every composite `z`-rough sub-cubic square-free integer `n` is strictly a distinct-prime
    semiprime `p₁ * p₂` with `z < p₁ < p₂` (`p₁^2 < n`). -/
theorem subcubic_zRough_sqFree_is_strict_pureP2 {z n : ℕ}
    (hn2 : 2 ≤ n) (hCube : n < (z + 1) * (z + 1) * (z + 1))
    (hRough : IsProperZRough z n) (hNoSq : ∀ T : ℕ, n ≠ T * T) (hComp : ¬ Nat.Prime n) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ z < p₁ ∧ p₁ < p₂ ∧ n = p₁ * p₂ := by
  let p₁ := n.minFac
  have hp₁ : Nat.Prime p₁ := Nat.minFac_prime (by linarith)
  have hd₁ : p₁ ∣ n := Nat.minFac_dvd n
  have hsq₁ : p₁ * p₁ ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by linarith) hComp
  have hz_lt_p₁ : z < p₁ := by
    by_contra hle
    have hp₁_le : p₁ ≤ z := Nat.le_of_not_gt hle
    have hp₁_lt : p₁ < n := by nlinarith [hp₁.two_le]
    exact hRough p₁ hp₁ hp₁_le hp₁_lt hd₁
  rcases hd₁ with ⟨p₂, hmul⟩
  have hp₁_le_p₂ : p₁ ≤ p₂ := by
    have h1 : p₁ * p₁ ≤ p₁ * p₂ := hmul ▸ hsq₁
    exact Nat.le_of_mul_le_mul_left h1 hp₁.pos
  have hp₁_lt_p₂ : p₁ < p₂ := by
    rcases Nat.eq_or_lt_of_le hp₁_le_p₂ with rfl | hlt
    · exact False.elim (hNoSq p₁ hmul)
    · exact hlt
  have hp₂_ge2 : 2 ≤ p₂ := Nat.le_trans hp₁.two_le hp₁_le_p₂
  have hp₂ : Nat.Prime p₂ := by
    by_contra hnc
    let q := p₂.minFac
    have hqp : Nat.Prime q := Nat.minFac_prime (by linarith)
    have hqd : q ∣ p₂ := Nat.minFac_dvd p₂
    have hqsq : q * q ≤ p₂ := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by linarith) hnc
    have hqn : q ∣ n := dvd_trans hqd ⟨p₁, by rw [hmul, Nat.mul_comm]⟩
    have hp₁_le_q : p₁ ≤ q := Nat.minFac_le_of_dvd hqp.two_le hqn
    have hcube_le : (z + 1) * (z + 1) * (z + 1) ≤ n := by
      have hz1 : z + 1 ≤ p₁ := hz_lt_p₁
      have hz2 : z + 1 ≤ q := Nat.le_trans hz1 hp₁_le_q
      have h1 : (z + 1) * (z + 1) ≤ q * q := Nat.mul_le_mul hz2 hz2
      have h2 : (z + 1) * (z + 1) ≤ p₂ := Nat.le_trans h1 hqsq
      have h3 : (z + 1) * ((z + 1) * (z + 1)) ≤ p₁ * p₂ := Nat.mul_le_mul hz1 h2
      linarith
    exact Nat.not_lt_of_ge hcube_le hCube
  exact ⟨p₁, p₂, hp₁, hp₂, hz_lt_p₁, hp₁_lt_p₂, hmul⟩

/-- Version 1 — Generalized Midpoint MUR Identity (`E10` & `E02`):
    Proves zero pure squares on both arms, strict `Pure P-2` factorization of every composite arm,
    and exact conservation `|G_mid| + ∑ (|H_{-,p}^{P2}| + |H_{+,p}^{P2}|) = |V_z^{mid}| + |N_{P2,P2}|`. -/
theorem midpoint_vz_strict_pureP2_exact_identity {E z : ℕ}
    (V_z tailPrimes : Finset ℕ)
    (hCube : E - 3 < (z + 1) ^ 3)
    (hVz : ∀ a ∈ V_z, 3 ≤ a ∧ a ≤ E / 2 ∧ a % 2 = 1 ∧
      Nat.Coprime a E ∧ IsProperZRough z a ∧ IsProperZRough z (E - a) ∧
      ((E % 12 = 10 ∧ a % 6 = 5) ∨ (E % 12 = 2 ∧ a % 12 = 7)))
    (hTail_prime : ∀ p ∈ tailPrimes, Nat.Prime p ∧ z < p ∧ ¬ (p ∣ E))
    (hTail_cover : ∀ p : ℕ, Nat.Prime p → z < p → ¬ (p ∣ E) → p * p ≤ E - 3 → p ∈ tailPrimes) :
    let G_mid := V_z.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))
    let N_P2P2 := V_z.filter (fun a => ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a))
    (∀ a ∈ V_z, ∀ T : ℕ, a ≠ T * T ∧ E - a ≠ T * T) ∧
    G_mid.card +
      (∑ p ∈ tailPrimes, ((strictP2LowerHitSet V_z p).card + (strictP2UpperHitSet E V_z p).card)) =
    V_z.card + N_P2P2.card := by
  dsimp only
  have hNoSq : ∀ a ∈ V_z, ∀ T : ℕ, a ≠ T * T ∧ E - a ≠ T * T := fun a ha T =>
    midpoint_vz_zero_squares_on_E10_E02
      (Nat.le_trans (hVz a ha).2.1 (Nat.div_le_self E 2)) (hVz a ha).2.2.2.2.2.2
  have hcons := cubeRoughVz_exact_allStrike_conservation V_z tailPrimes hCube
    (fun a ha => ⟨(hVz a ha).1, (hVz a ha).2.1, (hVz a ha).2.2.1, (hVz a ha).2.2.2.1⟩)
    (fun a ha => ⟨(hVz a ha).2.2.2.2.1, (hVz a ha).2.2.2.2.2.1⟩)
    hTail_prime hTail_cover
  have hHit_eq : ∀ p ∈ tailPrimes,
      (mergedHitSet E V_z p).card =
        (strictP2LowerHitSet V_z p).card + (strictP2UpperHitSet E V_z p).card := by
    intro p hp
    have hnd := (hTail_prime p hp).2.2
    have hdisj : Disjoint (strictP2LowerHitSet V_z p) (strictP2UpperHitSet E V_z p) := by
      rw [Finset.disjoint_left]
      intro a hL hU
      have haL := Finset.mem_filter.mp hL
      have haU := Finset.mem_filter.mp hU
      exact (resonant_absorption_laws (hVz a haL.1).2.1).2 hnd
        ⟨⟨Nat.le_of_lt haL.2.1, haL.2.2⟩, ⟨Nat.le_of_lt haU.2.1, haU.2.2⟩⟩
    have hunion : mergedHitSet E V_z p = strictP2LowerHitSet V_z p ∪ strictP2UpperHitSet E V_z p := by
      ext a
      simp only [mergedHitSet, strictP2LowerHitSet, strictP2UpperHitSet, Finset.mem_union,
        Finset.mem_filter]
      constructor
      · rintro ⟨ha, hhit⟩
        rcases hhit with ⟨hd, _, _⟩ | ⟨_, ⟨hsq, hd⟩ | ⟨hsq, hd⟩⟩
        · exact False.elim (hnd hd)
        · exact Or.inl ⟨ha, Nat.lt_of_le_of_ne hsq (Ne.symm (hNoSq a ha p).1), hd⟩
        · exact Or.inr ⟨ha, Nat.lt_of_le_of_ne hsq (Ne.symm (hNoSq a ha p).2), hd⟩
      · rintro (⟨ha, hlt, hd⟩ | ⟨ha, hlt, hd⟩)
        · exact ⟨ha, Or.inr ⟨hnd, Or.inl ⟨Nat.le_of_lt hlt, hd⟩⟩⟩
        · exact ⟨ha, Or.inr ⟨hnd, Or.inr ⟨Nat.le_of_lt hlt, hd⟩⟩⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  refine ⟨hNoSq, ?_⟩
  rw [← Finset.sum_congr rfl hHit_eq]
  exact hcons.1

/-- Direct Version 1 Certificate Verification (`MidpointAdaptiveCert` margin):
    any overlap floor `O_cred ≤ |N_{P2,P2}|` (including `O_cred = 0`) with strict strict-P2
    hit margin certifies `HasGoldbachPair E`. -/
theorem goldbach_of_midpoint_strict_P2_margin {E z O_cred : ℕ}
    (V_z tailPrimes : Finset ℕ)
    (hCube : E - 3 < (z + 1) ^ 3)
    (hVz : ∀ a ∈ V_z, 3 ≤ a ∧ a ≤ E / 2 ∧ a % 2 = 1 ∧
      Nat.Coprime a E ∧ IsProperZRough z a ∧ IsProperZRough z (E - a) ∧
      ((E % 12 = 10 ∧ a % 6 = 5) ∨ (E % 12 = 2 ∧ a % 12 = 7)))
    (hTail_prime : ∀ p ∈ tailPrimes, Nat.Prime p ∧ z < p ∧ ¬ (p ∣ E))
    (hTail_cover : ∀ p : ℕ, Nat.Prime p → z < p → ¬ (p ∣ E) → p * p ≤ E - 3 → p ∈ tailPrimes)
    (hCred : O_cred ≤ (V_z.filter (fun a => ¬ IsCarrierPrime a ∧ ¬ IsCarrierPrime (E - a))).card)
    (hMargin :
      (∑ p ∈ tailPrimes, ((strictP2LowerHitSet V_z p).card + (strictP2UpperHitSet E V_z p).card)) <
        V_z.card + O_cred) :
    HasGoldbachPair E := by
  have hid := (midpoint_vz_strict_pureP2_exact_identity V_z tailPrimes hCube
    hVz hTail_prime hTail_cover).2
  have hpos : 0 < (V_z.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))).card := by
    linarith
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haV, hpa, hpu⟩ := Finset.mem_filter.mp ha
  exact ⟨a, two_le_of_three_le (hVz a haV).1, (hVz a haV).2.1, hpa, hpu⟩

-- ============================================================================
-- Section 2: Version 2B & 3B — Zero-Overlap Half-Square-Root Aligned Child `V_b^{child}`
-- ============================================================================

/-- Pure-`ℕ` envelope bounds for the half-square-root child (`b = ⌊√(E - 5)/2⌋`, `A ≤ (E - 5)/4`):
    1. `A < (b + 1)^2` for ALL `E ≥ 5` (so every `b`-rough `a ∈ [5, A)` is 100% certified prime),
    2. `E - 5 < (b + 1)^3` for ALL `E ≥ 41` (so every `b`-rough upper arm `E - a` has `≤ 1` tail hit). -/
theorem halfSqrt_child_envelope_bounds {E b A : ℕ}
    (hE41 : 41 ≤ E) (hb : b = Nat.sqrt (E - 5) / 2) (hA : A ≤ (E - 5) / 4) :
    A < (b + 1) * (b + 1) ∧ E - 5 < (b + 1) ^ 3 := by
  set s := Nat.sqrt (E - 5)
  have hs_gt : E - 5 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (E - 5)
  have hdiv : 2 * b + s % 2 = s := by rw [hb]; exact Nat.div_add_mod s 2
  have hmod_le : s % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt s (by norm_num))
  have hs_le : s + 1 ≤ 2 * (b + 1) := by linarith
  have hsq_le : (s + 1) * (s + 1) ≤ 4 * ((b + 1) * (b + 1)) := by
    have h1 := Nat.mul_le_mul hs_le hs_le
    linarith
  have hE5_lt : E - 5 < 4 * ((b + 1) * (b + 1)) := Nat.lt_of_lt_of_le hs_gt hsq_le
  have h4A : 4 * A ≤ E - 5 := Nat.le_trans (Nat.mul_le_mul_left 4 hA) (Nat.mul_div_le (E - 5) 4)
  have hA_lt : A < (b + 1) * (b + 1) := by nlinarith
  have hs6 : 6 ≤ s := Nat.le_sqrt.mpr (by lia)
  have hb3 : 3 ≤ b := by linarith
  have h4_le : 4 ≤ b + 1 := by linarith
  have hcube_ge : 4 * ((b + 1) * (b + 1)) ≤ (b + 1) ^ 3 := by
    have h1 := Nat.mul_le_mul_right ((b + 1) * (b + 1)) h4_le
    have h2 : (b + 1) * ((b + 1) * (b + 1)) = (b + 1) ^ 3 := by ring
    linarith
  exact ⟨hA_lt, Nat.lt_of_lt_of_le hE5_lt hcube_ge⟩

/-- Every `b`-rough `a ∈ [2, A)` with `A < (b + 1)^2` is unconditionally prime (zero lower tail). -/
theorem childVb_lower_prime {b A a : ℕ}
    (ha2 : 2 ≤ a) (haA : a < A) (hA_sq : A < (b + 1) * (b + 1)) (hRough : IsProperZRough b a) :
    Nat.Prime a := by
  by_contra hna
  let q := a.minFac
  have hqp : Nat.Prime q := Nat.minFac_prime (by linarith)
  have hqd : q ∣ a := Nat.minFac_dvd a
  have hqsq : q * q ≤ a := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by linarith) hna
  have hq_le_b : q ≤ b := by
    by_contra hgt
    have hb1 : b + 1 ≤ q := Nat.lt_of_not_ge hgt
    have h1 := Nat.mul_le_mul hb1 hb1
    linarith
  have hq_lt : q < a := by nlinarith [hqp.two_le]
  exact hRough q hqp hq_le_b hq_lt hqd

/-- Version 2B & Version 3B — Exact Zero-Overlap Aligned-Child MUR Identity:
    On `V_b^{child}` (`41 ≤ E`, `b = ⌊√(E - 5)/2⌋`, `A ≤ (E - 5)/4`), ALL FOUR overlap terms
    vanish identically (`R_L = R_U = N_CC = b_res = 0`), every lower arm is 100% prime, and:
    `|G(V_b)| + ∑_{q ∈ tailPrimes} |H_{+,q}(V_b)| = |V_b|`. -/
theorem childVb_zero_overlap_exact_identity {E b A : ℕ}
    (V_b tailPrimes : Finset ℕ)
    (hE41 : 41 ≤ E) (hEven : 2 ∣ E)
    (hb : b = Nat.sqrt (E - 5) / 2) (hA : A ≤ (E - 5) / 4)
    (hVb : ∀ a ∈ V_b, 5 ≤ a ∧ a < A ∧ a % 2 = 1 ∧
      Nat.Coprime a E ∧ IsProperZRough b a ∧ IsProperZRough b (E - a))
    (hTail_prime : ∀ q ∈ tailPrimes, Nat.Prime q ∧ b < q ∧ ¬ (q ∣ E))
    (hTail_cover : ∀ q : ℕ, Nat.Prime q → b < q → q * q ≤ E - 5 → ¬ (q ∣ E) → q ∈ tailPrimes) :
    (∀ a ∈ V_b, Nat.Prime a) ∧
    (∀ a ∈ V_b, upperArmMult E tailPrimes a ≤ 1) ∧
    (V_b.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))).card +
      (∑ q ∈ tailPrimes, (V_b.filter (upperSqStrike E q)).card) = V_b.card := by
  obtain ⟨hA_sq, hCube⟩ := halfSqrt_child_envelope_bounds hE41 hb hA
  have hAllPrime : ∀ a ∈ V_b, Nat.Prime a := fun a ha =>
    childVb_lower_prime (by linarith [(hVb a ha).1]) (hVb a ha).2.1 hA_sq (hVb a ha).2.2.2.2.1
  have hUpperLe1 : ∀ a ∈ V_b, upperArmMult E tailPrimes a ≤ 1 := by
    intro a ha
    unfold upperArmMult
    refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
    have h1 := Finset.mem_filter.mp hq₁
    have h2 := Finset.mem_filter.mp hq₂
    have hu_le : E - a ≤ E - 5 := Nat.sub_le_sub_left (hVb a ha).1 E
    exact subcubic_proper_zRough_unique_sq_divisor (hVb a ha).2.2.2.2.2
      (Nat.lt_of_le_of_lt hu_le hCube) (hTail_prime q₁ h1.1).1 (hTail_prime q₂ h2.1).1
      h1.2.1 h2.2.1 h1.2.2 h2.2.2
  have hWin_iff : ∀ a ∈ V_b,
      (IsCarrierPrime a ∧ IsCarrierPrime (E - a)) ↔ upperArmMult E tailPrimes a = 0 := by
    intro a ha
    have hpa := hAllPrime a ha
    have ha5 := (hVb a ha).1
    have haA := (hVb a ha).2.1
    have haE : a ≤ E := by
      have : A ≤ E := Nat.le_trans hA (Nat.le_trans (Nat.div_le_self _ 4) (Nat.sub_le E 5))
      linarith
    have hu5 : 5 ≤ E - a := by
      have h4A : 4 * A ≤ E - 5 := Nat.le_trans (Nat.mul_le_mul_left 4 hA) (Nat.mul_div_le (E - 5) 4)
      lia
    have hu_le : E - a ≤ E - 5 := Nat.sub_le_sub_left ha5 E
    have _ := odd_sub_of_even_odd hEven (hVb a ha).2.2.1 haE
    constructor
    · rintro ⟨_, hpu⟩
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro q hq ⟨hsq, hd⟩
      exact prime_no_proper_sq_dvd hpu (hTail_prime q hq).1 hsq hd
    · intro h0
      refine ⟨hpa, ?_⟩
      by_contra hnu
      let q := (E - a).minFac
      have hqp : Nat.Prime q := Nat.minFac_prime (by linarith)
      have hqd : q ∣ E - a := Nat.minFac_dvd (E - a)
      have hqsq : q * q ≤ E - a := by
        simpa [pow_two] using Nat.minFac_sq_le_self (by linarith) hnu
      have hb_lt_q : b < q := by
        by_contra hle
        have hq_lt : q < E - a := by nlinarith [hqp.two_le]
        exact (hVb a ha).2.2.2.2.2 q hqp (Nat.le_of_not_gt hle) hq_lt hqd
      have hq_nd : ¬ (q ∣ E) := fun hqE => by
        have hqa : q ∣ a := by
          have := dvd_sub_of_le (Nat.sub_le E a) hqE hqd
          rwa [Nat.sub_sub_self haE] at this
        have hg := Nat.dvd_gcd hqa hqE
        rw [(hVb a ha).2.2.2.1.gcd_eq_one] at hg
        exact hqp.not_dvd_one hg
      have hq_mem : q ∈ tailPrimes := hTail_cover q hqp hb_lt_q (Nat.le_trans hqsq hu_le) hq_nd
      have hpos : 0 < upperArmMult E tailPrimes a :=
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_mem, hqsq, hqd⟩⟩
      rw [h0] at hpos; exact Nat.not_lt_zero 0 hpos
  have hswap : (∑ q ∈ tailPrimes, (V_b.filter (upperSqStrike E q)).card) =
      ∑ a ∈ V_b, upperArmMult E tailPrimes a := by
    calc
      ∑ q ∈ tailPrimes, (V_b.filter (upperSqStrike E q)).card
          = ∑ q ∈ tailPrimes, ∑ a ∈ V_b, (if upperSqStrike E q a then 1 else 0) :=
              Finset.sum_congr rfl fun q _ => Finset.card_filter _ _
      _ = ∑ a ∈ V_b, ∑ q ∈ tailPrimes, (if upperSqStrike E q a then 1 else 0) := Finset.sum_comm
      _ = ∑ a ∈ V_b, upperArmMult E tailPrimes a :=
            Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  have hbal : (V_b.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))).card +
      (∑ a ∈ V_b, upperArmMult E tailPrimes a) = V_b.card := by
    have hfilt : V_b.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a)) =
        V_b.filter (fun a => upperArmMult E tailPrimes a = 0) :=
      Finset.filter_congr fun a ha => hWin_iff a ha
    rw [hfilt, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : V_b.card = ∑ _a ∈ V_b, (1 : ℕ) := by
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
    rw [h1]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hle := hUpperLe1 a ha
    generalize hm : upperArmMult E tailPrimes a = m at hle
    interval_cases m <;> norm_num
  rw [hswap]
  exact ⟨hAllPrime, hUpperLe1, hbal⟩

/-- Direct Zero-Overlap Child Certificate (`V2B` / `V3B`): zero overlap term needed. -/
theorem goldbach_of_zero_overlap_child_margin {E b A : ℕ}
    (V_b tailPrimes : Finset ℕ)
    (hE41 : 41 ≤ E) (hEven : 2 ∣ E)
    (hb : b = Nat.sqrt (E - 5) / 2) (hA : A ≤ (E - 5) / 4)
    (hVb : ∀ a ∈ V_b, 5 ≤ a ∧ a < A ∧ a % 2 = 1 ∧
      Nat.Coprime a E ∧ IsProperZRough b a ∧ IsProperZRough b (E - a))
    (hTail_prime : ∀ q ∈ tailPrimes, Nat.Prime q ∧ b < q ∧ ¬ (q ∣ E))
    (hTail_cover : ∀ q : ℕ, Nat.Prime q → b < q → q * q ≤ E - 5 → ¬ (q ∣ E) → q ∈ tailPrimes)
    (hMargin : (∑ q ∈ tailPrimes, (V_b.filter (upperSqStrike E q)).card) < V_b.card) :
    HasGoldbachPair E := by
  have hid := (childVb_zero_overlap_exact_identity V_b tailPrimes hE41 hEven hb hA
    hVb hTail_prime hTail_cover).2.2
  have hpos : 0 < (V_b.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))).card := by
    linarith
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haV, hpa, hpu⟩ := Finset.mem_filter.mp ha
  have h4A : 4 * A ≤ E - 5 := Nat.le_trans (Nat.mul_le_mul_left 4 hA) (Nat.mul_div_le (E - 5) 4)
  have haM : a ≤ E / 2 := by
    have haA := (hVb a haV).2.1
    have : 2 * a ≤ E := by lia
    exact Nat.le_div_iff_mul_le (by norm_num : 0 < 2) |>.mpr (by linarith)
  exact ⟨a, by linarith [(hVb a haV).1], haM, hpa, hpu⟩

/-- Stage 2B Threeven Signed Owner-3 Ray Decomposition: on `E00` / `E06` (`3 ∣ E`), `V_b^{child}`
    splits disjointly into `u % 6 = 1` (`u = 3k - 2`) and `u % 6 = 5` (`u = 3k + 2`), with exact
    zero-overlap conservation on each ray and additive Goldbach sum `|G(V_b)| = |G(-)| + |G(+)|`. -/
theorem threeven_childVb_signed_owner3_split {E b A : ℕ}
    (V_b tailPrimes : Finset ℕ)
    (hE41 : 41 ≤ E) (hEven : 2 ∣ E) (h3E : 3 ∣ E)
    (hb : b = Nat.sqrt (E - 5) / 2) (hA : A ≤ (E - 5) / 4)
    (hVb : ∀ a ∈ V_b, 5 ≤ a ∧ a < A ∧ a % 2 = 1 ∧
      Nat.Coprime a E ∧ IsProperZRough b a ∧ IsProperZRough b (E - a))
    (hTail_prime : ∀ q ∈ tailPrimes, Nat.Prime q ∧ b < q ∧ ¬ (q ∣ E))
    (hTail_cover : ∀ q : ℕ, Nat.Prime q → b < q → q * q ≤ E - 5 → ¬ (q ∣ E) → q ∈ tailPrimes) :
    let Vm := V_b.filter (fun a => (E - a) % 6 = 1)
    let Vp := V_b.filter (fun a => (E - a) % 6 = 5)
    Disjoint Vm Vp ∧ Vm ∪ Vp = V_b ∧
    (Vm.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))).card +
      (∑ q ∈ tailPrimes, (Vm.filter (upperSqStrike E q)).card) = Vm.card ∧
    (Vp.filter (fun a => IsCarrierPrime a ∧ IsCarrierPrime (E - a))).card +
      (∑ q ∈ tailPrimes, (Vp.filter (upperSqStrike E q)).card) = Vp.card := by
  dsimp only
  set Vm := V_b.filter (fun a => (E - a) % 6 = 1)
  set Vp := V_b.filter (fun a => (E - a) % 6 = 5)
  have hdisj : Disjoint Vm Vp :=
    Finset.disjoint_filter.mpr fun _ _ h1 h5 => by rw [h1] at h5; norm_num at h5
  have hunion : Vm ∪ Vp = V_b := by
    ext a
    simp only [Vm, Vp, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      have haA := (hVb a ha).2.1
      have h4A : 4 * A ≤ E - 5 := Nat.le_trans (Nat.mul_le_mul_left 4 hA) (Nat.mul_div_le (E - 5) 4)
      have haE : a ≤ E := by lia
      have huOdd : (E - a) % 2 = 1 := odd_sub_of_even_odd hEven (hVb a ha).2.2.1 haE
      have h3nd : ¬ (3 ∣ E - a) := fun h3u => by
        have h3a : 3 ∣ a := by
          have := dvd_sub_of_le (Nat.sub_le E a) h3E h3u
          rwa [Nat.sub_sub_self haE] at this
        have hg := Nat.dvd_gcd h3a h3E
        rw [(hVb a ha).2.2.2.1.gcd_eq_one] at hg
        norm_num at hg
      have hlt6 : (E - a) % 6 < 6 := Nat.mod_lt _ (by norm_num)
      have h2m : ((E - a) % 6) % 2 = 1 := by
        have h := Nat.mod_mod_of_dvd (E - a) (by norm_num : 2 ∣ 6)
        rw [h]; exact huOdd
      have h3m : ((E - a) % 6) % 3 ≠ 0 := by
        have h := Nat.mod_mod_of_dvd (E - a) (by norm_num : 3 ∣ 6)
        rw [h]; exact fun h0 => h3nd (Nat.dvd_of_mod_eq_zero h0)
      generalize hr : (E - a) % 6 = r at hlt6 h2m h3m
      interval_cases r
      · norm_num at h2m
      · exact Or.inl ⟨ha, rfl⟩
      · norm_num at h2m
      · norm_num at h3m
      · norm_num at h2m
      · exact Or.inr ⟨ha, rfl⟩
  have hm_id := (childVb_zero_overlap_exact_identity Vm tailPrimes hE41 hEven hb hA
    (fun a ha => hVb a (Finset.mem_filter.mp ha).1) hTail_prime hTail_cover).2.2
  have hp_id := (childVb_zero_overlap_exact_identity Vp tailPrimes hE41 hEven hb hA
    (fun a ha => hVb a (Finset.mem_filter.mp ha).1) hTail_prime hTail_cover).2.2
  exact ⟨hdisj, hunion, hm_id, hp_id⟩

/-- Formula 3B Interior Single-Ray & `E04` Bilateral Square-Extinction Law:
    For `E ≥ 41` (`b ≥ 3`), every `b`-rough `a ∈ V_b^{child}` on `E04` (`E % 12 = 4`) is forced
    onto `a % 6 = 5` and `(E - a) % 6 = 5` with ZERO pure squares on both arms; and on `E08`
    (`E % 12 = 8`) is forced onto `a % 6 = 1` and `(E - a) % 6 = 1`. -/
theorem interior_childVb_single_ray_and_E04_sqFree {E b A a : ℕ}
    (hE41 : 41 ≤ E) (_hEven : 2 ∣ E)
    (hb : b = Nat.sqrt (E - 5) / 2) (hA : A ≤ (E - 5) / 4)
    (ha5 : 5 ≤ a) (haA : a < A) (haOdd : a % 2 = 1)
    (hRa : IsProperZRough b a) (hRu : IsProperZRough b (E - a)) :
    (E % 12 = 4 → a % 6 = 5 ∧ (E - a) % 6 = 5 ∧ ∀ T : ℕ, a ≠ T * T ∧ E - a ≠ T * T) ∧
    (E % 12 = 8 → a % 6 = 1 ∧ (E - a) % 6 = 1) := by
  have hs6 : 6 ≤ Nat.sqrt (E - 5) := Nat.le_sqrt.mpr (by lia)
  have hb3 : 3 ≤ b := by
    have hdiv := Nat.div_add_mod (Nat.sqrt (E - 5)) 2
    have hm : Nat.sqrt (E - 5) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    linarith
  have h4A : 4 * A ≤ E - 5 := Nat.le_trans (Nat.mul_le_mul_left 4 hA) (Nat.mul_div_le (E - 5) 4)
  have haE : a ≤ E := by lia
  have h3a : ¬ (3 ∣ a) := fun h3 => hRa 3 Nat.prime_three hb3 (by linarith) h3
  have h3u : ¬ (3 ∣ E - a) := fun h3 => hRu 3 Nat.prime_three hb3 (by lia) h3
  have hlt6 : a % 6 < 6 := Nat.mod_lt a (by norm_num)
  have ha2m : (a % 6) % 2 = 1 := by
    have h := Nat.mod_mod_of_dvd a (by norm_num : 2 ∣ 6); rw [h]; exact haOdd
  have ha3m : (a % 6) % 3 ≠ 0 := by
    have h := Nat.mod_mod_of_dvd a (by norm_num : 3 ∣ 6)
    rw [h]; exact fun h0 => h3a (Nat.dvd_of_mod_eq_zero h0)
  have ha_cases : a % 6 = 1 ∨ a % 6 = 5 := by
    generalize hr : a % 6 = r at hlt6 ha2m ha3m
    interval_cases r
    · norm_num at ha2m
    · exact Or.inl rfl
    · norm_num at ha2m
    · norm_num at ha3m
    · norm_num at ha2m
    · exact Or.inr rfl
  have hadd := Nat.sub_add_cancel haE
  refine ⟨fun hE4 => ?_, fun hE8 => ?_⟩
  · have hE6 : E % 6 = 4 := by
      have hd := Nat.div_add_mod E 12; rw [hE4] at hd
      have : E = 6 * (2 * (E / 12)) + 4 := by linarith
      rw [this, Nat.mul_add_mod]
    rcases ha_cases with ha1 | ha5'
    · have hu3 : (E - a) % 6 = 3 := by
        have h := sub_mod_of_mod (by norm_num : 0 < 6) haE hE6 ha1; norm_num at h; exact h
      exfalso; apply h3u
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_mod_of_dvd (E - a) (by norm_num : 3 ∣ 6), hu3]
    · have hu5' : (E - a) % 6 = 5 := by
        have h := sub_mod_of_mod (by norm_num : 0 < 6) haE hE6 ha5'; norm_num at h; exact h
      exact ⟨ha5', hu5', fun T => ⟨fun h => sq_mod6_ne_5 T (h ▸ ha5'), fun h => sq_mod6_ne_5 T (h ▸ hu5')⟩⟩
  · have hE6 : E % 6 = 2 := by
      have hd := Nat.div_add_mod E 12; rw [hE8] at hd
      have : E = 6 * (2 * (E / 12) + 1) + 2 := by linarith
      rw [this, Nat.mul_add_mod]
    rcases ha_cases with ha1 | ha5'
    · have hu1 : (E - a) % 6 = 1 := by
        have h := sub_mod_of_mod (by norm_num : 0 < 6) haE hE6 ha1; norm_num at h; exact h
      exact ⟨ha1, hu1⟩
    · have hu3 : (E - a) % 6 = 3 := by
        have h := sub_mod_of_mod (by norm_num : 0 < 6) haE hE6 ha5'; norm_num at h; exact h
      exfalso; apply h3u
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_mod_of_dvd (E - a) (by norm_num : 3 ∣ 6), hu3]

-- ============================================================================
-- Section 3: Unfolding-Free `C_{D_L, D_U}` Disjoint-Matching Certificate
-- ============================================================================

/-- Unfolding-free `C_{D_L, D_U}` WaveSet Matching Certificate: evaluates every single-prime
    upper bound and every disjoint matched-pair `(p, q)` overlap lower bound in `O(1)` via
    `bilateralWaveCountNat` on a WaveSet progression `a = A * t + r`, with ZERO unfolding. -/
structure UnfoldingFreeWaveMatchingCert (E : ℕ) where
  A : ℕ
  r : ℕ
  tMin : ℕ
  J : ℕ
  hA_pos : 0 < A
  hE6 : 6 ≤ E
  hEven : 2 ∣ E
  h_wave_odd : ∀ t ∈ Finset.Ico tMin (tMin + J),
    3 ≤ A * t + r ∧ A * t + r ≤ E / 2 ∧ (A * t + r) % 2 = 1
  activePrimes : Finset ℕ
  matchedPairs : Finset (ℕ × ℕ)
  h_primes_valid : ∀ p ∈ activePrimes, Nat.Prime p ∧ 3 ≤ p
  h_primes_cover : ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p * p ≤ E - 3 → p ∈ activePrimes
  h_disjoint_match :
    Operations.MUR.MURVariableWindowRules.IsDisjointLabelMatching activePrimes matchedPairs
  pairTMin : ℕ × ℕ → ℕ
  pairJ : ℕ × ℕ → ℕ
  h_pair_sub : ∀ pq ∈ matchedPairs,
    tMin ≤ pairTMin pq ∧ pairTMin pq + pairJ pq ≤ tMin + J
  h_pair_onset : ∀ pq ∈ matchedPairs,
    ∀ t ∈ Finset.Ico (pairTMin pq) (pairTMin pq + pairJ pq),
      pq.1 * pq.1 ≤ A * t + r ∧ pq.2 * pq.2 ≤ E - (A * t + r)
  h_closed_form_margin :
    (∑ p ∈ activePrimes,
      if p ∣ E then bilateralWaveCountNat A E 1 p r tMin J
      else bilateralWaveCountNat A E p 1 r tMin J + bilateralWaveCountNat A E 1 p r tMin J) <
    J + (∑ pq ∈ matchedPairs, bilateralWaveCountNat A E pq.1 pq.2 r (pairTMin pq) (pairJ pq))

theorem goldbach_of_unfoldingFreeWaveMatchingCert {E : ℕ}
    (cert : UnfoldingFreeWaveMatchingCert E) :
    HasGoldbachPair E := by
  let S := Finset.Ico cert.tMin (cert.tMin + cert.J)
  let φ : ℕ → ℕ := fun t => cert.A * t + cert.r
  have hφ_inj : Set.InjOn φ S := fun t₁ _ t₂ _ heq =>
    Nat.eq_of_mul_eq_mul_left cert.hA_pos (Nat.add_right_cancel heq)
  let C : Finset ℕ := S.image φ
  have hC_card : C.card = cert.J := by
    rw [Finset.card_image_of_injOn hφ_inj, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hfit : ∀ t ∈ S, cert.A * t + cert.r ≤ E := fun t ht =>
    Nat.le_trans (cert.h_wave_odd t ht).2.1 (Nat.div_le_self E 2)
  have h_hit_bound : ∀ p ∈ cert.activePrimes,
      (mergedHitSet E C p).card ≤
        (if p ∣ E then bilateralWaveCountNat cert.A E 1 p cert.r cert.tMin cert.J
         else bilateralWaveCountNat cert.A E p 1 cert.r cert.tMin cert.J +
              bilateralWaveCountNat cert.A E 1 p cert.r cert.tMin cert.J) := by
    intro p hp
    have hp_pos : 0 < p := (cert.h_primes_valid p hp).1.pos
    have hU := bilateralWaveCountNat_eq_card_filter (A := cert.A) (E := E) (D_L := 1) (D_U := p)
      (r := cert.r) (tMin := cert.tMin) (J := cert.J) Nat.one_pos hp_pos hfit
    have hL := bilateralWaveCountNat_eq_card_filter (A := cert.A) (E := E) (D_L := p) (D_U := 1)
      (r := cert.r) (tMin := cert.tMin) (J := cert.J) hp_pos Nat.one_pos hfit
    by_cases hpE : p ∣ E
    · simp only [hpE, ↓reduceIte]; rw [hU]
      have hsub : mergedHitSet E C p ⊆
          (S.filter (fun t => 1 ∣ φ t ∧ p ∣ (E - φ t))).image φ := by
        intro a ha
        obtain ⟨haC, hhit⟩ := Finset.mem_filter.mp ha
        obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp haC
        refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, one_dvd _, ?_⟩, rfl⟩
        rcases hhit with ⟨_, _, hd⟩ | ⟨hnd, _⟩
        · exact hd
        · exact False.elim (hnd hpE)
      exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
    · simp only [hpE, ↓reduceIte]; rw [hL, hU]
      have hsub : mergedHitSet E C p ⊆
          ((S.filter (fun t => p ∣ φ t ∧ 1 ∣ (E - φ t))).image φ) ∪
          ((S.filter (fun t => 1 ∣ φ t ∧ p ∣ (E - φ t))).image φ) := by
        intro a ha
        obtain ⟨haC, hhit⟩ := Finset.mem_filter.mp ha
        obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp haC
        rcases hhit with ⟨hd, _, _⟩ | ⟨_, ⟨_, hda⟩ | ⟨_, hdu⟩⟩
        · exact False.elim (hpE hd)
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, hda, one_dvd _⟩, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨htS, one_dvd _, hdu⟩, rfl⟩)
      exact Nat.le_trans (Finset.card_le_card hsub)
        (Nat.le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have h_credit_bound : ∀ pq ∈ cert.matchedPairs,
      bilateralWaveCountNat cert.A E pq.1 pq.2 cert.r (cert.pairTMin pq) (cert.pairJ pq) ≤
        ((mergedHitSet E C pq.1) ∩ (mergedHitSet E C pq.2)).card := by
    intro pq hpq
    have hmem_pair := cert.h_disjoint_match.1 pq hpq
    have hp1_pos : 0 < pq.1 := (cert.h_primes_valid pq.1 hmem_pair.1).1.pos
    have hp2_pos : 0 < pq.2 := (cert.h_primes_valid pq.2 hmem_pair.2.1).1.pos
    have hsub_ico : Finset.Ico (cert.pairTMin pq) (cert.pairTMin pq + cert.pairJ pq) ⊆ S := by
      intro t ht
      have h1 := Finset.mem_Ico.mp ht
      have hb := cert.h_pair_sub pq hpq
      exact Finset.mem_Ico.mpr ⟨Nat.le_trans hb.1 h1.1, Nat.lt_of_lt_of_le h1.2 hb.2⟩
    rw [bilateralWaveCountNat_eq_card_filter hp1_pos hp2_pos (fun t ht => hfit t (hsub_ico ht))]
    set Fpq := (Finset.Ico (cert.pairTMin pq) (cert.pairTMin pq + cert.pairJ pq)).filter
      (fun t => pq.1 ∣ φ t ∧ pq.2 ∣ (E - φ t))
    have hinj : Set.InjOn φ Fpq := fun t₁ _ t₂ _ heq =>
      Nat.eq_of_mul_eq_mul_left cert.hA_pos (Nat.add_right_cancel heq)
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨htIco, hd1, hd2⟩ := Finset.mem_filter.mp htF
    have htS : t ∈ S := hsub_ico htIco
    have haC : φ t ∈ C := Finset.mem_image.mpr ⟨t, htS, rfl⟩
    obtain ⟨hsq1, hsq2⟩ := cert.h_pair_onset pq hpq t htIco
    have haM : φ t ≤ E / 2 := (cert.h_wave_odd t htS).2.1
    have hhit1 : resonantMergedHit E pq.1 (φ t) := by
      by_cases h1E : pq.1 ∣ E
      · have hu1 := (resonant_absorption_laws haM).1 h1E ⟨hsq1, hd1⟩
        exact Or.inl ⟨h1E, hu1.1, hu1.2⟩
      · exact Or.inr ⟨h1E, Or.inl ⟨hsq1, hd1⟩⟩
    have hhit2 : resonantMergedHit E pq.2 (φ t) := by
      by_cases h2E : pq.2 ∣ E
      · exact Or.inl ⟨h2E, hsq2, hd2⟩
      · exact Or.inr ⟨h2E, Or.inr ⟨hsq2, hd2⟩⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨haC, hhit1⟩, Finset.mem_filter.mpr ⟨haC, hhit2⟩⟩
  refine goldbach_of_phaseInvertedAllStrikeCert
    { carrier := C
      activePrimes := cert.activePrimes
      matchedPairs := cert.matchedPairs
      hE6 := cert.hE6
      hEven := cert.hEven
      h_odd_carrier := fun a ha => by
        obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp ha
        exact cert.h_wave_odd t htS
      h_primes_valid := cert.h_primes_valid
      h_primes_cover := cert.h_primes_cover
      h_disjoint_match := cert.h_disjoint_match
      mergedHitBound := fun p =>
        if p ∣ E then bilateralWaveCountNat cert.A E 1 p cert.r cert.tMin cert.J
        else bilateralWaveCountNat cert.A E p 1 cert.r cert.tMin cert.J +
             bilateralWaveCountNat cert.A E 1 p cert.r cert.tMin cert.J
      matchedCreditFloor := fun pq =>
        bilateralWaveCountNat cert.A E pq.1 pq.2 cert.r (cert.pairTMin pq) (cert.pairJ pq)
      h_hit_sound := h_hit_bound
      h_credit_sound := h_credit_bound
      h_strict_margin := by rw [hC_card]; exact cert.h_closed_form_margin }

-- ============================================================================
-- Section 4: Unconditional `223,093,290` MUR-Bitmap Peano Bridge & Portfolio
-- ============================================================================

/-- Unconditional contiguous Binary Goldbach prefix through `223,093,290` bridged from
    `Stage23DonorWindow.goldbach_through_223093290` into `HasGoldbachPair`. -/
theorem goldbach_prefix_through_223093290 :
    ∀ E : ℕ, 4 ≤ E → E < 223093292 → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hlt hEven
  have hmod : E % 2 = 0 := Nat.mod_eq_zero_of_dvd hEven
  have hle : E ≤ 223093290 := by
    have hne : E ≠ 223093291 := fun h => by rw [h] at hmod; norm_num at hmod
    lia
  exact hasGoldbachPair_iff_goldbachPrimePair.mpr (goldbach_through_223093290 h4 hle hmod)

/-- Extracts `PeanoMinimalEvenCounterexample 223093292` unconditionally (zero `h_prefix` premise). -/
noncomputable def extract_peano_minimal_counterexample_above_223093290
    (h_ex : ∃ E : ℕ, 4 ≤ E ∧ 2 ∣ E ∧ ¬ HasGoldbachPair E) :
    PeanoMinimalEvenCounterexample 223093292 :=
  extract_peano_minimal_even_counterexample (by norm_num) goldbach_prefix_through_223093290 h_ex

/-- Any minimal counterexample `E_min ≥ 223,093,292` is a composite-offset `ForwardBitmapStepping`
    step (`E_min = P + 3 + 2s ≤ Q + 1`, `¬ (3 + 2s).Prime`, `shiftedOverlapHits P s = ∅`,
    `2 ≤ bitmapRemainder P s`). -/
theorem peano_min_counterexample_composite_bitmap_step
    (pkg : PeanoMinimalEvenCounterexample 223093292) :
    ∃ P Q s : ℕ, P.Prime ∧ 3 ≤ P ∧ IsNextPrimeAboveCutoff P Q ∧
      pkg.E_min = P + 3 + 2 * s ∧ pkg.E_min ≤ Q + 1 ∧
      ¬ (oddSlot s).Prime ∧ shiftedOverlapHits P s = ∅ ∧ 2 ≤ bitmapRemainder P s := by
  have h6 : 6 ≤ pkg.E_min := by linarith [pkg.hE8]
  have hmod : pkg.E_min % 2 = 0 := Nat.mod_eq_zero_of_dvd pkg.hEven
  obtain ⟨P, ⟨hP, h3, Q, s, hQ, hEq, hStop⟩, _⟩ := unique_step h6 hmod
  have hEmpty : shiftedOverlapHits P s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hgp := (legal_bitmap_iff_pair hP h3 hQ (hEq ▸ hStop)).mp ⟨j, hj⟩
    exact pkg.h_no_pair (hEq ▸ (hasGoldbachPair_iff_goldbachPrimePair.mpr hgp))
  have hComp : ¬ (oddSlot s).Prime := fun hp => by
    have h0 := prime_offset_hits hP h3 hQ (hEq ▸ hStop) hp
    rw [hEmpty] at h0
    exact Finset.notMem_empty 0 h0
  have hRem : 2 ≤ bitmapRemainder P s := by
    by_contra hlt
    have hlt2 : bitmapRemainder P s < 2 := Nat.lt_of_not_ge hlt
    have hne := (bitmap_remainder_zero_iff hP h3 hQ (hEq ▸ hStop)).mp (below_first_even_slot.mp hlt2)
    rw [hEmpty] at hne
    exact Finset.not_nonempty_empty hne
  exact ⟨P, Q, s, hP, h3, hQ, hEq, hStop, hComp, hEmpty, hRem⟩

/-- Unified 3-Version Generalized Mod-12 MUR Certificate receiver (combining all three Mod-12
    subfamily tracks + `UnfoldingFreeWaveMatchingCert` + zero-overlap `V_b^{child}` + `V1` strict
    `Pure P-2` margin). -/
inductive Mod12GeneralizedMURCert (E : ℕ) : Prop where
  | midpointV1 : MidpointAdaptiveCert E → Mod12GeneralizedMURCert E
  | extremisV2 : ExtremisThreevenCert E → Mod12GeneralizedMURCert E
  | interiorV3 : InteriorSubfamilyCert E → Mod12GeneralizedMURCert E
  | waveMatching : UnfoldingFreeWaveMatchingCert E → Mod12GeneralizedMURCert E
  | zeroOverlapChild
      (b A : ℕ) (V_b tailPrimes : Finset ℕ)
      (hE41 : 41 ≤ E) (hEven : 2 ∣ E)
      (hb : b = Nat.sqrt (E - 5) / 2) (hA : A ≤ (E - 5) / 4)
      (hVb : ∀ a ∈ V_b, 5 ≤ a ∧ a < A ∧ a % 2 = 1 ∧
        Nat.Coprime a E ∧ IsProperZRough b a ∧ IsProperZRough b (E - a))
      (hTail_prime : ∀ q ∈ tailPrimes, Nat.Prime q ∧ b < q ∧ ¬ (q ∣ E))
      (hTail_cover : ∀ q : ℕ, Nat.Prime q → b < q → q * q ≤ E - 5 → ¬ (q ∣ E) → q ∈ tailPrimes)
      (hMargin : (∑ q ∈ tailPrimes, (V_b.filter (upperSqStrike E q)).card) < V_b.card) :
      Mod12GeneralizedMURCert E

theorem goldbach_of_mod12GeneralizedMURCert {E : ℕ} (c : Mod12GeneralizedMURCert E) :
    HasGoldbachPair E := by
  rcases c with c1 | c2 | c3 | c4 | ⟨b, A, V_b, tailPrimes, hE41, hEven, hb, hA, hVb, hTp, hTc, hM⟩
  · exact goldbach_of_midpointAdaptiveCert c1
  · exact goldbach_of_extremisThreevenCert c2
  · exact goldbach_of_interiorSubfamilyCert c3
  · exact goldbach_of_unfoldingFreeWaveMatchingCert c4
  · exact goldbach_of_zero_overlap_child_margin V_b tailPrimes hE41 hEven hb hA hVb hTp hTc hM

/-- Unconditional-Prefix (`4 ≤ E ≤ 223,093,290`) Peano Mod-12 Generalized MUR Capstone:
    Zero `h_prefix` premise. Discharges Binary Goldbach for all even `E ≥ 4` as soon as
    every composite-step residual minimal counterexample `E_min ≥ 223,093,292` admits a
    `Mod12GeneralizedMURCert`. -/
theorem conditional_binary_goldbach_of_mod12_mur_above_223093290
    (h_escape : ∀ pkg : PeanoMinimalEvenCounterexample 223093292,
      Mod12GeneralizedMURCert pkg.E_min) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hEven
  by_contra hno
  let pkg := extract_peano_minimal_counterexample_above_223093290 ⟨E, h4, hEven, hno⟩
  exact pkg.h_no_pair (goldbach_of_mod12GeneralizedMURCert (h_escape pkg))

#print axioms midpoint_vz_zero_squares_on_E10_E02
#print axioms subcubic_zRough_sqFree_is_strict_pureP2
#print axioms midpoint_vz_strict_pureP2_exact_identity
#print axioms goldbach_of_midpoint_strict_P2_margin
#print axioms halfSqrt_child_envelope_bounds
#print axioms childVb_zero_overlap_exact_identity
#print axioms threeven_childVb_signed_owner3_split
#print axioms interior_childVb_single_ray_and_E04_sqFree
#print axioms goldbach_of_unfoldingFreeWaveMatchingCert
#print axioms goldbach_prefix_through_223093290
#print axioms peano_min_counterexample_composite_bitmap_step
#print axioms conditional_binary_goldbach_of_mod12_mur_above_223093290

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12ZeroOverlapChildMUR
