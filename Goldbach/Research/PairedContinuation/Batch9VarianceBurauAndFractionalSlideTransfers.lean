import Goldbach.Research.PairedContinuation.Batch8SparseH1SignedEnergyAndTwinTransfers
import Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor
import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch8SparseH1SignedEnergyAndTwinTransfers
  (h1_guarded_sparse_and_dense_regime3_receiver)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion
  (adjSteps maxStep quadEnergy maxStep_sq_le_quadEnergy)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor
  (anchoredTile listPairSum chordKernel tile_maxGap_exclusion tile_chord_energy_witness_floor)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (coalesceAt)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.42` — Batch 9 Pure-Discrete Transfers: Legendre Centered Two-Colour Cofactor Variance Receiver,
  Twin & Legendre Burau Coalescence / `H2` Exclusion, Jesse's Q1 Fractional-Window Zero-Reset Slide,
  Off-Diagonal Squarefree CRT Expansion & 3-Term Newton Step Energy

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):
1. **Legendre Upfront (`Batch 9 T2`):** Exact centered two-colour cofactor variance inequality
   `(a * P - G * N)^2 ≤ G * (a - G) * (a * L - N^2)` (valid even on empty/edge bands `G ∈ {0, a}`
   and `N = 0`), exact integer ceiling prime-hit floor, and direct wiring into `G2.41a`'s guarded
   `H1` sparse + dense receiver.
2. **Twin Primes & Legendre Burau Coalescence (`Batch 10 T1a/T2b` Receiver):** Exact Burau excess
   coalescence energy `X(V) = ∑ d_i (d_i - 1) = quadEnergy - span`, zero-excess full-coverage
   equivalence, exact `+2 d₁ d₂` coalescence jump under `coalesceAt`, zero-coalescence absorption
   for redundant / `J_both` double-composite hits (`ΔX = 0`), and direct Twin Prime & Legendre
   `H2` max-gap / quadratic-energy / `ℚ^3`-chord multi-witness exclusion receivers!
3. **Goldbach Back-Burner (`Q1` + `Batch 9 T1`):** Exact zero-reset fractional-window one-arm slide
   `(a + s) + (E₀ - a) = E₀ + s` holding the upper window `[E₀ - W, E₀]` frozen while sliding the
   lower window `[0, W] ↦ [s, W + s]` (covering `s = W`, i.e. `2/X ↔ (X-1)/X`), exact squarefree
   CRT off-diagonal pair-weight expansion `∏ (1 + [q ∣ t]/(q - 2)) = ∑_{d ∣ Q} [d ∣ t]/∏(q - 2)`,
   and exact 3-term signed Newton step allocation `(ΔW)^2 = ΔD·ΔW - ΔK·ΔW - ΔN·ΔW`.
-/

-- ============================================================================
-- Section 1 (Legendre Upfront): Centered Two-Colour Cofactor Variance Receiver
-- ============================================================================

private theorem card_filter_add_not' {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simpa [Finset.sum_boole] using Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

private theorem cauchy_schwarz_int {ι : Type*} (S : Finset ι) (u v : ι → ℤ) :
    (∑ i ∈ S, u i * v i) ^ 2 ≤ (∑ i ∈ S, u i ^ 2) * (∑ i ∈ S, v i ^ 2) := by
  have hnn : (0 : ℤ) ≤ ∑ i ∈ S, ∑ j ∈ S, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ S, ∑ j ∈ S, (u i * v j - u j * v i) ^ 2) =
      2 * ((∑ i ∈ S, u i ^ 2) * (∑ i ∈ S, v i ^ 2) - (∑ i ∈ S, u i * v i) ^ 2) := by
    have hinner : ∀ i ∈ S, ∑ j ∈ S, (u i * v j - u j * v i) ^ 2 =
        u i ^ 2 * (∑ j ∈ S, v j ^ 2) - 2 * (u i * v i) * (∑ j ∈ S, u j * v j) +
          v i ^ 2 * (∑ j ∈ S, u j ^ 2) := fun i _ => by
      have hpt : ∀ j ∈ S, (u i * v j - u j * v i) ^ 2 =
          u i ^ 2 * v j ^ 2 - 2 * (u i * v i) * (u j * v j) + v i ^ 2 * u j ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- **Centered Two-Colour Cofactor Variance Inequality & Exact Integer Prime-Hit Floor (`Batch 9 T2`):**
    On ANY finite cofactor band `C` with hit multiplicities `m : ℕ → ℕ`, let
    `a = C.card`, `G = (C.filter Nat.Prime).card`, `N = ∑_{k ∈ C} m k`,
    `P = ∑_{k ∈ C_pr} m k`, `L = ∑_{k ∈ C} (m k)^2`, and `D = Nat.sqrt (G * (a - G) * (a * L - N^2))`:
    1. `N ^ 2 ≤ a * L` (nonnegative variance);
    2. `((a : ℤ) * P - G * N) ^ 2 ≤ G * (a - G) * (a * L - N ^ 2)` (model-free exact `ℤ` bound,
       covering `a = 0`, `G = 0`, `G = a`, `N = 0`);
    3. `((G * N : ℕ) : ℤ) - D ≤ a * P`;
    4. Exact integer ceiling prime-hit floor: if `0 < a` and `D ≤ G * N`, then
       `(G * N - D + a - 1) / a ≤ P`! -/
theorem centered_two_colour_cofactor_variance_ineq (C : Finset ℕ) (m : ℕ → ℕ) :
    let a : ℕ := C.card
    let G : ℕ := (C.filter Nat.Prime).card
    let N : ℕ := ∑ k ∈ C, m k
    let P : ℕ := ∑ k ∈ C.filter Nat.Prime, m k
    let L : ℕ := ∑ k ∈ C, (m k) ^ 2
    let D : ℕ := Nat.sqrt (G * (a - G) * (a * L - N ^ 2))
    N ^ 2 ≤ a * L ∧
    ((a : ℤ) * (P : ℤ) - (G : ℤ) * (N : ℤ)) ^ 2 ≤ ((G * (a - G) * (a * L - N ^ 2) : ℕ) : ℤ) ∧
    ((G * N : ℕ) : ℤ) - (D : ℤ) ≤ (a : ℤ) * (P : ℤ) ∧
    (0 < a → D ≤ G * N → (G * N - D + a - 1) / a ≤ P) := by
  intro a G N P L D
  have hG_le_a : G ≤ a := Finset.card_le_card (Finset.filter_subset _ _)
  have hQ_card : (C.filter (fun k => ¬ k.Prime)).card = a - G := by
    have h := card_filter_add_not' C Nat.Prime
    change G + (C.filter (fun k => ¬ k.Prime)).card = a at h; lia
  have hN2_le : N ^ 2 ≤ a * L := by
    have hcs := cauchy_schwarz_int C (fun _ => (1 : ℤ)) (fun k => (m k : ℤ))
    have h1 : (∑ _k ∈ C, (1 : ℤ) ^ 2) = (a : ℤ) := by simp [a]
    have h2 : (∑ k ∈ C, (1 : ℤ) * (m k : ℤ)) = (N : ℤ) := by
      simp only [one_mul]; dsimp only [N]; push_cast; rfl
    have h3 : (∑ k ∈ C, (m k : ℤ) ^ 2) = (L : ℤ) := by dsimp only [L]; push_cast; rfl
    rw [h1, h2, h3] at hcs; exact_mod_cast hcs
  have hvar : ((a : ℤ) * (P : ℤ) - (G : ℤ) * (N : ℤ)) ^ 2 ≤ ((G * (a - G) * (a * L - N ^ 2) : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
    · have hC : C = ∅ := Finset.card_eq_zero.mp ha0
      subst hC; simp [a, G, N, P, L]
    · set B : ℕ := a - G
      let u : ℕ → ℤ := fun k => if k.Prime then (B : ℤ) else -(G : ℤ)
      let v : ℕ → ℤ := fun k => (a : ℤ) * (m k : ℤ) - (N : ℤ)
      have hu_sum : ∑ k ∈ C, u k = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not C Nat.Prime]
        have h1 : ∑ k ∈ C.filter Nat.Prime, u k = (G : ℤ) * (B : ℤ) := by
          have hpt : ∀ k ∈ C.filter Nat.Prime, u k = (B : ℤ) := fun k hk => by
            dsimp only [u]; simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ k ∈ C.filter (fun k => ¬ k.Prime), u k = -((B : ℤ) * (G : ℤ)) := by
          have hpt : ∀ k ∈ C.filter (fun k => ¬ k.Prime), u k = -(G : ℤ) := fun k hk => by
            dsimp only [u]; simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, hQ_card, nsmul_eq_mul]; ring
        rw [h1, h2]; ring
      have hu2 : ∑ k ∈ C, u k ^ 2 = (a : ℤ) * ((G : ℤ) * (B : ℤ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not C Nat.Prime]
        have h1 : ∑ k ∈ C.filter Nat.Prime, u k ^ 2 = (G : ℤ) * (B : ℤ) ^ 2 := by
          have hpt : ∀ k ∈ C.filter Nat.Prime, u k ^ 2 = (B : ℤ) ^ 2 := fun k hk => by
            dsimp only [u]; simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ k ∈ C.filter (fun k => ¬ k.Prime), u k ^ 2 = (B : ℤ) * (G : ℤ) ^ 2 := by
          have hpt : ∀ k ∈ C.filter (fun k => ¬ k.Prime), u k ^ 2 = (G : ℤ) ^ 2 := fun k hk => by
            dsimp only [u]; simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]; ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, hQ_card, nsmul_eq_mul]
        have hGB : (G : ℤ) + (B : ℤ) = (a : ℤ) := by dsimp only [B]; exact_mod_cast Nat.add_sub_of_le hG_le_a
        rw [h1, h2]; linear_combination (G : ℤ) * (B : ℤ) * hGB
      have hv2 : ∑ k ∈ C, v k ^ 2 = (a : ℤ) * ((a : ℤ) * (L : ℤ) - (N : ℤ) ^ 2) := by
        have hpt : ∀ k ∈ C, v k ^ 2 = (a : ℤ) ^ 2 * (m k : ℤ) ^ 2 - 2 * (a : ℤ) * (N : ℤ) * (m k : ℤ) + (N : ℤ) ^ 2 :=
          fun k _ => by dsimp only [v]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        have hL' : (∑ k ∈ C, (m k : ℤ) ^ 2) = (L : ℤ) := by dsimp only [L]; push_cast; rfl
        have hN' : (∑ k ∈ C, (m k : ℤ)) = (N : ℤ) := by dsimp only [N]; push_cast; rfl
        rw [hL', hN']; change (a : ℤ) ^ 2 * (L : ℤ) - 2 * (a : ℤ) * (N : ℤ) * (N : ℤ) + (a : ℤ) * (N : ℤ) ^ 2 = _; ring
      have huv : ∑ k ∈ C, u k * v k = (a : ℤ) * ((a : ℤ) * (P : ℤ) - (G : ℤ) * (N : ℤ)) := by
        have hpt : ∀ k ∈ C, u k * v k = (a : ℤ) * (u k * (m k : ℤ)) - (N : ℤ) * u k := fun k _ => by dsimp only [v]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu_sum, mul_zero, sub_zero]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not C Nat.Prime]
        have h1 : ∑ k ∈ C.filter Nat.Prime, u k * (m k : ℤ) = (B : ℤ) * (P : ℤ) := by
          have hpt1 : ∀ k ∈ C.filter Nat.Prime, u k * (m k : ℤ) = (B : ℤ) * (m k : ℤ) := fun k hk => by
            dsimp only [u]; simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]
          rw [Finset.sum_congr rfl hpt1, ← Finset.mul_sum]; dsimp only [P]; push_cast; rfl
        have h2 : ∑ k ∈ C.filter (fun k => ¬ k.Prime), u k * (m k : ℤ) = -(G : ℤ) * ((N : ℤ) - (P : ℤ)) := by
          have hpt2 : ∀ k ∈ C.filter (fun k => ¬ k.Prime), u k * (m k : ℤ) = -(G : ℤ) * (m k : ℤ) := fun k hk => by
            dsimp only [u]; simp only [(Finset.mem_filter.mp hk).2, ↓reduceIte]
          rw [Finset.sum_congr rfl hpt2, ← Finset.mul_sum]
          have hNP : (∑ k ∈ C.filter Nat.Prime, m k) + ∑ k ∈ C.filter (fun k => ¬ k.Prime), m k = N :=
            Finset.sum_filter_add_sum_filter_not C Nat.Prime m
          have hNPz : (P : ℤ) + ∑ k ∈ C.filter (fun k => ¬ k.Prime), (m k : ℤ) = (N : ℤ) := by
            have h2 : ∑ k ∈ C.filter (fun k => ¬ k.Prime), (m k : ℤ) =
                ((∑ k ∈ C.filter (fun k => ¬ k.Prime), m k : ℕ) : ℤ) := by rw [Nat.cast_sum]
            rw [h2]; exact_mod_cast hNP
          have hdiff : ∑ k ∈ C.filter (fun k => ¬ k.Prime), (m k : ℤ) = (N : ℤ) - (P : ℤ) := by linarith
          rw [hdiff]
        have hGB : (G : ℤ) + (B : ℤ) = (a : ℤ) := by dsimp only [B]; exact_mod_cast Nat.add_sub_of_le hG_le_a
        rw [h1, h2]; linear_combination (P : ℤ) * hGB
      have hcs := cauchy_schwarz_int C u v
      rw [huv, hu2, hv2] at hcs
      have ha2_pos : (0 : ℤ) < (a : ℤ) ^ 2 := by positivity
      have hcast : ((G * B * (a * L - N ^ 2) : ℕ) : ℤ) = (G : ℤ) * (B : ℤ) * ((a : ℤ) * (L : ℤ) - (N : ℤ) ^ 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN2_le]; push_cast; ring
      rw [hcast]
      have hfac : (a : ℤ) ^ 2 * ((a : ℤ) * (P : ℤ) - (G : ℤ) * (N : ℤ)) ^ 2 ≤
          (a : ℤ) ^ 2 * ((G : ℤ) * (B : ℤ) * ((a : ℤ) * (L : ℤ) - (N : ℤ) ^ 2)) := by
        calc (a : ℤ) ^ 2 * ((a : ℤ) * (P : ℤ) - (G : ℤ) * (N : ℤ)) ^ 2
            = ((a : ℤ) * ((a : ℤ) * (P : ℤ) - (G : ℤ) * (N : ℤ))) ^ 2 := by ring
          _ ≤ (a : ℤ) * ((G : ℤ) * (B : ℤ)) * ((a : ℤ) * ((a : ℤ) * (L : ℤ) - (N : ℤ) ^ 2)) := hcs
          _ = (a : ℤ) ^ 2 * ((G : ℤ) * (B : ℤ) * ((a : ℤ) * (L : ℤ) - (N : ℤ) ^ 2)) := by ring
      exact le_of_mul_le_mul_left hfac ha2_pos
  have hlin : ((G * N : ℕ) : ℤ) - (D : ℤ) ≤ (a : ℤ) * (P : ℤ) := by
    by_contra hlt
    have hgt : (a : ℤ) * (P : ℤ) < ((G * N : ℕ) : ℤ) - (D : ℤ) := not_le.mp hlt
    have hd_ge : (D : ℤ) + 1 ≤ (G : ℤ) * (N : ℤ) - (a : ℤ) * (P : ℤ) := by
      push_cast at hgt; linarith
    have hsq1 : ((D + 1 : ℕ) : ℤ) ^ 2 ≤ ((a : ℤ) * (P : ℤ) - (G : ℤ) * (N : ℤ)) ^ 2 := by
      have hnonneg : (0 : ℤ) ≤ (D : ℤ) + 1 := by positivity
      have h1 : ((D : ℤ) + 1) ^ 2 ≤ ((G : ℤ) * (N : ℤ) - (a : ℤ) * (P : ℤ)) ^ 2 := by nlinarith
      push_cast; linarith
    have hsqrt_lt : G * (a - G) * (a * L - N ^ 2) < (D + 1) ^ 2 := by
      rw [sq (D + 1)]; exact Nat.lt_succ_sqrt (G * (a - G) * (a * L - N ^ 2))
    have hsqrt_ltZ : ((G * (a - G) * (a * L - N ^ 2) : ℕ) : ℤ) < ((D + 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hsqrt_lt
    linarith
  refine ⟨hN2_le, hvar, hlin, fun ha_pos hDle => ?_⟩
  have hmul : G * N - D ≤ a * P := by
    have h1 : ((G * N - D : ℕ) : ℤ) ≤ (a : ℤ) * (P : ℤ) := by rw [Nat.cast_sub hDle]; exact hlin
    exact_mod_cast h1
  exact (Nat.div_le_iff_le_mul_add_pred ha_pos).mpr (by lia)

/-- **Legendre `H1` Guarded Cofactor-Band Variance Receiver (`Batch 9 T2` × `G2.41a`):**
    Wires the centered two-colour integer variance floor directly into `G2.41a`'s guarded `H1`
    sparse + dense receiver across any finite family of cofactor bands `I_dense`, `I_sparse`:
    positive variance-corrected `H1` floor unconditionally certifies a prime inside `T`! -/
theorem legendre_h1_variance_cofactor_band_floor {T : Finset ℕ} {z c B_max : ℕ}
    (E_dense : Finset (ℕ × ℕ))
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hE_sub : E_dense ⊆ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max))
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n)
    {ι : Type*} (I_d I_s : Finset ι)
    (C_d C_s : ι → Finset ℕ) (m_d m_s : ι → ℕ → ℕ)
    (hPd : (∑ i ∈ I_d, ∑ k ∈ (C_d i).filter Nat.Prime, m_d i k : ℤ) ≤
      ∑ e ∈ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ))
    (hPs : (∑ i ∈ I_s, ∑ k ∈ (C_s i).filter Nat.Prime, m_s i k : ℤ) ≤
      ∑ e ∈ (primeBand z c ×ˢ primeBand c (Nat.sqrt B_max)) \ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ)) :
    let varFloor : Finset ℕ → (ℕ → ℕ) → ℕ := fun C m =>
      let a := C.card; let G := (C.filter Nat.Prime).card
      let N := ∑ k ∈ C, m k; let L := ∑ k ∈ C, (m k) ^ 2
      let D := Nat.sqrt (G * (a - G) * (a * L - N ^ 2))
      if 0 < a ∧ D ≤ G * N then (G * N - D + a - 1) / a else 0
    let S_AB : ℤ := ∑ p ∈ primeBand z c ∪ primeBand c (Nat.sqrt B_max), ((guardedOwnerFiber T p).card : ℤ)
    let L_var : ℤ := (∑ i ∈ I_d, (varFloor (C_d i) (m_d i) : ℤ)) + ∑ i ∈ I_s, (varFloor (C_s i) (m_s i) : ℤ)
    (T.card : ℤ) - S_AB + L_var ≤ ((T.filter Nat.Prime).card : ℤ) ∧
    (0 < (T.card : ℤ) - S_AB + L_var → (T.filter Nat.Prime).Nonempty) := by
  intro varFloor S_AB L_var
  have hvf_le : ∀ (C : Finset ℕ) (m : ℕ → ℕ), (varFloor C m : ℤ) ≤ ∑ k ∈ C.filter Nat.Prime, (m k : ℤ) := fun C m => by
    dsimp only [varFloor]; split_ifs with h
    · have hle := (centered_two_colour_cofactor_variance_ineq C m).2.2.2 h.1 h.2
      exact_mod_cast hle
    · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hLd : (∑ i ∈ I_d, (varFloor (C_d i) (m_d i) : ℤ)) ≤ ∑ e ∈ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ) := by
    refine le_trans (Finset.sum_le_sum fun i _ => hvf_le (C_d i) (m_d i)) ?_
    simpa [Nat.cast_sum] using hPd
  have hLs : (∑ i ∈ I_s, (varFloor (C_s i) (m_s i) : ℤ)) ≤
      ∑ e ∈ (primeBand z c ×ˢ primeBand c (Nat.sqrt B_max)) \ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ) := by
    refine le_trans (Finset.sum_le_sum fun i _ => hvf_le (C_s i) (m_s i)) ?_
    simpa [Nat.cast_sum] using hPs
  have hH1 := (h1_guarded_sparse_and_dense_regime3_receiver E_dense hz_le hc_le hz4 hE_sub hT).2.1
    (∑ i ∈ I_d, (varFloor (C_d i) (m_d i) : ℤ)) (∑ i ∈ I_s, (varFloor (C_s i) (m_s i) : ℤ)) hLd hLs
  have hbound : (T.card : ℤ) - S_AB + L_var ≤ ((T.filter Nat.Prime).card : ℤ) := by
    dsimp only [L_var]; linarith
  exact ⟨hbound, fun hpos => Finset.card_pos.mp (by lia)⟩

-- ============================================================================
-- Section 2 (Twin Primes & Legendre Upfront): Burau Coalescence-Energy Budget
-- ============================================================================

/-- Burau excess coalescence energy `X(ds) = ∑ d_i * (d_i - 1)` (`= quadEnergy ds - ds.sum`). -/
def burauExcessEnergy (ds : List ℕ) : ℕ :=
  (ds.map (fun d => d * (d - 1))).sum

/-- Pure-`ℕ` local coalescence energy gain `2 d₁ d₂` at merge index `k`. -/
def localCoalesceEnergyGainNat : ℕ → List ℕ → ℕ
  | 0, d₁ :: d₂ :: _ => 2 * d₁ * d₂
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, _ :: rest => localCoalesceEnergyGainNat k rest

/-- **Exact Burau Excess Energy, Coverage Zero-Criterion & `+2 d₁ d₂` Coalescence Jump (`Batch 10 T1a/T2b`):**
    1. `burauExcessEnergy ds + ds.sum = quadEnergy ds`;
    2. `burauExcessEnergy ds = 0 ↔ ∀ d ∈ ds, d ≤ 1` (zero excess iff zero uncovered gaps);
    3. `(coalesceAt k ds).sum = ds.sum` (span conservation under every strike coalescence);
    4. `quadEnergy (coalesceAt k ds) = quadEnergy ds + localCoalesceEnergyGainNat k ds`;
    5. `burauExcessEnergy (coalesceAt k ds) = burauExcessEnergy ds + localCoalesceEnergyGainNat k ds`! -/
theorem burauExcessEnergy_identities_and_coalesce_jump :
    (∀ ds : List ℕ, burauExcessEnergy ds + ds.sum = quadEnergy ds) ∧
    (∀ ds : List ℕ, burauExcessEnergy ds = 0 ↔ ∀ d ∈ ds, d ≤ 1) ∧
    (∀ (k : ℕ) (ds : List ℕ), (coalesceAt k ds).sum = ds.sum) ∧
    (∀ (k : ℕ) (ds : List ℕ), quadEnergy (coalesceAt k ds) = quadEnergy ds + localCoalesceEnergyGainNat k ds) ∧
    (∀ (k : ℕ) (ds : List ℕ), burauExcessEnergy (coalesceAt k ds) = burauExcessEnergy ds + localCoalesceEnergyGainNat k ds) := by
  have hsum_eq : ∀ ds : List ℕ, burauExcessEnergy ds + ds.sum = quadEnergy ds := by
    intro ds; induction ds with
    | nil => simp [burauExcessEnergy, quadEnergy]
    | cons d rest ih =>
      simp only [burauExcessEnergy, quadEnergy, List.map_cons, List.sum_cons] at ih ⊢
      have hd : d * (d - 1) + d = d * d := by
        cases d with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      lia
  have hzero_iff : ∀ ds : List ℕ, burauExcessEnergy ds = 0 ↔ ∀ d ∈ ds, d ≤ 1 := by
    intro ds; induction ds with
    | nil => simp [burauExcessEnergy]
    | cons d rest ih =>
      simp only [burauExcessEnergy, List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
      constructor
      · intro h0
        have hd0 : d * (d - 1) = 0 := by lia
        have hr0 : (rest.map (fun d => d * (d - 1))).sum = 0 := by lia
        have hd1 : d ≤ 1 := by
          rcases Nat.mul_eq_zero.mp hd0 with rfl | hsub
          · exact Nat.zero_le 1
          · lia
        exact ⟨hd1, ih.mp hr0⟩
      · rintro ⟨hd1, hr⟩
        have hd0 : d * (d - 1) = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl <;> simp
        rw [hd0, ih.mpr hr]
  have hcoal_sum : ∀ (k : ℕ) (ds : List ℕ), (coalesceAt k ds).sum = ds.sum := by
    intro k; induction k with
    | zero =>
      intro ds; rcases ds with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
      · rfl
      · rfl
      · simp [coalesceAt, add_assoc]
    | succ k ih =>
      intro ds; rcases ds with _ | ⟨d, rest⟩
      · rfl
      · simp [coalesceAt, ih rest]
  have hcoal_quad : ∀ (k : ℕ) (ds : List ℕ),
      quadEnergy (coalesceAt k ds) = quadEnergy ds + localCoalesceEnergyGainNat k ds := by
    intro k; induction k with
    | zero =>
      intro ds; rcases ds with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
      · simp [coalesceAt, quadEnergy, localCoalesceEnergyGainNat]
      · simp [coalesceAt, quadEnergy, localCoalesceEnergyGainNat]
      · simp only [coalesceAt, quadEnergy, localCoalesceEnergyGainNat, List.map_cons, List.sum_cons]
        ring
    | succ k ih =>
      intro ds; rcases ds with _ | ⟨d, rest⟩
      · simp [coalesceAt, quadEnergy, localCoalesceEnergyGainNat]
      · simp only [coalesceAt, quadEnergy, localCoalesceEnergyGainNat, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih rest]; ring
  refine ⟨hsum_eq, hzero_iff, hcoal_sum, hcoal_quad, fun k ds => ?_⟩
  have h1 := hsum_eq (coalesceAt k ds)
  have h2 := hsum_eq ds
  have h3 := hcoal_sum k ds
  have h4 := hcoal_quad k ds
  lia

/-- **Zero-Coalescence Absorption of Redundant & `J_both` Arm-2 Hits (`Batch 10 T1a`):**
    On any twin carrier `R` partitioned into lower composites `T_minus`, upper composites `T_plus`,
    and double composites `J_both = T_minus ∩ T_plus`:
    1. `W_twin = R \ (T_minus ∪ T_plus) = (R \ T_minus) \ (T_plus \ J_both)`;
    2. Removing any already-dead subset `K ⊆ T_minus` (in particular `J_both`!) after `T_minus`
       leaves the live subset `V = R \ T_minus`, its anchored tile gap list, its `quadEnergy`,
       and its `burauExcessEnergy` **100% identically unchanged (`ΔX = 0`)**! -/
theorem twin_burau_zero_coalescence_redundant_and_jboth_absorption (R : Finset ℕ) (a b : ℕ) :
    let T_minus := R.filter (fun x => ¬ x.Prime)
    let T_plus := R.filter (fun x => ¬ (x + 2).Prime)
    let J_both := T_minus ∩ T_plus
    let W_twin := R.filter (fun x => x.Prime ∧ (x + 2).Prime)
    W_twin = (R \ T_minus) \ (T_plus \ J_both) ∧
    (R \ T_minus) \ J_both = R \ T_minus ∧
    quadEnergy (adjSteps (anchoredTile a b ((R \ T_minus) \ J_both))) =
      quadEnergy (adjSteps (anchoredTile a b (R \ T_minus))) ∧
    burauExcessEnergy (adjSteps (anchoredTile a b ((R \ T_minus) \ J_both))) =
      burauExcessEnergy (adjSteps (anchoredTile a b (R \ T_minus))) := by
  intro T_minus T_plus J_both W_twin
  have hW : W_twin = (R \ T_minus) \ (T_plus \ J_both) := by
    ext x; simp only [W_twin, T_minus, T_plus, J_both, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hJ : (R \ T_minus) \ J_both = R \ T_minus := by
    ext x; simp only [T_minus, T_plus, J_both, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  exact ⟨hW, hJ, by rw [hJ], by rw [hJ]⟩

/-- **Twin Prime & Legendre Single-Arm Burau Max-Gap, Quadratic Energy & `H2` Chord-Energy Receivers:**
    Directly lifts `H2`'s tile-level Burau max-gap (`D_R < D_S`), quadratic energy (`ℰ_R < D_S^2`),
    and quantitative `ℚ^3` chord-energy floor (`E_Φ(S) ≤ (|W| + 1) E_Φ(R)`) to ANY Twin Prime
    carrier `R_twin ⊆ (a, b)` AND ANY single-arm Legendre shell carrier `R_leg ⊆ (a, b)`! -/
theorem twin_and_legendre_burau_H2_exclusion_receivers {a b : ℕ} (hab : a < b)
    (R : Finset ℕ) (hR : ∀ r ∈ R, a < r ∧ r < b) :
    let S_twin := R.filter (fun x => ¬ x.Prime ∨ ¬ (x + 2).Prime)
    let W_twin := R.filter (fun x => x.Prime ∧ (x + 2).Prime)
    let S_leg := R.filter (fun x => ¬ x.Prime)
    let W_leg := R.filter Nat.Prime
    (maxStep (adjSteps (anchoredTile a b R)) < maxStep (adjSteps (anchoredTile a b S_twin)) ∨
      quadEnergy (adjSteps (anchoredTile a b R)) < (maxStep (adjSteps (anchoredTile a b S_twin))) ^ 2 →
      W_twin.Nonempty) ∧
    (maxStep (adjSteps (anchoredTile a b R)) < maxStep (adjSteps (anchoredTile a b S_leg)) ∨
      quadEnergy (adjSteps (anchoredTile a b R)) < (maxStep (adjSteps (anchoredTile a b S_leg))) ^ 2 →
      W_leg.Nonempty) ∧
    (∀ (Φ : ℕ → ℚ × ℚ × ℚ),
      (∀ x y z : ℕ, a ≤ x → x ≤ y → y ≤ z → z ≤ b →
        chordKernel Φ x y + chordKernel Φ y z ≤ chordKernel Φ x z) →
      listPairSum (chordKernel Φ) (anchoredTile a b S_twin) ≤
        ((W_twin.card + 1 : ℕ) : ℚ) * listPairSum (chordKernel Φ) (anchoredTile a b R) ∧
      listPairSum (chordKernel Φ) (anchoredTile a b S_leg) ≤
        ((W_leg.card + 1 : ℕ) : ℚ) * listPairSum (chordKernel Φ) (anchoredTile a b R)) := by
  intro S_twin W_twin S_leg W_leg
  have hS_twin_bd : ∀ s ∈ S_twin, a < s ∧ s < b := fun s hs => hR s (Finset.mem_filter.mp hs).1
  have hS_leg_bd : ∀ s ∈ S_leg, a < s ∧ s < b := fun s hs => hR s (Finset.mem_filter.mp hs).1
  have hdiff_twin : R \ S_twin = W_twin := by
    ext x; simp only [S_twin, W_twin, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hdiff_leg : R \ S_leg = W_leg := by
    ext x; simp only [S_leg, W_leg, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have h_energy_to_gap : ∀ (S : Finset ℕ),
      quadEnergy (adjSteps (anchoredTile a b R)) < (maxStep (adjSteps (anchoredTile a b S))) ^ 2 →
      maxStep (adjSteps (anchoredTile a b R)) < maxStep (adjSteps (anchoredTile a b S)) := fun S he => by
    have hsq := maxStep_sq_le_quadEnergy (adjSteps (anchoredTile a b R))
    by_contra hge
    have hle := Nat.le_of_not_lt hge
    have hp := Nat.pow_le_pow_left hle 2
    lia
  refine ⟨fun h => ?_, fun h => ?_, fun Φ hsub => ?_⟩
  · have hg : maxStep (adjSteps (anchoredTile a b R)) < maxStep (adjSteps (anchoredTile a b S_twin)) :=
      h.elim id (h_energy_to_gap S_twin)
    rw [← hdiff_twin]; exact tile_maxGap_exclusion hab hR hS_twin_bd hg
  · have hg : maxStep (adjSteps (anchoredTile a b R)) < maxStep (adjSteps (anchoredTile a b S_leg)) :=
      h.elim id (h_energy_to_gap S_leg)
    rw [← hdiff_leg]; exact tile_maxGap_exclusion hab hR hS_leg_bd hg
  · have ht := tile_chord_energy_witness_floor hab hsub hR hS_twin_bd
    have hl := tile_chord_energy_witness_floor hab hsub hR hS_leg_bd
    rw [hdiff_twin] at ht; rw [hdiff_leg] at hl
    exact ⟨ht, hl⟩

-- ============================================================================
-- Section 3 (Goldbach Back-Burner): Q1 Fractional Slide & Batch 9 T1 Identities
-- ============================================================================

/-- **Jesse's `Q1` Zero-Reset Fractional-Window One-Arm Slide (`2/X ↔ (E-1)/X` Generalization):**
    For any even target `E₀`, fractional width `W` (`W ≤ E₀ / 2`), and ANY slide `s : ℕ`:
    1. Holding Upper Window `[E₀ - W, E₀]` **100% frozen** (zero bitmap reset, `b ≤ E₀`) and
       pairing Lower Window `[s, W + s]` via `a' = a + s` (`a ∈ [0, W]`) hits the exact advanced
       target `a' + (E₀ - a) = E₀ + s` (at `s = W`, comparing Window 2 `[W, 2W]` to Upper Window
       `[E₀ - W, E₀]` yields `E₀ + W = ((X + 1) / X) E₀` with zero bitmap reset!);
    2. `12 ∣ s` preserves the exact Mod-12 species (`(E₀ + s) % 12 = E₀ % 12`), and `6 ∣ s`
       preserves the Mod-6 parent clock (`(E₀ + s) % 6 = E₀ % 6`);
    3. Any `PA-PA` witness `a' ∈ [s, W + s]` (`a' ≥ 2`, `a' ≤ (E₀ + s) / 2`) with `a'.Prime` and
       `((E₀ + s) - a').Prime` certifies `HasGoldbachPair (E₀ + s)`! -/
theorem fractional_window_zero_reset_one_arm_slide {E₀ W s : ℕ}
    (hW_le : W ≤ E₀ / 2) :
    (∀ a : ℕ, a ≤ W →
      (a + s) + (E₀ - a) = E₀ + s ∧
      E₀ - W ≤ E₀ - a ∧ E₀ - a ≤ E₀ ∧
      (E₀ + s) - (a + s) = E₀ - a) ∧
    (12 ∣ s → (E₀ + s) % 12 = E₀ % 12) ∧
    (6 ∣ s → (E₀ + s) % 6 = E₀ % 6) ∧
    (∀ a : ℕ, a ≤ W → 2 ≤ a + s → a + s ≤ (E₀ + s) / 2 →
      (a + s).Prime → (E₀ - a).Prime → HasGoldbachPair (E₀ + s)) := by
  have hW_E0 : W ≤ E₀ := le_trans hW_le (Nat.div_le_self E₀ 2)
  refine ⟨fun a ha => ⟨by lia, by lia, Nat.sub_le E₀ a, by lia⟩,
    fun ⟨k, hk⟩ => by rw [hk, Nat.add_mul_mod_self_left],
    fun ⟨k, hk⟩ => by rw [hk, Nat.add_mul_mod_self_left],
    fun a ha h2 hmid hpa hpb => ?_⟩
  have hsub : (E₀ + s) - (a + s) = E₀ - a := by lia
  exact ⟨a + s, h2, hmid, hpa, hsub.symm ▸ hpb⟩

private theorem prod_primes_dvd_iff {t : ℕ} :
    ∀ d : Finset ℕ, (∀ q ∈ d, q.Prime) → ((∏ q ∈ d, q) ∣ t ↔ ∀ q ∈ d, q ∣ t) := by
  intro d; induction d using Finset.cons_induction with
  | empty => intro _; simp
  | cons p s hps ih =>
    intro hpr
    have hp : p.Prime := hpr p (Finset.mem_cons_self _ _)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_cons]
    constructor
    · intro hdvd q hq
      rcases Finset.mem_cons.mp hq with rfl | hqs
      · exact dvd_trans (dvd_mul_right q _) hdvd
      · exact (ih hs).mp (dvd_trans (dvd_mul_left _ p) hdvd) q hqs
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd (hall p (Finset.mem_cons_self _ _))
        ((ih hs).mpr fun q hq => hall q (Finset.mem_cons_of_mem hq))

/-- **Exact Squarefree CRT Off-Diagonal Pair-Weight Expansion (`Batch 9 T1`):**
    For ANY finite set `S` of distinct primes and ANY integer separation `t : ℕ`:
    `∏_{q ∈ S} (1 + [q ∣ t] / (q - 2)) = ∑_{d ⊆ S} [(∏_{q ∈ d} q) ∣ t] / ∏_{q ∈ d} (q - 2)`. -/
theorem squarefree_crt_pair_weight_expansion_Q (S : Finset ℕ) (t : ℕ)
    (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, ((1 : ℚ) + if q ∣ t then 1 / ((q : ℚ) - 2) else 0)) =
      ∑ d ∈ S.powerset, if (∏ q ∈ d, q) ∣ t then 1 / (∏ q ∈ d, ((q : ℚ) - 2)) else 0 := by
  have hcomm : (∏ q ∈ S, ((1 : ℚ) + if q ∣ t then 1 / ((q : ℚ) - 2) else 0)) =
      ∏ q ∈ S, ((if q ∣ t then (1 : ℚ) / ((q : ℚ) - 2) else 0) + (1 : ℚ)) :=
    Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, Finset.prod_add (fun q : ℕ => if q ∣ t then (1 : ℚ) / ((q : ℚ) - 2) else 0)
    (fun _ : ℕ => (1 : ℚ)) S]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_sub : d ⊆ S := Finset.mem_powerset.mp hd
  have hd_pr : ∀ q ∈ d, q.Prime := fun q hq => hS q (hd_sub hq)
  simp only [Finset.prod_const_one, mul_one]
  by_cases hdiv : (∏ q ∈ d, q) ∣ t
  · simp only [hdiv, ↓reduceIte]
    have hall : ∀ q ∈ d, q ∣ t := (prod_primes_dvd_iff d hd_pr).mp hdiv
    have hpt : ∀ q ∈ d, (if q ∣ t then (1 : ℚ) / ((q : ℚ) - 2) else 0) = 1 / ((q : ℚ) - 2) :=
      fun q hq => by simp only [hall q hq, ↓reduceIte]
    rw [Finset.prod_congr rfl hpt, Finset.prod_div_distrib, Finset.prod_const_one]
  · simp only [hdiv, ↓reduceIte]
    have hnot : ¬ ∀ q ∈ d, q ∣ t := fun hall => hdiv ((prod_primes_dvd_iff d hd_pr).mpr hall)
    push Not at hnot
    obtain ⟨q₀, hq₀, hq₀_ndvd⟩ := hnot
    exact Finset.prod_eq_zero hq₀ (by simp only [hq₀_ndvd, ↓reduceIte])

/-- **Exact 3-Term Signed Newton Step Energy Allocation (`Batch 9 T1`):**
    When `W i = D i - K i - N i` across frames `i ∈ I` (donors minus squarefree `K` minus
    Newton-powered `N`), every prescribed step `h` decomposes `(ΔW)^2` without double-counting:
    `∑ (ΔW)^2 = ∑ (ΔD)(ΔW) - ∑ (ΔK)(ΔW) - ∑ (ΔN)(ΔW)`. -/
theorem newton_step_three_term_allocation_Z (I : Finset ℕ) (D K N : ℕ → ℤ) (h : ℕ) :
    let W : ℕ → ℤ := fun i => D i - K i - N i
    (∑ i ∈ I, (W (i + h) - W i) ^ 2) =
      (∑ i ∈ I, (D (i + h) - D i) * (W (i + h) - W i)) -
      (∑ i ∈ I, (K (i + h) - K i) * (W (i + h) - W i)) -
      (∑ i ∈ I, (N (i + h) - N i) * (W (i + h) - W i)) := by
  intro W
  have hpt : ∀ i ∈ I, (W (i + h) - W i) ^ 2 =
      (D (i + h) - D i) * (W (i + h) - W i) -
      (K (i + h) - K i) * (W (i + h) - W i) -
      (N (i + h) - N i) * (W (i + h) - W i) := fun i _ => by dsimp only [W]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

#print axioms centered_two_colour_cofactor_variance_ineq
#print axioms legendre_h1_variance_cofactor_band_floor
#print axioms burauExcessEnergy_identities_and_coalesce_jump
#print axioms twin_burau_zero_coalescence_redundant_and_jboth_absorption
#print axioms twin_and_legendre_burau_H2_exclusion_receivers
#print axioms fractional_window_zero_reset_one_arm_slide
#print axioms squarefree_crt_pair_weight_expansion_Q
#print axioms newton_step_three_term_allocation_Z

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers
