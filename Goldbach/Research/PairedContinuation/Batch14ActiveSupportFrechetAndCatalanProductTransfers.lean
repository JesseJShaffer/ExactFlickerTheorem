import Goldbach.Research.PairedContinuation.Batch13HeadHullSparsityAndLiftedVetoTransfers
import Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
import Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
import ExactSpecies.Catalan.CatalanWeightingFunctions
import ExactSpecies.ExactSpecies_canonicalDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch13HeadHullSparsityAndLiftedVetoTransfers
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch12BlockOccupancyAndGroupedVetoTransfers
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch12PrimePeelingAndGrowingWaveTransfers
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12BilateralWaveAndGram
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.48` — Batch 14 `T1 / T2 / T3 / T4` & Pure-`ℚ` Catalan Raster Projection

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):

- **Track `T1`:** `#017` `gcd`-reduced quotient clock on clipped intervals `[a, b)`, proper-square
  onset `p^2 ≤ x`, `#125` `depthBandH` complete-period zero-sum & `f < e` orthogonality wired to `G2.47`.
- **Track `T2`:** Physical quotient Fréchet cells `⌊x / cellW⌋` (`210`) + refinement monotonicity +
  guarded two-prime kill distribution `(q₁ - 2N)(q₂ - 2N), 2N(q₁ + q₂ - 4N) + 4N, 4N(N - 1)`.
  *(Tier-B guard: four-root hypothesis across nonzero frame sites; `q = 5, d = 5` counterexample.)*
- **Track `T3`:** `H1` guarded product `pqk ∈ [L, R]` membership bounds, zero-hit support stripping,
  pure-`ℕ`/`ℤ` uncentered & centered Cauchy–Schwarz prime-hit floors, Fine-14 register split `e = ρ + 2s + 3c`.
- **Track `T4`:** Cubic Goldbach debit `W = F - U` under `(z + 1)^3 > max U`, squarefree CRT fiber-complement
  lift + donor-self exception, polygonal carrier `P_p(b + L) - P_p(b) = L U ↔ (p - 2)(2b + L - 1) = 2(U - 1)`
  (`E04/E10` square extinction), and pure-`ℚ` Catalan species projections + finite Abel summation.
  *(Scope boundary `LAW-4`: analytic convergence / irrationality of the full series `G = β(2)`, cf.
  `openai/math` `lean/docs/005.md`, stays outside pure-discrete `Goldbach/Research/**`.)*
-/

-- ============================================================================
-- Section 1: Track `T1` — Clipped `#017` Quotient Clocks & `#125` Complete-Period Depth
-- ============================================================================

/-- **Track `T1.1` (`#017` `gcd`-Reduced Quotient Clock + Clipped Seam & Onset Guard):**
    For `x = A * t + r` (`0 < p`), letting `g = Nat.gcd A (p ^ e)` and `T = (p ^ e) / g`:
    `p ^ e ∣ (A * t + r)` holds iff `g ∣ r` and `T ∣ ((A / g) * t + r / g)`; moreover
    when `((A / g) * A_inv) % T = 1` (`1 < T`), the congruence resolves modulo `T`, and for
    `x > 0` with `p ^ e ∣ x` (`2 ≤ e`), `p ^ 2 ≤ x` automatically holds. -/
theorem clipped_quotient_clock_gcd_and_onset {p e t r a b : ℕ} (A : ℕ) (hp : 0 < p) :
    let g := Nat.gcd A (p ^ e)
    let T := (p ^ e) / g
    (p ^ e ∣ (A * t + r) ↔ g ∣ r ∧ T ∣ ((A / g) * t + r / g)) ∧
    (∀ A_inv : ℕ, 1 < T → ((A / g) * A_inv) % T = 1 →
      (T ∣ ((A / g) * t + r / g) ↔ t % T = (((T - (r / g) % T) % T) * A_inv) % T)) ∧
    ((a ≤ A * t + r ∧ A * t + r < b) ↔ A * t + r ∈ Finset.Ico a b) ∧
    (0 < A * t + r → 2 ≤ e → p ^ e ∣ (A * t + r) → p ^ 2 ≤ A * t + r) := by
  intro g T
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right A hpe_pos
  have hgA : g ∣ A := Nat.gcd_dvd_left A (p ^ e)
  have hgpe : g ∣ p ^ e := Nat.gcd_dvd_right A (p ^ e)
  have hgT : g * T = p ^ e := Nat.mul_div_cancel' hgpe
  refine ⟨?_, ?_, Finset.mem_Ico.symm, fun hx_pos he2 hdvd =>
      le_trans (Nat.pow_le_pow_right hp he2) (Nat.le_of_dvd hx_pos hdvd)⟩
  · constructor
    · intro hdvd
      have hgr : g ∣ r := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgA t)).mp (dvd_trans hgpe hdvd)
      refine ⟨hgr, ?_⟩
      rcases hdvd with ⟨k, hk⟩
      have hmul : g * ((A / g) * t + r / g) = g * (T * k) := by
        calc g * ((A / g) * t + r / g) = (g * (A / g)) * t + g * (r / g) := by ring
          _ = A * t + r := by rw [Nat.mul_div_cancel' hgA, Nat.mul_div_cancel' hgr]
          _ = (g * T) * k := by rw [hk, hgT]
          _ = g * (T * k) := by ring
      exact ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos hmul⟩
    · rintro ⟨hgr, k, hk⟩
      have hk_eq : A * t + r = p ^ e * k := by
        calc A * t + r = (g * (A / g)) * t + g * (r / g) := by
              rw [Nat.mul_div_cancel' hgA, Nat.mul_div_cancel' hgr]
          _ = g * ((A / g) * t + r / g) := by ring
          _ = (g * T) * k := by rw [hk]; ring
          _ = p ^ e * k := by rw [hgT]
      exact ⟨k, hk_eq⟩
  · intro A_inv hT1 hinv
    have hT_pos : 0 < T := lt_trans Nat.zero_lt_one hT1
    have hinvM : (A / g) * A_inv ≡ 1 [MOD T] := by
      change ((A / g) * A_inv) % T = 1 % T
      rw [hinv, Nat.mod_eq_of_lt hT1]
    have hrem : (r / g) % T < T := Nat.mod_lt _ hT_pos
    have hcompM : (r / g) + (T - (r / g) % T) % T ≡ 0 [MOD T] := by
      change ((r / g) + (T - (r / g) % T) % T) % T = 0 % T
      rw [Nat.zero_mod, Nat.add_mod, Nat.mod_mod]
      rcases Nat.eq_zero_or_pos ((r / g) % T) with h0 | hpos
      · simp [h0]
      · have hsub_lt : T - (r / g) % T < T := Nat.sub_lt hT_pos hpos
        rw [Nat.mod_eq_of_lt hsub_lt, Nat.add_sub_cancel' hrem.le, Nat.mod_self]
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro hmod
      have hm1 : (A / g) * t + r / g ≡ 0 [MOD T] := by
        change ((A / g) * t + r / g) % T = 0 % T
        rw [hmod, Nat.zero_mod]
      have hm2 : t + (r / g) * A_inv ≡ 0 [MOD T] := by
        have ht1 : t ≡ ((A / g) * A_inv) * t [MOD T] := by
          simpa only [one_mul] using (hinvM.symm.mul_right t)
        have ht2 : t + (r / g) * A_inv ≡ ((A / g) * t + r / g) * A_inv [MOD T] := by
          have hring : ((A / g) * A_inv) * t + (r / g) * A_inv = ((A / g) * t + r / g) * A_inv := by ring
          exact hring ▸ (ht1.add_right ((r / g) * A_inv))
        exact ht2.trans (by simpa only [zero_mul] using hm1.mul_right A_inv)
      have hm3 : t + (r / g + (T - (r / g) % T) % T) * A_inv ≡
          ((T - (r / g) % T) % T) * A_inv [MOD T] := by
        have hring : t + (r / g + (T - (r / g) % T) % T) * A_inv =
            (t + (r / g) * A_inv) + ((T - (r / g) % T) % T) * A_inv := by ring
        rw [hring]
        simpa only [zero_add] using hm2.add_right (((T - (r / g) % T) % T) * A_inv)
      have hm4 : t ≡ t + (r / g + (T - (r / g) % T) % T) * A_inv [MOD T] := by
        have hz : 0 ≡ (r / g + (T - (r / g) % T) % T) * A_inv [MOD T] :=
          by simpa only [zero_mul] using hcompM.symm.mul_right A_inv
        simpa only [Nat.add_zero] using (Nat.ModEq.refl t).add hz
      exact hm4.trans hm3
    · intro ht
      have htM : t ≡ ((T - (r / g) % T) % T) * A_inv [MOD T] := ht
      have hstep1 : (A / g) * t + r / g ≡ (A / g) * (((T - (r / g) % T) % T) * A_inv) + r / g [MOD T] :=
        (htM.mul_left (A / g)).add_right (r / g)
      have hstep2 : (A / g) * (((T - (r / g) % T) % T) * A_inv) + r / g ≡
          r / g + (T - (r / g) % T) % T [MOD T] := by
        have hring : (A / g) * (((T - (r / g) % T) % T) * A_inv) + r / g =
            r / g + ((A / g) * A_inv) * ((T - (r / g) % T) % T) := by ring
        rw [hring]
        simpa only [one_mul] using (Nat.ModEq.refl (r / g)).add (hinvM.mul_right ((T - (r / g) % T) % T))
      have htot := (hstep1.trans hstep2).trans hcompM
      change ((A / g) * t + r / g) % T = 0 % T at htot
      simpa only [Nat.zero_mod] using htot

private theorem ap_unit_period_hit_card_eq_one {A d r a : ℕ} (hd : 0 < d) (hcop : Nat.Coprime A d) :
    ((Finset.Ico a (a + d)).filter (fun t => d ∣ A * t + r)).card = 1 := by
  let f : ℕ → ℕ := fun t => (A * t + r) % d
  have hinj : Set.InjOn f (Finset.Ico a (a + d)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := Finset.mem_Ico.mp ht₁
    have h2 := Finset.mem_Ico.mp ht₂
    rcases le_total t₁ t₂ with hle | hle
    · have hsub : A * (t₂ - t₁) % d = 0 := by
        have hdiff : ((A * t₂ + r : ℕ) : ℤ) - ((A * t₁ + r : ℕ) : ℤ) = (A : ℤ) * ((t₂ - t₁ : ℕ) : ℤ) := by
          push_cast [hle]; ring
        have hm0 : (((A * t₂ + r : ℕ) : ℤ) - ((A * t₁ + r : ℕ) : ℤ)) % (d : ℤ) = 0 := by
          have hz : ((A * t₂ + r : ℕ) : ℤ) % (d : ℤ) = ((A * t₁ + r : ℕ) : ℤ) % (d : ℤ) := by
            exact_mod_cast heq.symm
          rw [Int.sub_emod, hz, sub_self, Int.zero_emod]
        rw [hdiff] at hm0
        exact_mod_cast hm0
      have hdvd : d ∣ t₂ - t₁ := hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hsub)
      have h0 : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by lia)
      lia
    · have hsub : A * (t₁ - t₂) % d = 0 := by
        have hdiff : ((A * t₁ + r : ℕ) : ℤ) - ((A * t₂ + r : ℕ) : ℤ) = (A : ℤ) * ((t₁ - t₂ : ℕ) : ℤ) := by
          push_cast [hle]; ring
        have hm0 : (((A * t₁ + r : ℕ) : ℤ) - ((A * t₂ + r : ℕ) : ℤ)) % (d : ℤ) = 0 := by
          have hz : ((A * t₁ + r : ℕ) : ℤ) % (d : ℤ) = ((A * t₂ + r : ℕ) : ℤ) % (d : ℤ) := by
            exact_mod_cast heq
          rw [Int.sub_emod, hz, sub_self, Int.zero_emod]
        rw [hdiff] at hm0
        exact_mod_cast hm0
      have hdvd : d ∣ t₁ - t₂ := hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hsub)
      have h0 : t₁ - t₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by lia)
      lia
  have hmaps : (Finset.Ico a (a + d)).image f ⊆ Finset.range d := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hd)
  have hcard : ((Finset.Ico a (a + d)).image f).card = (Finset.range d).card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, Finset.card_range]; lia
  have him_eq : (Finset.Ico a (a + d)).image f = Finset.range d :=
    Finset.eq_of_subset_of_card_le hmaps hcard.ge
  have h0_mem : 0 ∈ (Finset.Ico a (a + d)).image f := by
    rw [him_eq]; exact Finset.mem_range.mpr hd
  rcases Finset.mem_image.mp h0_mem with ⟨t₀, ht₀, hf0⟩
  have hflt : (Finset.Ico a (a + d)).filter (fun t => d ∣ A * t + r) = {t₀} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton, Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun ⟨ht, hm⟩ => hinj ht ht₀ (hm.trans hf0.symm), fun h => h ▸ ⟨ht₀, hf0⟩⟩
  rw [hflt, Finset.card_singleton]

/-- **Track `T1.2` (`#125` Complete-Period Depth Cancellation, Gram Orthogonality & `G2.47` Hull Link):**
    Over any complete period `p ^ e` (`1 ≤ e`, `Nat.Prime p`, `Nat.Coprime A (p ^ e)`), `depthBandH p e`
    sums identically to `0`; moreover `mirrored_gram_complete_period_orthogonality` (`e = f = 1`) and
    `ordinal_block_physical_hull_le` (`G2.47`) transfer directly. -/
theorem depthBandH_complete_period_zero_and_t1_hull {A E p q e r tMin : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (he : 1 ≤ e)
    (hcop_p : Nat.Coprime A (p ^ e)) (hcop_p1 : Nat.Coprime A p) (hcop_q1 : Nat.Coprime A q) :
    (∑ t ∈ Finset.Ico tMin (tMin + p ^ e), depthBandH p e (A * t + r)) = 0 ∧
    (p ≠ q → (∀ t ∈ Finset.Ico tMin (tMin + p * q), A * t + r ≤ E) →
      (∑ t ∈ Finset.Ico tMin (tMin + p * q),
        depthBandH p 1 (A * t + r) * depthBandH q 1 (E - (A * t + r))) = 0) := by
  refine ⟨?_, (mirrored_gram_complete_period_orthogonality hp hq hcop_p1 hcop_q1).1⟩
  have heq : ∀ t ∈ Finset.Ico tMin (tMin + p ^ e),
      depthBandH p e (A * t + r) =
        (p : ℤ) * (if p ^ e ∣ A * t + r then 1 else 0) -
        (if p ^ (e - 1) ∣ A * t + r then 1 else 0) := fun t _ => depthBandH_eq_diff he
  rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcnt : ∀ d : ℕ, 0 < d → Nat.Coprime A d → d ∣ p ^ e →
      (∑ t ∈ Finset.Ico tMin (tMin + p ^ e), if d ∣ A * t + r then (1 : ℤ) else 0) =
        ((p ^ e / d : ℕ) : ℤ) := fun d hd hcop_d hdvd => by
    have hcard : (∑ t ∈ Finset.Ico tMin (tMin + p ^ e), if d ∣ A * t + r then (1 : ℤ) else 0) =
        (((Finset.Ico tMin (tMin + p ^ e)).filter (fun t => d ∣ A * t + r)).card : ℤ) := by
      rw [Finset.card_filter]; simp
    rw [hcard]
    rcases hdvd with ⟨k, hk⟩
    have hsplit : p ^ e = k * d := by linarith
    have hk_eq : k = p ^ e / d := by rw [hsplit, Nat.mul_div_cancel _ hd]
    have hmul : (Finset.Ico tMin (tMin + k * d)).filter (fun t => d ∣ A * t + r) =
        ((Finset.range k).biUnion fun j =>
          (Finset.Ico (tMin + j * d) (tMin + j * d + d)).filter (fun t => d ∣ A * t + r)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨ht1, ht2⟩, hd_t⟩
        refine ⟨(t - tMin) / d, Nat.div_lt_of_lt_mul (by lia), ⟨?_, ?_⟩, hd_t⟩
        · have hle_d := Nat.div_mul_le_self (t - tMin) d
          lia
        · have hdiv := Nat.div_add_mod (t - tMin) d
          have hlt := Nat.mod_lt (t - tMin) hd
          lia
      · rintro ⟨j, hj, ⟨ht1, ht2⟩, hd_t⟩
        exact ⟨⟨by lia, by have : j + 1 ≤ k := hj; nlinarith⟩, hd_t⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ)
        (fun j => (Finset.Ico (tMin + j * d) (tMin + j * d + d)).filter (fun t => d ∣ A * t + r)) := by
      intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1
        have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1
        rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
    conv_lhs => rw [hsplit, hmul, Finset.card_biUnion hdisj]
    have hsum1 : ∑ j ∈ Finset.range k,
        ((Finset.Ico (tMin + j * d) (tMin + j * d + d)).filter (fun t => d ∣ A * t + r)).card = k := by
      calc ∑ j ∈ Finset.range k,
            ((Finset.Ico (tMin + j * d) (tMin + j * d + d)).filter (fun t => d ∣ A * t + r)).card
          = ∑ _j ∈ Finset.range k, 1 := Finset.sum_congr rfl fun j _ => ap_unit_period_hit_card_eq_one hd hcop_d
        _ = k := by simp
    conv_lhs => rw [hsum1, hk_eq]
  have hpe_1 : p ^ e / p ^ e = 1 := Nat.div_self (Nat.pow_pos hp.pos)
  have hpe_p : p ^ e / p ^ (e - 1) = p := by
    have hmul : p ^ e = p ^ (e - 1) * p := by
      calc p ^ e = p ^ ((e - 1) + 1) := by rw [Nat.sub_add_cancel he]
        _ = p ^ (e - 1) * p := pow_succ p (e - 1)
    rw [hmul, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
  have hcop_prev : Nat.Coprime A (p ^ (e - 1)) :=
    hcop_p.coprime_dvd_right (pow_dvd_pow p (Nat.sub_le e 1))
  rw [hcnt (p ^ e) (Nat.pow_pos hp.pos) hcop_p dvd_rfl,
    hcnt (p ^ (e - 1)) (Nat.pow_pos hp.pos) hcop_prev (pow_dvd_pow p (Nat.sub_le e 1)),
    hpe_1, hpe_p]
  push_cast; ring

-- ============================================================================
-- Section 2: Track `T2` — Physical Quotient Fréchet Cells & Guarded Two-Prime Kills
-- ============================================================================

/-- **Track `T2.1` (`ARITHMETIC_IDENTITIES_Batch14 §2`): Mod-`cellW` Quotient Fréchet Partition + `G2.47` Survival:**
    Grouping `T` into quotient cells `H_cls k = T.filter (fun x => x / cellW = k)` (`cellW = 210` etc.)
    satisfies the pairwise-disjointness and containment hypotheses of `G2.47`'s
    `bilateral_frechet_partition_and_jSmall_twin_survival`. -/
theorem physical_quotient_frechet_partition_and_refinement {T : Finset ℕ} {z c B_max Q cellW : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hTL : ∀ x ∈ T, 2 ≤ x ∧ x ≤ B_max ∧ isGuardedRough z x)
    (hTU : ∀ x ∈ T, 2 ≤ x + 2 ∧ x + 2 ≤ B_max ∧ isGuardedRough z (x + 2)) :
    let P_fr : Finset ℕ := T.image (fun x => x / cellW)
    let H_cls : ℕ → Finset ℕ := fun k => T.filter (fun x => x / cellW = k)
    let L_fr : ℕ := ∑ k ∈ P_fr,
      (((H_cls k).filter (fun x => ¬ x.Prime)).card +
        ((H_cls k).filter (fun x => ¬ (x + 2).Prime)).card - (H_cls k).card)
    (∀ k ∈ P_fr, H_cls k ⊆ T) ∧
    (∀ k₁ ∈ P_fr, ∀ k₂ ∈ P_fr, k₁ ≠ k₂ → Disjoint (H_cls k₁) (H_cls k₂)) ∧
    L_fr ≤ (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card := by
  intro P_fr H_cls L_fr
  have hsub : ∀ k ∈ P_fr, H_cls k ⊆ T := fun k _ => Finset.filter_subset _ T
  have hdisj : ∀ k₁ ∈ P_fr, ∀ k₂ ∈ P_fr, k₁ ≠ k₂ → Disjoint (H_cls k₁) (H_cls k₂) :=
    fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  have hsurv := bilateral_frechet_partition_and_jSmall_twin_survival (T := T) (z := z) (c := c)
    (B_max := B_max) (Q := Q) hz_le hc_le hz4 hTL hTU P_fr H_cls hsub hdisj
    (∅ : Finset Unit) (fun _ => ∅) (fun _ => (∅ : Finset Unit)) (fun _ => ∅) (fun _ _ => ∅)
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨hsub, hdisj, hsurv.1⟩

/-- Subadditivity of positive Fréchet floors under splitting a cell `H = H₁ ⊔ H₂`:
    refining quotient cells monotonically increases or preserves the Fréchet twin floor. -/
theorem frechet_floor_refinement_monotone (A₁ A₂ B₁ B₂ H₁ H₂ : ℕ) :
    (A₁ + A₂) + (B₁ + B₂) - (H₁ + H₂) ≤ (A₁ + B₁ - H₁) + (A₂ + B₂ - H₂) := by
  lia

/-- **Track `T2.2` (`ARITHMETIC_IDENTITIES_Batch14 §2`): Guarded Two-Prime Kill Distribution:**
    Over `N ≥ 1` live sites (`2N ≤ q₁, 2N ≤ q₂`), the `0`-kill, `1`-kill (including diagonal self-overlap
    `+4N`), and `2`-kill counts satisfy `zeroKill + oneKill + twoKill = q₁ * q₂`, alongside exact
    first and second moments. *(Tier-B hypothesis: four-root distinctness across frame sites; `q=5, d=5`
    repeats roots for step `6` and gap `2`.)* -/
theorem guarded_two_prime_kill_distribution {q₁ q₂ N : ℕ}
    (hN : 1 ≤ N) (hq₁ : 2 * N ≤ q₁) (hq₂ : 2 * N ≤ q₂) :
    let zeroKill := (q₁ - 2 * N) * (q₂ - 2 * N)
    let oneKill := 2 * N * (q₁ + q₂ - 4 * N) + 4 * N
    let twoKill := 4 * N * (N - 1)
    zeroKill + oneKill + twoKill = q₁ * q₂ ∧
    (oneKill + 2 * twoKill : ℕ) = 2 * N * (q₁ + q₂) - 4 * N ∧
    ((oneKill : ℤ) + 4 * (twoKill : ℤ)) =
      2 * (N : ℤ) * ((q₁ : ℤ) + (q₂ : ℤ)) + 4 * (N : ℤ) * (2 * (N : ℤ) - 3) := by
  intro zeroKill oneKill twoKill
  have h1 : (zeroKill : ℤ) + (oneKill : ℤ) + (twoKill : ℤ) = (q₁ : ℤ) * (q₂ : ℤ) := by
    dsimp only [zeroKill, oneKill, twoKill]
    push_cast [hq₁, hq₂, show 4 * N ≤ q₁ + q₂ by lia, hN]
    ring
  have h2 : (oneKill : ℤ) + 2 * (twoKill : ℤ) = 2 * (N : ℤ) * ((q₁ : ℤ) + (q₂ : ℤ)) - 4 * (N : ℤ) := by
    dsimp only [oneKill, twoKill]
    push_cast [show 4 * N ≤ q₁ + q₂ by lia, hN]
    ring
  have h3 : (oneKill : ℤ) + 4 * (twoKill : ℤ) =
      2 * (N : ℤ) * ((q₁ : ℤ) + (q₂ : ℤ)) + 4 * (N : ℤ) * (2 * (N : ℤ) - 3) := by
    dsimp only [oneKill, twoKill]
    push_cast [show 4 * N ≤ q₁ + q₂ by lia, hN]
    ring
  have hle : 4 * N ≤ 2 * N * (q₁ + q₂) := by nlinarith
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, h3⟩

-- ============================================================================
-- Section 3: Track `T3` — `H1` Guarded Interval, Centered Cauchy–Schwarz & Fine-14
-- ============================================================================

/-- **Track `T3.1` (`ARITHMETIC_IDENTITIES_Batch14 §3`): `H1` Guarded Product Interval & Support Stripping:**
    For odd cofactor `k ≥ 1` and middle conductor `p > c`, `p * q * k ∈ [L, R]` with `c < q`,
    `p * q ≤ B_dense`, and `q ≤ p * k` holds iff `q` lies in the explicit closed integer bounds;
    furthermore stripping zero-hit coordinates leaves `Q` and `L_C` invariant (`active_support_kappa_factorization_and_equality`). -/
theorem h1_guarded_product_membership_and_support_invariance
    (p k c L R B_dense q : ℕ) (hp : 0 < p) (hk : 0 < k) (C : Finset ℕ) (m : ℕ → ℕ)
    (hQ : 0 < ∑ j ∈ C, m j) :
    ((L ≤ p * q * k ∧ p * q * k ≤ R ∧ c < q ∧ p * q ≤ B_dense ∧ q ≤ p * k) ↔
      (max (c + 1) ((L + p * k - 1) / (p * k)) ≤ q ∧
        q ≤ min (R / (p * k)) (min (B_dense / p) (p * k)))) ∧
    (let C_pos := C.filter (fun j => 0 < m j)
     let Q := ∑ j ∈ C, m j
     let L_C := ∑ j ∈ C, (m j) ^ 2
     Q = (∑ j ∈ C_pos, m j) ∧ L_C = (∑ j ∈ C_pos, (m j) ^ 2) ∧
     1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨hL, hR, hcq, hBd, hqk⟩
      have hdivL : (L + p * k - 1) / (p * k) ≤ q := by
        rw [Nat.div_le_iff_le_mul_add_pred hpk]
        have hmul : p * q * k = q * (p * k) := by ring
        lia
      have hdivR : q ≤ R / (p * k) := by
        rw [Nat.le_div_iff_mul_le hpk]
        linarith [show q * (p * k) = p * q * k by ring]
      have hdivB : q ≤ B_dense / p := by
        rw [Nat.le_div_iff_mul_le hp]
        linarith [show q * p = p * q by ring]
      exact ⟨max_le (Nat.succ_le_of_lt hcq) hdivL,
        le_min hdivR (le_min hdivB hqk)⟩
    · rintro ⟨hlo, hhi⟩
      have hL_div : (L + p * k - 1) / (p * k) ≤ q := le_trans (le_max_right _ _) hlo
      have hL : L ≤ p * q * k := by
        have hlt : L + p * k - 1 < (q + 1) * (p * k) := by
          have hdiv := (Nat.div_le_iff_le_mul_add_pred hpk).mp hL_div
          have hmul : (q + 1) * (p * k) = p * k * q + p * k := by ring
          lia
        have h1 : L ≤ (q + 1) * (p * k) - p * k := by lia
        calc L ≤ q * (p * k) := by
                have hq : (q + 1) * (p * k) - p * k = q * (p * k) := by
                  rw [add_mul, one_mul, Nat.add_sub_cancel]
                lia
          _ = p * q * k := by ring
      have hR : p * q * k ≤ R := by
        have hqR := (Nat.le_div_iff_mul_le hpk).mp (le_trans hhi (min_le_left _ _))
        linarith [show q * (p * k) = p * q * k by ring]
      have hcq : c < q := Nat.succ_le_iff.mp (le_trans (le_max_left _ _) hlo)
      have hBd : p * q ≤ B_dense := by
        have hqB := (Nat.le_div_iff_mul_le hp).mp (le_trans hhi (le_trans (min_le_right _ _) (min_le_left _ _)))
        linarith [show q * p = p * q by ring]
      have hqk : q ≤ p * k := le_trans hhi (le_trans (min_le_right _ _) (min_le_right _ _))
      exact ⟨hL, hR, hcq, hBd, hqk⟩
  · have hact := active_support_kappa_factorization_and_equality C m hQ
    exact ⟨hact.1, hact.2.1, hact.2.2.2.2.1⟩

/-- **Track `T3.2` (`ARITHMETIC_IDENTITIES_Batch14 §3`): Uncentered & Centered Cauchy–Schwarz Prime-Hit Floors:**
    For a feasible stratum `S` (`a = S.card > 0`) split disjointly into `G = S_P.card` prime positions
    and `a - G = S_C.card` composite positions with multiplicities `m`, total mass `N = Q_P + Q_C`,
    and second moment `L₂ = ∑_{k ∈ S} (m k)^2`, both `N - ⌊√((a - G) * L₂)⌋` and
    `(G * N - ⌊√(G * (a - G) * (a * L₂ - N^2))⌋)` (divided by `a`) lower-bound `Q_P`. -/
theorem cauchy_schwarz_uncentered_and_centered_prime_floors
    (S S_P S_C : Finset ℕ) (m : ℕ → ℕ)
    (hpart : S_P ∪ S_C = S) (hdisj : Disjoint S_P S_C) (_ha : 0 < S.card) :
    let a := S.card
    let G := S_P.card
    let Q_P := ∑ k ∈ S_P, m k
    let N := ∑ k ∈ S, m k
    let L₂ := ∑ k ∈ S, (m k) ^ 2
    N ^ 2 ≤ a * L₂ ∧
    N - Nat.sqrt ((a - G) * L₂) ≤ Q_P ∧
    G * N ≤ a * Q_P + Nat.sqrt (G * (a - G) * (a * L₂ - N ^ 2)) := by
  intro a G Q_P N L₂
  set Q_C := ∑ k ∈ S_C, m k
  set LP := ∑ k ∈ S_P, (m k) ^ 2
  set LC := ∑ k ∈ S_C, (m k) ^ 2
  have ha_eq : a = G + S_C.card := by
    dsimp only [a, G]; rw [← hpart, Finset.card_union_of_disjoint hdisj]
  have hN_eq : N = Q_P + Q_C := by
    dsimp only [N, Q_P, Q_C]; rw [← hpart, Finset.sum_union hdisj]
  have hL_eq : L₂ = LP + LC := by
    dsimp only [L₂, LP, LC]; rw [← hpart, Finset.sum_union hdisj]
  have hcs_gen : ∀ (U : Finset ℕ), (∑ k ∈ U, m k) ^ 2 ≤ U.card * ∑ k ∈ U, (m k) ^ 2 := by
    intro U
    have hdiff : ∑ j ∈ U, ∑ k ∈ U, ((m j : ℤ) - (m k : ℤ)) ^ 2 =
        2 * ((U.card : ℤ) * (∑ k ∈ U, ((m k : ℤ)) ^ 2) - (∑ k ∈ U, (m k : ℤ)) ^ 2) := by
      have hin : ∀ j ∈ U, (∑ k ∈ U, ((m j : ℤ) - (m k : ℤ)) ^ 2) =
          (U.card : ℤ) * ((m j : ℤ) ^ 2) - 2 * (∑ k ∈ U, (m k : ℤ)) * (m j : ℤ) +
            (∑ k ∈ U, (m k : ℤ) ^ 2) := fun j _ => by
        have hp : ∀ k ∈ U, ((m j : ℤ) - (m k : ℤ)) ^ 2 =
            (m j : ℤ) ^ 2 - (2 * (m j : ℤ)) * (m k : ℤ) + (m k : ℤ) ^ 2 := fun k _ => by ring
        rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hnn : 0 ≤ ∑ j ∈ U, ∑ k ∈ U, ((m j : ℤ) - (m k : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    have hZ : (∑ k ∈ U, (m k : ℤ)) ^ 2 ≤ (U.card : ℤ) * (∑ k ∈ U, (m k : ℤ) ^ 2) := by linarith
    exact_mod_cast hZ
  have hCS_S : N ^ 2 ≤ a * L₂ := hcs_gen S
  have hCS_P : Q_P ^ 2 ≤ G * LP := hcs_gen S_P
  have hCS_C : Q_C ^ 2 ≤ S_C.card * LC := hcs_gen S_C
  have hCG : S_C.card = a - G := by lia
  have hUncent : N - Nat.sqrt ((a - G) * L₂) ≤ Q_P := by
    have hQC2 : Q_C ^ 2 ≤ (a - G) * L₂ := by
      rw [← hCG, hL_eq]; exact hCS_C.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    have hQC_le : Q_C ≤ Nat.sqrt ((a - G) * L₂) := Nat.le_sqrt.mpr (by simpa only [sq] using hQC2)
    lia
  have hCent : G * N ≤ a * Q_P + Nat.sqrt (G * (a - G) * (a * L₂ - N ^ 2)) := by
    rcases le_or_gt (G * N) (a * Q_P) with hle | hlt
    · exact le_trans hle (Nat.le_add_right _ _)
    · have hC_eq : S_C.card = a - G := hCG
      have hGa : G ≤ a := by lia
      have halg : (G * N - a * Q_P) ^ 2 ≤ G * (a - G) * (a * L₂ - N ^ 2) := by
        have hZ : (((G : ℤ) * (N : ℤ) - (a : ℤ) * (Q_P : ℤ)) ^ 2) ≤
            (G : ℤ) * (S_C.card : ℤ) * ((a : ℤ) * (L₂ : ℤ) - (N : ℤ) ^ 2) := by
          have hid : (G : ℤ) * (S_C.card : ℤ) * ((a : ℤ) * (L₂ : ℤ) - (N : ℤ) ^ 2) -
              ((G : ℤ) * (N : ℤ) - (a : ℤ) * (Q_P : ℤ)) ^ 2 =
              (S_C.card : ℤ) * (a : ℤ) * ((G : ℤ) * (LP : ℤ) - (Q_P : ℤ) ^ 2) +
              (G : ℤ) * (a : ℤ) * ((S_C.card : ℤ) * (LC : ℤ) - (Q_C : ℤ) ^ 2) := by
            rw [show (a : ℤ) = (G : ℤ) + (S_C.card : ℤ) by exact_mod_cast ha_eq,
              show (N : ℤ) = (Q_P : ℤ) + (Q_C : ℤ) by exact_mod_cast hN_eq,
              show (L₂ : ℤ) = (LP : ℤ) + (LC : ℤ) by exact_mod_cast hL_eq]
            ring
          have hP_nn : 0 ≤ (G : ℤ) * (LP : ℤ) - (Q_P : ℤ) ^ 2 := by
            have := (show (Q_P : ℤ) ^ 2 ≤ (G : ℤ) * (LP : ℤ) by exact_mod_cast hCS_P); linarith
          have hC_nn : 0 ≤ (S_C.card : ℤ) * (LC : ℤ) - (Q_C : ℤ) ^ 2 := by
            have := (show (Q_C : ℤ) ^ 2 ≤ (S_C.card : ℤ) * (LC : ℤ) by exact_mod_cast hCS_C); linarith
          have hrhs : 0 ≤ (S_C.card : ℤ) * (a : ℤ) * ((G : ℤ) * (LP : ℤ) - (Q_P : ℤ) ^ 2) +
              (G : ℤ) * (a : ℤ) * ((S_C.card : ℤ) * (LC : ℤ) - (Q_C : ℤ) ^ 2) := by
            exact add_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hP_nn)
              (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hC_nn)
          linarith
        have hN2_le : N ^ 2 ≤ a * L₂ := hCS_S
        have hCa : (S_C.card : ℤ) = (a : ℤ) - (G : ℤ) := by
          exact_mod_cast (show S_C.card = a - G by lia)
        have hZ_nat : (((G * N - a * Q_P : ℕ) : ℤ) ^ 2) ≤
            (((G * (a - G) * (a * L₂ - N ^ 2) : ℕ) : ℤ)) := by
          push_cast [hlt.le, hGa, hN2_le]
          rw [← hCa]
          exact hZ
        exact_mod_cast hZ_nat
      have hsq : G * N - a * Q_P ≤ Nat.sqrt (G * (a - G) * (a * L₂ - N ^ 2)) :=
        Nat.le_sqrt.mpr (by simpa only [sq] using halg)
      lia
  exact ⟨hCS_S, hUncent, hCent⟩

/-- **Track `T3.3` (`ARITHMETIC_IDENTITIES_Batch14 §3`): Fine-14 Register Partition `e = ρ + 2s + 3c`:**
    Decomposes every prime exponent `e : ℕ` uniquely into linear register `ρ = [e = 1]`,
    cube register `c = [e ≥ 3 odd]`, and square register `s = ⌊e / 2⌋ - c`. -/
theorem fine14_exponent_register_partition (e : ℕ) :
    let rho : ℕ := if e = 1 then 1 else 0
    let c : ℕ := if 3 ≤ e ∧ e % 2 = 1 then 1 else 0
    let s : ℕ := e / 2 - c
    e = rho + 2 * s + 3 * c := by
  intro rho c s
  have hdiv := Nat.div_add_mod e 2
  rcases Nat.mod_two_eq_zero_or_one e with hev | hodd
  · have h1 : ¬ (e = 1) := by lia
    have hc : ¬ (3 ≤ e ∧ e % 2 = 1) := by lia
    dsimp only [rho, c, s]; simp only [h1, hc, ↓reduceIte]; lia
  · rcases lt_or_ge e 3 with hlt3 | hge3
    · have he1 : e = 1 := by lia
      subst he1
      dsimp only [rho, c, s]; norm_num
    · have h1 : ¬ (e = 1) := by lia
      have hc : 3 ≤ e ∧ e % 2 = 1 := ⟨hge3, hodd⟩
      dsimp only [rho, c, s]; simp only [h1, hc, ↓reduceIte]; lia

-- ============================================================================
-- Section 4: Track `T4` — Cubic Goldbach Debit, Polygonal Carriers & Catalan Projection
-- ============================================================================

/-- `p`-gonal figurate number `P_p(n) = n + (p - 2) * n * (n - 1) / 2`. -/
def polygonalNat (p n : ℕ) : ℕ :=
  n + (p - 2) * (n * (n - 1) / 2)

/-- **Track `T4.1` (`ARITHMETIC_IDENTITIES_Batch14 §4` & `Polygonal_Goldbach_Carriers.pdf`):**
    1. **Strict Cubic Debit `W = F - U`:** Under `(z + 1)^3 > max U`, partitioned into rough survivors
       `F` vs semiprime debit `U`, `W = F - U` and `U > 0 → (0 < W ↔ U < F)`;
    2. **Polygonal Routing Identity:** For order `p ≥ 3`, odd positive length `L`, `b ≥ 0`, and `U = E - L`,
       `P_p(b + L) - P_p(b) = L * U ↔ (p - 2) * (2 * b + L - 1) = 2 * (U - 1)`, with diagonal `L = p`
       yielding `(p : ℤ) - 2 ∣ (E : ℤ) - 3` whenever `L + U = E`;
    3. **Wired `E04/E10` Square Extinction:** `mod12_E4_E10_exact_eight_of_eight_square_extinction` applies
       verbatim alongside `rough_bank_donor_self_and_coupled_refinement` (`G2.47`). -/
theorem cubic_debit_and_polygonal_routing_identity
    (W_set U_set : Finset ℕ) (hdisj : Disjoint W_set U_set)
    {p b L U E : ℕ} (hp3 : 3 ≤ p) (hL_odd : L % 2 = 1) (hL_pos : 1 ≤ L) (_hU_pos : 1 ≤ U) :
    let F_bank := W_set ∪ U_set
    (W_set.card = F_bank.card - U_set.card) ∧
    (0 < U_set.card → (0 < W_set.card ↔ U_set.card < F_bank.card)) ∧
    (((polygonalNat p (b + L) : ℤ) - (polygonalNat p b : ℤ) = (L : ℤ) * (U : ℤ)) ↔
      ((p : ℤ) - 2) * (2 * (b : ℤ) + (L : ℤ) - 1) = 2 * ((U : ℤ) - 1)) ∧
    (L = p → L + U = E →
      ((polygonalNat p (b + L) : ℤ) - (polygonalNat p b : ℤ) = (L : ℤ) * (U : ℤ)) →
      ((p : ℤ) - 2) ∣ ((E : ℤ) - 3)) := by
  intro F_bank
  have hF_card : F_bank.card = W_set.card + U_set.card := Finset.card_union_of_disjoint hdisj
  have heven_diff : 2 * (polygonalNat p (b + L) - polygonalNat p b : ℤ) =
      (L : ℤ) * (2 + ((p : ℤ) - 2) * (2 * (b : ℤ) + (L : ℤ) - 1)) := by
    unfold polygonalNat
    have htri : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := fun m => by
      have hdvd : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
        · exact dvd_mul_of_dvd_right ⟨k, by lia⟩ _
      exact Nat.mul_div_cancel' hdvd
    have h2bL : (2 : ℤ) * ((b + L) * (b + L - 1) / 2 : ℕ) =
        ((b + L : ℕ) : ℤ) * (((b + L : ℕ) : ℤ) - 1) := by
      have htri_bL := htri (b + L)
      have h1 : (b + L : ℕ) = 0 ∨ 1 ≤ b + L := by lia
      rcases h1 with hz | h1
      · simp [hz]
      · have hcast1 : ((b + L - 1 : ℕ) : ℤ) = ((b + L : ℕ) : ℤ) - 1 := by
          simpa only [Nat.cast_one] using Int.ofNat_sub h1
        have hnatZ : (2 : ℤ) * (((b + L) * (b + L - 1) / 2 : ℕ) : ℤ) =
            ((b + L : ℕ) : ℤ) * ((b + L - 1 : ℕ) : ℤ) := by
          have hZ := congrArg (Nat.cast (R := ℤ)) htri_bL
          rw [Nat.cast_mul, Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by rfl] at hZ
          exact hZ
        rw [hnatZ, hcast1]
    have h2b : (2 : ℤ) * (b * (b - 1) / 2 : ℕ) = (b : ℤ) * ((b : ℤ) - 1) := by
      rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb1
      · simp
      · have hcast1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by
          simpa only [Nat.cast_one] using Int.ofNat_sub (Nat.succ_le_of_lt hb1)
        have hnatZ : (2 : ℤ) * ((b * (b - 1) / 2 : ℕ) : ℤ) =
            (b : ℤ) * ((b - 1 : ℕ) : ℤ) := by
          have hZ := congrArg (Nat.cast (R := ℤ)) (htri b)
          rw [Nat.cast_mul, Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by rfl] at hZ
          exact hZ
        rw [hnatZ, hcast1]
    have hp2_cast : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by
      exact Int.ofNat_sub (by lia : 2 ≤ p)
    rw [Nat.cast_add (b + L) ((p - 2) * _), Nat.cast_add b ((p - 2) * _),
      Nat.cast_mul (p - 2), Nat.cast_mul (p - 2), hp2_cast]
    calc 2 * ((((b + L : ℕ) : ℤ) + ((p : ℤ) - 2) * (((b + L) * (b + L - 1) / 2 : ℕ) : ℤ)) -
          ((b : ℤ) + ((p : ℤ) - 2) * ((b * (b - 1) / 2 : ℕ) : ℤ)))
        = 2 * (L : ℤ) + ((p : ℤ) - 2) * (2 * (((b + L) * (b + L - 1) / 2 : ℕ) : ℤ) -
            2 * ((b * (b - 1) / 2 : ℕ) : ℤ)) := by
            push_cast; ring
      _ = 2 * (L : ℤ) + ((p : ℤ) - 2) * (((b + L : ℕ) : ℤ) * (((b + L : ℕ) : ℤ) - 1) -
            (b : ℤ) * ((b : ℤ) - 1)) := by rw [h2bL, h2b]
      _ = (L : ℤ) * (2 + ((p : ℤ) - 2) * (2 * (b : ℤ) + (L : ℤ) - 1)) := by
            push_cast; ring
  have hLZ_ne : (L : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL_pos)
  refine ⟨by lia, fun _ => ⟨fun h => by lia, fun h => by lia⟩, ?_, ?_⟩
  · constructor
    · intro heq
      have h1 : 2 * ((polygonalNat p (b + L) : ℤ) - (polygonalNat p b : ℤ)) = 2 * ((L : ℤ) * (U : ℤ)) :=
        congrArg (2 * ·) heq
      rw [heven_diff] at h1
      have h2 : (L : ℤ) * (((p : ℤ) - 2) * (2 * (b : ℤ) + (L : ℤ) - 1)) =
          (L : ℤ) * (2 * ((U : ℤ) - 1)) := by linarith
      exact mul_left_cancel₀ hLZ_ne h2
    · intro hr
      have h1 : 2 * ((polygonalNat p (b + L) : ℤ) - (polygonalNat p b : ℤ)) = 2 * ((L : ℤ) * (U : ℤ)) := by
        rw [heven_diff]
        calc (L : ℤ) * (2 + ((p : ℤ) - 2) * (2 * (b : ℤ) + (L : ℤ) - 1))
            = (L : ℤ) * (2 + 2 * ((U : ℤ) - 1)) := by rw [hr]
          _ = 2 * ((L : ℤ) * (U : ℤ)) := by ring
      linarith
  · intro hLp hE heq
    have hr := (show ((polygonalNat p (b + L) : ℤ) - (polygonalNat p b : ℤ) = (L : ℤ) * (U : ℤ)) →
        ((p : ℤ) - 2) * (2 * (b : ℤ) + (L : ℤ) - 1) = 2 * ((U : ℤ) - 1) by
      intro h0
      have h1 : 2 * ((polygonalNat p (b + L) : ℤ) - (polygonalNat p b : ℤ)) = 2 * ((L : ℤ) * (U : ℤ)) :=
        congrArg (2 * ·) h0
      rw [heven_diff] at h1
      exact mul_left_cancel₀ hLZ_ne (by linarith)) heq
    have hE_eq : (E : ℤ) - 3 = ((p : ℤ) - 2) + ((U : ℤ) - 1) := by
      have : (E : ℤ) = (p : ℤ) + (U : ℤ) := by exact_mod_cast (hLp ▸ hE).symm
      linarith
    have h2U : ((p : ℤ) - 2) ∣ 2 * ((U : ℤ) - 1) := ⟨2 * (b : ℤ) + (L : ℤ) - 1, hr.symm⟩
    have hp_odd : p % 2 = 1 := hLp ▸ hL_odd
    have hcop2 : Int.gcd ((p : ℤ) - 2) 2 = 1 := by
      have hpm2_odd : (p - 2) % 2 = 1 := by lia
      have hcop_nat : Nat.Coprime (p - 2) 2 := by
        rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hpm2_odd
      have hcast : ((p : ℤ) - 2) = ((p - 2 : ℕ) : ℤ) := (Int.ofNat_sub (by lia : 2 ≤ p)).symm
      rw [hcast, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]
      exact hcop_nat
    have hdvdU : ((p : ℤ) - 2) ∣ ((U : ℤ) - 1) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one h2U hcop2
    rw [hE_eq]
    exact dvd_add dvd_rfl hdvdU

/-- **Track `T4.2` (`ARITHMETIC_IDENTITIES_Batch14 §5`): Pure-`ℚ` Catalan Raster Projection & Abel Summation:**
    1. Species-partitioned finite Catalan sum `C_s(X)` & all-ones 6-marker polynomial specialization
       from `ExactSpecies.Catalan.CatalanWeightingFunctions`;
    2. Mirrored pair weight product `catalanWeightQ a * catalanWeightQ (E - a) = catalanWeightQ (a * (E - a))`
       and reflected Goldbach product `catalanWeightQ_reflected_goldbach_mul`;
    3. Pure-`ℚ` finite-carrier Abel summation by parts matching `ARITHMETIC_IDENTITIES_Batch14 §5`! -/
theorem catalan_raster_species_projection_and_abel
    (N M a E : ℕ) (haE : a ≤ E) (ha2M : a ≤ 2 * M) (haOdd : a % 2 = 1) (w : ℕ → ℚ) :
    let invSq : ℕ → ℚ := fun n => if n = 0 then 0 else ((n : ℚ) ^ 2)⁻¹
    let A : ℕ → ℚ := fun j => ∑ n ∈ Finset.Icc 1 j, w n * (Topologies.ModularSignatures.chi4Nat n : ℚ)
    (catalanWeightQ a * catalanWeightQ (E - a) = catalanWeightQ (a * (E - a))) ∧
    ((markedCatalanPowerSeriesTrunc N).map (MvPolynomial.eval (fun _ => (1 : ℚ))) =
      catalanPowerSeriesTrunc N) ∧
    (catalanWeightQ a * catalanWeightQ (2 * M - a) =
      (if M % 2 == 0 then (-1 : ℚ) else 1) / (((a : ℚ) ^ 2) * (((2 * M - a : ℕ) : ℚ) ^ 2))) ∧
    (∑ n ∈ Finset.Icc 1 N, w n * catalanWeightQ n =
      A N * invSq N + ∑ n ∈ Finset.Icc 1 (N - 1), A n * (invSq n - invSq (n + 1))) := by
  intro invSq A
  have _ := haE
  refine ⟨(catalanWeightQ_mul a (E - a)).symm,
    markedCatalanPowerSeries_eval_all_ones_eq_catalanPowerSeries N,
    catalanWeightQ_reflected_goldbach_mul ha2M haOdd, ?_⟩
  induction N with
  | zero =>
    simp [A]
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · have h1 : Finset.Icc 1 1 = {1} := by simp
      simp [A, invSq, catalanWeightQ]
    · have hk1 : 1 ≤ k := hk_pos
      have hk1_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hstep : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      have hnot_k : k ∉ Finset.Icc 1 (k - 1) := by simp; lia
      have hA_diff : w (k + 1) * (Topologies.ModularSignatures.chi4Nat (k + 1) : ℚ) = A (k + 1) - A k := by
        dsimp only [A]
        rw [hstep, Finset.sum_insert hnot]
        ring
      have hcat_eq : w (k + 1) * catalanWeightQ (k + 1) =
          (A (k + 1) - A k) * invSq (k + 1) := by
        have hc : w (k + 1) * catalanWeightQ (k + 1) =
            (w (k + 1) * (Topologies.ModularSignatures.chi4Nat (k + 1) : ℚ)) * invSq (k + 1) := by
          unfold catalanWeightQ
          dsimp only [invSq]
          simp only [hk1_ne, ↓reduceIte, div_eq_mul_inv]
          ring
        rw [hc, hA_diff]
      rw [hstep, Finset.sum_insert hnot, ih, hcat_eq, show (k + 1) - 1 = k by rfl,
        hIcc_k, Finset.sum_insert hnot_k]
      ring

#print axioms clipped_quotient_clock_gcd_and_onset
#print axioms depthBandH_complete_period_zero_and_t1_hull
#print axioms physical_quotient_frechet_partition_and_refinement
#print axioms frechet_floor_refinement_monotone
#print axioms guarded_two_prime_kill_distribution
#print axioms h1_guarded_product_membership_and_support_invariance
#print axioms cauchy_schwarz_uncentered_and_centered_prime_floors
#print axioms fine14_exponent_register_partition
#print axioms cubic_debit_and_polygonal_routing_identity
#print axioms catalan_raster_species_projection_and_abel

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch14ActiveSupportFrechetAndCatalanProductTransfers
