import Goldbach.Research.PairedContinuation.CofactorPrimalityAndBatch7Transfers
import TwinPrimes.SignedPolignacTwinBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch8SparseH1SignedEnergyAndTwinTransfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
  (isRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber
   general_guarded_fourthRoot_bipartite_lower_bound
   wide_band_guarded_fourthRoot_bipartite_exact_identity)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CofactorPrimalityAndBatch7Transfers
  (cofactor_regime_classification cubic_R2_goldbach_of_one_sided_energy_Q)
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
  (mod30WheelLanes)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
  (signedOMCComplement)
open ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge
  (postBangZeroNegSqStruckLanes twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync)

attribute [local instance 10] Classical.propDecidable

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simpa [Finset.sum_boole] using Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))

/-!
# `G2.41a` — Batch 8 Transfers: `H1` Sparse/Dense Regime-3 Cofactor Receiver (`T1`),
  Two-Sided Signed-Tail CRT Energy & Ordered Valuation Increments (`T2`),
  Bilateral Guarded `H1` Twin Transfer with `J_both` & `#149` Square Coordinates (`T3`)

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides), formalizing all three Lean transfer targets
from Codex Gap Placement Batch 8:
1. **Batch 8 T1 (`H1` Sparse + Dense Cofactor Receiver):** Proves exact absence of guarded
   Regime 1 (`k = 1`), Regime 2 (`2 ≤ k ≤ z`), and Regime 4 (`k ≥ (z + 1)^2`) on every ordered
   `H1` pair hit (`p < q`), forcing exact Regime-3 prime cofactors `z < k < (z + 1)^2`, routing
   directed dense + sparse lower bounds directly into `H1`, and proving both the uniform cofactor
   multiplicity floor and exact Cauchy–Schwarz `L^2` composite-cofactor cap.
2. **Batch 8 T2 (Two-Sided Signed-Tail Coupled CRT Energy & Ordered Valuation Increments):**
   Coupled Buchstab/arbitrary-center energy identity accepting either signed tail direction
   (`tail ≤ 0` or `tail > 0`), exact ordered valuation-increment decomposition
   `Φ(ℓ + s + e) = Φ(ℓ) + (Φ(ℓ + s) - Φ(ℓ)) + (Φ(ℓ + s + e) - Φ(ℓ + s))` with every piece `≥ 0`
   wired into `G2.40`'s `HasGoldbachPair E` transfer, and exact triangle class contraction.
3. **Batch 8 T3 (Bilateral Guarded `H1` Twin Transfer + `#149`):** Exact inclusion–exclusion
   with disjoint `J_both`, bilateral guarded `H1` twin lower bound (arbitrary width) and exact
   wide-band zero-slack twin identity, plus exact separation of physical lower-rail square
   immunity (`6k - 1` never a square) and `#149` signed Mod-30 `8/8` unit-lane immunity.
-/

-- ============================================================================
-- Section 1: Batch 8 T1 — `H1` Guarded Sparse/Dense Regime-3 Cofactor Receiver
-- ============================================================================

/-- **Exact Absence of Guarded Regimes 1, 2, 4 on Every Ordered `H1` Pair Hit (`Batch 8 T1`):**
    Whenever primes `z < p < q` both satisfy proper square-onset guards (`p^2 ≤ b`, `q^2 ≤ b`)
    on a guarded `z`-rough integer `b ≤ B_max < (z + 1)^4`, writing `b = p * q * k` gives:
    - Regime 1 (`k = 1`) is impossible (`p < q ⇒ p * q < q^2 ≤ b`);
    - Regime 2 (`2 ≤ k ≤ z`) is impossible (`isGuardedRough z (p * q * k)`);
    - Regime 4 (`(z + 1)^2 ≤ k`) is impossible (`(z + 1)^4 ≤ p * q * k = b ≤ B_max`);
    - Hence strictly **Regime 3**: `z < k ∧ k < (z + 1)^2 ∧ k.Prime`! -/
theorem h1_guarded_pair_hit_forces_regime3_prime_cofactor {z B_max p q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hzp : z < p) (hpq : p < q)
    (hz4 : B_max < (z + 1) ^ 4) (hb_le : b ≤ B_max) (hrough : isGuardedRough z b)
    (hp_dvd : p ∣ b) (hq_dvd : q ∣ b) (hq_sq : q ^ 2 ≤ b) :
    ∃ k : ℕ, b = p * q * k ∧ k ≠ 1 ∧ ¬ (2 ≤ k ∧ k ≤ z) ∧
      z < k ∧ k < (z + 1) ^ 2 ∧ k.Prime := by
  have hne : p ≠ q := ne_of_lt hpq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hqz : z < q := lt_trans hzp hpq
  have hcls := cofactor_regime_classification hp hq hzp hqz
  have hk_ne0 : k ≠ 0 := by
    intro hk0; rw [hk0, mul_zero] at hk
    have hqp := hq.pos
    have hq2 : 0 < q ^ 2 := by nlinarith
    lia
  have hk_ne1 : k ≠ 1 := by
    intro hk1; rw [hk1, mul_one] at hk
    have hlt : p * q < q ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hpq hq.pos
    lia
  have hk_not_R2 : ¬ (2 ≤ k ∧ k ≤ z) := by
    rintro ⟨hk2, hkz⟩
    exact (hcls.2.1 k hk2 hkz).2 (hk ▸ hrough)
  have hk_gt_z : z < k := by lia
  have hk_lt_sq : k < (z + 1) ^ 2 := by
    by_contra hge
    have hk_ge : (z + 1) ^ 2 ≤ k := Nat.le_of_not_lt hge
    have hpq_ge : (z + 1) ^ 2 ≤ p * q := by
      rw [sq]; exact Nat.mul_le_mul (by lia) (by lia)
    have hb_ge : (z + 1) ^ 4 ≤ b := by
      rw [hk]
      calc (z + 1) ^ 4 = (z + 1) ^ 2 * (z + 1) ^ 2 := by ring
        _ ≤ p * q * k := Nat.mul_le_mul hpq_ge hk_ge
    lia
  have hk_pr : k.Prime := (hcls.2.2.1 k hk_gt_z hk_lt_sq).2.2.mp (hk ▸ hrough)
  exact ⟨k, hk, hk_ne1, hk_not_R2, hk_gt_z, hk_lt_sq, hk_pr⟩

/-- **`H1` Guarded Sparse + Dense Regime-3 Cofactor Receiver (`Batch 8 T1` Lean Target):**
    Composes `H1` with any partition `A ×ˢ B = E_dense ⊔ E_sparse`:
    1. Every hit `b ∈ guardedPairFiber T p q` (`(p, q) ∈ A ×ˢ B`) has exact Regime-3 prime cofactor;
    2. Arbitrary-width lower bound with directed lower bounds `L_dense ≤ P_dense`, `L_sparse ≤ P_sparse`;
    3. Wide-band exact zero-slack identity `|T| - S_AB + P_dense + P_sparse = |T ∩ ℙ|`. -/
theorem h1_guarded_sparse_and_dense_regime3_receiver {T : Finset ℕ} {z c B_max : ℕ}
    (E_dense : Finset (ℕ × ℕ))
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hE_sub : E_dense ⊆ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max))
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n) :
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    let E_sparse := (A ×ˢ B) \ E_dense
    let S_AB : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)
    let P_dense : ℤ := ∑ e ∈ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ)
    let P_sparse : ℤ := ∑ e ∈ E_sparse, ((guardedPairFiber T e.1 e.2).card : ℤ)
    (∀ p ∈ A, ∀ q ∈ B, ∀ b ∈ guardedPairFiber T p q,
      ∃ k : ℕ, b = p * q * k ∧ z < k ∧ k < (z + 1) ^ 2 ∧ k.Prime) ∧
    (∀ L_dense L_sparse : ℤ, L_dense ≤ P_dense → L_sparse ≤ P_sparse →
      (T.card : ℤ) - S_AB + L_dense + L_sparse ≤ ((T.filter Nat.Prime).card : ℤ)) ∧
    (1 ≤ c → B_max < (c + 1) ^ 3 → (∀ n ∈ T, (c - 1) * c ^ 2 + 1 ≤ n) →
      (T.card : ℤ) - S_AB + P_dense + P_sparse = ((T.filter Nat.Prime).card : ℤ)) := by
  intro A B E_sparse S_AB P_dense P_sparse
  have hpair_eq : (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      P_dense + P_sparse := by
    have hprod : (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
        ∑ e ∈ A ×ˢ B, ((guardedPairFiber T e.1 e.2).card : ℤ) := by rw [Finset.sum_product]
    have hsdiff := Finset.sum_sdiff (s₁ := E_dense) (s₂ := A ×ˢ B)
      (f := fun e : ℕ × ℕ => ((guardedPairFiber T e.1 e.2).card : ℤ)) hE_sub
    rw [hprod]; dsimp only [P_dense, P_sparse, E_sparse]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq b hb
    obtain ⟨hp_ioc, hp_pr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq_ioc, hq_pr⟩ := Finset.mem_filter.mp hq
    have hpz : z < p := (Finset.mem_Ioc.mp hp_ioc).1
    have hpc : p ≤ c := (Finset.mem_Ioc.mp hp_ioc).2
    have hcq : c < q := (Finset.mem_Ioc.mp hq_ioc).1
    obtain ⟨hbT, ⟨hp_dvd, _⟩, ⟨hq_dvd, hq_sq⟩⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, hb_le, hrough⟩ := hT b hbT
    obtain ⟨k, hk, _, _, hkz, hklt, hkpr⟩ :=
      h1_guarded_pair_hit_forces_regime3_prime_cofactor hp_pr hq_pr hpz (by lia) hz4
        hb_le hrough hp_dvd hq_dvd (by simpa [sq] using hq_sq)
    exact ⟨k, hk, hkz, hklt, hkpr⟩
  · intro L_dense L_sparse hLd hLs
    have hlow := general_guarded_fourthRoot_bipartite_lower_bound hz_le hc_le hz4 hT
    change (T.card : ℤ) - S_AB + (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) ≤
      ((T.filter Nat.Prime).card : ℤ) at hlow
    rw [hpair_eq] at hlow; linarith
  · intro hc1 hcube hlo
    have hexact := wide_band_guarded_fourthRoot_bipartite_exact_identity hc1 hz_le hc_le
      hcube hz4 (fun n hn => ⟨(hT n hn).1, hlo n hn, (hT n hn).2.1, (hT n hn).2.2⟩)
    change (T.card : ℤ) - S_AB + (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      ((T.filter Nat.Prime).card : ℤ) at hexact
    rw [hpair_eq] at hexact; linarith

private theorem sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (S : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ S, f i) ^ 2 ≤ S.card * ∑ i ∈ S, f i ^ 2 := by
  have hQ : ((∑ i ∈ S, f i : ℕ) : ℚ) ^ 2 ≤ (S.card : ℚ) * ((∑ i ∈ S, f i ^ 2 : ℕ) : ℚ) := by
    have hnn : (0 : ℚ) ≤ ∑ i ∈ S, ∑ j ∈ S, ((f i : ℚ) - (f j : ℚ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ i ∈ S, ∑ j ∈ S, ((f i : ℚ) - (f j : ℚ)) ^ 2) =
        2 * ((S.card : ℚ) * (∑ i ∈ S, (f i : ℚ) ^ 2) - (∑ i ∈ S, (f i : ℚ)) ^ 2) := by
      have hinner : ∀ i ∈ S, ∑ j ∈ S, ((f i : ℚ) - (f j : ℚ)) ^ 2 =
          (S.card : ℚ) * (f i : ℚ) ^ 2 - 2 * (f i : ℚ) * (∑ j ∈ S, (f j : ℚ)) +
            ∑ j ∈ S, (f j : ℚ) ^ 2 := fun i _ => by
        have h1 : ∀ j ∈ S, ((f i : ℚ) - (f j : ℚ)) ^ 2 =
            (f i : ℚ) ^ 2 - 2 * (f i : ℚ) * (f j : ℚ) + (f j : ℚ) ^ 2 := fun j _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ i ∈ S, 2 * (f i : ℚ)) = 2 * ∑ i ∈ S, (f i : ℚ) := by rw [← Finset.mul_sum]
      rw [h2]; ring
    push_cast; rw [hexp] at hnn; linarith
  exact_mod_cast hQ

/-- **Cofactor-Band Multiplicity Floor & Exact `L^2` Composite-Cofactor Cap (`Batch 8 T1` + `Batch 9 T2`):**
    On any finite cofactor band `C` split into `C_pr = C.filter Nat.Prime` and
    `C_comp = C.filter (fun k => ¬ k.Prime)` with hit multiplicities `m : ℕ → ℕ`:
    1. Exact partition: `P + Q = N` and `C_pr.card + C_comp.card = C.card`;
    2. Uniform worst-case multiplicity floor (`Batch 8`): if `∀ k ∈ C_comp, m k ≤ M` and
       `G ≤ C_pr.card`, then `Q ≤ (C.card - G) * M` and `(N : ℤ) - ((C.card - G : ℕ) : ℤ) * M ≤ P`;
    3. Exact Cauchy–Schwarz `L^2` composite-cofactor cap (`Batch 9 T2`):
       `Q ^ 2 ≤ C_comp.card * ∑ k ∈ C_comp, m k ^ 2`, and for `G ≤ C_pr.card` and
       `∑ k ∈ C_comp, m k ^ 2 ≤ E2`, `Q ^ 2 ≤ (C.card - G) * E2`! -/
theorem cofactor_band_multiplicity_floor_and_L2_cap (C : Finset ℕ) (m : ℕ → ℕ) (G : ℕ)
    (hG : G ≤ (C.filter Nat.Prime).card) :
    let C_pr := C.filter Nat.Prime
    let C_comp := C.filter (fun k => ¬ k.Prime)
    let N : ℕ := ∑ k ∈ C, m k
    let P : ℕ := ∑ k ∈ C_pr, m k
    let Q : ℕ := ∑ k ∈ C_comp, m k
    (P + Q = N ∧ C_pr.card + C_comp.card = C.card ∧ C_comp.card ≤ C.card - G) ∧
    (∀ M : ℕ, (∀ k ∈ C_comp, m k ≤ M) →
      Q ≤ (C.card - G) * M ∧ (N : ℤ) - ((C.card - G : ℕ) : ℤ) * (M : ℤ) ≤ (P : ℤ)) ∧
    (Q ^ 2 ≤ C_comp.card * ∑ k ∈ C_comp, m k ^ 2 ∧
      ∀ E2 : ℕ, (∑ k ∈ C_comp, m k ^ 2) ≤ E2 → Q ^ 2 ≤ (C.card - G) * E2) := by
  intro C_pr C_comp N P Q
  have hsum : P + Q = N := Finset.sum_filter_add_sum_filter_not C Nat.Prime m
  have hcard : C_pr.card + C_comp.card = C.card := by
    simpa [C_pr, C_comp] using card_filter_add_not C Nat.Prime
  have hcomp_le : C_comp.card ≤ C.card - G := by lia
  have hcs : Q ^ 2 ≤ C_comp.card * ∑ k ∈ C_comp, m k ^ 2 := sq_sum_le_card_mul_sum_sq_nat C_comp m
  refine ⟨⟨hsum, hcard, hcomp_le⟩, fun M hM => ?_, ⟨hcs, fun E2 hE2 => ?_⟩⟩
  · have hQ1 : Q ≤ C_comp.card * M := by
      calc Q = ∑ k ∈ C_comp, m k := rfl
        _ ≤ ∑ _k ∈ C_comp, M := Finset.sum_le_sum hM
        _ = C_comp.card * M := by simp
    have hQ2 : Q ≤ (C.card - G) * M := le_trans hQ1 (Nat.mul_le_mul_right M hcomp_le)
    exact ⟨hQ2, by lia⟩
  · exact le_trans hcs (Nat.mul_le_mul hcomp_le hE2)

-- ============================================================================
-- Section 2: Batch 8 T2 — Two-Sided Signed-Tail CRT Energy & Valuation Split
-- ============================================================================

/-- **Two-Sided Signed-Tail Coupled CRT Energy Floor (`Batch 8 T2` Lean Target):**
    Accepts ANY signed tail direction (`tail ≤ 0` OR `tail > 0`) on a cell of `J` targets
    with `W t = F t - U t` and `∑_{t < J} (F t - c)^2 = main + arc + tail`:
    1. Exact coupled identity: `∑ (W t - c)^2 = (main + arc + tail) + late`;
    2. Whole-cell witness positivity (`0 < c ∧ (main + arc + tail) + late < c^2 ⇒ ∀ t < J, 0 < W t`);
    3. Explicit witness margin floor (`0 ≤ m ≤ c ∧ (main + arc + tail) + late ≤ (c - m)^2 ⇒ ∀ t < J, m ≤ W t`);
    4. Conservative decoupled interval upper bound compatibility. -/
theorem coupled_signed_tail_crt_energy_witness_floor_Q (F U : ℕ → ℚ) (J : ℕ)
    (c main arc tail : ℚ)
    (hF_split : ∑ t ∈ Finset.range J, (F t - c) ^ 2 = main + arc + tail) :
    let W : ℕ → ℚ := fun t => F t - U t
    let late : ℚ := ∑ t ∈ Finset.range J, (U t ^ 2 - 2 * F t * U t + 2 * c * U t)
    let E_W : ℚ := ∑ t ∈ Finset.range J, (W t - c) ^ 2
    E_W = (main + arc + tail) + late ∧
    (∀ t < J, (W t - c) ^ 2 ≤ E_W) ∧
    (0 < c → (main + arc + tail) + late < c ^ 2 → ∀ t < J, 0 < W t) ∧
    (∀ m : ℚ, 0 ≤ m → m ≤ c → (main + arc + tail) + late ≤ (c - m) ^ 2 → ∀ t < J, m ≤ W t) ∧
    (∀ main_hi arc_hi tail_hi late_hi : ℚ,
      main ≤ main_hi → arc ≤ arc_hi → tail ≤ tail_hi → late ≤ late_hi →
      E_W ≤ main_hi + arc_hi + tail_hi + late_hi) := by
  intro W late E_W
  have hEW_eq : E_W = (main + arc + tail) + late := by
    dsimp only [E_W, W, late]
    have hpt : ∀ t ∈ Finset.range J, (F t - U t - c) ^ 2 =
        (F t - c) ^ 2 + (U t ^ 2 - 2 * F t * U t + 2 * c * U t) := fun t _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, hF_split]
  have hpt_le : ∀ t < J, (W t - c) ^ 2 ≤ E_W := fun t ht =>
    Finset.single_le_sum (f := fun i => (W i - c) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr ht)
  refine ⟨hEW_eq, hpt_le, fun hc hlt t ht => ?_, fun m _ hmc hle t ht => ?_,
    fun _ _ _ _ h1 h2 h3 h4 => by linarith⟩
  · have hsq : (W t - c) ^ 2 < c ^ 2 := by linarith [hpt_le t ht]
    by_contra hle0; have hle0' : W t ≤ 0 := not_lt.mp hle0; nlinarith
  · have hsq : (W t - c) ^ 2 ≤ (c - m) ^ 2 := by linarith [hpt_le t ht]
    by_contra hltm; have hltm' : W t < m := not_le.mp hltm; nlinarith

/-- One-sided conductor energy contribution `Φ(x) = max(0, x / n - λ)^2 / λ`. -/
def oneSidedPhi (n lam x : ℚ) : ℚ :=
  (max 0 (x / n - lam)) ^ 2 / lam

/-- Monotonicity and nonnegativity of `oneSidedPhi`. -/
theorem oneSidedPhi_nonneg_and_mono {n lam x y : ℚ}
    (hn : 0 < n) (hlam : 0 < lam) (hxy : x ≤ y) :
    0 ≤ oneSidedPhi n lam x ∧ oneSidedPhi n lam x ≤ oneSidedPhi n lam y := by
  unfold oneSidedPhi
  have hnn : 0 ≤ (max 0 (x / n - lam)) ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
  refine ⟨hnn, div_le_div_of_nonneg_right ?_ hlam.le⟩
  have h1 : 0 ≤ max 0 (x / n - lam) := le_max_left _ _
  have h2 : max 0 (x / n - lam) ≤ max 0 (y / n - lam) :=
    max_le_max_left 0 (sub_le_sub_right (div_le_div_of_nonneg_right hxy hn.le) lam)
  nlinarith

/-- **Ordered Valuation-Increment Identity (`Batch 8 T2` Headline):**
    For `n > 0`, `λ > 0`, and nonnegative counts `ℓ, s, e ≥ 0` (linear semiprime, square/powered,
    and composite-cofactor hits):
    `Φ(ℓ + s + e) = Φ(ℓ) + [Φ(ℓ + s) - Φ(ℓ)] + [Φ(ℓ + s + e) - Φ(ℓ + s)]`
    with EVERY ordered piece proved `≥ 0`! -/
theorem ordered_valuation_energy_increment_nonneg_Q {n lam ell s e : ℚ}
    (hn : 0 < n) (hlam : 0 < lam) (hs : 0 ≤ s) (he : 0 ≤ e) :
    oneSidedPhi n lam (ell + s + e) =
      oneSidedPhi n lam ell +
      (oneSidedPhi n lam (ell + s) - oneSidedPhi n lam ell) +
      (oneSidedPhi n lam (ell + s + e) - oneSidedPhi n lam (ell + s)) ∧
    0 ≤ oneSidedPhi n lam ell ∧
    0 ≤ oneSidedPhi n lam (ell + s) - oneSidedPhi n lam ell ∧
    0 ≤ oneSidedPhi n lam (ell + s + e) - oneSidedPhi n lam (ell + s) := by
  have h1 := oneSidedPhi_nonneg_and_mono hn hlam (show ell ≤ ell + s by linarith)
  have h2 := oneSidedPhi_nonneg_and_mono hn hlam (show ell + s ≤ ell + s + e by linarith)
  exact ⟨by ring, h1.1, sub_nonneg.mpr h1.2, sub_nonneg.mpr h2.2⟩

/-- **Ordered `K`-Linear + `N`-Square Split Inside `R = 2` Cubic Goldbach Energy (`Batch 8 T2` × `G2.40`):**
    Splits each nonresonant conductor's cubic strike count `h_j = ℓ_j + s_j` into squarefree linear
    semiprime hits (`ℓ_j`) plus pure-square / powered hits (`s_j`), decomposing
    `V_+ = V_K + ΔV_N` with `0 ≤ V_K`, `0 ≤ ΔV_N`, and certifying `HasGoldbachPair E` directly! -/
theorem cubic_R2_goldbach_of_ordered_KN_energy_split_Q
    (F : Finset ℕ) (p : ℕ → ℕ) (lam : ℕ → ℚ) {E z m : ℕ}
    (hcube : E < (z + 1) ^ 3)
    (hp_inj : ∀ i < m, ∀ j < m, p i = p j → i = j)
    (hp_pr : ∀ j < m, (p j).Prime ∧ z < p j)
    (hp_cov : ∀ q : ℕ, q.Prime → z < q → q ^ 2 ≤ E → ∃ j < m, p j = q)
    (hF : ∀ a ∈ F, a.Prime ∧ a ≤ E ∧ 2 ≤ E - a ∧
      (∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ (E - a)))
    (hFne : F.Nonempty)
    (hlam_nn : ∀ j < m, ¬ p j ∣ E → 0 ≤ lam j)
    (hlam_zero : ∀ j < m, ¬ p j ∣ E → lam j = 0 →
      (F ∩ F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)).card = 0) :
    let S : ℕ → Finset ℕ := fun j => F.filter (fun a => p j ∣ (E - a) ∧ (p j) ^ 2 ≤ E - a)
    let S_lin : ℕ → Finset ℕ := fun j => (F ∩ S j).filter (fun a => E - a ≠ (p j) ^ 2)
    let S_sq : ℕ → Finset ℕ := fun j => (F ∩ S j).filter (fun a => E - a = (p j) ^ 2)
    let NR : Finset ℕ := (Finset.range m).filter (fun j => ¬ p j ∣ E)
    let NRpos : Finset ℕ := NR.filter (fun j => 0 < lam j)
    let U_res : ℕ := ∑ j ∈ (Finset.range m).filter (fun j => p j ∣ E), (F ∩ S j).card
    let B : ℚ := ∑ j ∈ NR, lam j
    let V_K : ℚ := ∑ j ∈ NRpos, oneSidedPhi (F.card : ℚ) (lam j) ((S_lin j).card : ℚ)
    let dV_N : ℚ := ∑ j ∈ NRpos,
      (oneSidedPhi (F.card : ℚ) (lam j) (((S_lin j).card + (S_sq j).card : ℕ) : ℚ) -
       oneSidedPhi (F.card : ℚ) (lam j) ((S_lin j).card : ℚ))
    let g : ℚ := 1 - (U_res : ℚ) / (F.card : ℚ) - B
    (∀ j, (S_lin j).card + (S_sq j).card = (F ∩ S j).card) ∧
    (0 ≤ V_K ∧ 0 ≤ dV_N) ∧
    (0 < B → 0 < g → B * (V_K + dV_N) < g ^ 2 → HasGoldbachPair E) := by
  intro S S_lin S_sq NR NRpos U_res B V_K dV_N g
  have hFpos : (0 : ℚ) < (F.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  have hpart : ∀ j, (S_lin j).card + (S_sq j).card = (F ∩ S j).card := fun j => by
    dsimp only [S_lin, S_sq]
    have h := card_filter_add_not (F ∩ S j) (fun a => E - a = (p j) ^ 2)
    linarith
  have hVK_nn : 0 ≤ V_K := Finset.sum_nonneg fun j hj =>
    (oneSidedPhi_nonneg_and_mono hFpos (Finset.mem_filter.mp hj).2 (le_refl _)).1
  have hdVN_nn : 0 ≤ dV_N := Finset.sum_nonneg fun j hj => by
    have hlamj : 0 < lam j := (Finset.mem_filter.mp hj).2
    have hle : ((S_lin j).card : ℚ) ≤ (((S_lin j).card + (S_sq j).card : ℕ) : ℚ) := by
      exact_mod_cast Nat.le_add_right _ _
    exact sub_nonneg.mpr (oneSidedPhi_nonneg_and_mono hFpos hlamj hle).2
  have hV_sum : V_K + dV_N = ∑ j ∈ NRpos,
      (max 0 (((F ∩ S j).card : ℚ) / (F.card : ℚ) - lam j)) ^ 2 / lam j := by
    dsimp only [V_K, dV_N]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpart j]; unfold oneSidedPhi; ring
  have hmain := cubic_R2_goldbach_of_one_sided_energy_Q F p lam hcube hp_inj hp_pr hp_cov hF
    hFne hlam_nn hlam_zero
  refine ⟨hpart, ⟨hVK_nn, hdVN_nn⟩, fun hBpos hgpos hlt => ?_⟩
  rw [hV_sum] at hlt
  exact hmain.2.2 hBpos hgpos hlt

/-- **Signed Conductor Class Contraction Bound (`Batch 8 T2`):**
    Grouping signed excesses `d_p` into residue classes `r ∈ R` satisfies exact triangle
    contraction `∑_{r ∈ R} |∑_{p ∈ S, cls p = r} d_p| ≤ ∑_{p ∈ S} |d_p|`. -/
theorem signed_class_contraction_le_sum_abs_Q {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (cls : ι → κ) (d : ι → ℚ) (hcov : ∀ p ∈ S, cls p ∈ R) :
    ∑ r ∈ R, |∑ p ∈ S.filter (fun p => cls p = r), d p| ≤ ∑ p ∈ S, |d p| := by
  calc ∑ r ∈ R, |∑ p ∈ S.filter (fun p => cls p = r), d p|
      ≤ ∑ r ∈ R, ∑ p ∈ S.filter (fun p => cls p = r), |d p| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ S, |d p| :=
        Finset.sum_fiberwise_of_maps_to (s := S) (t := R) (g := cls) (f := fun p => |d p|) hcov

-- ============================================================================
-- Section 3: Batch 8 T3 — Bilateral Guarded `H1` Twin Transfer & `#149`
-- ============================================================================

/-- **Exact Twin Inclusion–Exclusion With Disjoint `J_both` Credit (`Batch 8 T3`):**
    For any finite carrier `T : Finset ℕ` of lower twin addresses `(x, x + 2)`:
    1. `|W_twin| = |T| - |T_minus| - |T_plus| + |J_both|`;
    2. `|W_twin| = |T_L ∩ ℙ| + |T_U ∩ ℙ| - |T| + |J_both|`. -/
theorem bilateral_twin_inclusion_exclusion_Z (T : Finset ℕ) :
    let W_twin := T.filter (fun x => x.Prime ∧ (x + 2).Prime)
    let T_minus := T.filter (fun x => ¬ x.Prime)
    let T_plus := T.filter (fun x => ¬ (x + 2).Prime)
    let J_both := T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)
    (W_twin.card : ℤ) = (T.card : ℤ) - (T_minus.card : ℤ) - (T_plus.card : ℤ) + (J_both.card : ℤ) ∧
    (W_twin.card : ℤ) = ((T.filter Nat.Prime).card : ℤ) +
      ((T.filter (fun x => (x + 2).Prime)).card : ℤ) - (T.card : ℤ) + (J_both.card : ℤ) := by
  intro W_twin T_minus T_plus J_both
  have hsum : ∑ x ∈ T, (if x.Prime ∧ (x + 2).Prime then (1 : ℤ) else 0) =
      ∑ x ∈ T, ((1 : ℤ) - (if ¬ x.Prime then 1 else 0) - (if ¬ (x + 2).Prime then 1 else 0) +
        (if ¬ x.Prime ∧ ¬ (x + 2).Prime then 1 else 0)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x.Prime <;> by_cases h2 : (x + 2).Prime <;> simp [h1, h2]
  have h1 : (W_twin.card : ℤ) =
      (T.card : ℤ) - (T_minus.card : ℤ) - (T_plus.card : ℤ) + (J_both.card : ℤ) := by
    have hL : (W_twin.card : ℤ) = ∑ x ∈ T, (if x.Prime ∧ (x + 2).Prime then (1 : ℤ) else 0) := by
      dsimp only [W_twin]; rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> rfl
    have hTm : (T_minus.card : ℤ) = ∑ x ∈ T, (if ¬ x.Prime then (1 : ℤ) else 0) := by
      dsimp only [T_minus]; rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> rfl
    have hTp : (T_plus.card : ℤ) = ∑ x ∈ T, (if ¬ (x + 2).Prime then (1 : ℤ) else 0) := by
      dsimp only [T_plus]; rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> rfl
    have hJb : (J_both.card : ℤ) = ∑ x ∈ T, (if ¬ x.Prime ∧ ¬ (x + 2).Prime then (1 : ℤ) else 0) := by
      dsimp only [J_both]; rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> rfl
    have hT1 : (T.card : ℤ) = ∑ _x ∈ T, (1 : ℤ) := by simp
    rw [hL, hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← hT1, ← hTm, ← hTp, ← hJb]
  have hc1 : (T.filter Nat.Prime).card + T_minus.card = T.card := by
    simpa [T_minus] using card_filter_add_not T Nat.Prime
  have hc2 : (T.filter (fun x => (x + 2).Prime)).card + T_plus.card = T.card := by
    simpa [T_plus] using card_filter_add_not T (fun x => (x + 2).Prime)
  exact ⟨h1, by lia⟩

/-- **Bilateral Guarded `H1` Twin Transfer With Disjoint `J_both` LPF Credit (`Batch 8 T3` Headline):**
    Applies `H1` independently to BOTH arms `T_L = T` and `T_U = T.image (· + 2)` and welds them
    through exact inclusion–exclusion with disjoint double-composite credit `J_both`:
    1. **Universal Arbitrary-Width Lower Bound:**
       `|T| - (S_L + S_U) + (P_L + P_U) + |J_both| ≤ |W_twin|`;
    2. **Wide-Band Exact Zero-Slack Twin Identity:**
       `|T| - (S_L + S_U) + (P_L + P_U) + |J_both| = |W_twin|`. -/
theorem bilateral_guarded_H1_twin_lower_and_exact {T : Finset ℕ} {z c B_max : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hTL : ∀ x ∈ T, 2 ≤ x ∧ x ≤ B_max ∧ isGuardedRough z x)
    (hTU : ∀ x ∈ T, 2 ≤ x + 2 ∧ x + 2 ≤ B_max ∧ isGuardedRough z (x + 2)) :
    let T_U := T.image (fun x => x + 2)
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    let S_L : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)
    let S_U : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T_U p).card : ℤ)
    let P_L : ℤ := ∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)
    let P_U : ℤ := ∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_U p q).card : ℤ)
    let W_twin := T.filter (fun x => x.Prime ∧ (x + 2).Prime)
    let J_both := T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)
    (T.card : ℤ) - (S_L + S_U) + (P_L + P_U) + (J_both.card : ℤ) ≤ (W_twin.card : ℤ) ∧
    (1 ≤ c → B_max < (c + 1) ^ 3 →
      (∀ x ∈ T, (c - 1) * c ^ 2 + 1 ≤ x) →
      (T.card : ℤ) - (S_L + S_U) + (P_L + P_U) + (J_both.card : ℤ) = (W_twin.card : ℤ)) := by
  intro T_U A B S_L S_U P_L P_U W_twin J_both
  have hinj : Function.Injective (fun x : ℕ => x + 2) := fun x y h => by lia
  have hTU_card : T_U.card = T.card := Finset.card_image_of_injective T hinj
  have hTU_pr : (T_U.filter Nat.Prime).card = (T.filter (fun x => (x + 2).Prime)).card := by
    have hfilt : T_U.filter Nat.Prime = (T.filter (fun x => (x + 2).Prime)).image (fun x => x + 2) := by
      ext y; simp only [T_U, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hpr⟩; exact ⟨x, ⟨hx, hpr⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hpr⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hpr⟩
    rw [hfilt, Finset.card_image_of_injective _ hinj]
  have hTU_mem : ∀ n ∈ T_U, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n := by
    intro n hn; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn; exact hTU x hx
  have hIE := (bilateral_twin_inclusion_exclusion_Z T).2
  have hlowL := general_guarded_fourthRoot_bipartite_lower_bound hz_le hc_le hz4 hTL
  have hlowU := general_guarded_fourthRoot_bipartite_lower_bound hz_le hc_le hz4 hTU_mem
  rw [hTU_card, hTU_pr] at hlowU
  refine ⟨by linarith, fun hc1 hcube hloL => ?_⟩
  have hexL := wide_band_guarded_fourthRoot_bipartite_exact_identity hc1 hz_le hc_le hcube hz4
    (fun x hx => ⟨(hTL x hx).1, hloL x hx, (hTL x hx).2.1, (hTL x hx).2.2⟩)
  have hexU := wide_band_guarded_fourthRoot_bipartite_exact_identity hc1 hz_le hc_le hcube hz4
    (fun n hn => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      have hxlo := hloL x hx
      exact ⟨(hTU x hx).1, by lia, (hTU x hx).2.1, (hTU x hx).2.2⟩)
  rw [hTU_card, hTU_pr] at hexU
  linarith

/-- **Physical Lower Twin Rail Square Immunity vs. `#149` Signed Mod-30 Coordinates (`Batch 8 T3`):**
    Explicitly separates the two coordinate systems verified in Batch 8 T3:
    1. **Physical lower rail (`6k - 1`):** Every integer square obeys `m^2 % 6 ∈ {0, 1, 3, 4}`, so
       `6 * k - 1 ≠ m * m` for all `k ≥ 1, m : ℕ` (physical lower square strikes = `0` identically);
    2. **Signed post-`!0` obstruction (`#149`):** `2 - p_1 = -T^2` (`gcd(T, 30) = 1`) lands only on
       residues `3` and `21` mod `30`, giving `8 / 8` Mod-30 unit-lane immunity. -/
theorem twin_physical_lower_square_zero_and_signed_149_immunity :
    (∀ k m : ℕ, 1 ≤ k → 6 * k - 1 ≠ m * m) ∧
    (sdiff mod30WheelLanes (postBangZeroNegSqStruckLanes 2)).card = 8 ∧
    (∀ p_1 T : ℕ, ((p_1 : ℤ) % 30) ∈ mod30WheelLanes →
      T % 2 ≠ 0 → T % 3 ≠ 0 → T % 5 ≠ 0 →
      signedOMCComplement 2 (p_1 : ℤ) ≠ -((T * T : ℕ) : ℤ)) := by
  have h149 := twin_prime_eight_of_eight_neg_sq_immune_and_omc_sync
  refine ⟨fun k m hk h => ?_, h149.1, h149.2.1⟩
  have hmodL : (6 * k - 1) % 6 = 5 := by
    have hk6 : 6 * k - 1 = 6 * (k - 1) + 5 := by lia
    rw [hk6, Nat.mul_add_mod]
  have hmodR : (m * m) % 6 ≠ 5 := by
    have hr : m % 6 < 6 := Nat.mod_lt m (by norm_num)
    have hmul : (m * m) % 6 = ((m % 6) * (m % 6)) % 6 := Nat.mul_mod m m 6
    rw [hmul]
    have hcases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by lia
    rcases hcases with h | h | h | h | h | h <;> rw [h] <;> norm_num
  exact hmodR (h ▸ hmodL)

#print axioms h1_guarded_pair_hit_forces_regime3_prime_cofactor
#print axioms h1_guarded_sparse_and_dense_regime3_receiver
#print axioms cofactor_band_multiplicity_floor_and_L2_cap
#print axioms coupled_signed_tail_crt_energy_witness_floor_Q
#print axioms oneSidedPhi_nonneg_and_mono
#print axioms ordered_valuation_energy_increment_nonneg_Q
#print axioms cubic_R2_goldbach_of_ordered_KN_energy_split_Q
#print axioms signed_class_contraction_le_sum_abs_Q
#print axioms bilateral_twin_inclusion_exclusion_Z
#print axioms bilateral_guarded_H1_twin_lower_and_exact
#print axioms twin_physical_lower_square_zero_and_signed_149_immunity

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch8SparseH1SignedEnergyAndTwinTransfers
