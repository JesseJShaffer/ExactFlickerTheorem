module

public import TwinPrimes.Research.Korial3SemiprimeBijectionPrelims

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinReciprocalSegmentReduction
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.Research.PolignacCubeFloorAndQuadraticCovariance
open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT

open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionPrelims

@[expose] public section

attribute [local instance 10] Classical.propDecidable

export ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionPrelims
  (korial3SemiprimeMinus
   korial3SemiprimePlus
   korial3BilateralSemiprimes
   korial3AnchorPrimes
   korial3SemiprimeRailAt
   korial3RailMinusAt
   korial3RailPlusAt
   korial3RawCofactorRailAt
   rough_semiprime_unique_ordered_factors
   korial3_exact_semiprime_rail_bijection_and_conservation
   mem_foldT5Survivors_iff
   korial3_t5_master_equation_and_gate2_survival)

-- ============================================================================
-- SECTION 2: GATE 3 — SLIDING-WINDOW VARIANCE, PALEY-ZYGMUND & CRT AUTOCORR
-- ============================================================================

/-- Cyclic sliding-window sum `N_f(a) = ∑_{i < L} f((a + i) % P)` at shift `a`. -/
def slidingWindowCount (P L : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range L, f ((a + i) % P)

/-- Full-period sum `S_f = ∑_{j < P} f(j)`. -/
def periodicTotal (P : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range P, f j

/-- Cyclic lag-`d` autocorrelation `C_f(d) = ∑_{a < P} f(a) * f((a + d) % P)`. -/
def periodicAutocorr (P : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ a ∈ Finset.range P, f a * f ((a + d) % P)

/-- Pure-`ℤ` scaled sliding-window clipping variance `∑_{a < P} (P * N_f(a) - L * S_f)^2`. -/
def windowClippingVarianceInt (P L : ℕ) (f : ℕ → ℕ) : ℤ :=
  ∑ a ∈ Finset.range P,
    ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ)) ^ 2

/-- Cyclic shift bijection on `Finset.range P`: `∑_{a < P} g((a + shift) % P) = ∑_{a < P} g(a)`. -/
theorem sum_range_cyclic_shift {P : ℕ} (hP : 0 < P) (shift : ℕ) (g : ℕ → ℕ) :
    (∑ a ∈ Finset.range P, g ((a + shift) % P)) = ∑ a ∈ Finset.range P, g a := by
  refine Finset.sum_bij (fun a _ => (a + shift) % P) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hP)
  · intro a1 ha1 a2 ha2 heq
    have h1 : a1 < P := Finset.mem_range.mp ha1
    have h2 : a2 < P := Finset.mem_range.mp ha2
    have hle_eq : ∀ u v : ℕ, u ≤ v → v < P → (u + shift) % P = (v + shift) % P → u = v := by
      intro u v huv hvP hm
      have hsum : (v - u) + (u + shift) = v + shift := by
        have := Nat.sub_add_cancel huv; linarith
      have hd : P ∣ v - u := by
        have h1' : (u + shift) % P = ((v - u) + (u + shift)) % P := by rw [hsum, hm]
        have h2' : ((v - u) % P + (u + shift) % P) % P = (u + shift) % P := by
          rw [← Nat.add_mod, ← h1']
        have hlt1 : (v - u) % P < P := Nat.mod_lt _ hP
        have hlt2 : (u + shift) % P < P := Nat.mod_lt _ hP
        by_cases hs : (v - u) % P + (u + shift) % P < P
        · rw [Nat.mod_eq_of_lt hs] at h2'; exact Nat.dvd_of_mod_eq_zero (by linarith)
        · have hge := Nat.le_of_not_gt hs
          have hsub_lt : (v - u) % P + (u + shift) % P - P < P := by
            linarith [Nat.sub_add_cancel hge]
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at h2'
          linarith [Nat.sub_add_cancel hge]
      have hlt : v - u < P := lt_of_le_of_lt (Nat.sub_le v u) hvP
      have h0 : v - u = 0 := by
        rcases eq_or_lt_of_le (Nat.zero_le (v - u)) with hz | hpos
        · exact hz.symm
        · exfalso; linarith [Nat.le_of_dvd hpos hd]
      linarith [Nat.sub_add_cancel huv]
    rcases le_total a1 a2 with hle | hge
    · exact hle_eq a1 a2 hle h2 heq
    · exact (hle_eq a2 a1 hge h1 heq.symm).symm
  · intro r hr
    have hr_lt : r < P := Finset.mem_range.mp hr
    set a := (r + P - shift % P) % P
    have ha_lt : a < P := Nat.mod_lt _ hP
    refine ⟨a, Finset.mem_range.mpr ha_lt, ?_⟩
    have hs_lt : shift % P < P := Nat.mod_lt shift hP
    have hsub : r + P - shift % P + shift % P = r + P := Nat.sub_add_cancel (by linarith)
    dsimp only [a]
    calc ((r + P - shift % P) % P + shift) % P
        = ((r + P - shift % P) % P % P + shift % P) % P := Nat.add_mod _ shift P
      _ = ((r + P - shift % P) % P + shift % P % P) % P := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = ((r + P - shift % P) + shift % P) % P := (Nat.add_mod _ _ P).symm
      _ = (r + P) % P := by rw [hsub]
      _ = r % P := Nat.add_mod_right r P
      _ = r := Nat.mod_eq_of_lt hr_lt
  · intro _ _; rfl

/-- **`R5.3`:** Exact Sliding-Window Mean, Zero-Mean Clipping Balance, `Step93`-Style Variance
    Identity, and Fubini Autocorrelation Formula (`∑ N_f(a)^2 = L*S_f + 2 ∑ (L - d)*C_f(d)`)
    for ANY `0/1` indicator `f` and ANY period `P ≥ 1`, window length `L`! -/
theorem sliding_window_mean_variance_and_autocorr_identity
    {P L : ℕ} (hP : 0 < P) (f : ℕ → ℕ) (h01 : ∀ j < P, f j = 0 ∨ f j = 1) :
    (∑ a ∈ Finset.range P, slidingWindowCount P L f a) = L * periodicTotal P f ∧
    (∑ a ∈ Finset.range P,
      ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ))) = 0 ∧
    windowClippingVarianceInt P L f =
      (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, (slidingWindowCount P L f a : ℤ) ^ 2) -
      (P : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ 2 ∧
    (∑ a ∈ Finset.range P, (slidingWindowCount P L f a) ^ 2) =
      L * periodicTotal P f + 2 * ∑ d ∈ Finset.Ico 1 L, (L - d) * periodicAutocorr P f d := by
  have hmean : (∑ a ∈ Finset.range P, slidingWindowCount P L f a) = L * periodicTotal P f := by
    unfold slidingWindowCount periodicTotal
    rw [Finset.sum_comm]
    have hconst : ∀ i ∈ Finset.range L,
        (∑ a ∈ Finset.range P, f ((a + i) % P)) = ∑ j ∈ Finset.range P, f j :=
      fun i _ => sum_range_cyclic_shift hP i f
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hmean_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L f a : ℤ)) =
      (L : ℤ) * (periodicTotal P f : ℤ) := by
    have : ((∑ a ∈ Finset.range P, slidingWindowCount P L f a : ℕ) : ℤ) =
        ((L * periodicTotal P f : ℕ) : ℤ) := by exact_mod_cast hmean
    push_cast at this; exact this
  have hzero : (∑ a ∈ Finset.range P,
      ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hmean_z]
    ring
  have hvar : windowClippingVarianceInt P L f =
      (P : ℤ) ^ 2 * (∑ a ∈ Finset.range P, (slidingWindowCount P L f a : ℤ) ^ 2) -
      (P : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ)) ^ 2 := by
    unfold windowClippingVarianceInt
    have hexp : ∀ a ∈ Finset.range P,
        ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (periodicTotal P f : ℤ)) ^ 2 =
        (P : ℤ) ^ 2 * (slidingWindowCount P L f a : ℤ) ^ 2 -
        (2 * (P : ℤ) * ((L : ℤ) * (periodicTotal P f : ℤ))) * (slidingWindowCount P L f a : ℤ) +
        ((L : ℤ) * (periodicTotal P f : ℤ)) ^ 2 := fun a _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hmean_z]
    ring
  -- Autocorrelation shift lemma: ∑_{a < P} f((a+i)%P) * f((a+j)%P) = C_f(j - i) for i ≤ j
  have hcorr_pair : ∀ i j : ℕ, i ≤ j →
      (∑ a ∈ Finset.range P, f ((a + i) % P) * f ((a + j) % P)) = periodicAutocorr P f (j - i) := by
    intro i j hij
    have hj_eq : ∀ a : ℕ, (a + j) % P = ((a + i) % P + (j - i)) % P := by
      intro a
      have hadd : a + j = (a + i) + (j - i) := by linarith [Nat.sub_add_cancel hij]
      calc (a + j) % P = ((a + i) + (j - i)) % P := by rw [hadd]
        _ = ((a + i) % P + (j - i) % P) % P := Nat.add_mod (a + i) (j - i) P
        _ = ((a + i) % P % P + (j - i) % P) % P := by rw [Nat.mod_mod]
        _ = ((a + i) % P + (j - i)) % P := (Nat.add_mod ((a + i) % P) (j - i) P).symm
    have hcongr : (∑ a ∈ Finset.range P, f ((a + i) % P) * f ((a + j) % P)) =
        ∑ a ∈ Finset.range P, (fun b => f b * f ((b + (j - i)) % P)) ((a + i) % P) :=
      Finset.sum_congr rfl fun a _ => by dsimp only; rw [hj_eq a]
    exact hcongr.trans (sum_range_cyclic_shift hP i (fun b => f b * f ((b + (j - i)) % P)))
  -- Induction on L for exact Fubini second-moment expansion!
  have hM2 : ∀ n : ℕ,
      (∑ a ∈ Finset.range P, (slidingWindowCount P n f a) ^ 2) =
        n * periodicTotal P f + 2 * ∑ d ∈ Finset.Ico 1 n, (n - d) * periodicAutocorr P f d := by
    intro n
    induction n with
    | zero =>
      simp [slidingWindowCount]
    | succ k ih =>
      have hstep_cnt : ∀ a : ℕ,
          slidingWindowCount P (k + 1) f a = slidingWindowCount P k f a + f ((a + k) % P) := by
        intro a; unfold slidingWindowCount; rw [Finset.sum_range_succ]
      have hsq_exp : (∑ a ∈ Finset.range P, (slidingWindowCount P (k + 1) f a) ^ 2) =
          (∑ a ∈ Finset.range P, (slidingWindowCount P k f a) ^ 2) +
          2 * (∑ a ∈ Finset.range P, slidingWindowCount P k f a * f ((a + k) % P)) +
          (∑ a ∈ Finset.range P, f ((a + k) % P) ^ 2) := by
        have hterm : ∀ a ∈ Finset.range P,
            (slidingWindowCount P (k + 1) f a) ^ 2 =
              (slidingWindowCount P k f a) ^ 2 +
              2 * (slidingWindowCount P k f a * f ((a + k) % P)) +
              f ((a + k) % P) ^ 2 := fun a _ => by rw [hstep_cnt a]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      have hdiag : (∑ a ∈ Finset.range P, f ((a + k) % P) ^ 2) = periodicTotal P f := by
        have h01' : ∀ a ∈ Finset.range P, f ((a + k) % P) ^ 2 = f ((a + k) % P) := fun a _ => by
          rcases h01 _ (Nat.mod_lt _ hP) with h | h <;> rw [h] <;> ring
        exact (Finset.sum_congr rfl h01').trans (sum_range_cyclic_shift hP k f)
      have hcross : (∑ a ∈ Finset.range P, slidingWindowCount P k f a * f ((a + k) % P)) =
          ∑ d ∈ Finset.Ico 1 (k + 1), periodicAutocorr P f d := by
        unfold slidingWindowCount
        have hdist : ∀ a ∈ Finset.range P,
            (∑ i ∈ Finset.range k, f ((a + i) % P)) * f ((a + k) % P) =
              ∑ i ∈ Finset.range k, f ((a + i) % P) * f ((a + k) % P) :=
          fun a _ => Finset.sum_mul _ _ _
        rw [Finset.sum_congr rfl hdist, Finset.sum_comm]
        have hinner : ∀ i ∈ Finset.range k,
            (∑ a ∈ Finset.range P, f ((a + i) % P) * f ((a + k) % P)) =
              periodicAutocorr P f (k - i) :=
          fun i hi => hcorr_pair i k (le_of_lt (Finset.mem_range.mp hi))
        rw [Finset.sum_congr rfl hinner]
        refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · linarith [Nat.sub_add_cancel (le_of_lt hik)]
          · linarith [Nat.sub_le k i]
        · intro i1 hi1 i2 hi2 heq
          have h1 := Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hi1))
          have h2 := Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hi2))
          linarith
        · intro d hd
          obtain ⟨hd1, hdk1⟩ := Finset.mem_Ico.mp hd
          have hdk : d ≤ k := Nat.le_of_lt_succ hdk1
          refine ⟨k - d, Finset.mem_range.mpr ?_, ?_⟩
          · linarith [Nat.sub_add_cancel hdk]
          · have h1 := Nat.sub_add_cancel hdk
            have h2 := Nat.sub_add_cancel (Nat.sub_le k d)
            linarith
      have hico_step :
          (∑ d ∈ Finset.Ico 1 k, (k - d) * periodicAutocorr P f d) +
            (∑ d ∈ Finset.Ico 1 (k + 1), periodicAutocorr P f d) =
          ∑ d ∈ Finset.Ico 1 (k + 1), (k + 1 - d) * periodicAutocorr P f d := by
        cases k with
        | zero => simp
        | succ m =>
          have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
            ext d; simp only [Finset.mem_Ico, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ h2) with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, hlt⟩
            · rintro (rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
          have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by
            simp only [Finset.mem_Ico]; intro ⟨_, h2⟩; linarith
          rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
          have htop : m + 1 + 1 - (m + 1) = 1 := by
            rw [Nat.add_sub_cancel_left]
          rw [htop, one_mul]
          have hadd_in :
              (∑ d ∈ Finset.Ico 1 (m + 1), (m + 1 - d) * periodicAutocorr P f d) +
                (∑ d ∈ Finset.Ico 1 (m + 1), periodicAutocorr P f d) =
              ∑ d ∈ Finset.Ico 1 (m + 1), (m + 1 + 1 - d) * periodicAutocorr P f d := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdm : d ≤ m + 1 := le_of_lt (Finset.mem_Ico.mp hd).2
            have hsub1 : m + 1 + 1 - d = (m + 1 - d) + 1 := by
              have h1 := Nat.sub_add_cancel hdm
              have h2 := Nat.sub_add_cancel (le_trans hdm (Nat.le_succ _))
              linarith
            rw [hsub1]; ring
          linarith
      rw [hsq_exp, ih, hcross, hdiag]
      linarith
  exact ⟨hmean, hzero, hvar, hM2 L⟩

/-- **`R5.4`:** Pure-`ℕ`/`ℤ` Discrete Paley–Zygmund & Chebyshev Window-Survival Bounds:
    for ANY finite shift space `S` and window counts `N : α → ℕ`:
    1. **Paley–Zygmund Lower Bound:** `(∑ N)^2 ≤ |{a ∈ S | 0 < N a}| * (∑ N^2)`;
    2. **Chebyshev Upper Bound on Zero-Hit Windows:**
       `|{a ∈ S | N a = 0}| * (∑ N)^2 ≤ ∑_{a ∈ S} (|S| * N a - ∑ N)^2`! -/
theorem discrete_paley_zygmund_and_chebyshev_window_bounds
    {α : Type*} (S : Finset α) (N : α → ℕ) :
    let S_pos := S.filter (fun a => 0 < N a)
    let S_zero := S.filter (fun a => N a = 0)
    let μ_sum := ∑ a ∈ S, N a
    let M2 := ∑ a ∈ S, (N a) ^ 2
    μ_sum ^ 2 ≤ S_pos.card * M2 ∧
    (S_zero.card : ℤ) * (μ_sum : ℤ) ^ 2 ≤
      ∑ a ∈ S, ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2 := by
  dsimp only
  set S_pos := S.filter (fun a => 0 < N a)
  set S_zero := S.filter (fun a => N a = 0)
  set μ_sum := ∑ a ∈ S, N a
  set M2 := ∑ a ∈ S, (N a) ^ 2
  refine ⟨?_, ?_⟩
  · -- Paley–Zygmund via pure-ℤ Cauchy-Schwarz on S_pos
    have hsum_pos : ∑ a ∈ S_pos, N a = μ_sum := by
      have hdisj : Disjoint S_pos S_zero :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
      have hunion : S_pos ∪ S_zero = S := by
        ext a; simp only [S_pos, S_zero, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun ha =>
          (Nat.eq_zero_or_pos (N a)).elim (fun h0 => Or.inr ⟨ha, h0⟩) (fun hp => Or.inl ⟨ha, hp⟩)⟩
      have hzero_sum : ∑ a ∈ S_zero, N a = 0 :=
        Finset.sum_eq_zero fun a ha => (Finset.mem_filter.mp ha).2
      dsimp only [μ_sum]
      rw [← hunion, Finset.sum_union hdisj, hzero_sum, add_zero]
    have hM2_ge : ∑ a ∈ S_pos, (N a) ^ 2 ≤ M2 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    have hcs_z := (dyadic_block_t5_cancellation_and_energy_cauchy_schwarz S_pos 2 le_rfl
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) (fun a => (N a : ℤ))).2
    have hcs_nat : (∑ a ∈ S_pos, N a) ^ 2 ≤ S_pos.card * (∑ a ∈ S_pos, (N a) ^ 2) := by
      have hz : (((∑ a ∈ S_pos, N a) ^ 2 : ℕ) : ℤ) ≤
          ((S_pos.card * (∑ a ∈ S_pos, (N a) ^ 2) : ℕ) : ℤ) := by
        push_cast; exact hcs_z
      exact_mod_cast hz
    rw [hsum_pos] at hcs_nat
    exact le_trans hcs_nat (Nat.mul_le_mul_left S_pos.card hM2_ge)
  · -- Chebyshev zero-window upper bound
    have hsub_le : (∑ a ∈ S_zero, ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2) ≤
        ∑ a ∈ S, ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => sq_nonneg _)
    have hzero_eval : (∑ a ∈ S_zero, ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2) =
        (S_zero.card : ℤ) * (μ_sum : ℤ) ^ 2 := by
      have hterm : ∀ a ∈ S_zero,
          ((S.card : ℤ) * (N a : ℤ) - (μ_sum : ℤ)) ^ 2 = (μ_sum : ℤ) ^ 2 := by
        intro a ha
        rw [(Finset.mem_filter.mp ha).2, Nat.cast_zero, mul_zero, zero_sub, neg_sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    linarith

/-- Exact prime-local forbidden residue count `ν(q; d) ∈ {2, 3, 4}` for the twin/Polignac
    autocorrelation at lag `d`: `2` if `q ∣ d`, `3` if `q ∣ (step*d ± g)`, else `4`. -/
def twinAutocorrForbiddenCount (step g q d : ℕ) : ℕ :=
  if q ∣ d then 2
  else if ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
          ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)) then 3
  else 4

/-- Full-period `0/1` indicator of `harmonicBothOpen Q step b₁ b₂`. -/
def harmonicBothOpenInd (Q : Finset ℕ) (step b₁ b₂ j : ℕ) : ℕ :=
  if ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then 1 else 0

/-- **`R5.5`:** Exact Closed-Form CRT Twin/Polignac Autocorrelation Formula:
    for ANY finite set `Q` of primes `q ≥ 5`, ANY coprime `step`, ANY `b₁ ≤ b₂` with
    `∀ q ∈ Q, ¬ (q ∣ (b₂ - b₁))`, and ANY lag `d`:
    `periodicAutocorr (∏ q ∈ Q, q) (harmonicBothOpenInd Q step b₁ b₂) d = ∏ q ∈ Q, (q - ν(q; d))`! -/
theorem closed_form_crt_twin_autocorrelation
    (Q : Finset ℕ) {step b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (d : ℕ)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    periodicAutocorr (∏ q ∈ Q, q) (harmonicBothOpenInd Q step b₁ b₂) d =
      ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d) := by
  set P := ∏ q ∈ Q, q
  set g := b₂ - b₁
  have hQ_pr : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
  -- Rewrite periodicAutocorr as cardinality of a periodic filter over Q!
  have hper_dvd : ∀ (b q j : ℕ), (q ∣ (step * j + b)) ↔ (q ∣ (step * (j % q) + b)) := by
    intro b q j
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.add_mod (step * j) b q, Nat.mul_mod step j q,
      Nat.add_mod (step * (j % q)) b q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
  have hauto_card : periodicAutocorr P (harmonicBothOpenInd Q step b₁ b₂) d =
      ((Finset.range P).filter (fun j =>
        ∀ q ∈ Q,
          ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
          ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))).card := by
    unfold periodicAutocorr harmonicBothOpenInd
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hshift_eq : ∀ b q : ℕ, q ∈ Q →
        ((q ∣ (step * ((j + d) % P) + b)) ↔ (q ∣ (step * j + (step * d + b)))) := by
      intro b q hq
      have hqP : q ∣ P := Finset.dvd_prod_of_mem id hq
      have hmod : ((j + d) % P) % q = (j + d) % q := Nat.mod_mod_of_dvd (j + d) hqP
      rw [hper_dvd b q ((j + d) % P), hmod, ← hper_dvd b q (j + d)]
      have hrew : step * (j + d) + b = step * j + (step * d + b) := by ring
      rw [hrew]
    have hiff : ((∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))) ∧
        (∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₁)) ∧ ¬ (q ∣ (step * ((j + d) % P) + b₂)))) ↔
        (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
          ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) := by
      constructor
      · rintro ⟨h1, h2⟩ q hq
        exact ⟨(h1 q hq).1, (h1 q hq).2,
          fun hd => (h2 q hq).1 ((hshift_eq b₁ q hq).mpr hd),
          fun hd => (h2 q hq).2 ((hshift_eq b₂ q hq).mpr hd)⟩
      · intro hall
        exact ⟨fun q hq => ⟨(hall q hq).1, (hall q hq).2.1⟩,
          fun q hq => ⟨fun hd => (hall q hq).2.2.1 ((hshift_eq b₁ q hq).mp hd),
                       fun hd => (hall q hq).2.2.2 ((hshift_eq b₂ q hq).mp hd)⟩⟩
    by_cases h1 : ∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))
    · by_cases h2 : ∀ q ∈ Q, ¬ (q ∣ (step * ((j + d) % P) + b₁)) ∧ ¬ (q ∣ (step * ((j + d) % P) + b₂))
      · have h3 := hiff.mp ⟨h1, h2⟩
        simp only [eq_true h1, eq_true h2, eq_true h3, ↓reduceIte, mul_one]
      · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
            ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) :=
          fun ha => h2 (hiff.mpr ha).2
        simp only [eq_false h2, eq_false h3, ↓reduceIte, mul_zero]
    · have h3 : ¬ (∀ q ∈ Q, ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
          ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂)))) :=
        fun ha => h1 (hiff.mpr ha).1
      simp only [eq_false h1, eq_false h3, ↓reduceIte, zero_mul]
  rw [hauto_card]
  rw [crt_periodic_filter_card_prod Q hQ_pr
    (fun q j => ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
                ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))
    (fun q _ j => and_congr (not_congr (hper_dvd b₁ q j))
      (and_congr (not_congr (hper_dvd b₂ q j))
        (and_congr (not_congr (hper_dvd (step * d + b₁) q j))
          (not_congr (hper_dvd (step * d + b₂) q j)))))]
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hq_pr, hq5, hcop, hgap⟩ := hQ q hq
  -- Prime-local counting on Finset.range q via the 4 singleton hit-sets H1, H2, H3, H4!
  set H1 := (Finset.range q).filter (fun j => q ∣ (step * j + b₁))
  set H2 := (Finset.range q).filter (fun j => q ∣ (step * j + b₂))
  set H3 := (Finset.range q).filter (fun j => q ∣ (step * j + (step * d + b₁)))
  set H4 := (Finset.range q).filter (fun j => q ∣ (step * j + (step * d + b₂)))
  have hcard1 : H1.card = 1 :=
    (affine_single_prime_full_period_counts hq_pr hcop hb hgap).1
  have hcard2 : H2.card = 1 :=
    (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b₂ g) (by rwa [Nat.add_sub_cancel_left])).1
  have hcard3 : H3.card = 1 :=
    (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right _ g) (by rwa [Nat.add_sub_cancel_left])).1
  have hcard4 : H4.card = 1 :=
    (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right _ g) (by rwa [Nat.add_sub_cancel_left])).1
  obtain ⟨j1, hj1⟩ := Finset.card_eq_one.mp hcard1
  obtain ⟨j2, hj2⟩ := Finset.card_eq_one.mp hcard2
  obtain ⟨j3, hj3⟩ := Finset.card_eq_one.mp hcard3
  obtain ⟨j4, hj4⟩ := Finset.card_eq_one.mp hcard4
  -- Key characterization: H_a = H_b ↔ q ∣ (offset_a - offset_b) in ℤ!
  have hhit_eq_iff : ∀ (c₁ c₂ : ℕ) (x₁ x₂ : ℕ),
      (Finset.range q).filter (fun j => q ∣ (step * j + c₁)) = {x₁} →
      (Finset.range q).filter (fun j => q ∣ (step * j + c₂)) = {x₂} →
      (x₁ = x₂ ↔ ((q : ℤ) ∣ (c₁ : ℤ) - (c₂ : ℤ))) := by
    intro c₁ c₂ x₁ x₂ hx1 hx2
    have hm1 : x₁ ∈ (Finset.range q).filter (fun j => q ∣ (step * j + c₁)) := hx1 ▸ Finset.mem_singleton_self x₁
    have hm2 : x₂ ∈ (Finset.range q).filter (fun j => q ∣ (step * j + c₂)) := hx2 ▸ Finset.mem_singleton_self x₂
    obtain ⟨hx1_rng, hd1⟩ := Finset.mem_filter.mp hm1
    obtain ⟨hx2_rng, hd2⟩ := Finset.mem_filter.mp hm2
    constructor
    · rintro rfl
      have h1z : (q : ℤ) ∣ (step : ℤ) * (x₁ : ℤ) + (c₁ : ℤ) := by exact_mod_cast hd1
      have h2z : (q : ℤ) ∣ (step : ℤ) * (x₁ : ℤ) + (c₂ : ℤ) := by exact_mod_cast hd2
      have hdiff := dvd_sub h1z h2z
      have hrew : ((step : ℤ) * (x₁ : ℤ) + (c₁ : ℤ)) - ((step : ℤ) * (x₁ : ℤ) + (c₂ : ℤ)) =
          (c₁ : ℤ) - (c₂ : ℤ) := by ring
      rwa [hrew] at hdiff
    · intro hqz
      have h1z : (q : ℤ) ∣ (step : ℤ) * (x₁ : ℤ) + (c₁ : ℤ) := by exact_mod_cast hd1
      have hsub := dvd_sub h1z hqz
      have hrew : ((step : ℤ) * (x₁ : ℤ) + (c₁ : ℤ)) - ((c₁ : ℤ) - (c₂ : ℤ)) =
          (step : ℤ) * (x₁ : ℤ) + (c₂ : ℤ) := by ring
      rw [hrew] at hsub
      have hd12 : q ∣ (step * x₁ + c₂) := by exact_mod_cast hsub
      have hx1_in2 : x₁ ∈ (Finset.range q).filter (fun j => q ∣ (step * j + c₂)) :=
        Finset.mem_filter.mpr ⟨hx1_rng, hd12⟩
      rw [hx2] at hx1_in2
      exact Finset.mem_singleton.mp hx1_in2
  have hg_z : (b₂ : ℤ) - (b₁ : ℤ) = (g : ℤ) := by
    have := Nat.sub_add_cancel hb
    have hz : ((g : ℕ) : ℤ) + (b₁ : ℤ) = (b₂ : ℤ) := by exact_mod_cast this
    linarith
  have h12_ne : j1 ≠ j2 := by
    intro heq
    have hzd := (hhit_eq_iff b₁ b₂ j1 j2 hj1 hj2).mp heq
    have hneg : (q : ℤ) ∣ (g : ℤ) := by
      have : (g : ℤ) = -((b₁ : ℤ) - (b₂ : ℤ)) := by linarith
      rw [this]; exact dvd_neg.mpr hzd
    exact hgap (by exact_mod_cast hneg)
  have h34_ne : j3 ≠ j4 := by
    intro heq
    have hzd := (hhit_eq_iff (step * d + b₁) (step * d + b₂) j3 j4 hj3 hj4).mp heq
    have hneg : (q : ℤ) ∣ (g : ℤ) := by
      have : (g : ℤ) = -(((step * d + b₁ : ℕ) : ℤ) - ((step * d + b₂ : ℕ) : ℤ)) := by
        push_cast; linarith
      rw [this]; exact dvd_neg.mpr hzd
    exact hgap (by exact_mod_cast hneg)
  -- Complement identity: |filter (not in H1 ∪ H2 ∪ H3 ∪ H4)| + |{j1, j2, j3, j4}| = q
  have hU_eq : H1 ∪ H2 ∪ H3 ∪ H4 = {j1, j2, j3, j4} := by
    rw [hj1, hj2, hj3, hj4]; ext x; simp
  have hcomp_sum :
      ((Finset.range q).filter (fun j =>
        ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
        ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))).card +
      ({j1, j2, j3, j4} : Finset ℕ).card = q := by
    set S_open := (Finset.range q).filter (fun j =>
      ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) ∧
      ¬ (q ∣ (step * j + (step * d + b₁))) ∧ ¬ (q ∣ (step * j + (step * d + b₂))))
    rw [← hU_eq]
    have hdisj : Disjoint S_open (H1 ∪ H2 ∪ H3 ∪ H4) := by
      refine Finset.disjoint_left.mpr fun j hj1' hj2' => ?_
      simp only [S_open, H1, H2, H3, H4, Finset.mem_union, Finset.mem_filter] at hj1' hj2'
      tauto
    have hunion : S_open ∪ (H1 ∪ H2 ∪ H3 ∪ H4) = Finset.range q := by
      ext j; simp only [S_open, H1, H2, H3, H4, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  -- Exact pairwise equalities among j1, j2, j3, j4:
  have h13_iff : j1 = j3 ↔ q ∣ d := by
    rw [hhit_eq_iff b₁ (step * d + b₁) j1 j3 hj1 hj3]
    have hrew : (b₁ : ℤ) - ((step * d + b₁ : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ)) := by push_cast; ring
    rw [hrew, dvd_neg]
    have hnat : ((q : ℤ) ∣ (step : ℤ) * (d : ℤ)) ↔ q ∣ step * d := by
      constructor <;> intro h <;> exact_mod_cast h
    rw [hnat]
    exact ⟨fun hd => hcop.symm.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd step⟩
  have h24_iff : j2 = j4 ↔ q ∣ d := by
    rw [hhit_eq_iff b₂ (step * d + b₂) j2 j4 hj2 hj4]
    have hrew : (b₂ : ℤ) - ((step * d + b₂ : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ)) := by push_cast; ring
    rw [hrew, dvd_neg]
    have hnat : ((q : ℤ) ∣ (step : ℤ) * (d : ℤ)) ↔ q ∣ step * d := by
      constructor <;> intro h <;> exact_mod_cast h
    rw [hnat]
    exact ⟨fun hd => hcop.symm.dvd_of_dvd_mul_left hd, fun hd => dvd_mul_of_dvd_right hd step⟩
  have h14_iff : j1 = j4 ↔ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)) := by
    rw [hhit_eq_iff b₁ (step * d + b₂) j1 j4 hj1 hj4]
    have hrew : (b₁ : ℤ) - ((step * d + b₂ : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ) + (g : ℤ)) := by
      push_cast; linarith
    rw [hrew, dvd_neg]
  have h23_iff : j2 = j3 ↔ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) := by
    rw [hhit_eq_iff b₂ (step * d + b₁) j2 j3 hj2 hj3]
    have hrew : (b₂ : ℤ) - ((step * d + b₁ : ℕ) : ℤ) = -((step : ℤ) * (d : ℤ) - (g : ℤ)) := by
      push_cast; linarith
    rw [hrew, dvd_neg]
  have hcard4_eq : ({j1, j2, j3, j4} : Finset ℕ).card = twinAutocorrForbiddenCount step g q d := by
    unfold twinAutocorrForbiddenCount
    by_cases hqd : q ∣ d
    · simp only [hqd, ↓reduceIte]
      have h13 : j1 = j3 := h13_iff.mpr hqd
      have h24 : j2 = j4 := h24_iff.mpr hqd
      have hset : ({j1, j2, j3, j4} : Finset ℕ) = {j1, j2} := by
        rw [← h13, ← h24]; ext x; simp
      rw [hset, Finset.card_pair h12_ne]
    · simp only [hqd, ↓reduceIte]
      have h13 : j1 ≠ j3 := fun h => hqd (h13_iff.mp h)
      have h24 : j2 ≠ j4 := fun h => hqd (h24_iff.mp h)
      by_cases hhit3 : ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
                       ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))
      · simp only [hhit3, ↓reduceIte]
        have hnot_both : ¬ (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∧
                            ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) := by
          rintro ⟨hm, hp⟩
          have hadd := dvd_add hm hp
          have hrew : ((step : ℤ) * (d : ℤ) - (g : ℤ)) + ((step : ℤ) * (d : ℤ) + (g : ℤ)) =
              2 * ((step : ℤ) * (d : ℤ)) := by ring
          rw [hrew] at hadd
          have hnat : q ∣ 2 * (step * d) := by exact_mod_cast hadd
          have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hq_pr Nat.prime_two).mpr (by linarith)
          have hsd : q ∣ step * d := hcop2.dvd_of_dvd_mul_left hnat
          exact hqd (hcop.symm.dvd_of_dvd_mul_left hsd)
        rcases hhit3 with hm | hp
        · have h23 : j2 = j3 := h23_iff.mpr hm
          have h14 : j1 ≠ j4 := fun h => hnot_both ⟨hm, h14_iff.mp h⟩
          have hset : ({j1, j2, j3, j4} : Finset ℕ) = {j1, j2, j4} := by
            rw [← h23]; ext x; simp
          rw [hset]
          have hn1 : j1 ∉ ({j2, j4} : Finset ℕ) := by simp [h12_ne, h14]
          rw [Finset.card_insert_of_notMem hn1, Finset.card_pair h24]
        · have h14 : j1 = j4 := h14_iff.mpr hp
          have h23 : j2 ≠ j3 := fun h => hnot_both ⟨h23_iff.mp h, hp⟩
          have hset : ({j1, j2, j3, j4} : Finset ℕ) = {j1, j2, j3} := by
            rw [← h14]; ext x; simp; tauto
          rw [hset]
          have hn1 : j1 ∉ ({j2, j3} : Finset ℕ) := by simp [h12_ne, h13]
          rw [Finset.card_insert_of_notMem hn1, Finset.card_pair h23]
      · simp only [hhit3, ↓reduceIte]
        have h23 : j2 ≠ j3 := fun h => hhit3 (Or.inl (h23_iff.mp h))
        have h14 : j1 ≠ j4 := fun h => hhit3 (Or.inr (h14_iff.mp h))
        have hn1 : j1 ∉ ({j2, j3, j4} : Finset ℕ) := by simp [h12_ne, h13, h14]
        have hn2 : j2 ∉ ({j3, j4} : Finset ℕ) := by simp [h23, h24]
        rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
          Finset.card_pair h34_ne]
  rw [hcard4_eq] at hcomp_sum
  exact (Nat.sub_eq_of_eq_add hcomp_sum.symm).symm

end


end ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
