module

public import TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance

open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.Research.HarmonicAntiSyncFourSpeciesCRT
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds

@[expose] public section

attribute [local instance 10] Classical.propDecidable

-- ============================================================================
-- SECTION 1: EXACT PURE-ℤ PARSEVAL ORTHOGONAL MODE DECOMPOSITION OVER 2^|Q| - 1
-- ============================================================================

/-- Prime-local centered zero-mean wave `c_q(j) = q * 1_q(j) - (q - 2)` (`2` when open, `-(q - 2)` when hit). -/
def centeredPairWave (step b₁ b₂ q j : ℕ) : ℤ :=
  if ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then 2 else -((q - 2 : ℕ) : ℤ)

/-- Subset harmonic mode product `C_D(j) = ∏_{q ∈ D} c_q(j)`. -/
def modeWaveProd (step b₁ b₂ : ℕ) (D : Finset ℕ) (j : ℕ) : ℤ :=
  ∏ q ∈ D, centeredPairWave step b₁ b₂ q j

/-- Sliding-window sum of harmonic mode `D`: `W_D(a) = ∑_{i < L} C_D((a + i) % P)`. -/
def modeWindowSum (P L step b₁ b₂ : ℕ) (D : Finset ℕ) (a : ℕ) : ℤ :=
  ∑ i ∈ Finset.range L, modeWaveProd step b₁ b₂ D ((a + i) % P)

/-- Complement amplitude weight `∏_{q ∈ Q \ D} (q - 2)` for mode `D ⊆ Q`. -/
def modeComplementWeight (Q D : Finset ℕ) : ℤ :=
  ∏ q ∈ (Q \ D), ((q - 2 : ℕ) : ℤ)

/-- Pure-`ℤ` cyclic shift invariance on `Finset.range P`. -/
theorem sum_range_cyclic_shift_int {P : ℕ} (hP : 0 < P) (shift : ℕ) (g : ℕ → ℤ) :
    (∑ a ∈ Finset.range P, g ((a + shift) % P)) = ∑ a ∈ Finset.range P, g a := by
  refine Finset.sum_bij (fun a _ => (a + shift) % P) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a _; exact Finset.mem_range.mpr (Nat.mod_lt _ hP)
  · intro a1 ha1 a2 ha2 heq
    have h1 : a1 < P := Finset.mem_range.mp ha1
    have h2 : a2 < P := Finset.mem_range.mp ha2
    have hle_eq : ∀ u v : ℕ, u ≤ v → v < P → (u + shift) % P = (v + shift) % P → u = v := by
      intro u v huv hvP hm
      have hsum : (v - u) + (u + shift) = v + shift := by linarith [Nat.sub_add_cancel huv]
      have hd : P ∣ v - u := by
        have h1' : (u + shift) % P = ((v - u) + (u + shift)) % P := by rw [hsum, hm]
        have h2' : ((v - u) % P + (u + shift) % P) % P = (u + shift) % P := by
          rw [← Nat.add_mod, ← h1']
        have hlt1 : (v - u) % P < P := Nat.mod_lt _ hP
        have hlt2 : (u + shift) % P < P := Nat.mod_lt _ hP
        by_cases hs : (v - u) % P + (u + shift) % P < P
        · rw [Nat.mod_eq_of_lt hs] at h2'; exact Nat.dvd_of_mod_eq_zero (by linarith)
        · have hge := Nat.le_of_not_gt hs
          have hsub_lt : (v - u) % P + (u + shift) % P - P < P := by linarith [Nat.sub_add_cancel hge]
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
    refine ⟨a, Finset.mem_range.mpr (Nat.mod_lt _ hP), ?_⟩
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

/-- **`R7.1`:** Centered Prime-Wave Zero Mean & Exact `2^{|Q|} - 1` Window-Discrepancy Expansion:
    1. `(q - 2) + c_q(j) = q * 1_q(j)`;
    2. `∑_{j < q} c_q(j) = 0`;
    3. `P * N_Tw(a) - L * Tw = ∑_{∅ ≠ D ⊆ Q} (∏_{q ∈ Q \ D} (q - 2)) * W_D(a)`! -/
theorem centeredPairWave_zero_mean_and_window_powerset_expansion
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let f := harmonicBothOpenInd Q step b₁ b₂
    (∀ q ∈ Q, ∀ j : ℕ,
      ((q - 2 : ℕ) : ℤ) + centeredPairWave step b₁ b₂ q j =
        (q : ℤ) * (if ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then 1 else 0)) ∧
    (∀ q ∈ Q, (∑ j ∈ Finset.range q, centeredPairWave step b₁ b₂ q j) = 0) ∧
    (∀ a : ℕ,
      (P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (Tw : ℤ) =
        ∑ D ∈ Q.powerset.erase ∅,
          modeComplementWeight Q D * modeWindowSum P L step b₁ b₂ D a) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set f := harmonicBothOpenInd Q step b₁ b₂
  have hloc : ∀ q ∈ Q, ∀ j : ℕ,
      ((q - 2 : ℕ) : ℤ) + centeredPairWave step b₁ b₂ q j =
        (q : ℤ) * (if ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then 1 else 0) := by
    intro q hq j
    have hq2 : 2 ≤ q := by linarith [(hQ q hq).2.1]
    have hsub : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := Nat.cast_sub hq2
    unfold centeredPairWave
    by_cases ho : ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂))
    · simp only [eq_true ho, ↓reduceIte, mul_one]; linarith
    · simp only [eq_false ho, ↓reduceIte, mul_zero]; ring
  have hzero : ∀ q ∈ Q, (∑ j ∈ Finset.range q, centeredPairWave step b₁ b₂ q j) = 0 := by
    intro q hq
    obtain ⟨hq_pr, hq5, hcop, hgap⟩ := hQ q hq
    have hsum_loc : (∑ j ∈ Finset.range q, (((q - 2 : ℕ) : ℤ) + centeredPairWave step b₁ b₂ q j)) =
        ∑ j ∈ Finset.range q,
          (q : ℤ) * (if ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then 1 else 0) :=
      Finset.sum_congr rfl fun j _ => hloc q hq j
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_loc
    have hcard_open : (∑ j ∈ Finset.range q,
        (if ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then (1 : ℤ) else 0)) =
        ((q - 2 : ℕ) : ℤ) := by
      have hnat := (affine_single_prime_full_period_counts hq_pr hcop hb hgap).2.2.2.2
      have hcf : ((Finset.range q).filter
          (fun j => ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)))).card =
          ∑ j ∈ Finset.range q,
            if ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then 1 else 0 :=
        Finset.card_filter _ _
      rw [hcf] at hnat
      have hz : ((∑ j ∈ Finset.range q,
          if ¬ (q ∣ (step * j + b₁)) ∧ ¬ (q ∣ (step * j + b₂)) then (1 : ℕ) else 0 : ℕ) : ℤ) =
          ((q - 2 : ℕ) : ℤ) := by exact_mod_cast hnat
      rw [Nat.cast_sum] at hz
      rw [← hz]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    rw [hcard_open] at hsum_loc
    linarith
  have hpoint : ∀ x : ℕ,
      (P : ℤ) * (f x : ℤ) - (Tw : ℤ) =
        ∑ D ∈ Q.powerset.erase ∅, modeComplementWeight Q D * modeWaveProd step b₁ b₂ D x := by
    intro x
    have hprod_ind : (P : ℤ) * (f x : ℤ) =
        ∏ q ∈ Q, (centeredPairWave step b₁ b₂ q x + ((q - 2 : ℕ) : ℤ)) := by
      rw [Finset.prod_congr rfl fun q hq => by rw [add_comm, hloc q hq x], Finset.prod_mul_distrib]
      have hP_cast : (P : ℤ) = ∏ q ∈ Q, (q : ℤ) := by dsimp [P]; push_cast; rfl
      rw [hP_cast]
      congr 1
      unfold f harmonicBothOpenInd
      by_cases hall : ∀ q ∈ Q, ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))
      · simp only [eq_true hall, ↓reduceIte, Nat.cast_one]
        symm
        exact Finset.prod_eq_one fun q hq => by simp only [eq_true (hall q hq), ↓reduceIte]
      · simp only [eq_false hall, ↓reduceIte, Nat.cast_zero]
        push Not at hall
        obtain ⟨q0, hq0, hbad⟩ := hall
        have hbad' : ¬ (¬ (q0 ∣ (step * x + b₁)) ∧ ¬ (q0 ∣ (step * x + b₂))) := by tauto
        symm
        exact Finset.prod_eq_zero hq0 (by simp only [eq_false hbad', ↓reduceIte])
    have hexp := Finset.prod_add (fun q => centeredPairWave step b₁ b₂ q x) (fun q => ((q - 2 : ℕ) : ℤ)) Q
    rw [hprod_ind, hexp]
    have hemp_mem : (∅ : Finset ℕ) ∈ Q.powerset := Finset.empty_mem_powerset Q
    rw [← Finset.add_sum_erase Q.powerset _ hemp_mem]
    have hemp_term : (∏ q ∈ (∅ : Finset ℕ), centeredPairWave step b₁ b₂ q x) * (∏ q ∈ Q \ ∅, ((q - 2 : ℕ) : ℤ)) =
        (Tw : ℤ) := by
      rw [Finset.sdiff_empty, Finset.prod_empty, one_mul]
      dsimp [Tw]; push_cast; rfl
    rw [hemp_term, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun D _ => ?_
    exact mul_comm _ _
  refine ⟨hloc, hzero, fun a => ?_⟩
  have hsum_pt : (∑ i ∈ Finset.range L, ((P : ℤ) * (f ((a + i) % P) : ℤ) - (Tw : ℤ))) =
      ∑ i ∈ Finset.range L, ∑ D ∈ Q.powerset.erase ∅,
        modeComplementWeight Q D * modeWaveProd step b₁ b₂ D ((a + i) % P) :=
    Finset.sum_congr rfl fun i _ => hpoint ((a + i) % P)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_pt
  have hwin_cast : (∑ i ∈ Finset.range L, (f ((a + i) % P) : ℤ)) = (slidingWindowCount P L f a : ℤ) := by
    unfold slidingWindowCount; push_cast; rfl
  rw [hwin_cast] at hsum_pt
  rw [hsum_pt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← Finset.mul_sum]; rfl

/-- **`R7.2`:** Exact Pure-`ℤ` CRT Mode Orthogonality (ZERO `ℂ`!):
    any two distinct subsets `D₁, D₂ ⊆ Q` (`D₁ ≠ D₂`) have identically ZERO inner product over `ℤ/Pℤ`,
    both pointwise at arbitrary shifts `(i₁, i₂)` AND as sliding-window sums `W_{D₁}, W_{D₂}`! -/
theorem crt_mode_orthogonality_over_period
    (Q D₁ D₂ : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hD1 : D₁ ⊆ Q) (hD2 : D₂ ⊆ Q) (hne : D₁ ≠ D₂) :
    let P := ∏ q ∈ Q, q
    (∀ i₁ i₂ : ℕ,
      (∑ a ∈ Finset.range P,
        modeWaveProd step b₁ b₂ D₁ ((a + i₁) % P) *
        modeWaveProd step b₁ b₂ D₂ ((a + i₂) % P)) = 0) ∧
    (∑ a ∈ Finset.range P,
      modeWindowSum P L step b₁ b₂ D₁ a * modeWindowSum P L step b₁ b₂ D₂ a) = 0 := by
  dsimp only
  set P := ∏ q ∈ Q, q
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have hzero_q := (centeredPairWave_zero_mean_and_window_powerset_expansion Q (L := L) hb hQ).2.1
  have hper_c : ∀ (q x : ℕ), centeredPairWave step b₁ b₂ q x = centeredPairWave step b₁ b₂ q (x % q) := by
    intro q x
    unfold centeredPairWave
    have hd1 : (q ∣ (step * x + b₁)) ↔ (q ∣ (step * (x % q) + b₁)) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * x) b₁ q, Nat.mul_mod step x q,
        Nat.add_mod (step * (x % q)) b₁ q, Nat.mul_mod step (x % q) q, Nat.mod_mod]
    have hd2 : (q ∣ (step * x + b₂)) ↔ (q ∣ (step * (x % q) + b₂)) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * x) b₂ q, Nat.mul_mod step x q,
        Nat.add_mod (step * (x % q)) b₂ q, Nat.mul_mod step (x % q) q, Nat.mod_mod]
    by_cases h : ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))
    · have h' : ¬ (q ∣ (step * (x % q) + b₁)) ∧ ¬ (q ∣ (step * (x % q) + b₂)) :=
        ⟨fun d => h.1 (hd1.mpr d), fun d => h.2 (hd2.mpr d)⟩
      simp only [eq_true h, eq_true h', ↓reduceIte]
    · have h' : ¬ (¬ (q ∣ (step * (x % q) + b₁)) ∧ ¬ (q ∣ (step * (x % q) + b₂))) :=
        fun ha => h ⟨fun d => ha.1 (hd1.mp d), fun d => ha.2 (hd2.mp d)⟩
      simp only [eq_false h, eq_false h', ↓reduceIte]
  -- Core asymmetric helper: if q ∈ A \ B with A, B ⊆ Q, then ∑_{a < P} C_A(a+i₁) * C_B(a+i₂) = 0
  have hasym : ∀ (A B : Finset ℕ) (q0 : ℕ), A ⊆ Q → B ⊆ Q → q0 ∈ A → q0 ∉ B →
      ∀ i₁ i₂ : ℕ,
        (∑ a ∈ Finset.range P,
          modeWaveProd step b₁ b₂ A ((a + i₁) % P) *
          modeWaveProd step b₁ b₂ B ((a + i₂) % P)) = 0 := by
    intro A B q0 hA hB hq0A hq0nB i₁ i₂
    have hq0Q : q0 ∈ Q := hA hq0A
    have hq0_pr : Nat.Prime q0 := (hQ q0 hq0Q).1
    set Q' := Q.erase q0
    set P' := ∏ r ∈ Q', r
    have hP_eq : P = q0 * P' := (Finset.mul_prod_erase Q id hq0Q).symm
    have hP'_pos : 0 < P' := Finset.prod_pos fun r hr => (hQ r (Finset.mem_of_mem_erase hr)).1.pos
    have hcop : Nat.Coprime q0 P' := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hne_qr : q0 ≠ r := (Finset.ne_of_mem_erase hr).symm
      exact (Nat.coprime_primes hq0_pr (hQ r (Finset.mem_of_mem_erase hr)).1).mpr hne_qr
    -- Factor every term into (q0-part depending only on a % q0) * (P'-part depending only on a % P')!
    have hterm_split : ∀ a : ℕ,
        modeWaveProd step b₁ b₂ A ((a + i₁) % P) * modeWaveProd step b₁ b₂ B ((a + i₂) % P) =
        centeredPairWave step b₁ b₂ q0 ((a % q0 + i₁) % q0) *
          (modeWaveProd step b₁ b₂ (A.erase q0) (a % P' + i₁) *
           modeWaveProd step b₁ b₂ B (a % P' + i₂)) := by
      intro a
      unfold modeWaveProd
      rw [← Finset.mul_prod_erase A _ hq0A]
      have hq0_dvd_P : q0 ∣ P := hP_eq ▸ dvd_mul_right q0 P'
      have hq0_arg : centeredPairWave step b₁ b₂ q0 ((a + i₁) % P) =
          centeredPairWave step b₁ b₂ q0 ((a % q0 + i₁) % q0) := by
        rw [hper_c q0 ((a + i₁) % P), Nat.mod_mod_of_dvd (a + i₁) hq0_dvd_P,
          hper_c q0 ((a % q0 + i₁) % q0), Nat.mod_mod]
        have hm : (a + i₁) % q0 = (a % q0 + i₁) % q0 := by
          rw [Nat.add_mod a i₁ q0, Nat.add_mod (a % q0) i₁ q0, Nat.mod_mod]
        rw [hm]
      have hmod_r : ∀ (S : Finset ℕ) (hS : S ⊆ Q') (sh : ℕ),
          (∏ r ∈ S, centeredPairWave step b₁ b₂ r ((a + sh) % P)) =
          ∏ r ∈ S, centeredPairWave step b₁ b₂ r (a % P' + sh) := by
        intro S hS sh
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrQ' : r ∈ Q' := hS hr
        have hr_dvd_P' : r ∣ P' := Finset.dvd_prod_of_mem id hrQ'
        have hr_dvd_P : r ∣ P := hP_eq ▸ dvd_mul_of_dvd_right hr_dvd_P' q0
        rw [hper_c r ((a + sh) % P), Nat.mod_mod_of_dvd (a + sh) hr_dvd_P,
          hper_c r (a % P' + sh)]
        have hm : (a + sh) % r = (a % P' + sh) % r := by
          rw [Nat.add_mod a sh r, Nat.add_mod (a % P') sh r, Nat.mod_mod_of_dvd a hr_dvd_P']
        rw [hm]
      have hAe_sub : A.erase q0 ⊆ Q' := Finset.erase_subset_erase q0 hA
      have hB_sub : B ⊆ Q' := fun r hr => Finset.mem_erase.mpr ⟨fun h => hq0nB (h ▸ hr), hB hr⟩
      rw [hq0_arg, hmod_r (A.erase q0) hAe_sub i₁, hmod_r B hB_sub i₂]; ring
    rw [Finset.sum_congr rfl fun a _ => hterm_split a]
    -- CRT bijection Finset.range P ↔ Finset.range q0 ×ˢ Finset.range P'
    have hsum_crt :
        (∑ a ∈ Finset.range P,
          centeredPairWave step b₁ b₂ q0 ((a % q0 + i₁) % q0) *
            (modeWaveProd step b₁ b₂ (A.erase q0) (a % P' + i₁) *
             modeWaveProd step b₁ b₂ B (a % P' + i₂))) =
        ∑ p ∈ (Finset.range q0 ×ˢ Finset.range P'),
          centeredPairWave step b₁ b₂ q0 ((p.1 + i₁) % q0) *
            (modeWaveProd step b₁ b₂ (A.erase q0) (p.2 + i₁) *
             modeWaveProd step b₁ b₂ B (p.2 + i₂)) := by
      refine Finset.sum_bij (fun a _ => (a % q0, a % P')) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a _
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq0_pr.pos),
          Finset.mem_range.mpr (Nat.mod_lt a hP'_pos)⟩
      · intro a1 ha1 a2 ha2 heq
        have h1 : a1 < q0 * P' := hP_eq ▸ Finset.mem_range.mp ha1
        have h2 : a2 < q0 * P' := hP_eq ▸ Finset.mem_range.mp ha2
        have hm1 : a1 ≡ a2 [MOD q0] := congrArg Prod.fst heq
        have hm2 : a1 ≡ a2 [MOD P'] := congrArg Prod.snd heq
        have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
        change a1 % (q0 * P') = a2 % (q0 * P') at hm
        rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
      · rintro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        have hx_lt : x < q0 := Finset.mem_range.mp hx
        have hy_lt : y < P' := Finset.mem_range.mp hy
        set cr := Nat.chineseRemainder hcop x y
        set c := cr.val % (q0 * P')
        have hc_lt : c < P := hP_eq.symm ▸ Nat.mod_lt cr.val (Nat.mul_pos hq0_pr.pos hP'_pos)
        have hcx : c % q0 = x := by
          calc c % q0 = cr.val % q0 := Nat.mod_mod_of_dvd cr.val (dvd_mul_right q0 P')
            _ = x % q0 := cr.property.1
            _ = x := Nat.mod_eq_of_lt hx_lt
        have hcy : c % P' = y := by
          calc c % P' = cr.val % P' := Nat.mod_mod_of_dvd cr.val (dvd_mul_left P' q0)
            _ = y % P' := cr.property.2
            _ = y := Nat.mod_eq_of_lt hy_lt
        exact ⟨c, Finset.mem_range.mpr hc_lt, Prod.ext hcx hcy⟩
    rw [hsum_crt, Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_range_cyclic_shift_int hq0_pr.pos i₁ (centeredPairWave step b₁ b₂ q0),
      hzero_q q0 hq0Q, zero_mul]
  have hpt : ∀ i₁ i₂ : ℕ,
      (∑ a ∈ Finset.range P,
        modeWaveProd step b₁ b₂ D₁ ((a + i₁) % P) *
        modeWaveProd step b₁ b₂ D₂ ((a + i₂) % P)) = 0 := by
    intro i₁ i₂
    have hex : (∃ q0 ∈ D₁, q0 ∉ D₂) ∨ (∃ q0 ∈ D₂, q0 ∉ D₁) := by
      by_contra hnone
      push Not at hnone
      exact hne (Finset.Subset.antisymm hnone.1 hnone.2)
    rcases hex with ⟨q0, h1, h2⟩ | ⟨q0, h1, h2⟩
    · exact hasym D₁ D₂ q0 hD1 hD2 h1 h2 i₁ i₂
    · have hcomm := hasym D₂ D₁ q0 hD2 hD1 h1 h2 i₂ i₁
      rw [← hcomm]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨hpt, ?_⟩
  unfold modeWindowSum
  have hexp : ∀ a ∈ Finset.range P,
      (∑ i ∈ Finset.range L, modeWaveProd step b₁ b₂ D₁ ((a + i) % P)) *
      (∑ j ∈ Finset.range L, modeWaveProd step b₁ b₂ D₂ ((a + j) % P)) =
      ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        modeWaveProd step b₁ b₂ D₁ ((a + i) % P) * modeWaveProd step b₁ b₂ D₂ ((a + j) % P) := by
    intro a _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hpt i j

/-- **`R7.3`:** Exact Pure-`ℤ` Parseval Orthogonal Decomposition of Sliding-Window Variance:
    `Var(L; Q) = ∑_{∅ ≠ D ⊆ Q} (∏_{q ∈ Q \ D} (q - 2))^2 * ∑_{a < P} W_D(a)^2` (ZERO `ℂ`!),
    PLUS exact periodicity `W_{{q}}(L + q) = W_{{q}}(L)` for every single-prime mode! -/
theorem exact_pure_int_parseval_window_variance_decomposition
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁))) :
    let P := ∏ q ∈ Q, q
    let f := harmonicBothOpenInd Q step b₁ b₂
    windowClippingVarianceInt P L f =
      ∑ D ∈ Q.powerset.erase ∅,
        (modeComplementWeight Q D) ^ 2 *
          (∑ a ∈ Finset.range P, (modeWindowSum P L step b₁ b₂ D a) ^ 2) ∧
    (∀ q ∈ Q, ∀ a : ℕ,
      modeWindowSum P (L + q) step b₁ b₂ {q} a = modeWindowSum P L step b₁ b₂ {q} a) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set f := harmonicBothOpenInd Q step b₁ b₂
  set M := Q.powerset.erase ∅
  have hexp_base := centeredPairWave_zero_mean_and_window_powerset_expansion Q (L := L) hb hQ
  have hSf : periodicTotal P f = Tw :=
    (closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ).1
  refine ⟨?_, ?_⟩
  · unfold windowClippingVarianceInt
    rw [hSf]
    have hsq_term : ∀ a ∈ Finset.range P,
        ((P : ℤ) * (slidingWindowCount P L f a : ℤ) - (L : ℤ) * (Tw : ℤ)) ^ 2 =
        ∑ D₁ ∈ M, ∑ D₂ ∈ M,
          (modeComplementWeight Q D₁ * modeComplementWeight Q D₂) *
            (modeWindowSum P L step b₁ b₂ D₁ a * modeWindowSum P L step b₁ b₂ D₂ a) := by
      intro a _
      rw [hexp_base.2.2 a, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun D₂ _ => by ring
    rw [Finset.sum_congr rfl hsq_term, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D₁ hD1 => ?_
    rw [Finset.sum_comm]
    have hD1_sub : D₁ ⊆ Q := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD1)
    have hdiag : (∑ D₂ ∈ M, ∑ a ∈ Finset.range P,
        (modeComplementWeight Q D₁ * modeComplementWeight Q D₂) *
          (modeWindowSum P L step b₁ b₂ D₁ a * modeWindowSum P L step b₁ b₂ D₂ a)) =
        ∑ a ∈ Finset.range P,
          (modeComplementWeight Q D₁ * modeComplementWeight Q D₁) *
            (modeWindowSum P L step b₁ b₂ D₁ a * modeWindowSum P L step b₁ b₂ D₁ a) := by
      rw [Finset.sum_eq_single D₁]
      · intro D₂ hD2 hne
        have hD2_sub : D₂ ⊆ Q := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD2)
        rw [← Finset.mul_sum,
          (crt_mode_orthogonality_over_period Q D₁ D₂ (L := L) hb hQ hD1_sub hD2_sub hne.symm).2,
          mul_zero]
      · intro hnot; exact False.elim (hnot hD1)
    rw [hdiag, ← Finset.mul_sum, ← sq]
    congr 1
    exact Finset.sum_congr rfl fun a _ => (sq _).symm
  · intro q hq a
    unfold modeWindowSum modeWaveProd
    rw [Finset.sum_range_add]
    have htail0 : (∑ i ∈ Finset.range q, ∏ r ∈ ({q} : Finset ℕ),
        centeredPairWave step b₁ b₂ r ((a + (L + i)) % P)) = 0 := by
      have hqP : q ∣ P := Finset.dvd_prod_of_mem id hq
      have hper_q : ∀ x : ℕ, centeredPairWave step b₁ b₂ q x = centeredPairWave step b₁ b₂ q (x % q) := by
        intro x; unfold centeredPairWave
        have hd1 : (q ∣ (step * x + b₁)) ↔ (q ∣ (step * (x % q) + b₁)) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
            Nat.add_mod (step * x) b₁ q, Nat.mul_mod step x q,
            Nat.add_mod (step * (x % q)) b₁ q, Nat.mul_mod step (x % q) q, Nat.mod_mod]
        have hd2 : (q ∣ (step * x + b₂)) ↔ (q ∣ (step * (x % q) + b₂)) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
            Nat.add_mod (step * x) b₂ q, Nat.mul_mod step x q,
            Nat.add_mod (step * (x % q)) b₂ q, Nat.mul_mod step (x % q) q, Nat.mod_mod]
        by_cases h : ¬ (q ∣ (step * x + b₁)) ∧ ¬ (q ∣ (step * x + b₂))
        · have h' : ¬ (q ∣ (step * (x % q) + b₁)) ∧ ¬ (q ∣ (step * (x % q) + b₂)) :=
            ⟨fun d => h.1 (hd1.mpr d), fun d => h.2 (hd2.mpr d)⟩
          simp only [eq_true h, eq_true h', ↓reduceIte]
        · have h' : ¬ (¬ (q ∣ (step * (x % q) + b₁)) ∧ ¬ (q ∣ (step * (x % q) + b₂))) :=
            fun ha => h ⟨fun d => ha.1 (hd1.mp d), fun d => ha.2 (hd2.mp d)⟩
          simp only [eq_false h, eq_false h', ↓reduceIte]
      have hcongr : (∑ i ∈ Finset.range q, ∏ r ∈ ({q} : Finset ℕ),
          centeredPairWave step b₁ b₂ r ((a + (L + i)) % P)) =
          ∑ i ∈ Finset.range q, centeredPairWave step b₁ b₂ q ((i + (a + L)) % q) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.prod_singleton, hper_q ((a + (L + i)) % P), Nat.mod_mod_of_dvd _ hqP,
          show a + (L + i) = i + (a + L) by ring]
      rw [hcongr, sum_range_cyclic_shift_int (hQ q hq).1.pos (a + L), hexp_base.2.1 q hq]
    rw [htail0, add_zero]

-- ============================================================================
-- SECTION 2: SINGLE-HIT EXACT CLOSED-FORM VARIANCE & SUB-BINOMIAL LAWS
-- ============================================================================

/-- Elementary pure-`ℕ` triangle sum `2 * ∑_{d ∈ Ico 1 L} (L - d) = L * (L - 1)`. -/
theorem two_mul_sum_Ico_sub (L : ℕ) :
    2 * (∑ d ∈ Finset.Ico 1 L, (L - d)) = L * (L - 1) := by
  induction L with
  | zero => simp
  | succ k ih =>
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
      rw [hsplit, Finset.sum_insert hnot]
      have hadd : (∑ d ∈ Finset.Ico 1 (m + 1), (m + 2 - d)) =
          (∑ d ∈ Finset.Ico 1 (m + 1), (m + 1 - d)) + m := by
        have hstep : ∀ d ∈ Finset.Ico 1 (m + 1), m + 2 - d = (m + 1 - d) + 1 := by
          intro d hd
          have hdm : d ≤ m + 1 := le_of_lt (Finset.mem_Ico.mp hd).2
          have h1 := Nat.sub_add_cancel hdm
          have h2 := Nat.sub_add_cancel (le_trans hdm (Nat.le_succ _))
          linarith
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
          Nat.add_sub_cancel, smul_eq_mul, mul_one]
      have htop : m + 2 - (m + 1) = 1 := by linarith [Nat.sub_add_cancel (show m + 1 ≤ m + 2 by linarith)]
      rw [htop, hadd]
      have h1 : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
      have h2 : (m + 2) - 1 = m + 1 := by linarith [Nat.sub_add_cancel (show 1 ≤ m + 2 by linarith)]
      rw [h1] at ih; rw [h2]
      nlinarith

/-- Helper: when `step * L + g < q` and `∀ d ∈ Ico 1 L, step * d ≠ g`, every lag `1 ≤ d < L`
    has ZERO resonances (`twinAutocorrForbiddenCount step g q d = 4`)! -/
theorem single_hit_forbidden_count_eq_four
    {step g q L d : ℕ} (hstep : 0 < step) (hcut : step * L + g < q) (hd : d ∈ Finset.Ico 1 L)
    (hne_g : step * d ≠ g) :
    twinAutocorrForbiddenCount step g q d = 4 := by
  obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
  have hd_lt_q : d < q := by
    have h1 : d ≤ step * d := Nat.le_mul_of_pos_left d hstep
    have h2 : step * d ≤ step * L := Nat.mul_le_mul_left step (le_of_lt hdL)
    linarith
  have hnd_d : ¬ (q ∣ d) := fun h => by linarith [Nat.le_of_dvd (by linarith) h]
  have hsd_lt : step * d + g < q := by
    have : step * d ≤ step * L := Nat.mul_le_mul_left step (le_of_lt hdL)
    linarith
  have hnd_plus : ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ)) := by
    intro h
    have hnat : q ∣ step * d + g := by exact_mod_cast h
    have hpos : 0 < step * d + g := by nlinarith
    linarith [Nat.le_of_dvd hpos hnat]
  have hnd_minus : ¬ ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) := by
    intro h
    rcases lt_or_gt_of_ne hne_g with hlt | hgt
    · have hneg : (q : ℤ) ∣ (g : ℤ) - (step : ℤ) * (d : ℤ) := by
        have : (g : ℤ) - (step : ℤ) * (d : ℤ) = -((step : ℤ) * (d : ℤ) - (g : ℤ)) := by ring
        rw [this]; exact dvd_neg.mpr h
      have hsub_z : ((g - step * d : ℕ) : ℤ) = (g : ℤ) - (step : ℤ) * (d : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
      rw [← hsub_z] at hneg
      have hnat : q ∣ g - step * d := by exact_mod_cast hneg
      have hpos : 0 < g - step * d := Nat.sub_pos_of_lt hlt
      linarith [Nat.le_of_dvd hpos hnat, Nat.sub_le g (step * d)]
    · have hsub_z : ((step * d - g : ℕ) : ℤ) = (step : ℤ) * (d : ℤ) - (g : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hgt)]; push_cast; rfl
      rw [← hsub_z] at h
      have hnat : q ∣ step * d - g := by exact_mod_cast h
      have hpos : 0 < step * d - g := Nat.sub_pos_of_lt hgt
      linarith [Nat.le_of_dvd hpos hnat, Nat.sub_le (step * d) g]
  unfold twinAutocorrForbiddenCount
  have hor : ¬ (((q : ℤ) ∣ (step : ℤ) * (d : ℤ) - (g : ℤ)) ∨
                ((q : ℤ) ∣ (step : ℤ) * (d : ℤ) + (g : ℤ))) :=
    not_or.mpr ⟨hnd_minus, hnd_plus⟩
  simp only [eq_false hnd_d, eq_false hor, ↓reduceIte]

/-- **`R7.4`:** Pure Single-Hit Exact Closed-Form Variance, Strict Sub-Binomial Law (`Fano ≤ 1 - δ < 1`),
    and Unconditional Zero-Window Survival Bound `|S_zero| * (L * Tw) ≤ P * (P - Tw)`! -/
theorem single_hit_exact_closed_form_variance_and_sub_binomial
    (Q : Finset ℕ) {step b₁ b₂ L : ℕ} (hb : b₁ ≤ b₂)
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      step * L + (b₂ - b₁) < q)
    (hne_g : ∀ d ∈ Finset.Ico 1 L, step * d ≠ b₂ - b₁) :
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let C4 := ∏ q ∈ Q, (q - 4)
    let f := harmonicBothOpenInd Q step b₁ b₂
    let S_zero := (Finset.range P).filter (fun a => slidingWindowCount P L f a = 0)
    windowClippingVarianceInt P L f =
      (P : ℤ) * (L : ℤ) * (Tw : ℤ) * ((P : ℤ) - (Tw : ℤ)) -
      (P : ℤ) * ((L * (L - 1) : ℕ) : ℤ) * ((Tw : ℤ) ^ 2 - (P : ℤ) * (C4 : ℤ)) ∧
    windowClippingVarianceInt P L f ≤ (P : ℤ) * (L : ℤ) * (Tw : ℤ) * ((P : ℤ) - (Tw : ℤ)) ∧
    windowClippingVarianceInt P L f ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) ∧
    (0 < L → S_zero.card * (L * Tw) ≤ P * (P - Tw)) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set C4 := ∏ q ∈ Q, (q - 4)
  set f := harmonicBothOpenInd Q step b₁ b₂
  have hQ4 : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) :=
    fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1, (hQ q hq).2.2.2.1⟩
  have hcrit := closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ4
  have hsum_c4 : (2 * ∑ d ∈ Finset.Ico 1 L, (L - d) *
      ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)) = (L * (L - 1)) * C4 := by
    have hconst : ∀ d ∈ Finset.Ico 1 L,
        (L - d) * (∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)) =
        (L - d) * C4 := by
      intro d hd
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hstep : 0 < step := by
        rcases Nat.eq_zero_or_pos step with rfl | hpos
        · exfalso
          have hq1 : q = 1 := by simpa [Nat.Coprime] using (hQ q hq).2.2.1
          linarith [(hQ q hq).2.1]
        · exact hpos
      rw [single_hit_forbidden_count_eq_four hstep (hQ q hq).2.2.2.2 hd (hne_g d hd)]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← mul_assoc, two_mul_sum_Ico_sub L]
  have hclosed : windowClippingVarianceInt P L f =
      (P : ℤ) * (L : ℤ) * (Tw : ℤ) * ((P : ℤ) - (Tw : ℤ)) -
      (P : ℤ) * ((L * (L - 1) : ℕ) : ℤ) * ((Tw : ℤ) ^ 2 - (P : ℤ) * (C4 : ℤ)) := by
    rw [hcrit.2.2.1, hsum_c4]
    have hL2 : ((L * (L - 1) : ℕ) : ℤ) + (L : ℤ) = (L : ℤ) ^ 2 := by
      cases L with
      | zero => simp
      | succ k =>
        have : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [this]; push_cast; ring
    have hcast : ((L * Tw + L * (L - 1) * C4 : ℕ) : ℤ) =
        (L : ℤ) * (Tw : ℤ) + ((L * (L - 1) : ℕ) : ℤ) * (C4 : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    change (P : ℤ) ^ 2 * ((L * Tw + L * (L - 1) * C4 : ℕ) : ℤ) - (P : ℤ) * ((L : ℤ) * (Tw : ℤ)) ^ 2 = _
    rw [hcast]
    linear_combination (P : ℤ) * (Tw : ℤ) ^ 2 * hL2
  have hPC4_le : P * C4 ≤ Tw ^ 2 := by
    dsimp [P, C4, Tw]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun q hq =>
      le_of_lt (crt_autocorr_generic_anti_bunching_and_resonance_laws (hQ q hq).2.1).1.2
  have hdiff_nn : (0 : ℤ) ≤ (Tw : ℤ) ^ 2 - (P : ℤ) * (C4 : ℤ) := by
    have hz : ((P * C4 : ℕ) : ℤ) ≤ ((Tw ^ 2 : ℕ) : ℤ) := by exact_mod_cast hPC4_le
    push_cast at hz; linarith
  have hsub_bin : windowClippingVarianceInt P L f ≤
      (P : ℤ) * (L : ℤ) * (Tw : ℤ) * ((P : ℤ) - (Tw : ℤ)) := by
    rw [hclosed]
    have hprod_nn : (0 : ℤ) ≤ (P : ℤ) * ((L * (L - 1) : ℕ) : ℤ) * ((Tw : ℤ) ^ 2 - (P : ℤ) * (C4 : ℤ)) := by
      positivity
    linarith
  have hTw_le_P : Tw ≤ P := Finset.prod_le_prod fun q _ => Nat.sub_le q 2
  have hsub_pois : windowClippingVarianceInt P L f ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) := by
    have hnn : (0 : ℤ) ≤ (P : ℤ) * (L : ℤ) * (Tw : ℤ) * (Tw : ℤ) := by positivity
    linarith
  refine ⟨hclosed, hsub_bin, hsub_pois, fun hLpos => ?_⟩
  have hcheb := hcrit.2.2.2.2.1
  rw [← hcrit.2.2.1] at hcheb
  have hle_z : (((Finset.range P).filter (fun a => slidingWindowCount P L f a = 0)).card : ℤ) *
      ((L : ℤ) * (Tw : ℤ)) ^ 2 ≤
      (P : ℤ) * (L : ℤ) * (Tw : ℤ) * ((P : ℤ) - (Tw : ℤ)) := le_trans hcheb hsub_bin
  have hTw_pos : 0 < Tw := Finset.prod_pos fun q hq => by
    have hq5 := (hQ q hq).2.1
    linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]
  have hLT_pos : (0 : ℤ) < (L : ℤ) * (Tw : ℤ) := by
    exact_mod_cast Nat.mul_pos hLpos hTw_pos
  have hcancel : (((Finset.range P).filter (fun a => slidingWindowCount P L f a = 0)).card : ℤ) *
      ((L : ℤ) * (Tw : ℤ)) ≤ (P : ℤ) * ((P : ℤ) - (Tw : ℤ)) := by
    have h1 : (0 : ℤ) ≤ ((L : ℤ) * (Tw : ℤ)) *
        ((P : ℤ) * ((P : ℤ) - (Tw : ℤ)) -
          (((Finset.range P).filter (fun a => slidingWindowCount P L f a = 0)).card : ℤ) *
            ((L : ℤ) * (Tw : ℤ))) := by
      linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hLT_pos
    linarith
  have hsub_cast : ((P - Tw : ℕ) : ℤ) = (P : ℤ) - (Tw : ℤ) := Nat.cast_sub hTw_le_P
  rw [← hsub_cast] at hcancel
  have hz : ((((Finset.range P).filter (fun a => slidingWindowCount P L f a = 0)).card * (L * Tw) : ℕ) : ℤ) ≤
      ((P * (P - Tw) : ℕ) : ℤ) := by
    push_cast; exact hcancel
  exact_mod_cast hz

/-- **`R7.5`:** Single-Rail Single-Hit Exact Closed-Form Variance & Strict Sub-Binomial Law
    (requires ONLY `∀ q ∈ Q, L ≤ q`!):
    `Var_single(L; Q) = P·L·φ(P)·(P - φ(P)) - P·L(L - 1)·(φ(P)^2 - P·Tw) ≤ P·L·φ(P)·(P - φ(P))`! -/
theorem single_rail_single_hit_exact_closed_form_and_sub_binomial
    (Q : Finset ℕ) {step b L : ℕ}
    (hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ L ≤ q) :
    let P := ∏ q ∈ Q, q
    let Phi := ∏ q ∈ Q, (q - 1)
    let Tw := ∏ q ∈ Q, (q - 2)
    let f := harmonicSingleOpenInd Q step b
    windowClippingVarianceInt P L f =
      (P : ℤ) * (L : ℤ) * (Phi : ℤ) * ((P : ℤ) - (Phi : ℤ)) -
      (P : ℤ) * ((L * (L - 1) : ℕ) : ℤ) * ((Phi : ℤ) ^ 2 - (P : ℤ) * (Tw : ℤ)) ∧
    windowClippingVarianceInt P L f ≤ (P : ℤ) * (L : ℤ) * (Phi : ℤ) * ((P : ℤ) - (Phi : ℤ)) := by
  dsimp only
  set P := ∏ q ∈ Q, q
  set Phi := ∏ q ∈ Q, (q - 1)
  set Tw := ∏ q ∈ Q, (q - 2)
  set f := harmonicSingleOpenInd Q step b
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have h01 : ∀ j < P, f j = 0 ∨ f j = 1 := fun j _ => by
    unfold f harmonicSingleOpenInd; split_ifs <;> simp
  have hSf : periodicTotal P f = Phi := by
    have hcf : periodicTotal P f = ((Finset.range P).filter (fun j => ∀ q ∈ Q, ¬ (q ∣ (step * j + b)))).card := by
      unfold periodicTotal f harmonicSingleOpenInd; rw [Finset.card_filter]
    rw [hcf]
    have hper : ∀ q ∈ Q, ∀ j : ℕ, (¬ (q ∣ (step * j + b))) ↔ (¬ (q ∣ (step * (j % q) + b))) := by
      intro q _ j; refine not_congr ?_
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.add_mod (step * j) b q, Nat.mul_mod step j q,
        Nat.add_mod (step * (j % q)) b q, Nat.mul_mod step (j % q) q, Nat.mod_mod]
    rw [crt_periodic_filter_card_prod Q (fun q hq => (hQ q hq).1) (fun q j => ¬ (q ∣ (step * j + b))) hper]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨hq_pr, _, hcop, _⟩ := hQ q hq
    have hgap1 : ¬ (q ∣ ((b + 1) - b)) := by rw [Nat.add_sub_cancel_left]; exact hq_pr.not_dvd_one
    exact (affine_single_prime_full_period_counts hq_pr hcop (Nat.le_add_right b 1) hgap1).2.1
  have hbase := sliding_window_mean_variance_and_autocorr_identity (L := L) hP_pos f h01
  have hsum_tw : (2 * ∑ d ∈ Finset.Ico 1 L, (L - d) * periodicAutocorr P f d) = (L * (L - 1)) * Tw := by
    have hconst : ∀ d ∈ Finset.Ico 1 L, (L - d) * periodicAutocorr P f d = (L - d) * Tw := by
      intro d hd
      congr 1
      rw [closed_form_crt_single_rail_autocorrelation Q d (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2.1⟩)]
      refine Finset.prod_congr rfl fun q hq => ?_
      obtain ⟨hd1, hdL⟩ := Finset.mem_Ico.mp hd
      have hnd : ¬ (q ∣ d) := fun h => by linarith [Nat.le_of_dvd (by linarith) h, (hQ q hq).2.2.2]
      simp only [eq_false hnd, ↓reduceIte]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← mul_assoc, two_mul_sum_Ico_sub L]
  have hclosed : windowClippingVarianceInt P L f =
      (P : ℤ) * (L : ℤ) * (Phi : ℤ) * ((P : ℤ) - (Phi : ℤ)) -
      (P : ℤ) * ((L * (L - 1) : ℕ) : ℤ) * ((Phi : ℤ) ^ 2 - (P : ℤ) * (Tw : ℤ)) := by
    have hM2 := hbase.2.2.2
    rw [hSf, hsum_tw] at hM2
    rw [hbase.2.2.1, hSf]
    have hM2_z : (∑ a ∈ Finset.range P, (slidingWindowCount P L f a : ℤ) ^ 2) =
        (L : ℤ) * (Phi : ℤ) + ((L * (L - 1) : ℕ) : ℤ) * (Tw : ℤ) := by
      have hz : ((∑ a ∈ Finset.range P, (slidingWindowCount P L f a) ^ 2 : ℕ) : ℤ) =
          ((L * Phi + (L * (L - 1)) * Tw : ℕ) : ℤ) := by exact_mod_cast hM2
      rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hz
      simpa only [Nat.cast_pow] using hz
    rw [hM2_z]
    have hL2 : ((L * (L - 1) : ℕ) : ℤ) + (L : ℤ) = (L : ℤ) ^ 2 := by
      cases L with
      | zero => simp
      | succ k =>
        have : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [this]; push_cast; ring
    linear_combination (P : ℤ) * (Phi : ℤ) ^ 2 * hL2
  have hPTw_le : P * Tw ≤ Phi ^ 2 := by
    dsimp [P, Tw, Phi]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun q hq =>
      le_of_lt (crt_autocorr_generic_anti_bunching_and_resonance_laws (hQ q hq).2.1).2.2.2.2
  have hdiff_nn : (0 : ℤ) ≤ (Phi : ℤ) ^ 2 - (P : ℤ) * (Tw : ℤ) := by
    have hz : ((P * Tw : ℕ) : ℤ) ≤ ((Phi ^ 2 : ℕ) : ℤ) := by exact_mod_cast hPTw_le
    push_cast at hz; linarith
  refine ⟨hclosed, ?_⟩
  rw [hclosed]
  have hnn : (0 : ℤ) ≤ (P : ℤ) * ((L * (L - 1) : ℕ) : ℤ) * ((Phi : ℤ) ^ 2 - (P : ℤ) * (Tw : ℤ)) := by
    positivity
  linarith

-- ============================================================================
-- SECTION 3: BISECTED SUB-POISSON CONVEX INHERITANCE THEOREM (PROBE 10B(ii))
-- ============================================================================

/-- **`R7.6`:** Bisected Sub-Poisson Convex Inheritance Theorem (Gate 3 Main Structural Theorem!):
    For ANY disjoint split `Q = Q₁ ∪ Q₂` where `Q₁` is ANY resonant wheel set and `Q₂` is ANY
    single-hit active wave set (`∀ q ∈ Q₂, step * L + (b₂ - b₁) < q`):
    1. **Pure-`ℤ` Variance Inheritance:**
       `Var(L; Q₁ ∪ Q₂) ≤ P₂ · Tw₂² · Var(L; Q₁) + P₁² · P₂ · L · Tw₁ · Tw₂ · (P₂ - Tw₂)`;
    2. **Sub-Poisson Preservation (`Fano(Q₁) ≤ 1 ⇒ Fano(Q₁ ∪ Q₂) ≤ 1` FOREVER!):**
       Whenever `Var(L; Q₁) ≤ P₁² · L · Tw₁`, adding ARBITRARILY MANY single-hit prime waves `Q₂`
       preserves `Var(L; Q₁ ∪ Q₂) ≤ P² · L · Tw`!
    3. **Pure-`ℕ` Chebyshev Survival Floor:**
       Whenever `Var(L; Q₁) ≤ P₁² · L · Tw₁` and `0 < L`, `|S_zero(Q₁ ∪ Q₂)| * (L * Tw) ≤ P^2`! -/
theorem bisected_single_hit_sub_poisson_convex_inheritance
    (Q₁ Q₂ : Finset ℕ) {step b₁ b₂ L : ℕ} (hdisj : Disjoint Q₁ Q₂) (hb : b₁ ≤ b₂)
    (hQ1 : ∀ q ∈ Q₁, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQ2 : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      step * L + (b₂ - b₁) < q)
    (hne_g : ∀ d ∈ Finset.Ico 1 L, step * d ≠ b₂ - b₁) :
    let P₁ := ∏ q ∈ Q₁, q
    let Tw₁ := ∏ q ∈ Q₁, (q - 2)
    let P₂ := ∏ q ∈ Q₂, q
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let Q := Q₁ ∪ Q₂
    let P := ∏ q ∈ Q, q
    let Tw := ∏ q ∈ Q, (q - 2)
    let f1 := harmonicBothOpenInd Q₁ step b₁ b₂
    let f12 := harmonicBothOpenInd Q step b₁ b₂
    let S_zero := (Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)
    windowClippingVarianceInt P L f12 ≤
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Tw₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) ∧
    (windowClippingVarianceInt P₁ L f1 ≤ (P₁ : ℤ) ^ 2 * (L : ℤ) * (Tw₁ : ℤ) →
      windowClippingVarianceInt P L f12 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) ∧
      (0 < L → S_zero.card * (L * Tw) ≤ P ^ 2)) := by
  dsimp only
  set P₁ := ∏ q ∈ Q₁, q
  set Tw₁ := ∏ q ∈ Q₁, (q - 2)
  set P₂ := ∏ q ∈ Q₂, q
  set Tw₂ := ∏ q ∈ Q₂, (q - 2)
  set Q := Q₁ ∪ Q₂
  set P := ∏ q ∈ Q, q
  set Tw := ∏ q ∈ Q, (q - 2)
  set C4₂ := ∏ q ∈ Q₂, (q - 4)
  set f1 := harmonicBothOpenInd Q₁ step b₁ b₂
  set f12 := harmonicBothOpenInd Q step b₁ b₂
  have hQ : ∀ q ∈ Q, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact hQ1 q h1
    · exact ⟨(hQ2 q h2).1, (hQ2 q h2).2.1, (hQ2 q h2).2.2.1, (hQ2 q h2).2.2.2.1⟩
  have hP_mul : P = P₁ * P₂ := Finset.prod_union hdisj
  have hTw_mul : Tw = Tw₁ * Tw₂ := Finset.prod_union hdisj
  have hcrit1 := closed_form_harmonic_window_survival_and_zero_desert_criterion Q₁ (L := L) hb hQ1
  have hcrit12 := closed_form_harmonic_window_survival_and_zero_desert_criterion Q (L := L) hb hQ
  set S1 := ∑ d ∈ Finset.Ico 1 L, (L - d) *
    ∏ q ∈ Q₁, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)
  set S12 := ∑ d ∈ Finset.Ico 1 L, (L - d) *
    ∏ q ∈ Q, (q - twinAutocorrForbiddenCount step (b₂ - b₁) q d)
  have hS12_eq : S12 = S1 * C4₂ := by
    dsimp [S12, S1, C4₂]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.prod_union hdisj, ← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    have hstep : 0 < step := by
      rcases Nat.eq_zero_or_pos step with rfl | hpos
      · exfalso
        have hq1 : q = 1 := by simpa [Nat.Coprime] using (hQ2 q hq).2.2.1
        linarith [(hQ2 q hq).2.1]
      · exact hpos
    rw [single_hit_forbidden_count_eq_four hstep (hQ2 q hq).2.2.2.2 hd (hne_g d hd)]
  have hPC4_le : P₂ * C4₂ ≤ Tw₂ ^ 2 := by
    dsimp [P₂, C4₂, Tw₂]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun q hq =>
      le_of_lt (crt_autocorr_generic_anti_bunching_and_resonance_laws (hQ2 q hq).2.1).1.2
  have hPC4_z : (P₂ : ℤ) * (C4₂ : ℤ) ≤ (Tw₂ : ℤ) ^ 2 := by
    have hz : ((P₂ * C4₂ : ℕ) : ℤ) ≤ ((Tw₂ ^ 2 : ℕ) : ℤ) := by exact_mod_cast hPC4_le
    rw [Nat.cast_mul, Nat.cast_pow] at hz; exact hz
  have hvar1 : windowClippingVarianceInt P₁ L f1 =
      (P₁ : ℤ) ^ 2 * ((L : ℤ) * (Tw₁ : ℤ) + 2 * (S1 : ℤ)) - (P₁ : ℤ) * ((L : ℤ) * (Tw₁ : ℤ)) ^ 2 := by
    rw [hcrit1.2.2.1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rfl
  have hvar12 : windowClippingVarianceInt P L f12 =
      (P : ℤ) ^ 2 * ((L : ℤ) * (Tw : ℤ) + 2 * ((S1 : ℤ) * (C4₂ : ℤ))) -
      (P : ℤ) * ((L : ℤ) * (Tw : ℤ)) ^ 2 := by
    rw [hcrit12.2.2.1, hS12_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rfl
  have hPz : (P : ℤ) = (P₁ : ℤ) * (P₂ : ℤ) := by exact_mod_cast hP_mul
  have hTwz : (Tw : ℤ) = (Tw₁ : ℤ) * (Tw₂ : ℤ) := by exact_mod_cast hTw_mul
  -- Exact identity showing the difference is `2 * P₁^2 * P₂ * S1 * (Tw₂^2 - P₂ * C4₂) ≥ 0`!
  have hdiff_id :
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Tw₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) -
      windowClippingVarianceInt P L f12 =
      2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (S1 : ℤ) * ((Tw₂ : ℤ) ^ 2 - (P₂ : ℤ) * (C4₂ : ℤ)) := by
    rw [hvar1, hvar12, hPz, hTwz]; ring
  have hmain : windowClippingVarianceInt P L f12 ≤
      (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 +
      (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Tw₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) := by
    have hnn : (0 : ℤ) ≤ 2 * (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (S1 : ℤ) * ((Tw₂ : ℤ) ^ 2 - (P₂ : ℤ) * (C4₂ : ℤ)) := by
      have h1 : (0 : ℤ) ≤ (Tw₂ : ℤ) ^ 2 - (P₂ : ℤ) * (C4₂ : ℤ) := by linarith
      positivity
    linarith
  refine ⟨hmain, fun hsub1 => ?_⟩
  have hsub12 : windowClippingVarianceInt P L f12 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) := by
    have hmul_le : (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * windowClippingVarianceInt P₁ L f1 ≤
        (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (Tw₁ : ℤ)) :=
      mul_le_mul_of_nonneg_left hsub1 (by positivity)
    have hsum_eq :
        (P₂ : ℤ) * (Tw₂ : ℤ) ^ 2 * ((P₁ : ℤ) ^ 2 * (L : ℤ) * (Tw₁ : ℤ)) +
        (P₁ : ℤ) ^ 2 * (P₂ : ℤ) * (L : ℤ) * (Tw₁ : ℤ) * (Tw₂ : ℤ) * ((P₂ : ℤ) - (Tw₂ : ℤ)) =
        (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) := by
      rw [hPz, hTwz]; ring
    linarith
  refine ⟨hsub12, fun hLpos => ?_⟩
  have hcheb := hcrit12.2.2.2.2.1
  rw [← hcrit12.2.2.1] at hcheb
  have hle_z : (((Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)).card : ℤ) *
      ((L : ℤ) * (Tw : ℤ)) ^ 2 ≤ (P : ℤ) ^ 2 * (L : ℤ) * (Tw : ℤ) := le_trans hcheb hsub12
  have hTw_pos : 0 < Tw := Finset.prod_pos fun q hq => by
    have hq5 := (hQ q hq).2.1
    linarith [Nat.sub_add_cancel (show 2 ≤ q by linarith)]
  have hLT_pos : (0 : ℤ) < (L : ℤ) * (Tw : ℤ) := by
    exact_mod_cast Nat.mul_pos hLpos hTw_pos
  have hcancel : (((Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)).card : ℤ) *
      ((L : ℤ) * (Tw : ℤ)) ≤ (P : ℤ) ^ 2 := by
    have h1 : (0 : ℤ) ≤ ((L : ℤ) * (Tw : ℤ)) *
        ((P : ℤ) ^ 2 -
          (((Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)).card : ℤ) *
            ((L : ℤ) * (Tw : ℤ))) := by
      linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hLT_pos
    linarith
  have hz : ((((Finset.range P).filter (fun a => slidingWindowCount P L f12 a = 0)).card * (L * Tw) : ℕ) : ℤ) ≤
      ((P ^ 2 : ℕ) : ℤ) := by
    push_cast; exact hcancel
  exact_mod_cast hz

end

#print axioms sum_range_cyclic_shift_int
#print axioms centeredPairWave_zero_mean_and_window_powerset_expansion
#print axioms crt_mode_orthogonality_over_period
#print axioms exact_pure_int_parseval_window_variance_decomposition
#print axioms two_mul_sum_Ico_sub
#print axioms single_hit_forbidden_count_eq_four
#print axioms single_hit_exact_closed_form_variance_and_sub_binomial
#print axioms single_rail_single_hit_exact_closed_form_and_sub_binomial
#print axioms bisected_single_hit_sub_poisson_convex_inheritance

end ExactFlickerTheorem.TwinPrimes.Research.HarmonicParsevalAndSubPoissonInheritance
