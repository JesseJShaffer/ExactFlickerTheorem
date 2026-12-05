module

public import FlickerWaveform.PrimeFlicker_Definitions
public import Topologies.CoordinateGridTopology
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OrthogonalPulseBandIncompleteGramAndClippedPhaseBridge

open scoped BigOperators
open FlickerWaveform.PrimeFlicker_Definitions
  (clockPeriod clockPeriod_pos clockPhaseInt intFloorClockCount shiftedClockCountNat
   shiftedClockCountNat_eq_intFloor_and_card wavesetDepthPulse wavesetDepthPulse_eq_dvd_indicator)
open Topologies.CoordinateGridTopology (GridCoord ofGridCoord)

@[expose] public section

/-!
# `27-M3d` — Kurama Tail 6 Rescued Pure-`ℤ` Companion: Orthogonal Pulse Band, Incomplete-Frame Gram & `Int.ediv` Clipped Phase
Pure discrete `ℕ / ℤ` companion (`LAW-4` / `LAW-5`, log-free):
1. Division-free `pulseDivZ` (`D_{p,e}(X)`) & `orthPulseBandZ` (`H_{p,e}(X)`): 3-value range & telescoping law;
2. Pointwise absorption, diagonal/off-diagonal band products, arbitrary finite incomplete-frame Gram
   entries, and complete-period orthogonality;
3. `Int.ediv` `clippedPhaseCount`: shift law, `{0, 1}` & `Int.ediv` bounds, `Ico` orthogonality, and clock bridge.
-/

-- SECTION 1: DIVISION-FREE PURE-`ℤ` DIVISIBILITY PULSE & ORTHOGONAL PULSE BAND

/-- Division-free pure-`ℤ` divisibility pulse `D_{p,e}(X) ∈ {0, 1}`. -/
def pulseDivZ (p e : ℕ) (X : ℤ) : ℤ :=
  if ((p ^ e : ℕ) : ℤ) ∣ X then 1 else 0

/-- Orthogonal prime-power pulse band `H_{p,e}(X) = p * D_{p,e}(X) - D_{p,e-1}(X)` (for `e ≥ 1`). -/
def orthPulseBandZ (p e : ℕ) (X : ℤ) : ℤ :=
  (p : ℤ) * pulseDivZ p e X - pulseDivZ p (e - 1) X

/-- Count `C_m(F) = ∑_{X ∈ F} D_{p,m}(X)` of `p^m`-multiples inside an arbitrary finite frame `F`. -/
def frameDivCountZ (F : Finset ℤ) (p m : ℕ) : ℤ :=
  ∑ X ∈ F, pulseDivZ p m X

/-- Exact `Int.ediv` clipped phase count across a length-`J` integer window at offset `t₀` and phase `β`. -/
def clippedPhaseCount (t₀ J β T : ℤ) : ℤ :=
  Int.ediv (t₀ + J - 1 - β) T - Int.ediv (t₀ - 1 - β) T

private theorem pow_int_dvd_of_le (p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((p ^ a : ℕ) : ℤ) ∣ ((p ^ b : ℕ) : ℤ) :=
  Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hab)

/-- Exact 3-value range theorem for `orthPulseBandZ` (`e ≥ 1`): values lie strictly in `{-1, 0, p - 1}`. -/
theorem orthPulseBandZ_three_value_range (p e : ℕ) (X : ℤ) (he : 1 ≤ e) :
    (orthPulseBandZ p e X = -1 ∨ orthPulseBandZ p e X = 0 ∨
      orthPulseBandZ p e X = (p : ℤ) - 1) ∧
    orthPulseBandZ p e X ∈ ({-1, 0, (p : ℤ) - 1} : Set ℤ) := by
  have hd := pow_int_dvd_of_le p (le_of_lt (Nat.sub_lt he Nat.zero_lt_one))
  have hdisj : orthPulseBandZ p e X = -1 ∨ orthPulseBandZ p e X = 0 ∨
      orthPulseBandZ p e X = (p : ℤ) - 1 := by
    unfold orthPulseBandZ pulseDivZ
    by_cases h1 : ((p ^ e : ℕ) : ℤ) ∣ X
    · right; right; rw [ite_eq_left h1, ite_eq_left (dvd_trans hd h1), mul_one]
    · by_cases h0 : ((p ^ (e - 1) : ℕ) : ℤ) ∣ X
      · left; rw [ite_eq_right h1, ite_eq_left h0]; ring
      · right; left; rw [ite_eq_right h1, ite_eq_right h0]; ring
  exact ⟨hdisj, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hdisj⟩

/-- Exact pure-`ℤ` telescoping law for `orthPulseBandZ` across `h ∈ [1, e]`. -/
theorem orthPulseBandZ_telescope (p e : ℕ) (X : ℤ) :
    1 + ∑ h ∈ Finset.Icc 1 e, (p : ℤ) ^ (h - 1) * orthPulseBandZ p h X =
      (p : ℤ) ^ e * pulseDivZ p e X := by
  induction e with
  | zero => simp [pulseDivZ]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl fun hlt => Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩,
        fun h => h.elim (fun hm => hm.symm ▸ ⟨Nat.succ_pos k, le_rfl⟩) fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩⟩
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (p : ℤ) ^ ((k + 1) - 1) * orthPulseBandZ p (k + 1) X =
        (p : ℤ) ^ (k + 1) * pulseDivZ p (k + 1) X - (p : ℤ) ^ k * pulseDivZ p k X := by
      unfold orthPulseBandZ; rw [Nat.add_sub_cancel, pow_succ]; ring
    linarith

-- SECTION 2: POINTWISE BOOLEAN ABSORPTION & EXACT INCOMPLETE-FRAME GRAM IDENTITIES

/-- Pointwise Boolean absorption (`a ≤ b → D_{p,a} * D_{p,b} = D_{p,b}`) and idempotence (`D_{p,e}^2 = D_{p,e}`). -/
theorem pulseDivZ_absorption (p : ℕ) (X : ℤ) :
    (∀ {a b : ℕ}, a ≤ b → pulseDivZ p a X * pulseDivZ p b X = pulseDivZ p b X) ∧
    (∀ e : ℕ, pulseDivZ p e X * pulseDivZ p e X = pulseDivZ p e X) := by
  have habs : ∀ {a b : ℕ}, a ≤ b → pulseDivZ p a X * pulseDivZ p b X = pulseDivZ p b X := by
    intro a b hab; unfold pulseDivZ
    by_cases hb : ((p ^ b : ℕ) : ℤ) ∣ X
    · rw [ite_eq_left (dvd_trans (pow_int_dvd_of_le p hab) hb), ite_eq_left hb, mul_one]
    · rw [ite_eq_right hb, mul_zero]
  exact ⟨habs, fun e => habs le_rfl⟩

/-- Exact pointwise diagonal (`e ≥ 1`) and off-diagonal (`1 ≤ e < f`) product laws for `orthPulseBandZ`. -/
theorem orthPulseBandZ_pointwise_products (p e : ℕ) (X : ℤ) (he : 1 ≤ e) :
    (orthPulseBandZ p e X) ^ 2 =
      (p : ℤ) * ((p : ℤ) - 2) * pulseDivZ p e X + pulseDivZ p (e - 1) X ∧
    (∀ f : ℕ, e < f →
      orthPulseBandZ p e X * orthPulseBandZ p f X =
        ((p : ℤ) - 1) * ((p : ℤ) * pulseDivZ p f X - pulseDivZ p (f - 1) X)) := by
  obtain ⟨habs, hidem⟩ := pulseDivZ_absorption p X
  have he1 : e - 1 ≤ e := le_of_lt (Nat.sub_lt he Nat.zero_lt_one)
  refine ⟨?_, fun f hef => ?_⟩
  · unfold orthPulseBandZ
    have h1 := hidem e; have h2 := habs he1; have h3 := hidem (e - 1)
    linear_combination (p : ℤ) ^ 2 * h1 - 2 * (p : ℤ) * h2 + h3
  · unfold orthPulseBandZ
    have h1 := habs (le_of_lt hef); have h2 := habs (Nat.le_sub_one_of_lt hef)
    have h3 := habs (he1.trans (le_of_lt hef)); have h4 := habs (he1.trans (Nat.le_sub_one_of_lt hef))
    linear_combination (p : ℤ) ^ 2 * h1 - (p : ℤ) * h2 - (p : ℤ) * h3 + h4

/-- Exact incomplete-frame Gram diagonal on ANY finite integer frame `F : Finset ℤ`. -/
theorem incompleteFrame_gram_diag (F : Finset ℤ) (p e : ℕ) (he : 1 ≤ e) :
    ∑ X ∈ F, (orthPulseBandZ p e X) ^ 2 =
      (p : ℤ) * ((p : ℤ) - 2) * frameDivCountZ F p e + frameDivCountZ F p (e - 1) := by
  calc ∑ X ∈ F, (orthPulseBandZ p e X) ^ 2
      = ∑ X ∈ F, ((p : ℤ) * ((p : ℤ) - 2) * pulseDivZ p e X + pulseDivZ p (e - 1) X) :=
        Finset.sum_congr rfl fun X _ => (orthPulseBandZ_pointwise_products p e X he).1
    _ = (p : ℤ) * ((p : ℤ) - 2) * frameDivCountZ F p e + frameDivCountZ F p (e - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl

/-- Exact incomplete-frame Gram off-diagonal (`1 ≤ e < f`) on ANY finite integer frame `F`,
    with immediate complete-period vanishing whenever `p * C_f(F) = C_{f-1}(F)`. -/
theorem incompleteFrame_gram_offDiag_and_orthogonality (F : Finset ℤ) (p e f : ℕ)
    (he : 1 ≤ e) (hef : e < f) :
    ∑ X ∈ F, orthPulseBandZ p e X * orthPulseBandZ p f X =
      ((p : ℤ) - 1) * ((p : ℤ) * frameDivCountZ F p f - frameDivCountZ F p (f - 1)) ∧
    ((p : ℤ) * frameDivCountZ F p f = frameDivCountZ F p (f - 1) →
      ∑ X ∈ F, orthPulseBandZ p e X * orthPulseBandZ p f X = 0) := by
  have hgram : ∑ X ∈ F, orthPulseBandZ p e X * orthPulseBandZ p f X =
      ((p : ℤ) - 1) * ((p : ℤ) * frameDivCountZ F p f - frameDivCountZ F p (f - 1)) := by
    calc ∑ X ∈ F, orthPulseBandZ p e X * orthPulseBandZ p f X
        = ∑ X ∈ F, ((p : ℤ) - 1) * ((p : ℤ) * pulseDivZ p f X - pulseDivZ p (f - 1) X) :=
          Finset.sum_congr rfl fun X _ => (orthPulseBandZ_pointwise_products p e X he).2 f hef
      _ = ((p : ℤ) - 1) * ((p : ℤ) * frameDivCountZ F p f - frameDivCountZ F p (f - 1)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  exact ⟨hgram, fun hbal => by rw [hgram, hbal, sub_self, mul_zero]⟩

-- SECTION 3: `Int.ediv` CLIPPED PHASE COUNT, CONTIGUOUS FULL-PERIOD ORTHOGONALITY & CLOCK BRIDGE

/-- Exact full-period shift law (`J ↦ J + k * T`), zero-window vanish, and `J = T` unit period count. -/
theorem clippedPhaseCount_period_shift (t₀ J β T k : ℤ) (hT : 0 < T) :
    clippedPhaseCount t₀ (J + k * T) β T = clippedPhaseCount t₀ J β T + k ∧
    clippedPhaseCount t₀ 0 β T = 0 ∧
    clippedPhaseCount t₀ T β T = 1 ∧
    clippedPhaseCount t₀ (k * T) β T = k := by
  have hshift : ∀ J' k' : ℤ,
      clippedPhaseCount t₀ (J' + k' * T) β T = clippedPhaseCount t₀ J' β T + k' := fun J' k' => by
    unfold clippedPhaseCount
    rw [show t₀ + (J' + k' * T) - 1 - β = (t₀ + J' - 1 - β) + k' * T by ring,
      show Int.ediv ((t₀ + J' - 1 - β) + k' * T) T =
        Int.ediv (t₀ + J' - 1 - β) T + k' from Int.add_mul_ediv_right _ _ hT.ne']
    ring
  have hzero : clippedPhaseCount t₀ 0 β T = 0 := by simp [clippedPhaseCount]
  exact ⟨hshift J k, hzero,
    by simpa [hzero] using hshift 0 1, by simpa [hzero] using hshift 0 k⟩

/-- Exact `{0, 1}` bound for `0 ≤ J ≤ T` and universal `Int.ediv J T` / `+ 1` bounds for `clippedPhaseCount`. -/
theorem clippedPhaseCount_bounds (t₀ J β T : ℤ) (hT : 0 < T) :
    (0 ≤ J → J ≤ T → 0 ≤ clippedPhaseCount t₀ J β T ∧ clippedPhaseCount t₀ J β T ≤ 1) ∧
    (Int.ediv J T ≤ clippedPhaseCount t₀ J β T ∧ clippedPhaseCount t₀ J β T ≤ Int.ediv J T + 1) := by
  have hsub : ∀ J' : ℤ, 0 ≤ J' → J' ≤ T →
      0 ≤ clippedPhaseCount t₀ J' β T ∧ clippedPhaseCount t₀ J' β T ≤ 1 := fun J' h0 hJT => by
    have hlo : Int.ediv (t₀ - 1 - β) T ≤ Int.ediv (t₀ + J' - 1 - β) T :=
      Int.ediv_le_ediv hT (by linarith)
    have hhi : Int.ediv (t₀ + J' - 1 - β) T ≤ Int.ediv (t₀ + T - 1 - β) T :=
      Int.ediv_le_ediv hT (by linarith)
    have hunit : clippedPhaseCount t₀ T β T = 1 := (clippedPhaseCount_period_shift t₀ 0 β T 0 hT).2.2.1
    unfold clippedPhaseCount at hunit ⊢; exact ⟨by linarith, by linarith⟩
  have hsplit : J = Int.emod J T + Int.ediv J T * T := by
    have hdm : Int.emod J T + T * Int.ediv J T = J := Int.emod_add_mul_ediv J T
    linarith [mul_comm T (Int.ediv J T)]
  have hred : clippedPhaseCount t₀ J β T =
      clippedPhaseCount t₀ (Int.emod J T) β T + Int.ediv J T := by
    conv_lhs => rw [hsplit]
    exact (clippedPhaseCount_period_shift t₀ (Int.emod J T) β T (Int.ediv J T) hT).1
  obtain ⟨hr0, hr1⟩ := hsub (Int.emod J T) (Int.emod_nonneg J hT.ne') (le_of_lt (Int.emod_lt_of_pos J hT))
  exact ⟨hsub J, ⟨by linarith, by linarith⟩⟩

private theorem card_Ico_filter_dvd (t₀ J T : ℤ) (hJ : 0 ≤ J) (hT : 0 < T) :
    (((Finset.Ico t₀ (t₀ + J)).filter (fun X => T ∣ X)).card : ℤ) =
      clippedPhaseCount t₀ J 0 T := by
  have hcard : ((Finset.Ico t₀ (t₀ + J)).filter (fun X => T ∣ X)).card =
      (Finset.Ioc (Int.ediv (t₀ - 1) T) (Int.ediv (t₀ + J - 1) T)).card := by
    symm; apply Finset.card_bij (fun q _ => q * T)
    · intro q hq; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hq
      have h1 := (Int.ediv_lt_iff_lt_mul hT).mp hlo
      have h2 := (Int.le_ediv_iff_mul_le hT).mp hhi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩, dvd_mul_left T q⟩
    · intro q₁ _ q₂ _ heq; exact mul_right_cancel₀ hT.ne' heq
    · intro X hX; obtain ⟨hIco, ⟨q, hq⟩⟩ := Finset.mem_filter.mp hX
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hIco
      have hqT : q * T = X := by rw [mul_comm]; exact hq.symm
      exact ⟨q, Finset.mem_Ioc.mpr ⟨(Int.ediv_lt_iff_lt_mul hT).mpr (by linarith),
        (Int.le_ediv_iff_mul_le hT).mpr (by linarith)⟩, hqT⟩
  have hnn : 0 ≤ Int.ediv (t₀ + J - 1) T - Int.ediv (t₀ - 1) T :=
    sub_nonneg.mpr (Int.ediv_le_ediv hT (by linarith))
  rw [hcard, Int.card_Ioc, Int.toNat_of_nonneg hnn]; unfold clippedPhaseCount; simp only [sub_zero]

/-- Exact `Ico` divisibility count equals `clippedPhaseCount`, yielding complete-period Gram
    orthogonality on every integer interval `Finset.Ico t₀ (t₀ + k * p^f)` (`k ≥ 0`, `1 ≤ e < f`). -/
theorem frameDivCountZ_Ico_and_fullPeriod_orthogonality (t₀ : ℤ) {p : ℕ} (hp : 1 ≤ p) :
    (∀ (J : ℤ) (m : ℕ), 0 ≤ J →
      frameDivCountZ (Finset.Ico t₀ (t₀ + J)) p m = clippedPhaseCount t₀ J 0 ((p ^ m : ℕ) : ℤ)) ∧
    (∀ (k : ℤ) (e f : ℕ), 0 ≤ k → 1 ≤ e → e < f →
      ∑ X ∈ Finset.Ico t₀ (t₀ + k * ((p ^ f : ℕ) : ℤ)),
        orthPulseBandZ p e X * orthPulseBandZ p f X = 0) := by
  have hico : ∀ (J : ℤ) (m : ℕ), 0 ≤ J →
      frameDivCountZ (Finset.Ico t₀ (t₀ + J)) p m = clippedPhaseCount t₀ J 0 ((p ^ m : ℕ) : ℤ) := by
    intro J m hJ; unfold frameDivCountZ pulseDivZ; rw [Finset.sum_boole]
    exact card_Ico_filter_dvd t₀ J ((p ^ m : ℕ) : ℤ) hJ (by exact_mod_cast pow_pos hp m)
  refine ⟨hico, fun k e f hk he hef => ?_⟩
  have hpf : (0 : ℤ) < ((p ^ f : ℕ) : ℤ) := by exact_mod_cast pow_pos hp f
  have hpf1 : (0 : ℤ) < ((p ^ (f - 1) : ℕ) : ℤ) := by exact_mod_cast pow_pos hp (f - 1)
  have hJ0 : 0 ≤ k * ((p ^ f : ℕ) : ℤ) := mul_nonneg hk hpf.le
  have hpow : ((p ^ f : ℕ) : ℤ) = (p : ℤ) * ((p ^ (f - 1) : ℕ) : ℤ) := by
    have hnat : p ^ f = p ^ (f - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (le_trans he (le_of_lt hef))]
    exact_mod_cast (by rw [hnat, mul_comm])
  have hCf : frameDivCountZ (Finset.Ico t₀ (t₀ + k * ((p ^ f : ℕ) : ℤ))) p f = k := by
    rw [hico _ f hJ0]; exact (clippedPhaseCount_period_shift t₀ 0 0 ((p ^ f : ℕ) : ℤ) k hpf).2.2.2
  have hCf1 : frameDivCountZ (Finset.Ico t₀ (t₀ + k * ((p ^ f : ℕ) : ℤ))) p (f - 1) = k * (p : ℤ) := by
    rw [hico _ (f - 1) hJ0, show k * ((p ^ f : ℕ) : ℤ) = (k * (p : ℤ)) * ((p ^ (f - 1) : ℕ) : ℤ) by rw [hpow]; ring]
    exact (clippedPhaseCount_period_shift t₀ 0 0 ((p ^ (f - 1) : ℕ) : ℤ) (k * (p : ℤ)) hpf1).2.2.2
  exact (incompleteFrame_gram_offDiag_and_orthogonality _ p e f he hef).2 (by rw [hCf, hCf1]; ring)

/-- Exact bridge linking `pulseDivZ` to `CoordinateGridTopology.ofGridCoord` / `wavesetDepthPulse`,
    and `clippedPhaseCount` (with its `Int.ediv` bounds) to `shiftedClockCountNat` / `intFloorClockCount`. -/
theorem gridCoord_pulseDivZ_and_clockCount_bridge {A p e m t₀ J : ℕ} (c : GridCoord A) (u : ℤ)
    (hp : 1 ≤ p) (hm : 0 < m) :
    pulseDivZ p e (ofGridCoord c : ℤ) = wavesetDepthPulse A p e c.t_wave c.r_slot ∧
    ((A.gcd m : ℤ) ∣ u →
      (shiftedClockCountNat A m t₀ J u : ℤ) =
        clippedPhaseCount (t₀ : ℤ) (J : ℤ) (clockPhaseInt A m u) (clockPeriod A m : ℤ) ∧
      Int.ediv (J : ℤ) (clockPeriod A m : ℤ) ≤ (shiftedClockCountNat A m t₀ J u : ℤ) ∧
      (shiftedClockCountNat A m t₀ J u : ℤ) ≤ Int.ediv (J : ℤ) (clockPeriod A m : ℤ) + 1) := by
  refine ⟨?_, fun hgu => ?_⟩
  · unfold pulseDivZ ofGridCoord; rw [wavesetDepthPulse_eq_dvd_indicator hp]
    by_cases h : p ^ e ∣ A * c.t_wave + c.r_slot
    · rw [ite_eq_left (Int.natCast_dvd_natCast.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (Int.natCast_dvd_natCast.mp h')), ite_eq_right h]
  · have hclk : (shiftedClockCountNat A m t₀ J u : ℤ) =
        clippedPhaseCount (t₀ : ℤ) (J : ℤ) (clockPhaseInt A m u) (clockPeriod A m : ℤ) := by
      rw [(shiftedClockCountNat_eq_intFloor_and_card u hm).1]; unfold intFloorClockCount clippedPhaseCount
      rw [ite_eq_left hgu]; rfl
    have hT : (0 : ℤ) < (clockPeriod A m : ℤ) := by exact_mod_cast clockPeriod_pos (A := A) hm
    obtain ⟨hlo, hhi⟩ := (clippedPhaseCount_bounds (t₀ : ℤ) (J : ℤ) (clockPhaseInt A m u) _ hT).2
    exact ⟨hclk, hclk.symm ▸ hlo, hclk.symm ▸ hhi⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OrthogonalPulseBandIncompleteGramAndClippedPhaseBridge
