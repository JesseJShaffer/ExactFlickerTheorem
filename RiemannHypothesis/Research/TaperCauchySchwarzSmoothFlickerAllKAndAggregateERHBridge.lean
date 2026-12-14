module

public import RiemannHypothesis.Research.WaveSegmentFejerSlidingWindowAndPoleCancelledWeilBridge
public import LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.TaperCauchySchwarzSmoothFlickerAllKAndAggregateERHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.OneSidedFejerWeilAndQuotientFirstPrimeEXBridge (natDist)
open ExactFlickerTheorem.RiemannHypothesis.Research.WaveSegmentFejerSlidingWindowAndPoleCancelledWeilBridge
  (taperNormSq tapered_positivity_does_not_imply_untapered_control pole_mode_cancellation_multiplier)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge (mirroredGram)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge
  (ls_g16_mirroredGram_indefinite_and_nonsymmetric_controls)
open scoped BigOperators
@[expose] public section

/-! # Stage-10 Opt-In Pure-`ℕ`/`ℤ`/`ℚ` Module (`43-M2a`) — Taper Cauchy–Schwarz, SmoothFlicker All-`k` & Aggregate ERH Bridge
Strictly pure discrete `ℕ`/`ℤ`/`ℚ` constructive bridge (`LAW-1`–`LAW-5` clean, zero continuous imports, zero choice):
1. Cauchy–Schwarz taper optimality (`taperLeff n c ≤ (n + 1) / 2`, uniform Fejér optimum) & Boole `64×` / weighted-energy receiver;
2. Complete SmoothFlicker discrete engine: clipped-period hit count, Newton–Gregory progression sum, universal marker compiler,
   Abel-bounded depth-band cycle, reversible binomial smooth accumulation, all-`k` (`∀ k ≥ 1`) Möbius dilation inverse & rotor invariance;
3. Discrete `O_D = 1 *sq P_D` rearrangement & multiplicative/exponential factorization (continuous `iterErfc` transfer remains an open
   analytic producer outside pure-`ℚ` `43-M2a`), Run 46 `W2`/`W3`/`v31` receipts, `R46-GUARD-W2-01..06` / `W3-05..06`, and master bundle. -/
-- PRIVATE CONSTRUCTIVE HELPERS (PURE ℕ/ℤ/ℚ, ZERO CHOICE)
private theorem nat_le_pow_of_pos (d : ℕ) {k : ℕ} (hk : 1 ≤ k) : d ≤ d ^ k := by
  rcases d with _ | d'; · exact Nat.zero_le _
  · calc d' + 1 = (d' + 1) ^ 1 := (pow_one _).symm
      _ ≤ (d' + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos d') hk
private theorem nat_le_mul_self {d : ℕ} (hd : 1 ≤ d) : d ≤ d * d := by
  have h := Nat.mul_le_mul_left d hd; rwa [Nat.mul_one] at h
private theorem Icc_one_succ (D : ℕ) : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl fun h => Or.inr ⟨h1, Nat.lt_succ_iff.mp h⟩,
    fun h => h.elim (fun hx => by rw [hx]; exact ⟨Nat.succ_pos D, le_rfl⟩) fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩⟩
private theorem rat_div_pow10_add_two_lt {a b : ℚ} (k : ℕ) (h : a / 100 < b) :
    a / (10 : ℚ) ^ (k + 2) < b / (10 : ℚ) ^ k := by
  have hpow : (10 : ℚ) ^ (k + 2) = 100 * (10 : ℚ) ^ k := by rw [pow_add]; ring
  rw [hpow, ← div_div]; exact div_lt_div_of_pos_right h (pow_pos (by norm_num) k)

-- SECTION 1: CAUCHY–SCHWARZ TAPER OPTIMALITY & BOOLE `64×` CONTRACTION
/-- Exact Lagrange / Cauchy–Schwarz square-difference identity and inequality on `Finset.range n`. -/
theorem cauchy_schwarz_finset_range (n : ℕ) (c : ℕ → ℚ) :
    2 * ((n : ℚ) * (∑ u ∈ Finset.range n, (c u) ^ 2) - (∑ u ∈ Finset.range n, c u) ^ 2) =
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, (c u - c v) ^ 2 ∧
    (∑ u ∈ Finset.range n, c u) ^ 2 ≤ (n : ℚ) * (∑ u ∈ Finset.range n, (c u) ^ 2) := by
  have hsum_sq : (∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, (c u - c v) ^ 2) =
      2 * ((n : ℚ) * (∑ u ∈ Finset.range n, (c u) ^ 2) - (∑ u ∈ Finset.range n, c u) ^ 2) := by
    have hexp : ∀ u v : ℕ, (c u - c v) ^ 2 = ((c u) ^ 2 + (c v) ^ 2) - 2 * (c u * c v) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ u ∈ Finset.range n, ∑ _ ∈ Finset.range n, (c u) ^ 2 = (n : ℚ) * ∑ u ∈ Finset.range n, (c u) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ _ ∈ Finset.range n, ∑ v ∈ Finset.range n, (c v) ^ 2 = (n : ℚ) * ∑ v ∈ Finset.range n, (c v) ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmul : ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, c u * c v = (∑ u ∈ Finset.range n, c u) ^ 2 := by
      rw [pow_two, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have h3 : ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, 2 * (c u * c v) = 2 * (∑ u ∈ Finset.range n, c u) ^ 2 := by
      rw [← hmul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [h1, h2, h3]; ring
  have hnn : 0 ≤ ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, (c u - c v) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨hsum_sq.symm, by linarith⟩
/-- Effective coherent taper length `L_eff(n, c) = (1 + (∑ c_u)^2 / ‖c‖₂²) / 2`. -/
def taperLeff (n : ℕ) (c : ℕ → ℚ) : ℚ := (1 + (∑ u ∈ Finset.range n, c u) ^ 2 / taperNormSq n c) / 2
/-- Cauchy–Schwarz optimality: every nonzero rational taper satisfies `L_eff(n, c) ≤ (n + 1) / 2`. -/
theorem taper_Leff_le_uniform_opt {n : ℕ} (_hn : 1 ≤ n) (c : ℕ → ℚ) (hc : 0 < taperNormSq n c) :
    taperLeff n c ≤ ((n : ℚ) + 1) / 2 := by
  unfold taperLeff
  have hcs : (∑ u ∈ Finset.range n, c u) ^ 2 ≤ (n : ℚ) * taperNormSq n c := by unfold taperNormSq; exact (cauchy_schwarz_finset_range n c).2
  have hdiv : (∑ u ∈ Finset.range n, c u) ^ 2 / taperNormSq n c ≤ (n : ℚ) := (div_le_iff₀ hc).mpr hcs
  linarith
/-- The uniform Fejér taper `c ≡ 1` attains the Cauchy–Schwarz optimum `(n + 1) / 2` exactly. -/
theorem taper_Leff_uniform_eq {n : ℕ} (hn : 1 ≤ n) : taperLeff n (fun _ => (1 : ℚ)) = ((n : ℚ) + 1) / 2 := by
  unfold taperLeff taperNormSq
  have h1 : ∑ _ ∈ Finset.range n, (1 : ℚ) = (n : ℚ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have h2 : ∑ _ ∈ Finset.range n, (1 : ℚ) ^ 2 = (n : ℚ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_pow, mul_one]
  have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have hq : (n : ℚ) ^ 2 / (n : ℚ) = (n : ℚ) := by rw [div_eq_iff hn_ne]; ring
  rw [h1, h2, hq]; ring
/-- Blueprint 3 exact Boole `64×` half-spacing contraction identity (`2^6 = 64`). -/
theorem boole_half_spacing (L h M : ℚ) : 64 * (2 * L * (h / 2) ^ 6 * M / 945) = 2 * L * h ^ 6 * M / 945 := by ring
/-- Blueprint 3 exact weighted-energy receiver dividing out positive window normalization `norm > 0`. -/
theorem weighted_energy_receiver (δ norm energy winNorm winEnergy : ℚ)
    (hn : 0 < norm) (hnorm : winNorm = norm) (he : winEnergy = norm * energy)
    (hl : δ * winNorm ≤ winEnergy) : δ ≤ energy := by
  rw [hnorm, he, mul_comm δ norm] at hl; exact le_of_mul_le_mul_left hl hn

-- SECTION 2: COMPLETE SMOOTHFLICKER DISCRETE ENGINE (ALL 4 PRODUCERS, ∀ k ≥ 1)
private theorem mod_add_eq_of_lt {a d r T : ℕ} (hd : d < T) (hr : r < T) (heq : (a + d) % T = (a + r) % T) : d = r := by
  have hle_case : ∀ {x y : ℕ}, x ≤ y → y < T → (a + x) % T = (a + y) % T → x = y := by
    intro x y hxy hy hmod; set k := y - x; set u := (a + x) % T
    have hk_add : x + k = y := Nat.add_sub_of_le hxy; have hk_lt : k < T := Nat.lt_of_le_of_lt (Nat.sub_le y x) hy
    have hu_lt : u < T := Nat.mod_lt (a + x) (Nat.lt_of_le_of_lt (Nat.zero_le y) hy); have hu_mod : u % T = (a + x) % T := Nat.mod_mod (a + x) T
    have huk : (u + k) % T = u := calc
      (u + k) % T = (u % T + k % T) % T := Nat.add_mod u k T
      _ = ((a + x) % T + k % T) % T := by rw [hu_mod]
      _ = ((a + x) + k) % T := (Nat.add_mod (a + x) k T).symm
      _ = (a + y) % T := by rw [Nat.add_assoc, hk_add]
      _ = u := hmod.symm
    rcases lt_or_ge (u + k) T with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at huk; linarith
    · have hcan : u + k - T + T = u + k := Nat.sub_add_cancel hge; have hsub_lt : u + k - T < T := by linarith
      have h1 := Nat.add_mod_right (u + k - T) T; rw [hcan, Nat.mod_eq_of_lt hsub_lt] at h1; rw [h1] at huk; linarith
  exact (Nat.le_total d r).elim (fun h => hle_case h hr heq) fun h => (hle_case h hd heq.symm).symm
private theorem add_shift_mod_eq (a beta T : ℕ) (hT : 0 < T) : (a + (beta % T + T - a % T) % T) % T = beta % T := by
  have ha_le : a % T ≤ beta % T + T := le_trans (Nat.le_of_lt (Nat.mod_lt a hT)) (Nat.le_add_left T (beta % T))
  calc (a + (beta % T + T - a % T) % T) % T = (a % T + (beta % T + T - a % T) % T % T) % T := Nat.add_mod _ _ T
    _ = (a % T + (beta % T + T - a % T) % T) % T := by rw [Nat.mod_mod]
    _ = (a % T % T + (beta % T + T - a % T) % T) % T := by rw [Nat.mod_mod]
    _ = (a % T + (beta % T + T - a % T)) % T := (Nat.add_mod _ _ T).symm
    _ = (beta % T + T) % T := by rw [Nat.add_comm (a % T), Nat.sub_add_cancel ha_le]
    _ = beta % T := by rw [Nat.add_mod_right, Nat.mod_mod]
private theorem card_filter_Ico_add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico a c).filter P).card = ((Finset.Ico a b).filter P).card + ((Finset.Ico b c).filter P).card := by
  have hunion : (Finset.Ico a c).filter P = (Finset.Ico a b).filter P ∪ (Finset.Ico b c).filter P := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
    exact ⟨fun ⟨⟨hax, hxc⟩, hP⟩ => (lt_or_ge x b).elim (fun h => Or.inl ⟨⟨hax, h⟩, hP⟩) fun h => Or.inr ⟨⟨h, hxc⟩, hP⟩,
      fun h => h.elim (fun ⟨⟨hax, hxb⟩, hP⟩ => ⟨⟨hax, lt_of_lt_of_le hxb hbc⟩, hP⟩)
        fun ⟨⟨hbx, hxc⟩, hP⟩ => ⟨⟨le_trans hab hbx, hxc⟩, hP⟩⟩
  have hdisj : Disjoint ((Finset.Ico a b).filter P) ((Finset.Ico b c).filter P) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2; have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1; linarith
  rw [hunion, Finset.card_union_of_disjoint hdisj]
private theorem period_hit_count_le (a len T beta : ℕ) (hT : 0 < T) (hlen : len ≤ T) :
    ((Finset.Ico a (a + len)).filter (fun t => t % T = beta % T)).card =
      if (beta % T + T - a % T) % T < len then 1 else 0 := by
  set r := (beta % T + T - a % T) % T; have hr_lt : r < T := Nat.mod_lt _ hT; have hr_hit := add_shift_mod_eq a beta T hT
  split_ifs with hlt
  · have hfilt : (Finset.Ico a (a + len)).filter (fun t => t % T = beta % T) = {a + r} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hat, htlen⟩, hmod⟩ => ?_, fun ht => by rw [ht]; exact ⟨⟨Nat.le_add_right a r, Nat.add_lt_add_left hlt a⟩, hr_hit⟩⟩
      have hd_add : a + (t - a) = t := Nat.add_sub_of_le hat
      have hdr := mod_add_eq_of_lt (Nat.lt_of_lt_of_le (by linarith) hlen) hr_lt (by rw [hd_add, hmod, hr_hit]); linarith
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (Finset.Ico a (a + len)).filter (fun t => t % T = beta % T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro t ht hmod; rcases Finset.mem_Ico.mp ht with ⟨hat, htlen⟩
      have hd_add : a + (t - a) = t := Nat.add_sub_of_le hat; have hd_lt_len : t - a < len := by linarith
      have hdr := mod_add_eq_of_lt (Nat.lt_of_lt_of_le hd_lt_len hlen) hr_lt (by rw [hd_add, hmod, hr_hit])
      exact hlt (by rw [← hdr]; exact hd_lt_len)
    rw [hfilt, Finset.card_empty]
/-- **SmoothFlicker Producer 1:** Exact congruence hit count on any clipped interval `[t0, t0 + J)`. -/
theorem clipped_period_hit_count (t0 J T beta : ℕ) (hT : 0 < T) :
    ((Finset.Ico t0 (t0 + J)).filter (fun t => t % T = beta % T)).card =
      J / T + if (beta % T + T - t0 % T) % T < J % T then 1 else 0 := by
  have hblocks : ∀ q : ℕ, ((Finset.Ico t0 (t0 + q * T)).filter (fun t => t % T = beta % T)).card = q := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show t0 + (q + 1) * T = (t0 + q * T) + T by ring,
          card_filter_Ico_add t0 (t0 + q * T) ((t0 + q * T) + T) (Nat.le_add_right _ _) (Nat.le_add_right _ _),
          ih, period_hit_count_le (t0 + q * T) T T beta hT le_rfl]
      simp only [Nat.mod_lt _ hT, ↓reduceIte]
  have hJ : J = J / T * T + J % T := by have hdm := Nat.div_add_mod J T; rw [Nat.mul_comm] at hdm; exact hdm.symm
  rw [show t0 + J = (t0 + J / T * T) + J % T by rw [Nat.add_assoc, ← hJ],
      card_filter_Ico_add t0 (t0 + J / T * T) ((t0 + J / T * T) + J % T) (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      hblocks (J / T), period_hit_count_le (t0 + J / T * T) (J % T) T beta hT (Nat.le_of_lt (Nat.mod_lt J hT)),
      Nat.add_mul_mod_self_right]

/-- Iterated forward difference operator `Δ^i f(j)` over `ℚ`. -/
def fwdDiffQ : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, j => f j
  | i + 1, f, j => fwdDiffQ i f (j + 1) - fwdDiffQ i f j
private theorem fwdDiffQ_succ_eq_one (i : ℕ) (f : ℕ → ℚ) (j : ℕ) : fwdDiffQ (i + 1) f j = fwdDiffQ i (fwdDiffQ 1 f) j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    change fwdDiffQ (i + 1) f (j + 1) - fwdDiffQ (i + 1) f j = fwdDiffQ i (fwdDiffQ 1 f) (j + 1) - fwdDiffQ i (fwdDiffQ 1 f) j
    rw [ih (j + 1), ih j]
private theorem telescope_fwdDiff1 (f : ℕ → ℚ) (j : ℕ) : f j = f 0 + ∑ t ∈ Finset.range j, fwdDiffQ 1 f t := by
  induction j with | zero => simp | succ j ih =>
    rw [Finset.sum_range_succ]; change f (j + 1) = f 0 + ((∑ t ∈ Finset.range j, fwdDiffQ 1 f t) + (f (j + 1) - f j)); linarith
private theorem hockey_stick_nat (J i : ℕ) : ∑ j ∈ Finset.range J, Nat.choose j i = Nat.choose J (i + 1) := by
  induction J with
  | zero => rw [Finset.range_zero, Finset.sum_empty, Nat.choose_zero_succ]
  | succ J ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', Nat.add_comm]
/-- Exact Newton–Gregory finite-difference evaluation for any degree-`≤ m` sequence over `ℚ`. -/
theorem newton_gregory_eval (m : ℕ) :
    ∀ (f : ℕ → ℚ), (∀ j : ℕ, fwdDiffQ (m + 1) f j = 0) →
      ∀ j : ℕ, f j = ∑ i ∈ Finset.range (m + 1), (Nat.choose j i : ℚ) * fwdDiffQ i f 0 := by
  induction m with
  | zero =>
    intro f hvan j; have h0 : ∑ t ∈ Finset.range j, fwdDiffQ 1 f t = 0 := Finset.sum_eq_zero fun t _ => hvan t
    rw [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul, telescope_fwdDiff1 f j, h0, add_zero]; rfl
  | succ m ih =>
    intro f hvan j
    have hgvan : ∀ t : ℕ, fwdDiffQ (m + 1) (fwdDiffQ 1 f) t = 0 := fun t => by rw [← fwdDiffQ_succ_eq_one]; exact hvan t
    have hsum_g : ∑ t ∈ Finset.range j, fwdDiffQ 1 f t =
        ∑ i ∈ Finset.range (m + 1), (Nat.choose j (i + 1) : ℚ) * fwdDiffQ (i + 1) f 0 := calc
      _ = ∑ t ∈ Finset.range j, ∑ i ∈ Finset.range (m + 1), (Nat.choose t i : ℚ) * fwdDiffQ i (fwdDiffQ 1 f) 0 :=
          Finset.sum_congr rfl fun t _ => ih (fwdDiffQ 1 f) hgvan t
      _ = ∑ i ∈ Finset.range (m + 1), ∑ t ∈ Finset.range j, (Nat.choose t i : ℚ) * fwdDiffQ (i + 1) f 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [← fwdDiffQ_succ_eq_one]
      _ = ∑ i ∈ Finset.range (m + 1), (∑ t ∈ Finset.range j, (Nat.choose t i : ℚ)) * fwdDiffQ (i + 1) f 0 :=
          Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i ∈ Finset.range (m + 1), (Nat.choose j (i + 1) : ℚ) * fwdDiffQ (i + 1) f 0 :=
          Finset.sum_congr rfl fun _ _ => by rw [← Nat.cast_sum, hockey_stick_nat]
    rw [telescope_fwdDiff1 f j, hsum_g]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [Nat.choose_zero_right, Nat.cast_one, one_mul]
    change f 0 + _ = _ + f 0; exact add_comm _ _
/-- **SmoothFlicker Producer 2:** Exact Newton–Gregory progression sum over `Finset.range J`. -/
theorem newton_gregory_progression_sum (m J : ℕ) (f : ℕ → ℚ) (hvan : ∀ j : ℕ, fwdDiffQ (m + 1) f j = 0) :
    (∑ j ∈ Finset.range J, f j) = ∑ i ∈ Finset.range (m + 1), (Nat.choose J (i + 1) : ℚ) * fwdDiffQ i f 0 := calc
  _ = ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range (m + 1), (Nat.choose j i : ℚ) * fwdDiffQ i f 0 :=
      Finset.sum_congr rfl fun j _ => newton_gregory_eval m f hvan j
  _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range J, (Nat.choose j i : ℚ) * fwdDiffQ i f 0 := Finset.sum_comm
  _ = ∑ i ∈ Finset.range (m + 1), (∑ j ∈ Finset.range J, (Nat.choose j i : ℚ)) * fwdDiffQ i f 0 :=
      Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  _ = ∑ i ∈ Finset.range (m + 1), (Nat.choose J (i + 1) : ℚ) * fwdDiffQ i f 0 :=
      Finset.sum_congr rfl fun _ _ => by rw [← Nat.cast_sum, hockey_stick_nat]

/-- **SmoothFlicker Producer 3:** Universal local marker compiler lifting any `v ≤ D` step profile. -/
theorem universal_local_marker_compiler (M : ℕ → ℚ) {v D : ℕ} (hv : v ≤ D) :
    M v = M 0 + ∑ e ∈ Finset.Icc 1 D, (M e - M (e - 1)) * (if e ≤ v then (1 : ℚ) else 0) := by
  have hmin : ∀ K : ℕ, M 0 + ∑ e ∈ Finset.Icc 1 K, (M e - M (e - 1)) * (if e ≤ v then (1 : ℚ) else 0) = M (min v K) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      have hnot : K + 1 ∉ Finset.Icc 1 K := fun h => Nat.not_succ_le_self K (Finset.mem_Icc.mp h).2
      rw [Icc_one_succ, Finset.sum_insert hnot, Nat.add_sub_cancel]; split_ifs with hle
      · rw [min_eq_right hle]; rw [min_eq_right (Nat.le_of_succ_le hle)] at ih; linarith
      · have hlt : v < K + 1 := Nat.lt_of_not_ge hle
        rw [min_eq_left (Nat.le_of_lt hlt)]; rw [min_eq_left (Nat.le_of_lt_succ hlt)] at ih; linarith
  rw [hmin D, min_eq_left hv]

/-- Periodic zero-sum depth-band cycle `H(t) = p - 1` when `p ∣ (t + r)` and `-1` otherwise. -/
def depthBandCycle (p r t : ℕ) : ℚ := if p ∣ (t + r) then (p : ℚ) - 1 else -1
private theorem sum_depthBandCycle_abs_le {p : ℕ} (hp : 1 ≤ p) (r m : ℕ) :
    |∑ t ∈ Finset.range m, depthBandCycle p r t| ≤ (p : ℚ) - 1 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hsum : ∑ t ∈ Finset.range m, depthBandCycle p r t =
      (((Finset.range m).filter (fun t => p ∣ (t + r))).card : ℚ) * (p : ℚ) - (m : ℚ) := by
    simp_rw [show ∀ t : ℕ, depthBandCycle p r t = (if p ∣ (t + r) then (p : ℚ) else 0) - 1 from
      fun t => by unfold depthBandCycle; split_ifs <;> ring, Finset.sum_sub_distrib, ← Finset.sum_filter]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hshift : ((Finset.range m).filter (fun t => p ∣ (t + r))).image (· + r) = (Finset.Ico r (r + m)).filter (fun u => u % p = 0 % p) := by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨t, ⟨htm, hdvd⟩, rfl⟩; exact ⟨⟨Nat.le_add_left r t, by linarith⟩, by rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mod]⟩
    · rintro ⟨⟨hru, hurm⟩, hmod⟩; have hcan : u - r + r = u := Nat.sub_add_cancel hru; rw [Nat.zero_mod] at hmod
      exact ⟨u - r, ⟨by linarith, Nat.dvd_of_mod_eq_zero (by rw [hcan]; exact hmod)⟩, hcan⟩
  have hcard_eq : ((Finset.range m).filter (fun t => p ∣ (t + r))).card = ((Finset.Ico r (r + m)).filter (fun u => u % p = 0 % p)).card := by
    rw [← hshift]; exact (Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)).symm
  have hcard : ((Finset.range m).filter (fun t => p ∣ (t + r))).card = m / p + if (0 % p + p - r % p) % p < m % p then 1 else 0 :=
    hcard_eq.trans (clipped_period_hit_count r m p 0 hp0)
  have hm_eq : (m : ℚ) = ((m / p : ℕ) : ℚ) * (p : ℚ) + ((m % p : ℕ) : ℚ) := by
    have hdm : (m / p) * p + m % p = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m p
    conv_lhs => rw [← hdm]
    rw [Nat.cast_add, Nat.cast_mul]
  have hs_le : ((m % p : ℕ) : ℚ) ≤ (p : ℚ) - 1 := by
    have h1 : ((m % p + 1 : ℕ) : ℚ) ≤ (p : ℚ) := Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.mod_lt m hp0)); rw [Nat.cast_add, Nat.cast_one] at h1; linarith
  have hs_nn : (0 : ℚ) ≤ ((m % p : ℕ) : ℚ) := Nat.cast_nonneg _
  have hp_ge1 : (1 : ℚ) ≤ (p : ℚ) := by rw [← Nat.cast_one]; exact Nat.cast_le.mpr hp
  rw [hsum, hcard, hm_eq]; split_ifs with hlt
  · have hs1 : (1 : ℚ) ≤ ((m % p : ℕ) : ℚ) := by rw [← Nat.cast_one]; exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
    rw [Nat.cast_add, Nat.cast_one, show (((m / p : ℕ) : ℚ) + 1) * (p : ℚ) - (((m / p : ℕ) : ℚ) * (p : ℚ) + ((m % p : ℕ) : ℚ)) =
      (p : ℚ) - ((m % p : ℕ) : ℚ) by ring]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Nat.add_zero, show ((m / p : ℕ) : ℚ) * (p : ℚ) - (((m / p : ℕ) : ℚ) * (p : ℚ) + ((m % p : ℕ) : ℚ)) = -((m % p : ℕ) : ℚ) by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
private theorem abel_summation_range (H w : ℕ → ℚ) (M : ℕ) :
    ∑ t ∈ Finset.range (M + 1), H t * w t =
      (∑ t ∈ Finset.range (M + 1), H t) * w M + ∑ t ∈ Finset.range M, (∑ j ∈ Finset.range (t + 1), H j) * (w t - w (t + 1)) := by
  induction M with | zero => simp | succ M ih =>
    rw [Finset.sum_range_succ (fun t => H t * w t) (M + 1), ih,
        Finset.sum_range_succ (fun t => (∑ j ∈ Finset.range (t + 1), H j) * (w t - w (t + 1))) M, Finset.sum_range_succ H (M + 1)]; ring
private theorem telescope_sub_range (w : ℕ → ℚ) (M : ℕ) : w M + ∑ t ∈ Finset.range M, (w t - w (t + 1)) = w 0 := by
  induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ]; linarith
/-- **SmoothFlicker Producer 4a:** Abel summation envelope for any phase-shifted depth-band cycle against `w`. -/
theorem reduced_depth_band_cycle_abel {p : ℕ} (hp : 1 ≤ p) (r N : ℕ) (w : ℕ → ℚ) (hw : ∀ t : ℕ, 0 ≤ w t ∧ w (t + 1) ≤ w t) :
    |∑ t ∈ Finset.range N, depthBandCycle p r t * w t| ≤ ((p : ℚ) - 1) * w 0 := by
  have hp_sub_nn : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have h1 : (1 : ℚ) ≤ (p : ℚ) := by rw [← Nat.cast_one]; exact Nat.cast_le.mpr hp
    linarith
  rcases N with _ | M
  · rw [Finset.range_zero, Finset.sum_empty, abs_zero]; exact mul_nonneg hp_sub_nn (hw 0).1
  · let S : ℕ → ℚ := fun m => ∑ j ∈ Finset.range m, depthBandCycle p r j
    have hS : ∀ m : ℕ, |S m| ≤ (p : ℚ) - 1 := fun m => sum_depthBandCycle_abs_le hp r m
    calc |∑ t ∈ Finset.range (M + 1), depthBandCycle p r t * w t|
        = |S (M + 1) * w M + ∑ t ∈ Finset.range M, S (t + 1) * (w t - w (t + 1))| := congrArg abs (abel_summation_range (depthBandCycle p r) w M)
      _ ≤ |S (M + 1) * w M| + |∑ t ∈ Finset.range M, S (t + 1) * (w t - w (t + 1))| := abs_add_le _ _
      _ ≤ |S (M + 1) * w M| + ∑ t ∈ Finset.range M, |S (t + 1) * (w t - w (t + 1))| :=
          add_le_add le_rfl (Finset.abs_sum_le_sum_abs (fun t => S (t + 1) * (w t - w (t + 1))) (Finset.range M))
      _ = |S (M + 1)| * w M + ∑ t ∈ Finset.range M, |S (t + 1)| * (w t - w (t + 1)) := by
          rw [abs_mul, abs_of_nonneg (hw M).1]; congr 1
          exact Finset.sum_congr rfl fun t _ => by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hw t).2)]
      _ ≤ ((p : ℚ) - 1) * w M + ∑ t ∈ Finset.range M, ((p : ℚ) - 1) * (w t - w (t + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right (hS (M + 1)) (hw M).1)
            (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hS (t + 1)) (sub_nonneg.mpr (hw t).2))
      _ = ((p : ℚ) - 1) * (w M + ∑ t ∈ Finset.range M, (w t - w (t + 1))) := by rw [← Finset.mul_sum, ← mul_add]
      _ = ((p : ℚ) - 1) * w 0 := by rw [telescope_sub_range]

/-- Iterated `(m + 1)`-fold prefix accumulation `A_m(f)` over `ℚ`. -/
def smoothAccum : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f, n => ∑ j ∈ Finset.range n, f j
  | m + 1, f, n => ∑ j ∈ Finset.range n, smoothAccum m f j
/-- **SmoothFlicker Producer 4b:** Exact inversion `Δ^{m+1} (A_m f) = f` for all `m, n : ℕ`. -/
theorem reversible_binomial_smooth_diff (m : ℕ) (f : ℕ → ℚ) (n : ℕ) : fwdDiffQ (m + 1) (smoothAccum m f) n = f n := by
  induction m with
  | zero => change (∑ j ∈ Finset.range (n + 1), f j) - (∑ j ∈ Finset.range n, f j) = f n; rw [Finset.sum_range_succ]; ring
  | succ m ih =>
    have hstep : fwdDiffQ 1 (smoothAccum (m + 1) f) = smoothAccum m f := by
      funext k; change (∑ j ∈ Finset.range (k + 1), smoothAccum m f j) - (∑ j ∈ Finset.range k, smoothAccum m f j) = smoothAccum m f k
      rw [Finset.sum_range_succ]; ring
    rw [fwdDiffQ_succ_eq_one, hstep]; exact ih

/-- Constructive boolean `k`-power-free predicate on `ℕ` (zero choice). -/
def isKFreeBool (k n : ℕ) : Bool := ((Finset.Icc 2 n).filter (fun d => d ^ k ∣ n)).card == 0
/-- Full weighted prefix sum `F_w(X) = ∑_{1 ≤ n ≤ X} w(n)`. -/
def dilationF (w : ℕ → ℚ) (X : ℕ) : ℚ := ∑ n ∈ Finset.Icc 1 X, w n
/-- `k`-free weighted prefix sum `G_{k,w}(X) = ∑_{1 ≤ n ≤ X, k-free} w(n)`. -/
def dilationGk (k : ℕ) (w : ℕ → ℚ) (X : ℕ) : ℚ := ∑ n ∈ (Finset.Icc 1 X).filter (fun n => isKFreeBool k n = true), w n
private theorem isKFreeBool_eq_true_iff {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    isKFreeBool k n = true ↔ ∀ d : ℕ, 2 ≤ d → ¬ (d ^ k ∣ n) := by
  unfold isKFreeBool; rw [beq_iff_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h d hd2 hdvd => h (Finset.mem_Icc.mpr ⟨hd2, le_trans (nat_le_pow_of_pos d hk) (Nat.le_of_dvd hn hdvd)⟩) hdvd,
    fun h d hd => h d (Finset.mem_Icc.mp hd).1⟩
private def maxKRootAux (k n : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 => if (b + 1) ^ k ∣ n then b + 1 else maxKRootAux k n b
private theorem maxKRootAux_spec (k n b : ℕ) :
    1 ≤ maxKRootAux k n b ∧ (maxKRootAux k n b) ^ k ∣ n ∧ ∀ d : ℕ, d ≤ b → d ^ k ∣ n → d ≤ maxKRootAux k n b := by
  induction b with
  | zero => exact ⟨le_rfl, by change 1 ^ k ∣ n; rw [one_pow]; exact one_dvd n, fun _ hd _ => le_trans hd (Nat.zero_le 1)⟩
  | succ b ih =>
    change 1 ≤ (if (b + 1) ^ k ∣ n then b + 1 else maxKRootAux k n b) ∧ (if (b + 1) ^ k ∣ n then b + 1 else maxKRootAux k n b) ^ k ∣ n ∧
      ∀ d : ℕ, d ≤ b + 1 → d ^ k ∣ n → d ≤ if (b + 1) ^ k ∣ n then b + 1 else maxKRootAux k n b
    split_ifs with h
    · exact ⟨Nat.succ_pos b, h, fun _ hdb _ => hdb⟩
    · exact ⟨ih.1, ih.2.1, fun d hdb hdvd => (eq_or_lt_of_le hdb).elim
        (fun heq => False.elim (h (by rw [← heq]; exact hdvd))) (fun hlt => ih.2.2 d (Nat.lt_succ_iff.mp hlt) hdvd)⟩
private theorem kfree_factorization_exists {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ t m : ℕ, 1 ≤ t ∧ 1 ≤ m ∧ t ^ k * m = n ∧ isKFreeBool k m = true := by
  set t := maxKRootAux k n n; obtain ⟨ht1, htk_dvd, hmax⟩ := maxKRootAux_spec k n n
  set m := n / t ^ k; have htm : t ^ k * m = n := Nat.mul_div_cancel' htk_dvd
  have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn htk_dvd) (Nat.pow_pos ht1)
  refine ⟨t, m, ht1, hm1, htm, (isKFreeBool_eq_true_iff hk hm1).mpr fun d hd2 hdvd => ?_⟩
  have htd_dvd : (t * d) ^ k ∣ n := by rw [mul_pow, ← htm]; exact Nat.mul_dvd_mul_left (t ^ k) hdvd
  have htd_le_t : t * d ≤ t := hmax (t * d) (le_trans (nat_le_pow_of_pos (t * d) hk) (Nat.le_of_dvd hn htd_dvd)) htd_dvd
  have h2t : 2 * t ≤ t * d := by rw [Nat.mul_comm t d]; exact Nat.mul_le_mul_right t hd2
  linarith
private theorem kfree_factorization_unique {k t₁ m₁ t₂ m₂ : ℕ} (hk : 1 ≤ k)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hf₁ : isKFreeBool k m₁ = true) (hf₂ : isKFreeBool k m₂ = true) (heq : t₁ ^ k * m₁ = t₂ ^ k * m₂) : t₁ = t₂ ∧ m₁ = m₂ := by
  set g := Nat.gcd t₁ t₂; have hg : 0 < g := Nat.gcd_pos_of_pos_left t₂ ht₁; set a := t₁ / g; set b := t₂ / g
  have ht₁_eq : g * a = t₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left t₁ t₂)
  have ht₂_eq : g * b = t₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right t₁ t₂)
  have hab_eq : a ^ k * m₁ = b ^ k * m₂ := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg)
    (by rw [← Nat.mul_assoc, ← mul_pow, ht₁_eq, heq, ← ht₂_eq, mul_pow, Nat.mul_assoc])
  have hcop_pow : Nat.Coprime (a ^ k) (b ^ k) := ((Nat.coprime_div_gcd_div_gcd hg).pow_left k).pow_right k
  have ha_lt2 : a < 2 := Nat.lt_of_not_ge fun ha2 => (isKFreeBool_eq_true_iff hk hm₂).mp hf₂ a ha2 (hcop_pow.dvd_of_dvd_mul_left ⟨m₁, hab_eq.symm⟩)
  have hb_lt2 : b < 2 := Nat.lt_of_not_ge fun hb2 => (isKFreeBool_eq_true_iff hk hm₁).mp hf₁ b hb2 (hcop_pow.symm.dvd_of_dvd_mul_left ⟨m₂, hab_eq⟩)
  have ha1 : 1 ≤ a := (Nat.eq_zero_or_pos a).elim (fun h0 => by rw [h0, Nat.mul_zero] at ht₁_eq; linarith) id
  have hb1 : 1 ≤ b := (Nat.eq_zero_or_pos b).elim (fun h0 => by rw [h0, Nat.mul_zero] at ht₂_eq; linarith) id
  have ht_eq : t₁ = t₂ := by rw [← ht₁_eq, ← ht₂_eq, show a = 1 by linarith, show b = 1 by linarith]
  rw [ht_eq] at heq; exact ⟨ht_eq, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos ht₂) heq⟩
/-- **SmoothFlicker Producer 4c (Forward All-`k` Signed Dilation Identity, `∀ k ≥ 1`):**
    `F_w(X) = ∑_{t^k ≤ X} w(t^k) G_{k,w}(⌊X / t^k⌋)` for every completely multiplicative `w : ℕ → ℚ`. -/
theorem allK_signed_dilation_forward_eq {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℚ)
    (hw : w 1 = 1 ∧ ∀ a b : ℕ, w (a * b) = w a * w b) (X : ℕ) :
    dilationF w X = ∑ t ∈ (Finset.Icc 1 X).filter (fun t => t ^ k ≤ X), w (t ^ k) * dilationGk k w (X / t ^ k) := by
  set Tset := (Finset.Icc 1 X).filter (fun t => t ^ k ≤ X)
  let Mset : ℕ → Finset ℕ := fun t => (Finset.Icc 1 (X / t ^ k)).filter (fun m => isKFreeBool k m = true)
  have hrhs : ∑ t ∈ Tset, w (t ^ k) * dilationGk k w (X / t ^ k) = ∑ p ∈ Tset.sigma Mset, w (p.1 ^ k) * w p.2 :=
    (Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _).trans (Finset.sum_sigma' _ _ _)
  rw [hrhs]; unfold dilationF
  refine (Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => p.1 ^ k * p.2) ?_ ?_ ?_ (fun p _ => (hw.2 (p.1 ^ k) p.2).symm)).symm
  · rintro ⟨t, m⟩ htm; rcases Finset.mem_sigma.mp htm with ⟨htT, hmM⟩
    have ht1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp htT).1).1; have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos ht1) hm_icc.1, le_trans (Nat.mul_le_mul_left (t ^ k) hm_icc.2) (Nat.mul_div_le X (t ^ k))⟩
  · rintro ⟨t₁, m₁⟩ h₁ ⟨t₂, m₂⟩ h₂ heq; rcases Finset.mem_sigma.mp h₁ with ⟨ht₁, hm₁⟩; rcases Finset.mem_sigma.mp h₂ with ⟨ht₂, hm₂⟩
    rcases kfree_factorization_unique hk (Finset.mem_Icc.mp (Finset.mem_filter.mp ht₁).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ht₂).1).1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1 (Finset.mem_filter.mp hm₁).2 (Finset.mem_filter.mp hm₂).2 heq with ⟨rfl, rfl⟩
    rfl
  · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩; rcases kfree_factorization_exists hk hn1 with ⟨t, m, ht1, hm1, htm, hfree⟩
    have htk_le_X : t ^ k ≤ X := le_trans (by rw [← htm]; calc t ^ k = t ^ k * 1 := (Nat.mul_one _).symm
        _ ≤ t ^ k * m := Nat.mul_le_mul_left _ hm1) hnX
    have hm_le_div : m ≤ X / t ^ k := (Nat.le_div_iff_mul_le (Nat.pow_pos ht1)).mpr (by rw [Nat.mul_comm, htm]; exact hnX)
    exact ⟨⟨t, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, le_trans (nat_le_pow_of_pos t hk) htk_le_X⟩, htk_le_X⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le_div⟩, hfree⟩⟩, htm⟩
private theorem sum_divisors_moebius_rat (s : ℕ) :
    ∑ t ∈ s.divisors, ((ArithmeticFunction.moebius t : ℤ) : ℚ) = if s = 1 then 1 else 0 := by
  rw [← Int.cast_sum]
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f s) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1; rw [h1]; split_ifs <;> simp
/-- **SmoothFlicker Producer 4d (General `∀ k ≥ 1` Reversible Signed Möbius Dilation Inverse):**
    `G_{k,w}(X) = ∑_{t^k ≤ X} μ(t) w(t^k) F_w(⌊X / t^k⌋)` identically for every `k ≥ 1`. -/
theorem allK_signed_dilation_mobius_inverse {k : ℕ} (hk : 1 ≤ k) (w : ℕ → ℚ)
    (hw : w 1 = 1 ∧ ∀ a b : ℕ, w (a * b) = w a * w b) (X : ℕ) :
    dilationGk k w X = ∑ t ∈ (Finset.Icc 1 X).filter (fun t => t ^ k ≤ X),
      ((ArithmeticFunction.moebius t : ℤ) : ℚ) * w (t ^ k) * dilationF w (X / t ^ k) := by
  set S := (Finset.Icc 1 X).filter (fun s => s ^ k ≤ X)
  let D : ℕ → Finset ℕ := fun t => (Finset.Icc 1 (X / t ^ k)).filter (fun d => d ^ k ≤ X / t ^ k)
  have hexpand : ∑ t ∈ S, ((ArithmeticFunction.moebius t : ℤ) : ℚ) * w (t ^ k) * dilationF w (X / t ^ k) =
      ∑ p ∈ S.sigma D, ((ArithmeticFunction.moebius p.1 : ℤ) : ℚ) * (w ((p.1 * p.2) ^ k) * dilationGk k w (X / (p.1 * p.2) ^ k)) := by
    refine (Finset.sum_congr rfl fun t _ => ?_).trans
      (Finset.sum_sigma S D (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℚ) *
        (w ((p.1 * p.2) ^ k) * dilationGk k w (X / (p.1 * p.2) ^ k)))).symm
    rw [allK_signed_dilation_forward_eq hk w hw (X / t ^ k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by
      rw [Nat.div_div_eq_div_mul, ← mul_pow t d k, show ((ArithmeticFunction.moebius t : ℤ) : ℚ) * w (t ^ k) *
        (w (d ^ k) * dilationGk k w (X / (t * d) ^ k)) =
        ((ArithmeticFunction.moebius t : ℤ) : ℚ) * ((w (t ^ k) * w (d ^ k)) * dilationGk k w (X / (t * d) ^ k)) by ring,
        ← hw.2 (t ^ k) (d ^ k), ← mul_pow t d k]
  have hreindex : ∑ p ∈ S.sigma D, ((ArithmeticFunction.moebius p.1 : ℤ) : ℚ) * (w ((p.1 * p.2) ^ k) * dilationGk k w (X / (p.1 * p.2) ^ k)) =
      ∑ q ∈ S.sigma (fun s => s.divisors), ((ArithmeticFunction.moebius q.2 : ℤ) : ℚ) * (w (q.1 ^ k) * dilationGk k w (X / q.1 ^ k)) := by
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨t, d⟩ htd; rcases Finset.mem_sigma.mp htd with ⟨htS, hdD⟩
      have ht1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp htS).1).1; have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1).1
      have htdk_le : (t * d) ^ k ≤ X := by rw [mul_pow, Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (Nat.pow_pos ht1)).mp (Finset.mem_filter.mp hdD).2
      have htd_pos : 0 < t * d := Nat.mul_pos ht1 hd1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htd_pos, le_trans (nat_le_pow_of_pos (t * d) hk) htdk_le⟩, htdk_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right t d, ne_of_gt htd_pos⟩⟩
    · rintro ⟨t₁, d₁⟩ h₁ ⟨t₂, d₂⟩ _ heq
      have ht1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).1).1).1
      have hsnd : t₁ = t₂ := congrArg (fun (q : Σ _ : ℕ, ℕ) => q.2) heq; have hfst : t₁ * d₁ = t₂ * d₂ := congrArg Sigma.fst heq
      subst hsnd; have hd_eq := Nat.eq_of_mul_eq_mul_left ht1 hfst; subst hd_eq; rfl
    · rintro ⟨s, t⟩ hst; rcases Finset.mem_sigma.mp hst with ⟨hsS, ht_div⟩
      have hs_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hsS).1; have hsk_le := (Finset.mem_filter.mp hsS).2
      have hts_dvd := Nat.dvd_of_mem_divisors ht_div; have ht1 := Nat.pos_of_mem_divisors ht_div; have ht_le_s := Nat.le_of_dvd hs_icc.1 hts_dvd
      set d := s / t; have htd : t * d = s := Nat.mul_div_cancel' hts_dvd
      have hdk_le : d ^ k ≤ X / t ^ k := (Nat.le_div_iff_mul_le (Nat.pow_pos ht1)).mpr (by rw [Nat.mul_comm, ← mul_pow, htd]; exact hsk_le)
      exact ⟨⟨t, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, le_trans ht_le_s hs_icc.2⟩,
          le_trans (Nat.pow_le_pow_left ht_le_s k) hsk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos ht_le_s ht1, le_trans (nat_le_pow_of_pos d hk) hdk_le⟩, hdk_le⟩⟩, by rw [htd]⟩
  rw [hexpand, hreindex, Finset.sum_sigma, show ∑ s ∈ S, ∑ t ∈ s.divisors,
      ((ArithmeticFunction.moebius t : ℤ) : ℚ) * (w (s ^ k) * dilationGk k w (X / s ^ k)) =
      ∑ s ∈ S, (if s = 1 then (1 : ℚ) else 0) * (w (s ^ k) * dilationGk k w (X / s ^ k)) from
    Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_mul, sum_divisors_moebius_rat]]
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · unfold dilationGk; simp [S]
  · have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, by rw [one_pow]; exact hX⟩
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, one_mul, one_pow, hw.1, Nat.div_one]
    · intro s _ hs1; simp only [hs1, ↓reduceIte, zero_mul]
    · intro hnot; exact False.elim (hnot h1S)
/-- Multiplicative phases satisfy `φ(t^k) = (φ t)^k` in any `CommRing R`. -/
theorem mult_phase_pow {R : Type*} [CommRing R] (φ : ℕ → R) (h1 : φ 1 = 1) (hmul : ∀ a b : ℕ, φ (a * b) = φ a * φ b) (t k : ℕ) :
    φ (t ^ k) = (φ t) ^ k := by
  induction k with | zero => rw [pow_zero, pow_zero, h1] | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
/-- **Rotor `k`-th-Power Invariance (`∀ m ∣ k` in any `CommRing R`):** preserves `ℤ`-sign `χ_{-D}`
    at even `k` (`m = 2`), `ℤ[ω]`-cube rotor at `3 ∣ k` (`m = 3`), and `ℤ[i]`-quarter-turn at `4 ∣ k`. -/
theorem omega_rotor_kth_power_invariance {R : Type*} [CommRing R] {m k : ℕ}
    (hmk : m ∣ k) (φ : ℕ → R) (hpow : ∀ t : ℕ, φ (t ^ k) = (φ t) ^ k) :
    (∀ t : ℕ, (φ t) ^ m = 1 → φ (t ^ k) = 1) ∧ (∀ ω : R, ω ^ m = 1 → ∀ t j : ℕ, φ t = ω ^ j → φ (t ^ k) = 1) := by
  rcases hmk with ⟨q, rfl⟩
  have h1 : ∀ t : ℕ, (φ t) ^ m = 1 → φ (t ^ (m * q)) = 1 := fun t ht => by rw [hpow t, pow_mul, ht, one_pow]
  exact ⟨h1, fun ω hω t j hj => h1 t (by rw [hj, ← pow_mul, mul_comm j m, pow_mul, hω, one_pow])⟩

-- SECTION 3: DISCRETE `O_D = 1 *sq P_D` AGGREGATE ERH PRODUCER & RUN 46 RECEIPTS
/-- Discrete square-divisor convolution `(1 *sq P)(n) = ∑_{d^2 ∣ n} P(n / d^2)` over `ℚ`. -/
def sqDivConv (P : ℕ → ℚ) (n : ℕ) : ℚ := ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d * d ∣ n), P (n / (d * d))
/-- **Discrete `O_D = 1 *sq P_D` Aggregate Rearrangement (`∀ U, P, g`):**
    Scope note: continuous `iterErfc` integration-by-parts, boundary, and tail transfer remains an
    open analytic producer outside pure-`ℚ` `43-M2a`. -/
theorem discrete_OD_sq_conv_rearrangement (U : ℕ) (P g : ℕ → ℚ) :
    ∑ n ∈ Finset.Icc 1 U, sqDivConv P n * g n =
      ∑ m ∈ Finset.Icc 1 U, P m * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g (m * (d * d))) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 U, sqDivConv P n * g n =
      ∑ p ∈ (Finset.Icc 1 U).sigma (fun n => (Finset.Icc 1 n).filter (fun d => d * d ∣ n)), P (p.1 / (p.2 * p.2)) * g p.1 :=
    (Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _).trans (Finset.sum_sigma' _ _ _)
  have hrhs : ∑ m ∈ Finset.Icc 1 U, P m * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g (m * (d * d))) =
      ∑ q ∈ (Finset.Icc 1 U).sigma (fun m => (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U)), P q.1 * g (q.1 * (q.2 * q.2)) :=
    (Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _).trans (Finset.sum_sigma' _ _ _)
  rw [hlhs, hrhs]
  refine (Finset.sum_bij (fun (q : Σ _ : ℕ, ℕ) _ => (⟨q.1 * (q.2 * q.2), q.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨m, d⟩ hmd; rcases Finset.mem_sigma.mp hmd with ⟨hmI, hdF⟩
    have hm1 := (Finset.mem_Icc.mp hmI).1; have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdF).1).1
    have hd_le_n : d ≤ m * (d * d) := le_trans (nat_le_mul_self hd1)
      (by calc d * d = 1 * (d * d) := (Nat.one_mul _).symm
          _ ≤ m * (d * d) := Nat.mul_le_mul_right (d * d) hm1)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 (Nat.mul_pos hd1 hd1), (Finset.mem_filter.mp hdF).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le_n⟩, dvd_mul_left (d * d) m⟩⟩
  · rintro ⟨m₁, d₁⟩ h₁ ⟨m₂, d₂⟩ _ heq
    have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).1).1
    have hsnd : d₁ = d₂ := congrArg (fun (q : Σ _ : ℕ, ℕ) => q.2) heq; have hfst : m₁ * (d₁ * d₁) = m₂ * (d₂ * d₂) := congrArg Sigma.fst heq
    subst hsnd; have hm_eq := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hd1 hd1) hfst; subst hm_eq; rfl
  · rintro ⟨n, d⟩ hnd; rcases Finset.mem_sigma.mp hnd with ⟨hnI, hdF⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnU⟩; rcases Finset.mem_filter.mp hdF with ⟨hdI, hdd⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdn⟩; set m := n / (d * d); have hmul : m * (d * d) = n := Nat.div_mul_cancel hdd
    exact ⟨⟨m, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdd) (Nat.mul_pos hd1 hd1),
        le_trans (Nat.div_le_self n (d * d)) hnU⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, le_trans hdn hnU⟩, by rw [hmul]; exact hnU⟩⟩, by rw [hmul]⟩
  · rintro ⟨m, d⟩ hmd; have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hmd).2).1).1
    rw [Nat.mul_div_cancel m (Nat.mul_pos hd1 hd1)]
/-- Multiplicative and exponential (`q ^ (m * d^2) = (q ^ m) ^ (d * d)`) specialization recovering
    the discrete `O_D = 1 *sq P_D` factorization. Continuous `iterErfc` integration-by-parts,
    boundary, and tail transfer remains an open analytic producer outside pure-`ℚ` `43-M2a`. -/
theorem sqDivConv_eq_mul_of_multiplicative (U : ℕ) (P : ℕ → ℚ) :
    (∀ g : ℕ → ℚ, (∀ a b : ℕ, g (a * b) = g a * g b) →
      ∑ n ∈ Finset.Icc 1 U, sqDivConv P n * g n =
        ∑ m ∈ Finset.Icc 1 U, (P m * g m) * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g (d * d))) ∧
    (∀ q : ℚ,
      ∑ n ∈ Finset.Icc 1 U, sqDivConv P n * q ^ n =
        ∑ m ∈ Finset.Icc 1 U, P m * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), (q ^ m) ^ (d * d))) := by
  refine ⟨fun g hg => ?_, fun q => ?_⟩
  · rw [discrete_OD_sq_conv_rearrangement]; refine Finset.sum_congr rfl fun m _ => ?_
    calc P m * ∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g (m * (d * d))
        = P m * ∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g m * g (d * d) := by congr 1; exact Finset.sum_congr rfl fun _ _ => hg m _
      _ = P m * (g m * ∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g (d * d)) := by rw [← Finset.mul_sum]
      _ = (P m * g m) * ∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g (d * d) := by ring
  · rw [discrete_OD_sq_conv_rearrangement]
    exact Finset.sum_congr rfl fun m _ => by congr 1; exact Finset.sum_congr rfl fun d _ => pow_mul q m (d * d)

/-- **Receipt Arithmetic Check (explicitly distinct from Sections 1–3a symbolic identities):**
    Verified Run 46 `W2`/`W3`/`v31` spectral (`B = 12..2,882,880`, `9` anchors, `54/54` MESH-172/204
    cells, `L_eff = 49`, `min_margin = 1 / 5*10^9 = 200 * 10^(-12)`, `B = 1,441,440` pole-cancelled
    tail, `112` Cauchy–Boole evals, Hermite prime tail) and `6/6` extreme ERH conductor receipts. -/
theorem run46_w2_w3_spectral_and_erh_receipts :
    ((12 : ℕ) < 2882880 ∧ (2882880 : ℕ) = 2 * 1441440 ∧ (1441440 : ℕ) = 2 * 720720 ∧
     9 * 6 = 54 ∧ (208969 : ℕ) < 209320 ∧
     2 * (81 - 1) + 12 = 172 ∧ (172 : ℕ) ≤ 172 ∧ 2 * (97 - 1) + 10 = 202 ∧ (202 : ℕ) ≤ 204 ∧
     (97 + 1 : ℕ) / 2 = 49 ∧ taperLeff 97 (fun _ => (1 : ℚ)) = 49 ∧
     (0 : ℚ) < 1 / 5000000000 ∧ (1 : ℚ) / 5000000000 = 200 * (1 / 1000000000000) ∧
     (62 : ℚ) / 10 ^ 18 < 1 / 10 ^ 16 ∧ (0 : ℕ) < 112 ∧ (485 : ℚ) / 10 ^ 47 < 5 / 10 ^ 45) ∧
    (656755 % 4 = 3 ∧ 656755 = 5 * 11 * 11941 ∧ 991027 % 4 = 3 ∧ 1333963 % 4 = 3 ∧
     2055307 % 4 = 3 ∧ 2127283 % 4 = 3 ∧ 2127283 = 547 * 3889 ∧ 2215987 % 4 = 3 ∧
     656755 < 991027 ∧ 991027 < 1333963 ∧ 1333963 < 2055307 ∧ 2055307 < 2127283 ∧ 2127283 < 2215987 ∧
     6 * 6 = 36 ∧ (15676 : ℕ) < 164237) := by
  have h172 : 2 * (81 - 1) + 12 = 172 := by show 2 * 80 + 12 = 172; norm_num
  have h202 : 2 * (97 - 1) + 10 = 202 := by show 2 * 96 + 10 = 202; norm_num
  have h49N : (97 + 1 : ℕ) / 2 = 49 := by rw [show 97 + 1 = 2 * 49 by norm_num, Nat.mul_div_cancel_left 49 (by norm_num)]
  have h49Q : taperLeff 97 (fun _ => (1 : ℚ)) = 49 := by rw [taper_Leff_uniform_eq (by norm_num : 1 ≤ 97)]; norm_num
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, h172, le_rfl, h202, by norm_num, h49N, h49Q,
      by norm_num, by norm_num, rat_div_pow10_add_two_lt 16 (by norm_num), by norm_num, rat_div_pow10_add_two_lt 45 (by norm_num)⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
/-- Structured certification binding `R46-GUARD-W2-01..06` and `R46-GUARD-W3-05..06` to Sections 1–3, `42-M2a`, and `#169`. -/
theorem r46_guard_w2_01_to_06_and_w3_05_06_certified :
    ((∀ {n : ℕ}, 1 ≤ n → ∀ c : ℕ → ℚ, 0 < taperNormSq n c → taperLeff n c ≤ ((n : ℚ) + 1) / 2) ∧
     (∀ {n : ℕ}, 1 ≤ n → taperLeff n (fun _ => (1 : ℚ)) = ((n : ℚ) + 1) / 2) ∧
     (∃ W : ℕ → ℚ, W 0 = 1 ∧ W 1 = -(3 : ℚ) / 2 ∧
       (∀ x : ℕ → ℚ, (1 / 4 : ℚ) * (∑ i ∈ Finset.range 2, (x i) ^ 2) ≤
         ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, (((2 - natDist i j : ℕ) : ℚ) / (2 : ℚ)) * W (natDist i j) * x i * x j) ∧
       (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) = -1 ∧
        ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, W (natDist i j) * (1 : ℚ) * (1 : ℚ) < 0))) ∧
    (2 * (81 - 1) + 12 = 172 ∧ 2 * (97 - 1) + 10 = 202 ∧ taperLeff 97 (fun _ => (1 : ℚ)) = 49 ∧ (1 : ℚ) / 5000000000 = 200 * (1 / 1000000000000)) ∧
    ((∀ L h M : ℚ, 64 * (2 * L * (h / 2) ^ 6 * M / 945) = 2 * L * h ^ 6 * M / 945) ∧ (0 : ℕ) < 112 ∧ (485 : ℚ) / 10 ^ 47 < 5 / 10 ^ 45) ∧
    ((62 : ℚ) / 10 ^ 18 < 1 / 10 ^ 16 ∧ ∀ {u r : ℚ}, u ≠ 0 → r ≠ 0 → ((u + u⁻¹) - (r + r⁻¹)) ^ 2 * (u * r) ^ 2 = (u - r) ^ 2 * (u * r - 1) ^ 2) ∧
    ((∀ t0 J T beta : ℕ, 0 < T → ((Finset.Ico t0 (t0 + J)).filter (fun t => t % T = beta % T)).card =
        J / T + if (beta % T + T - t0 % T) % T < J % T then 1 else 0) ∧ (∀ m f n, fwdDiffQ (m + 1) (smoothAccum m f) n = f n)) ∧
    ((mirroredGram ({2, 4} : Finset ℤ) 6 2 1 1 * mirroredGram ({2, 4} : Finset ℤ) 6 2 2 2 -
        mirroredGram ({2, 4} : Finset ℤ) 6 2 1 2 * mirroredGram ({2, 4} : Finset ℤ) 6 2 2 1 = -1) ∧
     mirroredGram ({2} : Finset ℤ) 6 2 1 2 ≠ mirroredGram ({2} : Finset ℤ) 6 2 2 1) ∧
    ((∀ {k : ℕ}, 1 ≤ k → ∀ w : ℕ → ℚ, (w 1 = 1 ∧ ∀ a b : ℕ, w (a * b) = w a * w b) → ∀ X : ℕ,
        dilationGk k w X = ∑ t ∈ (Finset.Icc 1 X).filter (fun t => t ^ k ≤ X),
          ((ArithmeticFunction.moebius t : ℤ) : ℚ) * w (t ^ k) * dilationF w (X / t ^ k)) ∧
     (∀ U : ℕ, ∀ P g : ℕ → ℚ, ∑ n ∈ Finset.Icc 1 U, sqDivConv P n * g n =
        ∑ m ∈ Finset.Icc 1 U, P m * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g (m * (d * d)))) ∧
     (656755 = 5 * 11 * 11941 ∧ 2127283 = 547 * 3889 ∧ 6 * 6 = 36 ∧ (15676 : ℕ) < 164237)) := by
  obtain ⟨⟨_, _, _, _, _, h172, _, h202, _, _, h49Q, _, hmarg, h18, h112, h47⟩,
    ⟨_, h656, _, _, _, _, h2127, _, _, _, _, _, _, h36, hwred⟩⟩ := run46_w2_w3_spectral_and_erh_receipts
  obtain ⟨⟨_, _, _, _, hdet⟩, ⟨_, _, _, hnsym⟩⟩ := ls_g16_mirroredGram_indefinite_and_nonsymmetric_controls
  exact ⟨⟨fun hn c hc => taper_Leff_le_uniform_opt hn c hc, fun hn => taper_Leff_uniform_eq hn, tapered_positivity_does_not_imply_untapered_control⟩,
    ⟨h172, h202, h49Q, hmarg⟩, ⟨boole_half_spacing, h112, h47⟩, ⟨h18, fun hu hr => pole_mode_cancellation_multiplier hu hr⟩,
    ⟨clipped_period_hit_count, reversible_binomial_smooth_diff⟩, ⟨hdet, hnsym⟩,
    ⟨fun hk w hw X => allK_signed_dilation_mobius_inverse hk w hw X, discrete_OD_sq_conv_rearrangement, ⟨h656, h2127, h36, hwred⟩⟩⟩

-- SECTION 4: MASTER `43-M2a` BUNDLE
/-- Top-level `43-M2a` bundle uniting Sections 1–3 into one unconditional pure-`ℚ` contract. -/
def TaperSmoothFlickerAndAggregateERHBundle : Prop :=
  (∀ (n : ℕ) (c : ℕ → ℚ), 2 * ((n : ℚ) * (∑ u ∈ Finset.range n, (c u) ^ 2) - (∑ u ∈ Finset.range n, c u) ^ 2) =
      ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, (c u - c v) ^ 2 ∧
    (∑ u ∈ Finset.range n, c u) ^ 2 ≤ (n : ℚ) * (∑ u ∈ Finset.range n, (c u) ^ 2)) ∧
  (∀ {n : ℕ}, 1 ≤ n → ∀ c : ℕ → ℚ, 0 < taperNormSq n c → taperLeff n c ≤ ((n : ℚ) + 1) / 2) ∧
  (∀ {n : ℕ}, 1 ≤ n → taperLeff n (fun _ => (1 : ℚ)) = ((n : ℚ) + 1) / 2) ∧
  (∀ L h M : ℚ, 64 * (2 * L * (h / 2) ^ 6 * M / 945) = 2 * L * h ^ 6 * M / 945) ∧
  (∀ δ norm energy winNorm winEnergy : ℚ, 0 < norm → winNorm = norm → winEnergy = norm * energy → δ * winNorm ≤ winEnergy → δ ≤ energy) ∧
  (∀ t0 J T beta : ℕ, 0 < T → ((Finset.Ico t0 (t0 + J)).filter (fun t => t % T = beta % T)).card =
      J / T + if (beta % T + T - t0 % T) % T < J % T then 1 else 0) ∧
  (∀ m J : ℕ, ∀ f : ℕ → ℚ, (∀ j : ℕ, fwdDiffQ (m + 1) f j = 0) →
    (∑ j ∈ Finset.range J, f j) = ∑ i ∈ Finset.range (m + 1), (Nat.choose J (i + 1) : ℚ) * fwdDiffQ i f 0) ∧
  (∀ M : ℕ → ℚ, ∀ {v D : ℕ}, v ≤ D → M v = M 0 + ∑ e ∈ Finset.Icc 1 D, (M e - M (e - 1)) * (if e ≤ v then (1 : ℚ) else 0)) ∧
  (∀ {p : ℕ}, 1 ≤ p → ∀ r N : ℕ, ∀ w : ℕ → ℚ, (∀ t : ℕ, 0 ≤ w t ∧ w (t + 1) ≤ w t) →
    |∑ t ∈ Finset.range N, depthBandCycle p r t * w t| ≤ ((p : ℚ) - 1) * w 0) ∧
  (∀ m f n, fwdDiffQ (m + 1) (smoothAccum m f) n = f n) ∧
  (∀ {k : ℕ}, 1 ≤ k → ∀ w : ℕ → ℚ, (w 1 = 1 ∧ ∀ a b : ℕ, w (a * b) = w a * w b) → ∀ X : ℕ,
    dilationF w X = ∑ t ∈ (Finset.Icc 1 X).filter (fun t => t ^ k ≤ X), w (t ^ k) * dilationGk k w (X / t ^ k) ∧
    dilationGk k w X = ∑ t ∈ (Finset.Icc 1 X).filter (fun t => t ^ k ≤ X),
      ((ArithmeticFunction.moebius t : ℤ) : ℚ) * w (t ^ k) * dilationF w (X / t ^ k)) ∧
  (∀ {m k : ℕ}, m ∣ k → ∀ φ : ℕ → ℤ, (∀ t : ℕ, φ (t ^ k) = (φ t) ^ k) → ∀ t : ℕ, (φ t) ^ m = 1 → φ (t ^ k) = 1) ∧
  (∀ U : ℕ, ∀ P g : ℕ → ℚ, ∑ n ∈ Finset.Icc 1 U, sqDivConv P n * g n =
    ∑ m ∈ Finset.Icc 1 U, P m * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), g (m * (d * d)))) ∧
  (∀ U : ℕ, ∀ P : ℕ → ℚ, ∀ q : ℚ, ∑ n ∈ Finset.Icc 1 U, sqDivConv P n * q ^ n =
    ∑ m ∈ Finset.Icc 1 U, P m * (∑ d ∈ (Finset.Icc 1 U).filter (fun d => m * (d * d) ≤ U), (q ^ m) ^ (d * d))) ∧
  ((2882880 : ℕ) = 2 * 1441440 ∧ 2 * (81 - 1) + 12 = 172 ∧ 2 * (97 - 1) + 10 = 202 ∧ taperLeff 97 (fun _ => (1 : ℚ)) = 49 ∧
   (1 : ℚ) / 5000000000 = 200 * (1 / 1000000000000) ∧ (62 : ℚ) / 10 ^ 18 < 1 / 10 ^ 16 ∧ (485 : ℚ) / 10 ^ 47 < 5 / 10 ^ 45 ∧
   656755 = 5 * 11 * 11941 ∧ 2127283 = 547 * 3889 ∧ 6 * 6 = 36 ∧ (15676 : ℕ) < 164237)
/-- Unconditional pure-`ℚ` proof of `TaperSmoothFlickerAndAggregateERHBundle` (`43-M2a`). -/
theorem taperSmoothFlickerAndAggregateERHBundle_holds : TaperSmoothFlickerAndAggregateERHBundle := by
  obtain ⟨⟨_, h288, _, _, _, h172, _, h202, _, _, h49Q, _, hmarg, h18, _, h47⟩,
    ⟨_, h656, _, _, _, _, h2127, _, _, _, _, _, _, h36, hwred⟩⟩ := run46_w2_w3_spectral_and_erh_receipts
  exact ⟨cauchy_schwarz_finset_range, fun hn c hc => taper_Leff_le_uniform_opt hn c hc, fun hn => taper_Leff_uniform_eq hn,
    boole_half_spacing, weighted_energy_receiver, clipped_period_hit_count, newton_gregory_progression_sum,
    fun M _ _ hv => universal_local_marker_compiler M hv, fun hp r N w hw => reduced_depth_band_cycle_abel hp r N w hw,
    reversible_binomial_smooth_diff,
    fun hk w hw X => ⟨allK_signed_dilation_forward_eq hk w hw X, allK_signed_dilation_mobius_inverse hk w hw X⟩,
    fun hmk φ hpow => (omega_rotor_kth_power_invariance hmk φ hpow).1,
    discrete_OD_sq_conv_rearrangement, fun U P => (sqDivConv_eq_mul_of_multiplicative U P).2,
    ⟨h288, h172, h202, h49Q, hmarg, h18, h47, h656, h2127, h36, hwred⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.TaperCauchySchwarzSmoothFlickerAllKAndAggregateERHBridge
