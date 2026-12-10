module
public import RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
public import RiemannHypothesis.Research.ResidueMatrixShiftedMomentAndColumnMonotoneBridge
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Factorization.PrimePow

set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
@[expose] public section
noncomputable section
open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
  (log_ge_pade22_cubic log_le_pade11_upper harmonic_ge_log_succ log_atanh_threeTerm_sandwich log_two_atanh_threeTerm_sandwich)

/-!
# Run 23 `24-M3` — Factorial Valuation, Reciprocal Prime Bounds, Pair Constant Collapse & `θ > 1/4` Divergence
Quarantined pure-`ℝ` leaf (`HasDerivAt`, elementary factorial valuations, zero fractional powers):
1. Run 33 WP1 zero-PNT factorial valuation spine (`legendre_factorial_log_valuation_eq`, `chebyshev_psi_step_le_centralBinom_log`,
   `chebyshev_psi_le_two_mul`, `reciprocal_primePower_log_sandwich`, `reciprocal_prime_sum_elementary_bounds`, `factorial_cutoff_growth_pos_gap`);
2. Exact 1D smooth antiderivative collapse of Run 33's `C ≈ 0.56644169` (`run33_inner_antiderivative_collapse`, `run33_pairDensity_antitone`, `run33_pair_constant_upper_lt_689`);
3. Run 33 WP2 `θ > 1/4` divergence (`exists_rational_exponent_bracket`, `grouped_absolute_divergence_above_quarter`, `dyadic_block_grouped_error_unbounded`).
-/

/-! ## Section 1: Run 33 WP1 Zero-PNT Factorial Valuation Spine -/

/-- Elementary real von Mangoldt weight `Λ(n) = log(minFac n)` on prime powers and `0` otherwise. -/
def mangoldtReal (n : ℕ) : ℝ := if IsPrimePow n then Real.log (n.minFac : ℝ) else 0
/-- Chebyshev prime-power summatory function `ψ(m) = ∑_{1 ≤ d ≤ m} Λ(d)`. -/
def chebyshevPsi (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 m, mangoldtReal d
/-- Reciprocal prime-power mass `A(m) = ∑_{1 ≤ d ≤ m} Λ(d) / d`. -/
def recipPrimePowerMass (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 m, mangoldtReal d / (d : ℝ)
/-- Reciprocal prime sum `S₁(y, z) = ∑_{y < p ≤ z, p prime} 1 / p`. -/
def recipPrimeSum (y z : ℕ) : ℝ := ∑ p ∈ (Finset.Ioc y z).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private lemma mangoldtReal_nonneg (n : ℕ) : 0 ≤ mangoldtReal n := by
  unfold mangoldtReal; split_ifs with h; · exact Real.log_nonneg (by exact_mod_cast (Nat.minFac_prime h.ne_one).one_le)
  · exact le_refl 0
private lemma mangoldtReal_one : mangoldtReal 1 = 0 := by unfold mangoldtReal; simp [not_isPrimePow_one]
private lemma mangoldtReal_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : mangoldtReal (p ^ k) = Real.log (p : ℝ) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk; simp [mangoldtReal, (isPrimePow_pow_iff hk0).mpr hp.isPrimePow, hp.pow_minFac hk0]
private lemma mangoldtReal_prime {p : ℕ} (hp : p.Prime) : mangoldtReal p = Real.log (p : ℝ) := by simpa using mangoldtReal_prime_pow hp (le_refl 1)
private lemma log_le_pow_log {x b e : ℕ} (hx : 0 < x) (hle : x ≤ b ^ e) : Real.log (x : ℝ) ≤ (e : ℝ) * Real.log (b : ℝ) :=
  (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hle : (x : ℝ) ≤ ((b ^ e : ℕ) : ℝ))).trans_eq (by rw [Nat.cast_pow, Real.log_pow])
private lemma sum_Ico_telescope (f : ℕ → ℝ) {y z : ℕ} (hyz : y ≤ z) : ∑ n ∈ Finset.Ico y z, (f (n + 1) - f n) = f z - f y := by
  induction z, hyz using Nat.le_induction with | base => simp | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma sum_divisors_mangoldtReal : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, mangoldtReal d = Real.log (n : ℝ) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [mangoldtReal_one]
    · set p := n.minFac; set e := n.factorization p; set m := n / p ^ e; have hn0 : n ≠ 0 := by linarith
      have hp : p.Prime := Nat.minFac_prime (by linarith); have he : 1 ≤ e := hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
      have hsplit : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p; have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp hn0).pow_left e
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p hn0; have hm_lt : m < n := by rw [← hsplit]; exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt he))
      have hfilt : ∀ x : ℕ, ∑ d ∈ x.divisors, mangoldtReal d = ∑ d ∈ x.divisors.filter IsPrimePow, mangoldtReal d :=
        fun x => by rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun d _ => by unfold mangoldtReal; split_ifs <;> rfl
      have hunion : n.divisors.filter IsPrimePow = (p ^ e).divisors.filter IsPrimePow ∪ m.divisors.filter IsPrimePow := by
        ext d; simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_divisors]
        exact ⟨fun ⟨⟨hdn, _⟩, hdpp⟩ => ((hcop.isPrimePow_dvd_mul hdpp).mp (hsplit.symm ▸ hdn)).elim
            (fun hda => Or.inl ⟨⟨hda, pow_ne_zero e hp.ne_zero⟩, hdpp⟩) (fun hdb => Or.inr ⟨⟨hdb, Nat.ne_of_gt hm_pos⟩, hdpp⟩),
          fun h => h.elim (fun ⟨⟨hda, _⟩, hdpp⟩ => ⟨⟨hsplit ▸ dvd_mul_of_dvd_left hda m, hn0⟩, hdpp⟩)
            (fun ⟨⟨hdb, _⟩, hdpp⟩ => ⟨⟨hsplit ▸ dvd_mul_of_dvd_right hdb (p ^ e), hn0⟩, hdpp⟩)⟩
      rw [hfilt n, hunion, Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hcop), ← hfilt (p ^ e), ← hfilt m, ih m hm_lt hm_pos,
        Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', pow_zero, mangoldtReal_one, add_zero,
        Finset.sum_congr rfl fun j _ => mangoldtReal_prime_pow hp (Nat.succ_pos j), Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Real.log_pow, ← Nat.cast_pow, ← Real.log_mul (by exact_mod_cast pow_ne_zero e hp.ne_zero) (by exact_mod_cast Nat.ne_of_gt hm_pos)]
      norm_cast; rw [hsplit]

/-- Run 33 WP1 Legendre factorial log-valuation identity: `log(m!) = ∑_{1 ≤ d ≤ m} ⌊m / d⌋ * Λ(d)`. -/
theorem legendre_factorial_log_valuation_eq (m : ℕ) :
    Real.log ((Nat.factorial m : ℕ) : ℝ) = ∑ d ∈ Finset.Icc 1 m, ((m / d : ℕ) : ℝ) * mangoldtReal d := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero k), add_comm, ih, ← sum_divisors_mangoldtReal (k + 1) (Nat.succ_pos k)]
    have hdiv_eq : (k + 1).divisors = (Finset.Icc 1 (k + 1)).filter (fun d => d ∣ k + 1) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.succ_pos k), Nat.le_of_dvd (Nat.succ_pos k) hd⟩, hd⟩, fun ⟨_, hd⟩ => ⟨hd, Nat.succ_ne_zero k⟩⟩
    rw [show ∑ d ∈ Finset.Icc 1 k, ((k / d : ℕ) : ℝ) * mangoldtReal d = ∑ d ∈ Finset.Icc 1 (k + 1), ((k / d : ℕ) : ℝ) * mangoldtReal d by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.div_eq_of_lt (Nat.lt_succ_self k), Nat.cast_zero, zero_mul, add_zero], hdiv_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [Nat.succ_div]; split_ifs with h <;> push_cast <;> ring

private lemma psi_step_le_choose_log {m a b : ℕ} (hab : a + b = m) :
    chebyshevPsi m - chebyshevPsi (max a b) ≤ Real.log ((Nat.choose m a : ℕ) : ℝ) := by
  have ha_le : a ≤ m := by linarith
  have hmul : (m.choose a : ℝ) * ((a.factorial : ℝ) * (b.factorial : ℝ)) = (m.factorial : ℝ) := by
    have hcast : ((m.choose a * a.factorial * b.factorial : ℕ) : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast (show m.choose a * a.factorial * b.factorial = m.factorial by rw [show b = m - a by rw [← hab, Nat.add_sub_cancel_left]]; exact Nat.choose_mul_factorial_mul_factorial ha_le)
    push_cast at hcast; linarith
  have hlog_eq : Real.log ((m.choose a : ℕ) : ℝ) = Real.log ((m.factorial : ℕ) : ℝ) - Real.log ((a.factorial : ℕ) : ℝ) - Real.log ((b.factorial : ℕ) : ℝ) := by
    have h1 := congrArg Real.log hmul
    rw [Real.log_mul (by exact_mod_cast (Nat.choose_pos ha_le).ne') (ne_of_gt (mul_pos (by exact_mod_cast Nat.factorial_pos a) (by exact_mod_cast Nat.factorial_pos b))),
      Real.log_mul (by exact_mod_cast Nat.factorial_ne_zero a) (by exact_mod_cast Nat.factorial_ne_zero b)] at h1; linarith
  have hext : ∀ r : ℕ, r ≤ m → ∑ d ∈ Finset.Icc 1 r, ((r / d : ℕ) : ℝ) * mangoldtReal d = ∑ d ∈ Finset.Icc 1 m, ((r / d : ℕ) : ℝ) * mangoldtReal d :=
    fun r hrm => Finset.sum_subset (Finset.Icc_subset_Icc_right hrm) fun d hd hnot => by
      rw [Nat.div_eq_of_lt (by by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, Nat.le_of_not_gt hle⟩)), Nat.cast_zero, zero_mul]
  rw [hlog_eq, legendre_factorial_log_valuation_eq m, legendre_factorial_log_valuation_eq a, legendre_factorial_log_valuation_eq b,
    hext a ha_le, hext b (by linarith), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hpart : Finset.Icc 1 (max a b) ∪ Finset.Ioc (max a b) m = Finset.Icc 1 m := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, h2.trans (max_le ha_le (by linarith))⟩) (fun ⟨h1, h2⟩ => ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt h1), h2⟩),
      fun ⟨h1, h2⟩ => (le_or_gt d (max a b)).elim (fun hle => Or.inl ⟨h1, hle⟩) (fun hgt => Or.inr ⟨hgt, h2⟩)⟩
  rw [show chebyshevPsi m - chebyshevPsi (max a b) = ∑ d ∈ Finset.Ioc (max a b) m, mangoldtReal d by
    unfold chebyshevPsi; rw [← hpart, Finset.sum_union (Finset.disjoint_left.mpr fun d hd1 hd2 => absurd (Finset.mem_Icc.mp hd1).2 (not_le_of_gt (Finset.mem_Ioc.mp hd2).1))]; ring]
  refine (Finset.sum_le_sum fun d hd => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd => Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hd).1), (Finset.mem_Ioc.mp hd).2⟩) fun d hd _ => by
      have hleR : ((a / d : ℕ) : ℝ) + ((b / d : ℕ) : ℝ) ≤ ((m / d : ℕ) : ℝ) := by exact_mod_cast (Nat.le_div_iff_mul_le (Finset.mem_Icc.mp hd).1).mpr (by rw [add_mul]; linarith [Nat.div_mul_le_self a d, Nat.div_mul_le_self b d])
      nlinarith [mangoldtReal_nonneg d])
  obtain ⟨hd_gt, hd_le⟩ := Finset.mem_Ioc.mp hd; have hm1 : (1 : ℝ) ≤ ((m / d : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hd_le (Nat.zero_lt_of_lt hd_gt)
  rw [Nat.div_eq_of_lt (lt_of_le_of_lt (le_max_left a b) hd_gt), Nat.div_eq_of_lt (lt_of_le_of_lt (le_max_right a b) hd_gt), Nat.cast_zero, zero_mul, sub_zero, sub_zero]; nlinarith [mangoldtReal_nonneg d]

/-- Elementary central-binomial Chebyshev step: `ψ(2 k) - ψ(k) ≤ log(choose (2 k) k) ≤ 2 k log 2`. -/
theorem chebyshev_psi_step_le_centralBinom_log (k : ℕ) :
    chebyshevPsi (2 * k) - chebyshevPsi k ≤ Real.log ((Nat.choose (2 * k) k : ℕ) : ℝ) ∧
      Real.log ((Nat.choose (2 * k) k : ℕ) : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
  have h1 := psi_step_le_choose_log (m := 2 * k) (a := k) (b := k) (by ring); rw [max_self] at h1
  have hcb : (2 * k).choose k ≤ 2 ^ (2 * k) := (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.centralBinom_le_four_pow k).trans_eq (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul])
  exact ⟨h1, by simpa [Nat.cast_mul, Nat.cast_ofNat] using log_le_pow_log (Nat.choose_pos (by linarith : k ≤ 2 * k)) hcb⟩

/-- Zero-PNT Chebyshev upper bound `ψ(m) ≤ 2 m` for all `m : ℕ` (using `23-M3`'s `log 2 < 3/4`). -/
theorem chebyshev_psi_le_two_mul (m : ℕ) : chebyshevPsi m ≤ 2 * (m : ℝ) := by
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [log_two_atanh_threeTerm_sandwich.2]
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | _ | m'
    · simp [chebyshevPsi]
    · simp [chebyshevPsi, mangoldtReal_one]
    · have h := chebyshev_psi_step_le_centralBinom_log 1; have h1 : chebyshevPsi 1 = 0 := by simp [chebyshevPsi, mangoldtReal_one]
      push_cast at h ⊢; linarith
    · have h3 : chebyshevPsi 3 = mangoldtReal 1 + mangoldtReal 2 + mangoldtReal 3 := by unfold chebyshevPsi; rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 3), Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
      rw [h3, mangoldtReal_one, mangoldtReal_prime Nat.prime_two, mangoldtReal_prime Nat.prime_three]; push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    · set n := m' + 4 with hn_def
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hstep := chebyshev_psi_step_le_centralBinom_log k; have hih := ih k (by linarith); rw [show n = 2 * k by linarith]; push_cast; nlinarith
      · have hstep := psi_step_le_choose_log (m := 2 * k + 1) (a := k) (b := k + 1) (by ring); rw [show max k (k + 1) = k + 1 from max_eq_right (Nat.le_succ k)] at hstep
        have hch := log_le_pow_log (Nat.choose_pos (by linarith : k ≤ 2 * k + 1)) (Nat.choose_le_two_pow (2 * k + 1) k)
        have hih := ih (k + 1) (by linarith); have hkR : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast (show 2 ≤ k by linarith)); rw [hk]; push_cast at hch hih ⊢; nlinarith

private lemma reciprocal_primePower_bounds_strong {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m : ℝ) + 1) - 1 ≤ recipPrimePowerMass m ∧ recipPrimePowerMass m ≤ Real.log (m : ℝ) + 2 := by
  have hstep_log : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) + 1) hn_pos); rw [Real.log_div (by linarith) (ne_of_gt hn_pos)] at h
    exact (mul_le_mul_of_nonneg_left h (le_of_lt hn_pos)).trans_eq (by field_simp [ne_of_gt hn_pos]; ring)
  have hfac_lo : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log ((Nat.factorial n : ℕ) : ℝ) := fun n hn => by
    induction n, hn using Nat.le_induction with | base => simp | succ k hk ih => rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero k)]; push_cast; linarith [hstep_log k hk]
  have hfac_hi : ∀ n : ℕ, 1 ≤ n → Real.log ((Nat.factorial n : ℕ) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := fun n hn =>
    log_le_pow_log (Nat.factorial_pos n) (by induction n, hn using Nat.le_induction with | base => norm_num | succ k _ ih => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlo_sum : (m : ℝ) * recipPrimePowerMass m - chebyshevPsi m ≤ Real.log ((Nat.factorial m : ℕ) : ℝ) := by
    rw [legendre_factorial_log_valuation_eq m]; unfold recipPrimePowerMass chebyshevPsi; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_; have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hR : (m : ℝ) < (d : ℝ) * (((m / d : ℕ) : ℝ) + 1) := by exact_mod_cast (show m < d * (m / d + 1) by linarith [Nat.lt_mul_div_succ m hd_pos, mul_comm d (m / d + 1)])
    rw [show (m : ℝ) * (mangoldtReal d / (d : ℝ)) - mangoldtReal d = ((m : ℝ) / (d : ℝ) - 1) * mangoldtReal d by ring]
    exact mul_le_mul_of_nonneg_right (by rw [sub_le_iff_le_add, div_le_iff₀ (by exact_mod_cast hd_pos)]; linarith) (mangoldtReal_nonneg d)
  have hhi_sum : Real.log ((Nat.factorial m : ℕ) : ℝ) ≤ (m : ℝ) * recipPrimePowerMass m := by
    rw [legendre_factorial_log_valuation_eq m]; unfold recipPrimePowerMass; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_; rw [show (m : ℝ) * (mangoldtReal d / (d : ℝ)) = ((m : ℝ) / (d : ℝ)) * mangoldtReal d by ring]
    exact mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by exact_mod_cast (Finset.mem_Icc.mp hd).1)]; exact_mod_cast Nat.div_mul_le_self m d) (mangoldtReal_nonneg d)
  exact ⟨le_of_mul_le_mul_left (by linarith [hfac_lo m hm, hstep_log m hm]) hm_pos, le_of_mul_le_mul_left (by linarith [hfac_hi m hm, chebyshev_psi_le_two_mul m]) hm_pos⟩

/-- Run 33 WP1 reciprocal prime-power log sandwich: `-1 ≤ A(m) - log m ≤ 2` for all `m ≥ 1`. -/
theorem reciprocal_primePower_log_sandwich {m : ℕ} (hm : 1 ≤ m) :
    -(1 : ℝ) ≤ recipPrimePowerMass m - Real.log (m : ℝ) ∧ recipPrimePowerMass m - Real.log (m : ℝ) ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := reciprocal_primePower_bounds_strong hm
  exact ⟨by linarith [Real.log_le_log (by exact_mod_cast hm) (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)], by linarith⟩

private lemma higher_primePower_mass_le_two (z : ℕ) :
    ∑ d ∈ (Finset.Icc 1 z).filter (fun d => IsPrimePow d ∧ ¬ Nat.Prime d), mangoldtReal d / (d : ℝ) ≤ 2 := by
  have hgeom : ∀ p M : ℕ, 2 ≤ p → ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / ((p : ℝ) ^ k) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p M hp; have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have haux : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((p : ℝ) ^ k) ≤ (1 / (p : ℝ) - 1 / ((p : ℝ) ^ n)) / ((p : ℝ) - 1) := fun n hn => by
      induction n, hn using Nat.le_induction with | base => simp | succ r hr ih =>
        rw [Finset.sum_Icc_succ_top (by linarith : 2 ≤ r + 1)]
        have hstep : (1 : ℝ) / (p : ℝ) ^ (r + 1) = (1 / (p : ℝ) ^ r - 1 / (p : ℝ) ^ (r + 1)) / ((p : ℝ) - 1) := by
          rw [pow_succ]; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith, pow_ne_zero r (show (p : ℝ) ≠ 0 by linarith)]
        linarith [show (1 / (p : ℝ) - 1 / (p : ℝ) ^ r) / ((p : ℝ) - 1) + (1 / (p : ℝ) ^ r - 1 / (p : ℝ) ^ (r + 1)) / ((p : ℝ) - 1) = (1 / (p : ℝ) - 1 / (p : ℝ) ^ (r + 1)) / ((p : ℝ) - 1) by ring]
    rcases le_or_gt 1 M with hM1 | hM0
    · exact (haux M hM1).trans (by rw [show 1 / ((p : ℝ) * ((p : ℝ) - 1)) = (1 / (p : ℝ)) / ((p : ℝ) - 1) by field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]]; exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ M) by positivity]) (by linarith))
    · rw [Finset.Icc_eq_empty (by linarith), Finset.sum_empty]; exact div_nonneg zero_le_one (by nlinarith)
  have htelesc : ∀ M : ℕ, ∑ m ∈ Finset.Icc 2 M, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 := by
    intro M; have haux : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 - (Real.log (n : ℝ) + 2) / (n : ℝ) := fun n hn => by
      induction n, hn using Nat.le_induction with | base => norm_num | succ r hr ih =>
        rw [Finset.sum_Icc_succ_top (by linarith : 2 ≤ r + 1)]; have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (r : ℝ) + 1) (by linarith : (0 : ℝ) < (r : ℝ))); rw [Real.log_div (by linarith) (by linarith)] at hlog
        have hmul : ((r : ℝ) + 1) * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) ≤ 2 := by
          have h1 : ((r : ℝ) + 1) * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) ≤ ((r : ℝ) + 1) / (r : ℝ) :=
            (mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ (r : ℝ) + 1)).trans_eq (by field_simp [show (r : ℝ) ≠ 0 by linarith]; ring)
          linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < (r : ℝ))).mpr (by linarith : (r : ℝ) + 1 ≤ 2 * (r : ℝ))]
        push_cast
        have hdiff : (Real.log (r : ℝ) + 2) / (r : ℝ) - (Real.log ((r : ℝ) + 1) + 2) / ((r : ℝ) + 1) - Real.log ((r : ℝ) + 1) / (((r : ℝ) + 1) * ((r : ℝ) + 1 - 1)) =
            (2 - ((r : ℝ) + 1) * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ))) / (((r : ℝ) + 1) * (r : ℝ)) := by
          field_simp [show (r : ℝ) ≠ 0 by linarith, show (r : ℝ) + 1 ≠ 0 by linarith, show (r : ℝ) + 1 - 1 ≠ 0 by linarith]; ring
        linarith [div_nonneg (show 0 ≤ 2 - ((r : ℝ) + 1) * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) by linarith) (by positivity : (0 : ℝ) ≤ ((r : ℝ) + 1) * (r : ℝ))]
    rcases le_or_gt 1 M with hM1 | hM0
    · have hM_nn : 0 ≤ (Real.log (M : ℝ) + 2) / (M : ℝ) := div_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast hM1)) (by norm_num)) (by positivity)
      linarith [haux M hM1]
    · rw [Finset.Icc_eq_empty (by linarith), Finset.sum_empty]; norm_num
  set S := (Finset.Icc 1 z).filter (fun d => IsPrimePow d ∧ ¬ Nat.Prime d); let φ : ℕ → ℕ × ℕ := fun d => (d.minFac, d.factorization d.minFac)
  have hφ_inj : Set.InjOn φ S := fun d₁ hd₁ d₂ hd₂ heq => by
    have h1 := (Finset.mem_filter.mp hd₁).2.1.minFac_pow_factorization_eq; have h2 := (Finset.mem_filter.mp hd₂).2.1.minFac_pow_factorization_eq
    have hfst : d₁.minFac = d₂.minFac := congrArg Prod.fst heq; have hsnd : d₁.factorization d₁.minFac = d₂.factorization d₂.minFac := congrArg Prod.snd heq; rw [← h1, ← h2, hsnd, hfst]
  have hφ_sub : S.image φ ⊆ Finset.Icc 2 z ×ˢ Finset.Icc 2 z := by
    intro x hx; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨hd_icc, hdpp, hdnp⟩ := Finset.mem_filter.mp hd
    have hp : d.minFac.Prime := Nat.minFac_prime hdpp.ne_one; have hpow := hdpp.minFac_pow_factorization_eq
    have hk2 : 2 ≤ d.factorization d.minFac := by
      rcases hval : d.factorization d.minFac with _ | _ | k'
      · rw [hval, pow_zero] at hpow; exact absurd hpow.symm hdpp.ne_one
      · rw [hval, pow_one] at hpow; exact absurd (hpow ▸ hp) hdnp
      · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, (Nat.minFac_le (Finset.mem_Icc.mp hd_icc).1).trans (Finset.mem_Icc.mp hd_icc).2⟩,
      Finset.mem_Icc.mpr ⟨hk2, (le_of_lt Nat.lt_two_pow_self).trans ((Nat.pow_le_pow_left hp.two_le _).trans (hpow.le.trans (Finset.mem_Icc.mp hd_icc).2))⟩⟩
  rw [show ∑ d ∈ S, mangoldtReal d / (d : ℝ) = ∑ x ∈ S.image φ, Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2) by
    rw [Finset.sum_image hφ_inj]; refine Finset.sum_congr rfl fun d hd => ?_; obtain ⟨_, hdpp, _⟩ := Finset.mem_filter.mp hd
    dsimp only [φ]; simp only [mangoldtReal, hdpp, ↓reduceIte]; congr 1; exact_mod_cast hdpp.minFac_pow_factorization_eq.symm]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun x hx _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (by linarith [(Finset.mem_Icc.mp (Finset.mem_product.mp hx).1).1] : 1 ≤ x.1))) (by positivity)).trans
    ((show ∑ x ∈ Finset.Icc 2 z ×ˢ Finset.Icc 2 z, Real.log (x.1 : ℝ) / ((x.1 : ℝ) ^ x.2) = ∑ p ∈ Finset.Icc 2 z, Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 z, (1 : ℝ) / ((p : ℝ) ^ k) by
      rw [Finset.sum_product]; exact Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring).trans_le
      ((Finset.sum_le_sum fun p hp => (mul_le_mul_of_nonneg_left (hgeom p z (Finset.mem_Icc.mp hp).1) (Real.log_nonneg (by exact_mod_cast (by linarith [(Finset.mem_Icc.mp hp).1] : 1 ≤ p)))).trans_eq (by ring)).trans (htelesc z)))

private lemma abel_recipPrimePower_eq {y z : ℕ} (hyz : y ≤ z) :
    ∑ d ∈ Finset.Ioc y z, mangoldtReal d / ((d : ℝ) * Real.log (d : ℝ)) = recipPrimePowerMass z / Real.log (z : ℝ) - recipPrimePowerMass y / Real.log (y : ℝ) +
        ∑ n ∈ Finset.Ico y z, recipPrimePowerMass n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
  induction z, hyz using Nat.le_induction with | base => simp | succ k hk ih =>
    have hAdiff : recipPrimePowerMass (k + 1) - recipPrimePowerMass k = mangoldtReal (k + 1) / ((k + 1 : ℕ) : ℝ) := by unfold recipPrimePowerMass; rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]; ring
    rw [Finset.sum_Ioc_succ_top hk, ih, Finset.sum_Ico_succ_top hk,
      show mangoldtReal (k + 1) / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) = (recipPrimePowerMass (k + 1) - recipPrimePowerMass k) / Real.log ((k : ℝ) + 1) by rw [hAdiff, div_div]; push_cast; rfl]; push_cast; ring

/-- Run 33 WP1 explicit zero-PNT reciprocal prime sum bounds on `(y, z]` (`2 ≤ y ≤ z`). -/
theorem reciprocal_prime_sum_elementary_bounds {y z : ℕ} (hy : 2 ≤ y) (hyz : y ≤ z) :
    Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) - 41 / (8 * Real.log (y : ℝ)) ≤ recipPrimeSum y z ∧
      recipPrimeSum y z ≤ Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) + 3 / Real.log (y : ℝ) := by
  set P : ℝ := ∑ d ∈ Finset.Ioc y z, mangoldtReal d / ((d : ℝ) * Real.log (d : ℝ)); have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by linarith : 1 < y)); have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by linarith : 1 < z))
  have hsplit : P = recipPrimeSum y z + ∑ d ∈ (Finset.Ioc y z).filter (fun d => ¬ Nat.Prime d), mangoldtReal d / ((d : ℝ) * Real.log (d : ℝ)) := by
    dsimp only [P]; rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc y z) Nat.Prime]; congr 1
    exact Finset.sum_congr rfl fun p hp => by have hpr := (Finset.mem_filter.mp hp).2; rw [mangoldtReal_prime hpr, mul_comm (p : ℝ), div_mul_eq_div_div, div_self (ne_of_gt (Real.log_pos (show (1 : ℝ) < (p : ℝ) by exact_mod_cast hpr.one_lt)))]
  have hrem_nn : 0 ≤ ∑ d ∈ (Finset.Ioc y z).filter (fun d => ¬ Nat.Prime d), mangoldtReal d / ((d : ℝ) * Real.log (d : ℝ)) :=
    Finset.sum_nonneg fun d hd => div_nonneg (mangoldtReal_nonneg d) (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by linarith [(Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1] : 1 ≤ d))))
  have hrem_le : ∑ d ∈ (Finset.Ioc y z).filter (fun d => ¬ Nat.Prime d), mangoldtReal d / ((d : ℝ) * Real.log (d : ℝ)) ≤ 2 / Real.log (y : ℝ) := by
    rw [show ∑ d ∈ (Finset.Ioc y z).filter (fun d => ¬ Nat.Prime d), mangoldtReal d / ((d : ℝ) * Real.log (d : ℝ)) =
        ∑ d ∈ (Finset.Ioc y z).filter (fun d => IsPrimePow d ∧ ¬ Nat.Prime d), mangoldtReal d / ((d : ℝ) * Real.log (d : ℝ)) by
      rw [Finset.sum_filter, Finset.sum_filter]; exact Finset.sum_congr rfl fun d _ => by by_cases hpp : IsPrimePow d <;> by_cases hpr : Nat.Prime d <;> simp [hpp, hpr, mangoldtReal]]
    have hstep : ∑ d ∈ (Finset.Ioc y z).filter (fun d => IsPrimePow d ∧ ¬ Nat.Prime d), mangoldtReal d / ((d : ℝ) * Real.log (d : ℝ)) ≤
        ∑ d ∈ (Finset.Ioc y z).filter (fun d => IsPrimePow d ∧ ¬ Nat.Prime d), (mangoldtReal d / (d : ℝ)) * (Real.log (y : ℝ))⁻¹ :=
      Finset.sum_le_sum fun d hd => by
        have hdy := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; rw [← div_eq_mul_inv, div_div]
        exact div_le_div_of_nonneg_left (mangoldtReal_nonneg d) (mul_pos (by exact_mod_cast (by linarith : 0 < d)) hlogy)
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by linarith : 0 < y)) (by exact_mod_cast le_of_lt hdy)) (by positivity))
    rw [← Finset.sum_mul, ← div_eq_mul_inv] at hstep
    exact hstep.trans (div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
      obtain ⟨hIoc, hc⟩ := Finset.mem_filter.mp hd; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Ioc.mp hIoc).1], (Finset.mem_Ioc.mp hIoc).2⟩, hc⟩)
      fun d _ _ => div_nonneg (mangoldtReal_nonneg d) (by positivity)).trans (higher_primePower_mass_le_two z)) (le_of_lt hlogy))
  have htel1 : ∑ n ∈ Finset.Ico y z, (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) = Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) := by
    rw [Real.log_div (ne_of_gt hlogz) (ne_of_gt hlogy), ← sum_Ico_telescope (fun n => Real.log (Real.log (n : ℝ))) hyz]; exact Finset.sum_congr rfl fun n _ => by push_cast; rfl
  have htel2 : ∑ n ∈ Finset.Ico y z, (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) = 1 / Real.log (y : ℝ) - 1 / Real.log (z : ℝ) := by
    rw [show ∑ n ∈ Finset.Ico y z, (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) = ∑ n ∈ Finset.Ico y z, (-(1 / Real.log ((n + 1 : ℕ) : ℝ)) - -(1 / Real.log (n : ℝ))) from Finset.sum_congr rfl fun n _ => by push_cast; ring,
      sum_Ico_telescope (fun n => -(1 / Real.log (n : ℝ))) hyz]; ring
  have hAy := reciprocal_primePower_log_sandwich (by linarith : 1 ≤ y); have hAz := reciprocal_primePower_log_sandwich (by linarith : 1 ≤ z); have hPeq : P = _ := abel_recipPrimePower_eq hyz
  have hAz1 : 1 - 1 / Real.log (z : ℝ) ≤ recipPrimePowerMass z / Real.log (z : ℝ) := (div_le_div_of_nonneg_right (show Real.log (z : ℝ) - 1 ≤ recipPrimePowerMass z by linarith [hAz.1]) (le_of_lt hlogz)).trans_eq' (by rw [sub_div, div_self (ne_of_gt hlogz)])
  have hAz2 : recipPrimePowerMass z / Real.log (z : ℝ) ≤ 1 + 2 / Real.log (z : ℝ) := (div_le_div_of_nonneg_right (show recipPrimePowerMass z ≤ Real.log (z : ℝ) + 2 by linarith [hAz.2]) (le_of_lt hlogz)).trans_eq (by rw [add_div, div_self (ne_of_gt hlogz)])
  have hAy1 : 1 - 1 / Real.log (y : ℝ) ≤ recipPrimePowerMass y / Real.log (y : ℝ) := (div_le_div_of_nonneg_right (show Real.log (y : ℝ) - 1 ≤ recipPrimePowerMass y by linarith [hAy.1]) (le_of_lt hlogy)).trans_eq' (by rw [sub_div, div_self (ne_of_gt hlogy)])
  have hAy2 : recipPrimePowerMass y / Real.log (y : ℝ) ≤ 1 + 2 / Real.log (y : ℝ) := (div_le_div_of_nonneg_right (show recipPrimePowerMass y ≤ Real.log (y : ℝ) + 2 by linarith [hAy.2]) (le_of_lt hlogy)).trans_eq (by rw [add_div, div_self (ne_of_gt hlogy)])
  have hterm : ∀ n ∈ Finset.Ico y z, (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) - (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) ≤
      recipPrimePowerMass n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) ∧
      recipPrimePowerMass n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) ≤
      (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) + 2 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := fun n hn => by
    have hn2 : 2 ≤ n := (by linarith [(Finset.mem_Ico.mp hn).1]); have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by linarith : 1 < n)); have hln1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by exact_mod_cast (by linarith : 1 < n + 1))
    have hdnn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by linarith [one_div_le_one_div_of_le hln (Real.log_le_log (by exact_mod_cast (by linarith : 0 < n)) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1))]
    obtain ⟨hA1, hA2⟩ := reciprocal_primePower_bounds_strong (by linarith : 1 ≤ n)
    have hL1 := Real.log_le_sub_one_of_pos (div_pos hln1 hln); rw [Real.log_div (ne_of_gt hln1) (ne_of_gt hln)] at hL1
    have hL2 := Real.log_le_sub_one_of_pos (div_pos hln hln1); rw [Real.log_div (ne_of_gt hln) (ne_of_gt hln1)] at hL2
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hA1 hdnn, show Real.log ((n : ℝ) + 1) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) = Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) - 1 by field_simp [ne_of_gt hln, ne_of_gt hln1]],
      by linarith [mul_le_mul_of_nonneg_right hA2 hdnn, show Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) = 1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1) by field_simp [ne_of_gt hln, ne_of_gt hln1]]⟩
  have hsum_lo : Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) - (1 / Real.log (y : ℝ) - 1 / Real.log (z : ℝ)) ≤ ∑ n ∈ Finset.Ico y z, recipPrimePowerMass n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
    rw [← htel1, ← htel2, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun n hn => (hterm n hn).1
  have hsum_hi : ∑ n ∈ Finset.Ico y z, recipPrimePowerMass n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) ≤ Real.log (Real.log (z : ℝ) / Real.log (y : ℝ)) + 2 * (1 / Real.log (y : ℝ) - 1 / Real.log (z : ℝ)) := by
    rw [← htel1, ← htel2, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun n hn => (hterm n hn).2
  have h41 : 3 / Real.log (y : ℝ) + 2 / Real.log (y : ℝ) ≤ 41 / (8 * Real.log (y : ℝ)) := by
    rw [show 3 / Real.log (y : ℝ) + 2 / Real.log (y : ℝ) = (5 : ℝ) / Real.log (y : ℝ) by ring, show (41 : ℝ) / (8 * Real.log (y : ℝ)) = (41 / 8 : ℝ) / Real.log (y : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlogy)
  exact ⟨by linarith [show (3 : ℝ) / Real.log (y : ℝ) = 2 / Real.log (y : ℝ) + 1 / Real.log (y : ℝ) by ring],
    by linarith [show 2 * (1 / Real.log (z : ℝ)) = 2 / Real.log (z : ℝ) by ring, show (3 : ℝ) / Real.log (y : ℝ) = 2 * (1 / Real.log (y : ℝ)) + 1 / Real.log (y : ℝ) by ring]⟩

/-- Run 33 WP1 positive cutoff-growth gap `8 log 2 - 41 / 8 > 0` (locking `log y / log(N+1) → 3/8`). -/
theorem factorial_cutoff_growth_pos_gap : (0 : ℝ) < 8 * Real.log 2 - 41 / 8 := by linarith [log_two_atanh_threeTerm_sandwich.1]

/-! ## Section 2: Exact 1D Smooth Antiderivative Collapse & Upper Enclosure of Run 33's Pair Constant -/

/-- Exact inner antiderivative `F(s, t) = log(t / (1 - s - t)) / (1 - s)`. -/
def run33InnerPrimitive (s t : ℝ) : ℝ := Real.log (t / (1 - s - t)) / (1 - s)
/-- Collapsed 1D pair density `f(s) = (-log s) / (s * (1 - s))` on `[3/8, 1/2]`. -/
def run33PairDensity (s : ℝ) : ℝ := (-Real.log s) / (s * (1 - s))

/-- Exact 1D antiderivative collapse: `d/dt F(s, t) = 1 / (t * (1 - s - t))` and `F(s, 1/2) - F(s, s) = (-log s) / (1 - s)`. -/
theorem run33_inner_antiderivative_collapse {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2) :
    (∀ t : ℝ, 0 < t → t < 1 - s → HasDerivAt (run33InnerPrimitive s) (1 / (t * (1 - s - t))) t) ∧
    run33InnerPrimitive s (1 / 2) - run33InnerPrimitive s s = (-Real.log s) / (1 - s) := by
  have h1ms : 0 < 1 - s := by linarith
  refine ⟨fun t ht0 ht1 => ?_, ?_⟩
  · have hden_pos : 0 < 1 - s - t := by linarith
    have hden : HasDerivAt (fun x : ℝ => 1 - s - x) (-1) t := by convert (hasDerivAt_id' t).const_sub (1 - s) using 1
    convert (((hasDerivAt_id' t).div hden (ne_of_gt hden_pos)).log (ne_of_gt (div_pos ht0 hden_pos))).div_const (1 - s) using 1
    · funext x; unfold run33InnerPrimitive; simp [Pi.div_apply]
    · simp only [Pi.div_apply]; field_simp [ne_of_gt ht0, ne_of_gt hden_pos, ne_of_gt h1ms]; ring
  · unfold run33InnerPrimitive
    rw [← sub_div, ← Real.log_div (ne_of_gt (div_pos (by norm_num) (by linarith))) (ne_of_gt (div_pos hs0 (by linarith))),
      show 1 - s - 1 / 2 = (1 - 2 * s) / 2 by ring, show 1 - s - s = 1 - 2 * s by ring,
      show ((1 / 2 : ℝ) / ((1 - 2 * s) / 2)) / (s / (1 - 2 * s)) = s⁻¹ by field_simp [ne_of_gt hs0, show 1 - 2 * s ≠ 0 by linarith], Real.log_inv]

/-- `run33PairDensity` is antitone on `[3/8, 1/2]`. -/
theorem run33_pairDensity_antitone : AntitoneOn run33PairDensity (Set.Icc (3 / 8 : ℝ) (1 / 2)) := fun s₁ hs₁ s₂ hs₂ hle => by
  unfold run33PairDensity; have hden1 : 0 < s₁ * (1 - s₁) := mul_pos (by linarith [hs₁.1]) (by linarith [hs₁.2])
  exact (div_le_div_of_nonneg_left (by linarith [Real.log_nonpos (by linarith [hs₂.1]) (by linarith [hs₂.2])]) hden1 (by nlinarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2])).trans
    (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by linarith [hs₁.1]) hle)) (le_of_lt hden1))

private lemma antideriv_sub_le_trapezoid {H g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hH : ∀ u ∈ Set.Icc a b, HasDerivAt H (g u) u) (hg : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u)
    (hmono : MonotoneOn g' (Set.Icc a b)) : H b - H a ≤ (b - a) / 2 * (g a + g b) := by
  have hsec : ∀ u ∈ Set.Icc a b, g u ≤ g a + (g b - g a) / (b - a) * (u - a) := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | hau; · simp
    · rcases eq_or_lt_of_le hu.2 with rfl | hub
      · rw [show g a + (g u - g a) / (u - a) * (u - a) = g u by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hab))]; ring]
      · obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope g g' hau (fun x hx => (hg x ⟨hx.1, hx.2.trans hu.2⟩).continuousAt.continuousWithinAt) (fun x hx => hg x ⟨le_of_lt hx.1, (le_of_lt hx.2).trans hu.2⟩)
        obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope g g' hub (fun x hx => (hg x ⟨hu.1.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt) (fun x hx => hg x ⟨hu.1.trans (le_of_lt hx.1), le_of_lt hx.2⟩)
        have hmul := (div_le_div_iff₀ (sub_pos.mpr hau) (sub_pos.mpr hub)).mp
          (by rw [← hs1, ← hs2]; exact hmono ⟨le_of_lt hc₁.1, (le_of_lt hc₁.2).trans hu.2⟩ ⟨hu.1.trans (le_of_lt hc₂.1), le_of_lt hc₂.2⟩ (le_of_lt (hc₁.2.trans hc₂.1)))
        rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hab)]; nlinarith
  let Φ : ℝ → ℝ := fun u => (u - a) * g a + (g b - g a) / (2 * (b - a)) * (u - a) ^ 2 - (H u - H a)
  have hΦ_d : ∀ u ∈ Set.Icc a b, HasDerivAt Φ (g a + (g b - g a) / (b - a) * (u - a) - g u) u := fun u hu => by
    have h1 : HasDerivAt (fun x : ℝ => (x - a) * g a) (g a) u := by simpa using ((hasDerivAt_id' u).sub_const a).mul_const (g a)
    have h2 : HasDerivAt (fun x : ℝ => (g b - g a) / (2 * (b - a)) * (x - a) ^ 2) ((g b - g a) / (b - a) * (u - a)) u := by
      convert (((hasDerivAt_id' u).sub_const a).pow 2).const_mul ((g b - g a) / (2 * (b - a))) using 1; norm_num; field_simp [sub_ne_zero.mpr (ne_of_gt hab)]
    exact (h1.add h2).sub ((hH u hu).sub_const (H a))
  have hba := monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun u hu => (hΦ_d u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hΦ_d u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hΦ_d u (interior_subset hu)).deriv]; linarith [hsec u (interior_subset hu)]) ⟨le_refl a, le_of_lt hab⟩ ⟨le_of_lt hab, le_refl b⟩ (le_of_lt hab)
  dsimp only [Φ] at hba; have hid : (b - a) * g a + (g b - g a) / (2 * (b - a)) * (b - a) ^ 2 = (b - a) / 2 * (g a + g b) := by field_simp [sub_ne_zero.mpr (ne_of_gt hab)]; ring
  simp only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hba; linarith

/-- Run 33 pair constant upper enclosure via `u = 1/s - 1`, `23-M3` `[2/2]` Padé convexity of `log(1 + u) / u`,
and 3-panel Hermite–Hadamard quadrature: `(4 / 3) * (G(1/2) - G(3/8)) ≤ 567 / 1000 < 689 / 1000 < 16 / 3`. -/
theorem run33_pair_constant_upper_lt_689 {G : ℝ → ℝ}
    (hG : ∀ s ∈ Set.Icc (3 / 8 : ℝ) (1 / 2), HasDerivAt G (run33PairDensity s) s) :
    (4 / 3 : ℝ) * (G (1 / 2) - G (3 / 8)) ≤ 567 / 1000 ∧ (567 / 1000 : ℝ) < 689 / 1000 ∧ (689 / 1000 : ℝ) < 16 / 3 := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) / u; let g' : ℝ → ℝ := fun u => (u / (1 + u) - Real.log (1 + u)) / u ^ 2
  let g'' : ℝ → ℝ := fun u => (2 * Real.log (1 + u) - u * (3 * u + 2) / (1 + u) ^ 2) / u ^ 3; let H : ℝ → ℝ := fun u => -G (1 / (1 + u))
  have hH_eq : H (5 / 3) - H 1 = G (1 / 2) - G (3 / 8) := by dsimp only [H]; norm_num; ring
  have hH_deriv : ∀ u ∈ Set.Icc (1 : ℝ) (5 / 3), HasDerivAt H (g u) u := fun u hu => by
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hinv : HasDerivAt (fun x : ℝ => 1 / (1 + x)) (-1 / (1 + u) ^ 2) u := by convert (hasDerivAt_const u (1 : ℝ)).div (by simpa using (hasDerivAt_id' u).const_add (1 : ℝ)) (ne_of_gt h1u) using 1; ring
    convert ((hG (1 / (1 + u)) ⟨by rw [le_div_iff₀ h1u]; linarith [hu.2], by rw [div_le_iff₀ h1u]; linarith [hu.1]⟩).comp u hinv).neg using 1
    · funext x; rfl
    · unfold run33PairDensity; dsimp only [g]; rw [one_div, Real.log_inv]; field_simp [show u ≠ 0 by linarith [hu.1], ne_of_gt h1u]; ring
  have hg_deriv : ∀ u : ℝ, 1 ≤ u → HasDerivAt g (g' u) u := fun u hu => by
    have hnum : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by simpa using ((hasDerivAt_id' u).const_add (1 : ℝ)).log (by linarith)
    convert hnum.div (hasDerivAt_id' u) (by linarith) using 1; dsimp only [g']; field_simp [show u ≠ 0 by linarith, show 1 + u ≠ 0 by linarith]
  have hg'_deriv : ∀ u : ℝ, 1 ≤ u → HasDerivAt g' (g'' u) u := fun u hu => by
    have hq : HasDerivAt (fun x : ℝ => x / (1 + x)) (1 / (1 + u) ^ 2) u := by convert (hasDerivAt_id' u).div (by simpa using (hasDerivAt_id' u).const_add (1 : ℝ)) (by linarith) using 1; ring
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by simpa using ((hasDerivAt_id' u).const_add (1 : ℝ)).log (by linarith)
    have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    convert (hq.sub hlog).div hden (pow_ne_zero 2 (by linarith)) using 1; dsimp only [g'', Pi.sub_apply]; field_simp [show u ≠ 0 by linarith, show 1 + u ≠ 0 by linarith]; ring
  have hg''_nn : ∀ u : ℝ, 1 ≤ u → 0 ≤ g'' u := fun u hu => by
    have hpade := log_ge_pade22_cubic (by linarith : (1 : ℝ) ≤ 1 + u)
    have hgap : u * (3 * u + 2) / (1 + u) ^ 2 ≤ 2 * (3 * ((1 + u) ^ 2 - 1) / ((1 + u) ^ 2 + 4 * (1 + u) + 1)) := by
      rw [show 2 * (3 * ((1 + u) ^ 2 - 1) / ((1 + u) ^ 2 + 4 * (1 + u) + 1)) = 6 * ((1 + u) ^ 2 - 1) / ((1 + u) ^ 2 + 4 * (1 + u) + 1) by ring, div_le_div_iff₀ (by positivity) (by nlinarith)]
      linarith [show 6 * ((1 + u) ^ 2 - 1) * (1 + u) ^ 2 - u * (3 * u + 2) * ((1 + u) ^ 2 + 4 * (1 + u) + 1) = u ^ 3 * (3 * u + 4) by ring, show 0 ≤ u ^ 3 * (3 * u + 4) by positivity]
    exact div_nonneg (by linarith) (by positivity)
  have hg'_mono : MonotoneOn g' (Set.Ici (1 : ℝ)) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun u hu => (hg'_deriv u hu).continuousAt.continuousWithinAt) (fun u hu => (hg'_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hg'_deriv u (interior_subset hu)).deriv]; exact hg''_nn u (interior_subset hu))
  have hpanel : ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 5 / 3 → H b - H a ≤ (b - a) / 2 * (g a + g b) := fun a b ha hab hb =>
    antideriv_sub_le_trapezoid hab (fun u hu => hH_deriv u ⟨ha.trans hu.1, hu.2.trans hb⟩) (fun u hu => hg_deriv u (ha.trans hu.1)) (hg'_mono.mono fun u hu => ha.trans hu.1)
  have hp1 := hpanel 1 (11 / 9) (by norm_num) (by norm_num) (by norm_num); have hp2 := hpanel (11 / 9) (13 / 9) (by norm_num) (by norm_num) (by norm_num); have hp3 := hpanel (13 / 9) (5 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hg1 : g 1 ≤ 6932 / 10000 := by dsimp only [g]; have h := log_two_atanh_threeTerm_sandwich.2; norm_num at h ⊢; linarith
  have hg2 : g (11 / 9) ≤ 6534 / 10000 := by dsimp only [g]; have h := (log_atanh_threeTerm_sandwich (x := 20 / 9) (by norm_num)).2; norm_num at h ⊢; linarith
  have hg3 : g (13 / 9) ≤ 6189 / 10000 := by dsimp only [g]; have h := (log_atanh_threeTerm_sandwich (x := 22 / 9) (by norm_num)).2; norm_num at h ⊢; linarith
  have hg4 : g (5 / 3) ≤ 5886 / 10000 := by dsimp only [g]; have h := (log_atanh_threeTerm_sandwich (x := 8 / 3) (by norm_num)).2; norm_num at h ⊢; linarith
  exact ⟨by linarith, by norm_num, by norm_num⟩

/-! ## Section 3: Run 33 WP2 `θ > 1/4` Grouped-Absolute Divergence Law (Zero Fractional Powers) -/

/-- Exact integer rational-exponent floor bracket `D^b ≤ (N + 1)^a < (D + 1)^b` for `1 ≤ a ≤ b`, `N ≥ 2`. -/
theorem exists_rational_exponent_bracket {a b N : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hN : 2 ≤ N) :
    ∃ D : ℕ, 1 ≤ D ∧ D ^ b ≤ (N + 1) ^ a ∧ (N + 1) ^ a < (D + 1) ^ b := by
  have haux : ∀ k M : ℕ, M < k ^ b → ∃ D : ℕ, D ^ b ≤ M ∧ M < (D + 1) ^ b := fun k => by
    induction k with
    | zero => intro M hM; rw [zero_pow (by linarith)] at hM; exact absurd hM (Nat.not_lt_zero M)
    | succ k ih => intro M hM; exact (le_or_gt (k ^ b) M).elim (fun hle => ⟨k, hle, hM⟩) (fun hlt => ih M hlt)
  obtain ⟨D, hlo, hhi⟩ := haux (N + 2) ((N + 1) ^ a) ((Nat.pow_le_pow_right (by linarith) hab).trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self (N + 1)) (by linarith)))
  have hD1 : 1 ≤ D := by by_contra h0; have hDz : D = 0 := Nat.eq_zero_of_not_pos (by linarith); rw [hDz, zero_add, one_pow] at hhi; linarith [(show 3 ≤ N + 1 by linarith).trans (Nat.le_self_pow (Nat.ne_of_gt ha) (N + 1))]
  exact ⟨D, hD1, hlo, hhi⟩

/-- Run 33 WP2 `θ > 1/4` rational-exponent divergence law (`1/4 < a / b ≤ 3/8`, zero fractional powers). -/
theorem grouped_absolute_divergence_above_quarter {a b : ℕ} (_hb : 0 < b) (hlo : b < 4 * a) (_hhi : 8 * a ≤ 3 * b) (M : ℝ) :
    ∃ N₀ : ℕ, ∀ N D : ℕ, N₀ ≤ N → 1 ≤ D → (N + 1) ^ a < (D + 1) ^ b → M < (D : ℝ) ^ 4 / (N : ℝ) ∧ M < (D : ℝ) ^ 4 * Real.log ((N : ℝ) + 1) / (N : ℝ) := by
  let K : ℕ := max 2 (Nat.ceil (max M 1)); refine ⟨(16 * K) ^ b + 2, fun N D hN hD hbr => ?_⟩
  have hK2 : 2 ≤ K := le_max_left 2 _; have hMK : M ≤ (K : ℝ) := (le_max_left M 1).trans ((Nat.le_ceil (max M 1)).trans (by exact_mod_cast le_max_right 2 _))
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := (by exact_mod_cast (show 1 ≤ K by linarith)); have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two (le_trans (Nat.le_add_left 2 _) hN))
  have hstep1 : (N + 1) ^ (4 * a) < (16 * D ^ 4) ^ b := by
    have h1 := Nat.pow_lt_pow_left (hbr.trans_le (Nat.pow_le_pow_left (by linarith : D + 1 ≤ 2 * D) b)) (by norm_num : 4 ≠ 0)
    rwa [show ((N + 1) ^ a) ^ 4 = (N + 1) ^ (4 * a) by rw [← pow_mul, mul_comm], show ((2 * D) ^ b) ^ 4 = (16 * D ^ 4) ^ b by rw [← pow_mul, mul_comm b 4, pow_mul, mul_pow, show (2 : ℕ) ^ 4 = 16 by norm_num]] at h1
  have hstep2 : (16 * K * (N + 1)) ^ b < (16 * D ^ 4) ^ b := calc
    (16 * K * (N + 1)) ^ b = (16 * K) ^ b * (N + 1) ^ b := mul_pow (16 * K) (N + 1) b
    _ < (N + 1) * (N + 1) ^ b := Nat.mul_lt_mul_of_pos_right (by linarith) (pow_pos (Nat.succ_pos N) b)
    _ = (N + 1) ^ (b + 1) := (pow_succ' (N + 1) b).symm
    _ ≤ (N + 1) ^ (4 * a) := Nat.pow_le_pow_right (Nat.succ_pos N) hlo
    _ < (16 * D ^ 4) ^ b := hstep1
  have hdiv : (K : ℝ) < (D : ℝ) ^ 4 / (N : ℝ) := by rw [lt_div_iff₀ hN_pos]; exact_mod_cast (show K * N < D ^ 4 by linarith [lt_of_pow_lt_pow_left₀ b (Nat.zero_le _) hstep2])
  have hlog_gt1 : (1 : ℝ) < Real.log ((N : ℝ) + 1) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (show 4 ≤ N + 1 by linarith [Nat.one_le_pow b (16 * K) (by linarith)])
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4, log_two_atanh_threeTerm_sandwich.1]
  exact ⟨by linarith, by linarith [show (D : ℝ) ^ 4 / (N : ℝ) < (D : ℝ) ^ 4 * Real.log ((N : ℝ) + 1) / (N : ℝ) by rw [mul_div_right_comm]; exact lt_mul_of_one_lt_right (by linarith) hlog_gt1]⟩

/-- Run 33 WP2 dyadic-block averaging divergence (`R33-GUARD-GROUPED-POINTWISE-CRITICAL-EXPONENT-AT-OR-BELOW-QUARTER`):
`c * X^2 ≤ ∑_{N ∈ [X, 2 X]} B(N)` (`c > 0`) forces `B(N) * log(N + 1) / N > M` on every large dyadic block. -/
theorem dyadic_block_grouped_error_unbounded {B : ℕ → ℝ} {c : ℝ} {X₀ : ℕ} (hc : 0 < c)
    (hblock : ∀ X : ℕ, X₀ ≤ X → c * (X : ℝ) ^ 2 ≤ ∑ N ∈ Finset.Icc X (2 * X), B N) (M : ℝ) :
    ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∃ N ∈ Finset.Icc X (2 * X), M < B N * Real.log ((N : ℝ) + 1) / (N : ℝ) := by
  let k : ℕ := Nat.ceil (max 1 (9 * (max M 1) / c)) + 1; refine ⟨max (max X₀ 1) (2 ^ k), fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := (le_max_left X₀ 1).trans ((le_max_left _ _).trans hX); have hX1 : 1 ≤ X := (le_max_right X₀ 1).trans ((le_max_left _ _).trans hX)
  have hX2k : 2 ^ k ≤ X := (le_max_right _ _).trans hX; have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hex : ∃ N ∈ Finset.Icc X (2 * X), (c / 3) * (X : ℝ) ≤ B N := by
    by_contra hall; push Not at hall
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨X, Finset.mem_Icc.mpr ⟨le_refl X, by linarith⟩⟩ hall
    rw [Finset.sum_const, Nat.card_Icc, show 2 * X + 1 - X = X + 1 by rw [two_mul, add_assoc, Nat.add_sub_cancel_left], nsmul_eq_mul] at hsum_lt
    nlinarith [hblock X hX0, mul_le_mul_of_nonneg_right (show ((X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) by push_cast; linarith) (show 0 ≤ c / 3 * (X : ℝ) by positivity)]
  obtain ⟨N, hN_mem, hBN⟩ := hex; obtain ⟨hXN, hN2X⟩ := Finset.mem_Icc.mp hN_mem
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by linarith)
  have hratio : c / 6 ≤ B N / (N : ℝ) := by rw [le_div_iff₀ hN_pos]; nlinarith [show (N : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast hN2X]
  have hlogN : (k : ℝ) * (2 / 3 : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)) (by exact_mod_cast (show 2 ^ k ≤ N + 1 by linarith) : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) + 1)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le; nlinarith [log_two_atanh_threeTerm_sandwich.1, show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hk_gt : 9 * (max M 1) / c < (k : ℝ) := by dsimp only [k]; push_cast; linarith [(le_max_right (1 : ℝ) (9 * (max M 1) / c)).trans (Nat.le_ceil _)]
  have hlog_gt : 6 * (max M 1) / c < Real.log ((N : ℝ) + 1) := by linarith [show 9 * (max M 1) / c * (2 / 3 : ℝ) = 6 * (max M 1) / c by ring]
  refine ⟨N, hN_mem, ?_⟩
  have hmul := mul_lt_mul' hratio hlog_gt (div_nonneg (by linarith [le_max_right M 1]) (le_of_lt hc)) (lt_of_lt_of_le (by positivity) hratio)
  rw [show (c / 6) * (6 * (max M 1) / c) = max M 1 by field_simp [ne_of_gt hc], div_mul_eq_mul_div] at hmul; linarith [le_max_left M 1]

end
end
end ExactFlickerTheorem.RiemannHypothesis.Research.FactorialValuationReciprocalPrimeAndPairConstantBridge
