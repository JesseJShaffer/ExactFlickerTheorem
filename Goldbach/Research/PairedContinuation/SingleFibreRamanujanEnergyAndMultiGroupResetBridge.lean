module

public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
public import Goldbach.Research.PairedContinuation.JordanTotientBareissCrestAndDistributedResetBridge
public import Goldbach.Research.PairedContinuation.LegendreWaveAbelCC7AbsorberAndCubeDebitBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleFibreRamanujanEnergyAndMultiGroupResetBridge

open scoped BigOperators
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)
open LegendreShellMarginAndCrest30Bridge (shellTop crest30)
open JordanTotientBareissCrestAndDistributedResetBridge
  (mobiusZ distributedResetJump divisor_jump_moebius_inversion distributed_reset_exact_centering_and_L1_norm distributed_reset_head_silence)
open LegendreWaveAbelCC7AbsorberAndCubeDebitBridge (lmt_guard_08_headHit_positive_jump_N49_witness)

@[expose] public section

/-!
# `27-M3c` — Single-Fibre Pairwise Bridge, Pure-`ℤ` Ramanujan Mode Energy & `V3.2-LEG-02` Multi-Group Reset
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` & `LAW-5` clean; Kurama Tail 6): promoted `PhaseThreePairwiseBridge`
(`3 M_0 - 3 M_1 + 2 M_2` swap, wave discrepancy & partition, `LMT-GUARD-09` single-fibre degeneracy, zero-mean
phase variance, `c6`/`B_6`, base-`12` lifts), pure-`ℤ`/`ℚ` Ramanujan mode energy `E_d(H)` & eigenvalues `A_d`
(`mobiusZ`), and `V3.2-LEG-02` multi-group distributed reset, `LMT-GUARD-08` silencing & `R37-GUARD-W3-01`.
-/

-- SECTION 1: PROMOTED PAIRWISE SOURCE-OUTER SWAP, SINGLE-FIBRE DEGENERACY & ALL-PHASE VARIANCE

/-- Proper residual prime owner `p` of quotient `q` (`p^2 ≤ q` and `p ∣ q`). -/
def properResidualHit (p q : ℕ) : Prop := p.Prime ∧ p * p ≤ q ∧ p ∣ q
instance decProperResidualHit (p q : ℕ) : Decidable (properResidualHit p q) := by
  letI : DecidablePred Nat.Prime := Nat.decidablePrime; unfold properResidualHit; infer_instance
/-- Computable single proper-owner indicator at quotient address `q`. -/
def singleHit (p q : ℕ) : ℤ := if properResidualHit p q then 1 else 0
/-- Computable ordered pairwise proper-owner indicator (`p < r`) at quotient address `q`. -/
def pairHit (p r q : ℕ) : ℤ := if p < r ∧ properResidualHit p q ∧ properResidualHit r q then 1 else 0

/-- Every cofactor index retains its physical `(wave, slot)` and quotient-remainder grid. -/
theorem pairwise_physical_grid (W j q p : ℕ) :
    W * (j / W) + j % W = j ∧ j * q = (W * (j / W) + j % W) * q ∧ q = p * (q / p) + q % p := by
  have hslot : W * (j / W) + j % W = j := (by simpa only [mul_comm] using Nat.div_add_mod j W); exact ⟨hslot, by rw [hslot], (Nat.div_add_mod q p).symm⟩

/-- Exact first-moment and pairwise source-outer swaps plus pointwise proper-onset extraction. -/
theorem single_and_pairwise_outer_source_swap (J P : Finset ℕ) (C : ℕ → Finset ℕ) (a : ℕ → ℤ) :
    ((∑ j ∈ J, a j * (∑ q ∈ C j, ∑ p ∈ P, singleHit p q)) = ∑ p ∈ P, ∑ j ∈ J, a j * (∑ q ∈ C j, singleHit p q)) ∧
    ((∑ j ∈ J, a j * (∑ q ∈ C j, ∑ p ∈ P, ∑ r ∈ P, pairHit p r q)) = ∑ p ∈ P, ∑ r ∈ P, ∑ j ∈ J, a j * (∑ q ∈ C j, pairHit p r q)) ∧
    (∀ p r q : ℕ, pairHit p r q = 1 → p < r ∧ p.Prime ∧ r.Prime ∧ p * p ≤ q ∧ r * r ≤ q ∧ p ∣ q ∧ r ∣ q) := by
  refine ⟨by simp only [Finset.mul_sum]; exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm,
    by simp only [Finset.mul_sum]
       exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans
         (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)), fun p r q hit => by
      by_cases h : p < r ∧ properResidualHit p q ∧ properResidualHit r q
      · rcases h with ⟨hlt, ⟨pp, ps, pd⟩, ⟨rp, rs, rd⟩⟩; exact ⟨hlt, pp, rp, ps, rs, pd, rd⟩
      · simp [pairHit, h] at hit⟩

/-- Exact integer-scaled `3 M_0 - 3 M_1 + 2 M_2` source-outer moment swap on physical carriers. -/
theorem full_pairwise_moment_swap (J P : Finset ℕ) (C : ℕ → Finset ℕ) (a : ℕ → ℤ) :
    3 * (∑ j ∈ J, a j * (C j).card) - 3 * (∑ j ∈ J, a j * (∑ q ∈ C j, ∑ p ∈ P, singleHit p q)) +
      2 * (∑ j ∈ J, a j * (∑ q ∈ C j, ∑ p ∈ P, ∑ r ∈ P, pairHit p r q)) =
    3 * (∑ j ∈ J, a j * (C j).card) - 3 * (∑ p ∈ P, ∑ j ∈ J, a j * (∑ q ∈ C j, singleHit p q)) +
      2 * (∑ p ∈ P, ∑ r ∈ P, ∑ j ∈ J, a j * (∑ q ∈ C j, pairHit p r q)) := by
  obtain ⟨hs, hp, _⟩ := single_and_pairwise_outer_source_swap J P C a; rw [hs, hp]

/-- Zero-mean complete-wave baseline subtraction and exact disjoint clipped-wave additivity. -/
theorem pairwise_complete_wave_discrepancy_and_partition :
    (∀ (W : ℕ) (a g : ℕ → ℤ) (base : ℤ), ∑ r ∈ Finset.range W, a r = 0 →
      ∑ r ∈ Finset.range W, a r * g r = ∑ r ∈ Finset.range W, a r * (g r - base)) ∧
    (∀ (A B : Finset ℕ) (a g : ℕ → ℤ), Disjoint A B → ∑ j ∈ A ∪ B, a j * g j = (∑ j ∈ A, a j * g j) + ∑ j ∈ B, a j * g j) :=
  ⟨fun _ _ _ _ hz => by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero],
   fun _ _ _ _ hdisj => Finset.sum_union hdisj⟩

/-- **`LMT-GUARD-09` Single-Fibre Degeneracy:** any late quotient `n > 2 N` has at most one multiple in `(N^2, N^2 + 2 N]`. -/
theorem late_single_fibre {N n : ℕ} (late : 2 * N < n) :
    (∀ j₁ j₂ : ℕ, N * N < j₁ * n → j₂ * n ≤ N * N + 2 * N → j₂ ≤ j₁) ∧
    (∀ j₁ j₂ : ℕ, j₁ * n ∈ shellIoc N → j₂ * n ∈ shellIoc N → j₁ = j₂) := by
  have hle : ∀ j₁ j₂ : ℕ, N * N < j₁ * n → j₂ * n ≤ N * N + 2 * N → j₂ ≤ j₁ := fun _ _ first last => by
    by_contra! larger; have next := Nat.mul_le_mul_right n (Nat.succ_le_of_lt larger); nlinarith [next]
  have htop : (N + 1) * (N + 1) - 1 = N * N + 2 * N := by rw [show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring, Nat.add_sub_cancel]
  exact ⟨hle, fun j₁ j₂ h₁ h₂ => by rw [shellIoc, Finset.mem_Ioc, htop] at h₁ h₂; exact le_antisymm (hle j₂ j₁ h₂.1 h₁.2) (hle j₁ j₂ h₁.1 h₂.2)⟩

private theorem zero_mean_phase_variance_finset {α : Type} [DecidableEq α] (R : Finset α) (s : α) (D : α → ℚ)
    (hs : s ∈ R) (hz : ∑ t ∈ R, D t = 0) : (R.card : ℚ) * (D s) ^ 2 ≤ ((R.card : ℚ) - 1) * ∑ t ∈ R, (D t) ^ 2 := by
  have hcs : ∀ (T : Finset α), (∑ x ∈ T, D x) ^ 2 ≤ (T.card : ℚ) * ∑ x ∈ T, (D x) ^ 2 := fun T => by
    have hnn : (0 : ℚ) ≤ ∑ x ∈ T, ∑ y ∈ T, (D x - D y) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∀ x ∈ T, ∑ y ∈ T, (D x - D y) ^ 2 = (T.card : ℚ) * (D x) ^ 2 - 2 * D x * (∑ y ∈ T, D y) + ∑ y ∈ T, (D y) ^ 2 := fun x _ => by
      rw [Finset.sum_congr rfl fun y _ => show (D x - D y) ^ 2 = (D x) ^ 2 - 2 * D x * D y + (D y) ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hexp : ∑ x ∈ T, ∑ y ∈ T, (D x - D y) ^ 2 = 2 * ((T.card : ℚ) * ∑ x ∈ T, (D x) ^ 2 - (∑ x ∈ T, D x) ^ 2) := by
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        show ∑ x ∈ T, 2 * D x * (∑ y ∈ T, D y) = 2 * (∑ x ∈ T, D x) ^ 2 by rw [← Finset.sum_mul, show (∑ x ∈ T, 2 * D x) = 2 * ∑ x ∈ T, D x by rw [Finset.mul_sum]]; ring]; ring
    linarith
  have hcard : ((R.erase s).card : ℚ) = (R.card : ℚ) - 1 := by
    have he : ((R.erase s).card : ℚ) + 1 = (R.card : ℚ) := (by exact_mod_cast (by rw [Finset.card_erase_of_mem hs]; exact Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨s, hs⟩))); linarith
  have hsp : (∑ t ∈ R.erase s, D t) + D s = 0 := (by rw [Finset.sum_erase_add R D hs, hz]); have hsub : ∑ t ∈ R.erase s, (D t) ^ 2 = (∑ t ∈ R, (D t) ^ 2) - (D s) ^ 2 := (by linarith [Finset.sum_erase_add R (fun t => (D t) ^ 2) hs])
  have hle := hcs (R.erase s); rw [hcard, hsub, show (∑ t ∈ R.erase s, D t) ^ 2 = (D s) ^ 2 by rw [show ∑ t ∈ R.erase s, D t = -D s by linarith]; ring, mul_sub] at hle; linarith

/-- Exact all-phase variance bound `W D(s)^2 ≤ (W - 1) ∑ D(t)^2` on both `Finset.range W` and `Fin W`. -/
theorem zero_mean_phase_variance (W : ℕ) :
    (∀ (s : ℕ) (D : ℕ → ℚ), s ∈ Finset.range W → ∑ t ∈ Finset.range W, D t = 0 → (W : ℚ) * (D s) ^ 2 ≤ (W - 1 : ℚ) * ∑ t ∈ Finset.range W, (D t) ^ 2) ∧
    (∀ (s : Fin W) (F : Fin W → ℚ), ∑ t : Fin W, F t = 0 → (W : ℚ) * (F s) ^ 2 ≤ (W - 1 : ℚ) * ∑ t : Fin W, (F t) ^ 2) :=
  ⟨fun s D hs hz => by simpa only [Finset.card_range] using zero_mean_phase_variance_finset (Finset.range W) s D hs hz,
   fun s F hz => by simpa only [Finset.card_univ, Fintype.card_fin] using zero_mean_phase_variance_finset Finset.univ s F (Finset.mem_univ s) hz⟩

-- SECTION 2: PURE-`ℤ`/`ℚ` RAMANUJAN MODE ENERGY `E_d(H)`, EIGENVALUES `A_d`, `c6` & BASE-12 LIFTS

/-- Residue-class progression mass `B_{v, c} = ∑_{a < W, a ≡ c mod v} H(a)`. -/
def conductorResidueMass (W v c : ℕ) (H : ℕ → ℤ) : ℤ := ∑ a ∈ Finset.range W, if a % v = c then H a else 0
/-- Pure-`ℤ` Ramanujan divisor sum `c_m(h) = ∑_{v ∣ m, v ∣ h} v μ(m / v)` via `mobiusZ`. -/
def ramanujanSumZ (m h : ℕ) : ℤ := ∑ v ∈ m.divisors, if v ∣ h then (v : ℤ) * mobiusZ (m / v) else 0
/-- Pure-`ℤ` Ramanujan conductor mode energy `E_d(H) = ∑_{v ∣ d} v μ(d / v) ∑_{c < v} B_{v, c}^2`. -/
def ramanujanModeEnergy (W d : ℕ) (H : ℕ → ℤ) : ℤ := ∑ v ∈ d.divisors, (v : ℤ) * mobiusZ (d / v) * ∑ c ∈ Finset.range v, (conductorResidueMass W v c H) ^ 2
/-- Pure-`ℚ` distributed-reset Ramanujan eigenvalue `A_d = c_W(W/d) (1 - (1/K) ∑_i μ(d_i) φ(d_i))`. -/
def distributedResetEigenvalue (W K : ℕ) (g : Fin K → ℕ) (d : ℕ) : ℚ :=
  (ramanujanSumZ W (W / d) : ℚ) * (1 - (∑ i : Fin K, (mobiusZ (Nat.gcd (g i) d) : ℚ) * (Nat.totient (Nat.gcd (g i) d) : ℚ)) / (K : ℚ))
/-- Conductor-six cofactor character `c_6(j)` keeping all four `gcd(j, 6)` faces. -/
def c6 (j : ℕ) : ℤ := (1 - 2 * (if 2 ∣ j then 1 else 0)) * (1 - 3 * (if 3 ∣ j then 1 else 0))
/-- Count of square-one mod-`1728` children of a fixed mod-`144` parent residue `r`. -/
def squareOne1728LiftCount (r : ℕ) : ℕ := ((Finset.range 12).filter (fun k => ((r + 144 * k) * (r + 144 * k)) % 1728 = 1)).card
/-- Balanced two-group (`K = 2`) distributed reset split `10 * 21 = 210`. -/
def g210K2 (i : Fin 2) : ℕ := if i.1 = 0 then 10 else 21

private theorem mod_eq_iff_dvd_natAbs_sub {v a b : ℕ} (hv : 0 < v) : a % v = b % v ↔ v ∣ Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  have ha : (v : ℤ) * ((a / v : ℕ) : ℤ) + ((a % v : ℕ) : ℤ) = (a : ℤ) := (by exact_mod_cast Nat.div_add_mod a v)
  have hb : (v : ℤ) * ((b / v : ℕ) : ℤ) + ((b % v : ℕ) : ℤ) = (b : ℤ) := (by exact_mod_cast Nat.div_add_mod b v)
  rw [← Int.natCast_dvd]
  refine ⟨fun heq => ⟨((a / v : ℕ) : ℤ) - ((b / v : ℕ) : ℤ), by have hm : ((a % v : ℕ) : ℤ) = ((b % v : ℕ) : ℤ) := (by exact_mod_cast heq); rw [mul_sub]; linarith⟩, fun ⟨k, hk⟩ => ?_⟩
  have hdiff : ((a % v : ℕ) : ℤ) - ((b % v : ℕ) : ℤ) = (v : ℤ) * (k - ((a / v : ℕ) : ℤ) + ((b / v : ℕ) : ℤ)) := (by linarith)
  have hal : ((a % v : ℕ) : ℤ) < (v : ℤ) := (by exact_mod_cast Nat.mod_lt a hv); have hbl : ((b % v : ℕ) : ℤ) < (v : ℤ) := (by exact_mod_cast Nat.mod_lt b hv)
  have hm0 : k - ((a / v : ℕ) : ℤ) + ((b / v : ℕ) : ℤ) = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [Int.natCast_nonneg (a % v), Int.natCast_nonneg (b % v)]
  rw [hm0, mul_zero] at hdiff; exact_mod_cast (sub_eq_zero.mp hdiff)

/-- Rank-one conductor energy, generic integer Möbius identity, and bilinear `mobiusZ` mode energy `E_d(H)`. -/
theorem conductor_rank_one_and_ramanujan_mode_energy (W d : ℕ) (mu : ℕ → ℤ) (H : ℕ → ℤ) :
    (∀ v : ℕ, (∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W, ∑ c ∈ Finset.range v,
        (if a % v = c then H a else 0) * (if b % v = c then H b else 0)) = ∑ c ∈ Finset.range v, (conductorResidueMass W v c H) ^ 2) ∧
    ((∑ v ∈ d.divisors, (v : ℤ) * mu (d / v) * (∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W,
        ∑ c ∈ Finset.range v, (if a % v = c then H a else 0) * (if b % v = c then H b else 0))) =
      ∑ v ∈ d.divisors, (v : ℤ) * mu (d / v) * ∑ c ∈ Finset.range v, (conductorResidueMass W v c H) ^ 2) ∧
    (ramanujanModeEnergy W d H = ∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W, H a * H b * ramanujanSumZ d (Int.natAbs ((a : ℤ) - (b : ℤ)))) := by
  have hrank : ∀ v : ℕ, (∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W, ∑ c ∈ Finset.range v,
        (if a % v = c then H a else 0) * (if b % v = c then H b else 0)) = ∑ c ∈ Finset.range v, (conductorResidueMass W v c H) ^ 2 :=
    fun _ => ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans <| Finset.sum_congr rfl fun _ _ => by
      simp only [conductorResidueMass, pow_two, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hrank, Finset.sum_congr rfl fun v _ => by rw [hrank v], ?_⟩; unfold ramanujanModeEnergy
  have hstep : ∀ v ∈ d.divisors, (v : ℤ) * mobiusZ (d / v) * ∑ c ∈ Finset.range v, (conductorResidueMass W v c H) ^ 2 =
      ∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W, if v ∣ Int.natAbs ((a : ℤ) - (b : ℤ)) then H a * H b * ((v : ℤ) * mobiusZ (d / v)) else 0 := fun v hv => by
    have hvpos := Nat.pos_of_mem_divisors hv; rw [← hrank v, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    have hite : ∀ c ∈ Finset.range v, (if a % v = c then H a else 0) * (if b % v = c then H b else 0) = if c = a % v then (if a % v = b % v then H a * H b else 0) else 0 := fun c _ => by
      by_cases h1 : c = a % v
      · subst h1; by_cases h2 : a % v = b % v <;> simp [h2, eq_comm]
      · simp [h1, eq_comm]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range v) (a % v), ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt a hvpos))]
    simp only [mod_eq_iff_dvd_natAbs_sub hvpos]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; unfold ramanujanSumZ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring

private theorem mobiusZ_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) : mobiusZ (a * b) = mobiusZ a * mobiusZ b := by
  by_cases ha : a = 0; · subst ha; simp [mobiusZ]
  by_cases hb : b = 0; · subst hb; simp [mobiusZ]
  have hdisj := hab.disjoint_primeFactors; have ha0 := Nat.pos_of_ne_zero ha; have hb0 := Nat.pos_of_ne_zero hb
  have hle_a := Nat.le_of_dvd ha0 (Nat.prod_primeFactors_dvd a); have hle_b := Nat.le_of_dvd hb0 (Nat.prod_primeFactors_dvd b)
  have hiff : (∏ p ∈ (a * b).primeFactors, p = a * b) ↔ (∏ p ∈ a.primeFactors, p = a ∧ ∏ p ∈ b.primeFactors, p = b) := by
    rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
    exact ⟨fun h => ⟨le_antisymm hle_a (le_of_not_gt fun hlt => ne_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_b) (Nat.mul_lt_mul_of_pos_right hlt hb0)) h),
      le_antisymm hle_b (le_of_not_gt fun hlt => ne_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_a) (Nat.mul_lt_mul_of_pos_left hlt ha0)) h)⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  simp only [mobiusZ, ha, hb, mul_ne_zero ha hb, ne_eq, not_false_eq_true, true_and, hiff]
  by_cases hsa : ∏ p ∈ a.primeFactors, p = a <;> by_cases hsb : ∏ p ∈ b.primeFactors, p = b <;>
    simp [hsa, hsb, Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hdisj, pow_add]

private theorem coprime_div_of_sqf {W d : ℕ} (hW : Squarefree W) (hd : d ∣ W) : Nat.Coprime d (W / d) := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  have hpp := mul_dvd_mul (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d (W / d))) (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d (W / d)))
  rw [Nat.mul_div_cancel' hd] at hpp; exact (Nat.squarefree_iff_prime_squarefree.mp hW _ (Nat.minFac_prime hne)) hpp

private theorem sqf_prime_mul {p m : ℕ} (hp : Nat.Prime p) (hcop : Nat.Coprime p m) (hm : Squarefree m) : Squarefree (p * m) :=
  (Nat.squarefree_mul hcop).mpr ⟨(Nat.prime_iff.mp hp).squarefree, hm⟩

private theorem sum_divisors_mul_mobiusZ {g : ℕ} (hg : 1 ≤ g) : ∑ v ∈ g.divisors, (v : ℤ) * mobiusZ (g / v) = (g.totient : ℤ) := by
  have hQ := (divisor_jump_moebius_inversion hg (fun d => (d.totient : ℚ)) (fun m => (m : ℚ))).mp
    (fun m _ => by exact_mod_cast (Nat.sum_totient m).symm) g (Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hg⟩)
  apply Int.cast_injective (α := ℚ); rw [Int.cast_sum, Int.cast_natCast, hQ]; exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

/-- Pure-`ℤ` squarefree Hölder evaluation `c_m(h) = μ(m / gcd(m, h)) φ(gcd(m, h))` & coprime multiplicativity. -/
theorem ramanujanSumZ_squarefree_eval :
    (∀ {m : ℕ} (h : ℕ), Squarefree m → ramanujanSumZ m h = mobiusZ (m / Nat.gcd m h) * (Nat.totient (Nat.gcd m h) : ℤ)) ∧
    (∀ {a b : ℕ} (h : ℕ), Nat.Coprime a b → Squarefree a → Squarefree b → ramanujanSumZ (a * b) h = ramanujanSumZ a h * ramanujanSumZ b h) := by
  have heval : ∀ {m : ℕ} (h : ℕ), Squarefree m → ramanujanSumZ m h = mobiusZ (m / Nat.gcd m h) * (Nat.totient (Nat.gcd m h) : ℤ) := fun {m} h hm => by
    set g := Nat.gcd m h; set d := m / g; have hgpos : 1 ≤ g := Nat.gcd_pos_of_pos_left h (Nat.pos_of_ne_zero hm.ne_zero)
    have hgm : g ∣ m := Nat.gcd_dvd_left m h; have hcop : Nat.Coprime g d := coprime_div_of_sqf hm hgm
    have hfilt : ramanujanSumZ m h = ∑ v ∈ g.divisors, (v : ℤ) * mobiusZ (m / v) := by
      unfold ramanujanSumZ; rw [← Finset.sum_filter]; congr 1; ext v; simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hvm, _⟩, hvh⟩ => ⟨Nat.dvd_gcd hvm hvh, Nat.ne_of_gt hgpos⟩, fun ⟨hvg, _⟩ => ⟨⟨dvd_trans hvg hgm, hm.ne_zero⟩, dvd_trans hvg (Nat.gcd_dvd_right m h)⟩⟩
    rw [hfilt, ← sum_divisors_mul_mobiusZ hgpos, Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
    have hvg := Nat.dvd_of_mem_divisors hv
    have hdiv : m / v = d * (g / v) := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mem_divisors hv)
      (by rw [Nat.div_mul_cancel (dvd_trans hvg hgm), mul_assoc, Nat.div_mul_cancel hvg, mul_comm, Nat.mul_div_cancel' hgm])
    rw [hdiv, mobiusZ_mul_coprime (hcop.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hvg))]; ring
  refine ⟨heval, fun {a b} h hab ha hb => ?_⟩; rw [heval h ((Nat.squarefree_mul hab).mpr ⟨ha, hb⟩), heval h ha, heval h hb]
  have hga := Nat.gcd_dvd_left a h; have hgb := Nat.gcd_dvd_left b h
  have hgm : Nat.gcd (a * b) h = Nat.gcd a h * Nat.gcd b h := (by rw [Nat.gcd_comm (a * b) h, hab.gcd_mul h, Nat.gcd_comm h a, Nat.gcd_comm h b])
  have hdiv : a * b / (Nat.gcd a h * Nat.gcd b h) = (a / Nat.gcd a h) * (b / Nat.gcd b h) :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.gcd_pos_of_pos_left h (Nat.pos_of_ne_zero ha.ne_zero)) (Nat.gcd_pos_of_pos_left h (Nat.pos_of_ne_zero hb.ne_zero)))
      (by rw [Nat.mul_div_cancel' (mul_dvd_mul hga hgb), show Nat.gcd a h * Nat.gcd b h * (a / Nat.gcd a h * (b / Nat.gcd b h)) =
        (Nat.gcd a h * (a / Nat.gcd a h)) * (Nat.gcd b h * (b / Nat.gcd b h)) by ring, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb])
  rw [hgm, hdiv, mobiusZ_mul_coprime ((hab.coprime_dvd_left (Nat.div_dvd_of_dvd hga)).coprime_dvd_right (Nat.div_dvd_of_dvd hgb)),
    Nat.totient_mul ((hab.coprime_dvd_left hga).coprime_dvd_right hgb)]; push_cast; ring

/-- Exact distributed-reset Ramanujan eigenvalue `A_d`, universal `A_1 = 0`, and `W = 210` spectrum. -/
theorem distributed_reset_ramanujan_eigenvalue_formula :
    (∀ {W K : ℕ}, Squarefree W → 1 ≤ K → ∀ (g : Fin K → ℕ), (∀ i, g i ∣ W) → ∀ {d : ℕ}, d ∣ W →
      distributedResetEigenvalue W K g d = (ramanujanSumZ W (W / d) : ℚ) -
        (∑ i : Fin K, (Nat.totient (g i) : ℚ) * (ramanujanSumZ (W / g i) (W / d) : ℚ)) / (K : ℚ)) ∧
    (∀ (W K : ℕ), 1 ≤ K → ∀ (g : Fin K → ℕ), distributedResetEigenvalue W K g 1 = 0) ∧
    (distributedResetEigenvalue 210 2 g210K2 1 = 0 ∧ distributedResetEigenvalue 210 2 g210K2 30 = 0 ∧
      distributedResetEigenvalue 210 2 g210K2 7 = -28 ∧ distributedResetEigenvalue 210 2 g210K2 15 = 24 ∧
      distributedResetEigenvalue 210 2 g210K2 35 = 12 ∧ distributedResetEigenvalue 210 2 g210K2 210 = -7) := by
  have hmain : ∀ {W K : ℕ}, Squarefree W → 1 ≤ K → ∀ (g : Fin K → ℕ), (∀ i, g i ∣ W) → ∀ {d : ℕ}, d ∣ W →
      distributedResetEigenvalue W K g d = (ramanujanSumZ W (W / d) : ℚ) -
        (∑ i : Fin K, (Nat.totient (g i) : ℚ) * (ramanujanSumZ (W / g i) (W / d) : ℚ)) / (K : ℚ) := fun {W K} hW _ g hg {d} hd => by
    have hcop_d := coprime_div_of_sqf hW hd; unfold distributedResetEigenvalue; rw [mul_sub, mul_one, mul_div_assoc', Finset.mul_sum]; congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgi := hg i; have hcop_gi := coprime_div_of_sqf hW hgi; have hW_eq := Nat.mul_div_cancel' hgi
    have hgi_fac : Nat.gcd (g i) d * Nat.gcd (g i) (W / d) = g i := (by rw [← hcop_d.gcd_mul (g i), Nat.mul_div_cancel' hd]; exact Nat.gcd_eq_left hgi)
    have hgi_div : g i / Nat.gcd (g i) (W / d) = Nat.gcd (g i) d :=
      Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (W / d) (Nat.pos_of_ne_zero (hW.squarefree_of_dvd hgi).ne_zero)) (by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), hgi_fac])
    have htot_gi : (Nat.totient (g i) : ℤ) = (Nat.totient (Nat.gcd (g i) d) : ℤ) * (Nat.totient (Nat.gcd (g i) (W / d)) : ℤ) :=
      (by exact_mod_cast (by rw [← Nat.totient_mul ((hcop_d.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)), hgi_fac]))
    have hsq : mobiusZ (Nat.gcd (g i) d) * mobiusZ (Nat.gcd (g i) d) = 1 := by
      have hsf := hW.squarefree_of_dvd (dvd_trans (Nat.gcd_dvd_left (g i) d) hgi)
      simp only [mobiusZ, hsf.ne_zero, ne_eq, not_false_eq_true, Nat.prod_primeFactors_of_squarefree hsf, and_self, ↓reduceIte, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hW_split : ramanujanSumZ W (W / d) = ramanujanSumZ (g i) (W / d) * ramanujanSumZ (W / g i) (W / d) :=
      (by simpa only [hW_eq] using ramanujanSumZ_squarefree_eval.2 (W / d) hcop_gi (hW.squarefree_of_dvd hgi) (hW.squarefree_of_dvd (Nat.div_dvd_of_dvd hgi)))
    have htermZ : ramanujanSumZ W (W / d) * (mobiusZ (Nat.gcd (g i) d) * (Nat.totient (Nat.gcd (g i) d) : ℤ)) = (Nat.totient (g i) : ℤ) * ramanujanSumZ (W / g i) (W / d) := by
      rw [hW_split, ramanujanSumZ_squarefree_eval.1 (W / d) (hW.squarefree_of_dvd hgi), hgi_div]
      calc _ = (mobiusZ (Nat.gcd (g i) d) * mobiusZ (Nat.gcd (g i) d)) * ((Nat.totient (Nat.gcd (g i) d) : ℤ) * (Nat.totient (Nat.gcd (g i) (W / d)) : ℤ)) * ramanujanSumZ (W / g i) (W / d) := by ring
        _ = _ := by rw [hsq, one_mul, htot_gi]
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := ℚ)) htermZ
  have h1 : ∀ (W K : ℕ), 1 ≤ K → ∀ (g : Fin K → ℕ), distributedResetEigenvalue W K g 1 = 0 := fun _ K hK _ => by
    unfold distributedResetEigenvalue; have hKq : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
    simp only [Nat.gcd_one_right, show mobiusZ 1 = 1 by simp [mobiusZ], Nat.totient_one, Int.cast_one, Nat.cast_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_self hKq, sub_self, mul_zero]
  refine ⟨hmain, h1, h1 210 2 (by norm_num) g210K2, ?_⟩
  have hsq210 : Squarefree 210 := (by rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num]; exact sqf_prime_mul (by norm_num) (by norm_num) (sqf_prime_mul (by norm_num) (by norm_num) (sqf_prime_mul (by norm_num) (by norm_num) (Nat.prime_iff.mp (by norm_num)).squarefree)))
  have mp : ∀ p : ℕ, p.Prime → mobiusZ p = -1 := fun p hp => by simp [mobiusZ, hp.ne_zero, hp.primeFactors]
  have m1 : mobiusZ 1 = 1 := (by simp [mobiusZ]); have m2 := mp 2 (by norm_num); have m3 := mp 3 (by norm_num); have m5 := mp 5 (by norm_num); have m7 := mp 7 (by norm_num)
  have m10 : mobiusZ 10 = 1 := (by rw [show (10 : ℕ) = 2 * 5 by norm_num, mobiusZ_mul_coprime (by norm_num), m2, m5]; norm_num); have m15 : mobiusZ 15 = 1 := (by rw [show (15 : ℕ) = 3 * 5 by norm_num, mobiusZ_mul_coprime (by norm_num), m3, m5]; norm_num)
  have m21 : mobiusZ 21 = 1 := (by rw [show (21 : ℕ) = 3 * 7 by norm_num, mobiusZ_mul_coprime (by norm_num), m3, m7]; norm_num); have m30 : mobiusZ 30 = -1 := (by rw [show (30 : ℕ) = 2 * 15 by norm_num, mobiusZ_mul_coprime (by norm_num), m2, m15]; norm_num)
  have m35 : mobiusZ 35 = 1 := (by rw [show (35 : ℕ) = 5 * 7 by norm_num, mobiusZ_mul_coprime (by norm_num), m5, m7]; norm_num); have m210 : mobiusZ 210 = 1 := (by rw [show (210 : ℕ) = 10 * 21 by norm_num, mobiusZ_mul_coprime (by norm_num), m10, m21]; norm_num)
  have t2 : Nat.totient 2 = 1 := Nat.totient_prime (by norm_num); have t3 : Nat.totient 3 = 2 := Nat.totient_prime (by norm_num); have t5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num); have t7 : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num)
  have t6 : Nat.totient 6 = 2 := (by rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.totient_mul (by norm_num), t2, t3]); have t10 : Nat.totient 10 = 4 := (by rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.totient_mul (by norm_num), t2, t5])
  have t14 : Nat.totient 14 = 6 := (by rw [show (14 : ℕ) = 2 * 7 by norm_num, Nat.totient_mul (by norm_num), t2, t7]); have t15 : Nat.totient 15 = 8 := (by rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.totient_mul (by norm_num), t3, t5])
  have t21 : Nat.totient 21 = 12 := (by rw [show (21 : ℕ) = 3 * 7 by norm_num, Nat.totient_mul (by norm_num), t3, t7]); have t30 : Nat.totient 30 = 8 := (by rw [show (30 : ℕ) = 2 * 15 by norm_num, Nat.totient_mul (by norm_num), t2, t15])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold distributedResetEigenvalue; rw [ramanujanSumZ_squarefree_eval.1 _ hsq210, Fin.sum_univ_two]; norm_num [g210K2, m1, m2, m3, m5, m7, m10, m15, m21, m30, m35, m210, t2, t3, t5, t6, t7, t10, t14, t15, t21, t30])

/-- Conductor-six cofactor character four-class law, zero mean, two-crest recovery, and `B_6` identity. -/
theorem c6_conductor_face_and_b6_recovery :
    (∀ j : ℕ, c6 j = if 6 ∣ j then 2 else if 3 ∣ j then -2 else if 2 ∣ j then -1 else 1) ∧ (∑ j ∈ Finset.range 6, c6 j = 0) ∧
    (∀ j : ℕ, 2 * ((1 : ℚ) - 2 * (if 2 ∣ j then 1 else 0) - (3 / 2) * (if 3 ∣ j then 1 else 0) + 3 * (if 6 ∣ j then 1 else 0)) - (1 - 2 * (if 2 ∣ j then 1 else 0)) = (c6 j : ℚ)) ∧
    (∀ H1 H2 H3 H6 : ℚ, H2 + 2 * H3 - H1 - 2 * H6 = -(H1 + H2 + H3 + H6) + 2 * (H2 + H6) + 3 * (H3 + H6) - 6 * H6) := by
  have h6 : ∀ j : ℕ, 6 ∣ j ↔ 2 ∣ j ∧ 3 ∣ j := fun _ => ⟨fun h => ⟨dvd_trans (by norm_num : 2 ∣ 6) h, dvd_trans (by norm_num : 3 ∣ 6) h⟩, fun ⟨h2, h3⟩ => Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3⟩
  exact ⟨fun j => by by_cases h2 : 2 ∣ j <;> by_cases h3 : 3 ∣ j <;> simp [c6, h2, h3, h6 j], by norm_num [c6, Finset.sum_range_succ],
    fun j => by by_cases h2 : 2 ∣ j <;> by_cases h3 : 3 ∣ j <;> simp [c6, h2, h3, h6 j] <;> norm_num, fun _ _ _ _ => by ring⟩

/-- Exact mod-`144 → 1728` square-one lift counts (`2` vs. `0`) on the eight base-`12` parent classes. -/
theorem base12_square_one_parent_lifts :
    squareOne1728LiftCount 1 = 2 ∧ squareOne1728LiftCount 17 = 2 ∧ squareOne1728LiftCount 127 = 2 ∧ squareOne1728LiftCount 143 = 2 ∧
    squareOne1728LiftCount 55 = 0 ∧ squareOne1728LiftCount 71 = 0 ∧ squareOne1728LiftCount 73 = 0 ∧ squareOne1728LiftCount 89 = 0 := by
  norm_num [squareOne1728LiftCount, Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton]

-- SECTION 3: `V3.2-LEG-02` MULTI-GROUP DISTRIBUTED RESET, `LMT-GUARD-08` SILENCING & `R37-GUARD-W3-01`

/-- Single-group (`K = 1`) sharp reset target on `W = 30,030`. -/
def g30030K1 (_ : Fin 1) : ℕ := 30030
/-- Balanced two-group (`K = 2`) distributed reset split `110 * 273 = 30,030`. -/
def g30030K2 (i : Fin 2) : ℕ := if i.1 = 0 then 110 else 273

/-- **`V3.2-LEG-02` Multi-Group Distributed Reset Centering, `E|a_J| = 2 ρ_1`, `maxNeg` Envelope & Register Decomposition.** -/
theorem multi_group_distributed_reset_centering_L1_and_maxNeg_bound
    {W K : ℕ} (hW1 : 1 ≤ W) (hWsq : Squarefree W) (hK : 1 ≤ K) (g : Fin K → ℕ) (hg_inj : Function.Injective g) (hg_dvd : ∀ i, g i ∣ W ∧ 1 < g i) :
    (∑ d ∈ W.divisors, distributedResetJump K g d * ((Nat.totient (W / d) : ℚ) / (W : ℚ)) = 0) ∧
    ((∑ j ∈ Finset.Icc 1 W, |distributedResetJump K g (Nat.gcd j W)|) / (W : ℚ) = 2 * (Nat.totient W : ℚ) / (W : ℚ)) ∧
    (∀ M : ℚ, 0 ≤ M → (∀ i : Fin K, (Nat.totient (g i) : ℚ) / (K : ℚ) ≤ M) → ∀ d : ℕ, -M ≤ distributedResetJump K g d ∧ distributedResetJump K g d ≤ 1) ∧
    (∀ H : ℕ → ℚ, ∑ j ∈ Finset.Icc 1 W, H j * distributedResetJump K g (Nat.gcd j W) = (∑ j ∈ (Finset.Icc 1 W).filter (fun j => Nat.gcd j W = 1), H j) -
      (1 / (K : ℚ)) * ∑ i : Fin K, (Nat.totient (g i) : ℚ) * ∑ j ∈ (Finset.Icc 1 W).filter (fun j => Nat.gcd j W = g i), H j) := by
  have hbase := distributed_reset_exact_centering_and_L1_norm hW1 hWsq hK g hg_inj hg_dvd
  refine ⟨hbase.2.2.1, hbase.2.2.2.1, fun M hM hbound d => ?_, fun H => ?_⟩
  · unfold distributedResetJump; by_cases hd1 : d = 1
    · rw [ite_eq_left hd1]; exact ⟨by linarith, le_rfl⟩
    · rw [ite_eq_right hd1]; by_cases hex : ∃ i : Fin K, d = g i
      · obtain ⟨i₀, rfl⟩ := hex
        rw [Finset.sum_eq_single i₀ (fun j _ hj => ite_eq_right fun h => hj (hg_inj h.symm)) (fun h => absurd (Finset.mem_univ i₀) h), ite_eq_left rfl]
        have hb := hbound i₀; have hnn : (0 : ℚ) ≤ (Nat.totient (g i₀) : ℚ) / (K : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hneg : -(Nat.totient (g i₀) : ℚ) / (K : ℚ) = -((Nat.totient (g i₀) : ℚ) / (K : ℚ)) := (by ring); exact ⟨by linarith, by linarith⟩
      · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hex ⟨i, h⟩]; exact ⟨by linarith, by norm_num⟩
  · have hpt : ∀ j ∈ Finset.Icc 1 W, H j * distributedResetJump K g (Nat.gcd j W) = (if Nat.gcd j W = 1 then H j else 0) -
        (1 / (K : ℚ)) * ∑ i : Fin K, (Nat.totient (g i) : ℚ) * (if Nat.gcd j W = g i then H j else 0) := fun j _ => by
      unfold distributedResetJump; by_cases h1 : Nat.gcd j W = 1
      · rw [ite_eq_left h1, ite_eq_left h1, mul_one, Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (h1.symm ▸ Nat.ne_of_lt (hg_dvd i).2), mul_zero]]; ring
      · rw [ite_eq_right h1, ite_eq_right h1, zero_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by by_cases hi : Nat.gcd j W = g i <;> simp [hi]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_comm]
    congr 2; exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, ← Finset.sum_filter]

/-- **`LMT-GUARD-08` Universal Silencing:** `7 * 347 = 2429 ∈ I_49` leaks `+1` under `W = 30`, but `a_7 = a_{2429} = 0` once `7 ∣ W`, `7 < g i`. -/
theorem lmt_guard_08_silenced_when_seven_divides_W :
    (7 * 347 = 2429 ∧ 49 ^ 2 < 2429 ∧ 2429 ≤ 49 ^ 2 + 98 ∧ 2429 ∈ shellIoc 49 ∧ crest30 7 - crest30 6 = 1 ∧
      distributedResetJump 1 (fun _ => 30) (Nat.gcd 7 30) = 1 ∧ distributedResetJump 1 (fun _ => 30) (Nat.gcd 2429 30) = 1) ∧
    (∀ {W K : ℕ} (g : Fin K → ℕ), 7 ∣ W → (∀ i, 7 < g i) → Nat.gcd 7 W = 7 ∧ distributedResetJump K g (Nat.gcd 7 W) = 0 ∧
      (¬ 347 ∣ W → Nat.gcd (7 * 347) W = 7 ∧ distributedResetJump K g (Nat.gcd (7 * 347) W) = 0)) ∧
    (distributedResetJump 1 (fun _ => 210) (Nat.gcd 7 210) = 0 ∧ distributedResetJump 2 g30030K2 (Nat.gcd 7 30030) = 0 ∧ distributedResetJump 2 g30030K2 (Nat.gcd 2429 30030) = 0) := by
  have hg8 := lmt_guard_08_headHit_positive_jump_N49_witness
  have huniv : ∀ {W K : ℕ} (g : Fin K → ℕ), 7 ∣ W → (∀ i, 7 < g i) → Nat.gcd 7 W = 7 ∧ distributedResetJump K g (Nat.gcd 7 W) = 0 ∧
      (¬ 347 ∣ W → Nat.gcd (7 * 347) W = 7 ∧ distributedResetJump K g (Nat.gcd (7 * 347) W) = 0) := fun {W K} g h7W hgt => by
    have hg7 : Nat.gcd 7 W = 7 := Nat.gcd_eq_left h7W
    have hz7 : distributedResetJump K g 7 = 0 := (by unfold distributedResetJump; rw [ite_eq_right (by norm_num)]; exact Finset.sum_eq_zero fun i _ => ite_eq_right (Nat.ne_of_lt (hgt i)))
    refine ⟨hg7, by rw [hg7, hz7], fun h347 => ?_⟩
    have hg2429 : Nat.gcd (7 * 347) W = 7 := (by rw [mul_comm, ((by norm_num : Nat.Prime 347).coprime_iff_not_dvd.mpr h347).gcd_mul_left_cancel, hg7])
    exact ⟨hg2429, by rw [hg2429, hz7]⟩
  have h210 := huniv (W := 210) (fun _ : Fin 1 => 210) (by norm_num) (fun _ => by norm_num)
  have h30k := huniv (W := 30030) g30030K2 (by norm_num) (fun i => by fin_cases i <;> norm_num [g30030K2])
  exact ⟨⟨hg8.2.2.1, by norm_num, by norm_num, by rw [← hg8.2.2.1]; exact hg8.2.2.2.1, hg8.2.2.2.2.2.2.2.2.1, by norm_num [distributedResetJump], by norm_num [distributedResetJump]⟩,
    huniv, ⟨h210.2.1, h30k.2.1, by simpa only [show 7 * 347 = 2429 by norm_num] using (h30k.2.2 (by norm_num)).2⟩⟩

/-- **`R37-GUARD-W3-01` Concrete `W = 30,030` Witness (`N = 100,000`):** `K = 1` fires `0` resets (`j_max = 23,714 < 30,030`,
    `maxNeg = 5,760`), whereas `K = 2` split `110 * 273 = 30,030` fires both resets below `23,714` (`maxNeg = 72`, `80×` cut). -/
theorem r37_guard_w3_01_W30030_K1_zero_reset_vs_K2_split_witness :
    (421696 ^ 8 ≤ 100000 ^ 9 ∧ 100000 ^ 9 < 421697 ^ 8 ∧ shellTop 100000 / 421696 = 23714 ∧ 23714 < 30030) ∧
    (Squarefree 30030 ∧ Nat.totient 30030 = 5760 ∧ distributedResetJump 1 g30030K1 30030 = -5760 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 23714 → Nat.gcd j 30030 ≠ 30030 ∧ 0 ≤ distributedResetJump 1 g30030K1 (Nat.gcd j 30030)) ∧
    (110 * 273 = 30030 ∧ Nat.Coprime 110 273 ∧ 273 < 23714 ∧ Nat.totient 110 = 40 ∧ Nat.totient 273 = 144 ∧ 5760 = 80 * 72 ∧
      distributedResetJump 2 g30030K2 (Nat.gcd 110 30030) = -20 ∧ distributedResetJump 2 g30030K2 (Nat.gcd 273 30030) = -72 ∧
      (∀ d : ℕ, -(72 : ℚ) ≤ distributedResetJump 2 g30030K2 d ∧ distributedResetJump 2 g30030K2 d ≤ 1) ∧
      (∑ d ∈ (30030 : ℕ).divisors, distributedResetJump 2 g30030K2 d * ((Nat.totient (30030 / d) : ℚ) / 30030) = 0) ∧
      ((∑ j ∈ Finset.Icc 1 30030, |distributedResetJump 2 g30030K2 (Nat.gcd j 30030)|) / 30030 = 2 * (5760 : ℚ) / 30030) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ 13 → distributedResetJump 2 g30030K2 (Nat.gcd j 30030) = 0)) := by
  have hsq30030 : Squarefree 30030 := (by rw [show (30030 : ℕ) = 2 * (3 * (5 * (7 * (11 * 13)))) by norm_num]; exact sqf_prime_mul (by norm_num) (by norm_num) (sqf_prime_mul (by norm_num) (by norm_num) (sqf_prime_mul (by norm_num) (by norm_num) (sqf_prime_mul (by norm_num) (by norm_num) (sqf_prime_mul (by norm_num) (by norm_num) (Nat.prime_iff.mp (by norm_num)).squarefree)))))
  have t110 : Nat.totient 110 = 40 := (by rw [show (110 : ℕ) = 2 * (5 * 11) by norm_num, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)])
  have t273 : Nat.totient 273 = 144 := (by rw [show (273 : ℕ) = 3 * (7 * 13) by norm_num, Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)])
  have t30030 : Nat.totient 30030 = 5760 := (by rw [show (30030 : ℕ) = 110 * 273 by norm_num, Nat.totient_mul (by norm_num), t110, t273])
  have hmg := multi_group_distributed_reset_centering_L1_and_maxNeg_bound (by norm_num : 1 ≤ 30030) hsq30030 (by norm_num : 1 ≤ 2) g30030K2 (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [g30030K2]) (fun i => by fin_cases i <;> norm_num [g30030K2])
  refine ⟨⟨by norm_num, by norm_num, by unfold shellTop; norm_num, by norm_num⟩,
    ⟨hsq30030, t30030, by unfold distributedResetJump g30030K1; simp [t30030], fun j hj1 hj2 => ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, t110, t273, by norm_num,
      by rw [show Nat.gcd 110 30030 = 110 by norm_num]; unfold distributedResetJump; rw [ite_eq_right (by norm_num), Fin.sum_univ_two]; norm_num [g30030K2, t110],
      by rw [show Nat.gcd 273 30030 = 273 by norm_num]; unfold distributedResetJump; rw [ite_eq_right (by norm_num), Fin.sum_univ_two]; norm_num [g30030K2, t273],
      hmg.2.2.1 72 (by norm_num) (fun i => by fin_cases i <;> norm_num [g30030K2, t110, t273]),
      by simpa only [Nat.cast_ofNat] using hmg.1, by simpa only [t30030, Nat.cast_ofNat] using hmg.2.1,
      fun j h2 h13 => (distributed_reset_head_silence (by norm_num : 1 ≤ 30030) g30030K2 (fun m hm2 hm13 => by interval_cases m <;> norm_num) (by norm_num : 13 < 110) (fun i => by fin_cases i <;> norm_num [g30030K2]) j h2 h13).2.2⟩⟩
  have hlt : Nat.gcd j 30030 < 30030 := lt_of_le_of_lt (Nat.gcd_le_left 30030 (Nat.pos_of_ne_zero (by linarith))) (by linarith)
  refine ⟨Nat.ne_of_lt hlt, ?_⟩; unfold distributedResetJump g30030K1; by_cases hg1 : Nat.gcd j 30030 = 1 <;> simp [hg1, Nat.ne_of_lt hlt]

/-- **Kurama Tail 6 (`27-M3c`) Capstone Bundle:** unites promoted `PhaseThreePairwiseBridge`, pure-`ℤ`/`ℚ` Ramanujan
    mode energy `E_d(H)` & eigenvalues `A_d`, `LMT-GUARD-08` silencing, and `R37-GUARD-W3-01` `W = 30,030` witness. -/
theorem v3_2_leg_02_singleFibre_ramanujan_multiGroupReset_bundle :
    (∀ (J P : Finset ℕ) (C : ℕ → Finset ℕ) (a : ℕ → ℤ),
      3 * (∑ j ∈ J, a j * (C j).card) - 3 * (∑ j ∈ J, a j * (∑ q ∈ C j, ∑ p ∈ P, singleHit p q)) + 2 * (∑ j ∈ J, a j * (∑ q ∈ C j, ∑ p ∈ P, ∑ r ∈ P, pairHit p r q)) =
      3 * (∑ j ∈ J, a j * (C j).card) - 3 * (∑ p ∈ P, ∑ j ∈ J, a j * (∑ q ∈ C j, singleHit p q)) + 2 * (∑ p ∈ P, ∑ r ∈ P, ∑ j ∈ J, a j * (∑ q ∈ C j, pairHit p r q))) ∧
    (∀ {N n : ℕ}, 2 * N < n → ∀ j₁ j₂ : ℕ, j₁ * n ∈ shellIoc N → j₂ * n ∈ shellIoc N → j₁ = j₂) ∧
    (∀ (W s : ℕ) (D : ℕ → ℚ), s ∈ Finset.range W → ∑ t ∈ Finset.range W, D t = 0 → (W : ℚ) * (D s) ^ 2 ≤ (W - 1 : ℚ) * ∑ t ∈ Finset.range W, (D t) ^ 2) ∧
    (∀ (W d : ℕ) (H : ℕ → ℤ), ramanujanModeEnergy W d H = ∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W, H a * H b * ramanujanSumZ d (Int.natAbs ((a : ℤ) - (b : ℤ)))) ∧
    (∀ (W K : ℕ), 1 ≤ K → ∀ g : Fin K → ℕ, distributedResetEigenvalue W K g 1 = 0) ∧
    (∀ {W K : ℕ} (g : Fin K → ℕ), 7 ∣ W → (∀ i, 7 < g i) → ¬ 347 ∣ W → distributedResetJump K g (Nat.gcd 7 W) = 0 ∧ distributedResetJump K g (Nat.gcd (7 * 347) W) = 0) ∧
    (shellTop 100000 / 421696 = 23714 ∧ 23714 < 30030 ∧ 110 * 273 = 30030 ∧ Nat.Coprime 110 273 ∧ 5760 = 80 * 72 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 23714 → 0 ≤ distributedResetJump 1 g30030K1 (Nat.gcd j 30030)) ∧ distributedResetJump 2 g30030K2 (Nat.gcd 273 30030) = -72) := by
  obtain ⟨⟨_, _, hjm, hltW⟩, ⟨_, _, _, hk1⟩, ⟨hmul, hcop, _, _, _, h80, _, h72, _, _, _, _⟩⟩ := r37_guard_w3_01_W30030_K1_zero_reset_vs_K2_split_witness
  exact ⟨full_pairwise_moment_swap, fun h => (late_single_fibre h).2, fun W s D hs hz => (zero_mean_phase_variance W).1 s D hs hz,
    fun W d H => (conductor_rank_one_and_ramanujan_mode_energy W d mobiusZ H).2.2, fun W K hK g => distributed_reset_ramanujan_eigenvalue_formula.2.1 W K hK g,
    fun g h7 hgt h347 => ⟨(lmt_guard_08_silenced_when_seven_divides_W.2.1 g h7 hgt).2.1, ((lmt_guard_08_silenced_when_seven_divides_W.2.1 g h7 hgt).2.2 h347).2⟩,
    ⟨hjm, hltW, hmul, hcop, h80, fun j h1 h2 => (hk1 j h1 h2).2, h72⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleFibreRamanujanEnergyAndMultiGroupResetBridge
