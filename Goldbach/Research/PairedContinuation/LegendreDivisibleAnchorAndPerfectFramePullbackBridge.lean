module

public import Goldbach.Research.PairedContinuation.ThreePairWitnessCoverAndReachableQuotientBridge
public import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDivisibleAnchorAndPerfectFramePullbackBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ThreePairWitnessCoverAndReachableQuotientBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

@[expose] public section

/-!
# `25-M3d` — Divisible Anchor, Perfect-Frame Telescoping & Set-Pullback Bridge (`V3-LEG-01`)
Pure discrete `ℕ / ℤ / ℚ` constructive bridge (`LAW-4` & `LAW-5` clean):
1. Exact divisibility zero-sum `W ∣ N → ∑_{I_N} A_W = 0` (`W ∣ 2N`, half-open `-Φ_W`, pointwise `1_prime = Φ_W + A_W - 1_S`)
   and pure-`ℕ`/`ℤ`/`ℚ` necessity witness `N = 720, W = 2310` (`R35-GUARD-W3-02` / `#349`);
2. Perfect-Frame `[p_k^2, p_{k+1}^2)` frozen-alphabet multi-shell square-boundary telescoping (`24-M2`, `25-M3a`);
3. Finite-alphabet set-pullback conservation `r_{W_1} - ∑_{d ∈ (B_1, B_2]} H_d = r_{W_2}` and `#013` carrier conservation.
-/

-- PRIVATE CONSTRUCTIVE HELPERS
private theorem shellTop_eq_sq_add_two_mul (N : ℕ) : shellTop N = N * N + 2 * N := by
  unfold shellTop; rw [show (N + 1) * (N + 1) = N * N + 2 * N + 1 by ring, Nat.add_sub_cancel]
private theorem shellTop_eq_pow_sub (N : ℕ) : shellTop N = (N + 1) ^ 2 - 1 := by unfold shellTop; simp only [sq]
private theorem shellIoc_card_eq (N : ℕ) : (shellIoc N).card = 2 * N := by
  change (Finset.Ioc (N * N) (shellTop N)).card = 2 * N; rw [Nat.card_Ioc, shellTop_eq_sq_add_two_mul, Nat.add_sub_cancel_left]
private theorem squarefree_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_pr := hs p (Finset.mem_insert_self p s); have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop := Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr fun e => hp (e ▸ hq)
    rw [Finset.prod_insert hp]; exact squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp hcop, hp_pr.prime.squarefree, ih hs_pr⟩
private theorem prod_dvd_of_mem_dvd {S s : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {W : ℕ}
    (hW : ∀ p ∈ S, p ∣ W) (hs : s ⊆ S) : (∏ p ∈ s, p) ∣ W := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hpS := hs (Finset.mem_insert_self p s); have hsS : s ⊆ S := fun q hq => hs (Finset.mem_insert_of_mem hq)
    have hcop := Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (hS p hpS) (hS q (hsS hq))).mpr fun e => hp (e ▸ hq)
    rw [Finset.prod_insert hp]; exact hcop.mul_dvd_of_dvd_of_dvd (hW p hpS) (ih hsS)
private def ieListSum (a b : ℕ) : List ℕ → ℕ → ℤ → ℤ
  | [], d, sgn => sgn * (((b / d : ℕ) : ℤ) - ((a / d : ℕ) : ℤ))
  | p :: ps, d, sgn => ieListSum a b ps d sgn + ieListSum a b ps (d * p) (-sgn)
private theorem powerset_sum_eq_ieListSum (a b : ℕ) : ∀ (L : List ℕ) (_hnd : L.Nodup) (d : ℕ) (sgn : ℤ),
    (∑ s ∈ L.toFinset.powerset, sgn * (-1 : ℤ) ^ s.card *
      (((b / (d * ∏ p ∈ s, p) : ℕ) : ℤ) - ((a / (d * ∏ p ∈ s, p) : ℕ) : ℤ))) = ieListSum a b L d sgn
  | [], _, d, sgn => by simp [ieListSum]
  | p :: ps, hnd, d, sgn => by
    rw [List.nodup_cons] at hnd; have hp_fs : p ∉ ps.toFinset := mt List.mem_toFinset.mp hnd.1
    have hdisj : Disjoint ps.toFinset.powerset (ps.toFinset.powerset.image (insert p)) := Finset.disjoint_left.mpr
      fun s hs₁ hs₂ => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs₂; exact hp_fs (Finset.mem_powerset.mp hs₁ (Finset.mem_insert_self p t))
    have hinj : ∀ s₁ ∈ (ps.toFinset.powerset : Set (Finset ℕ)), ∀ s₂ ∈ (ps.toFinset.powerset : Set (Finset ℕ)),
        insert p s₁ = insert p s₂ → s₁ = s₂ := fun s₁ hs₁ s₂ hs₂ heq => by
      rw [← Finset.erase_insert (fun h => hp_fs (Finset.mem_powerset.mp hs₁ h)), heq, Finset.erase_insert (fun h => hp_fs (Finset.mem_powerset.mp hs₂ h))]
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hbr : ∑ s ∈ ps.toFinset.powerset, sgn * (-1 : ℤ) ^ (insert p s).card *
          (((b / (d * ∏ q ∈ insert p s, q) : ℕ) : ℤ) - ((a / (d * ∏ q ∈ insert p s, q) : ℕ) : ℤ)) =
        ∑ s ∈ ps.toFinset.powerset, (-sgn) * (-1 : ℤ) ^ s.card *
          (((b / (d * p * ∏ q ∈ s, q) : ℕ) : ℤ) - ((a / (d * p * ∏ q ∈ s, q) : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun s hs => by
        have hns : p ∉ s := fun h => hp_fs (Finset.mem_powerset.mp hs h)
        rw [Finset.card_insert_of_notMem hns, Finset.prod_insert hns, pow_succ, show d * (p * ∏ q ∈ s, q) = d * p * ∏ q ∈ s, q by ring]; ring
    rw [hbr, powerset_sum_eq_ieListSum a b ps hnd.2 d sgn, powerset_sum_eq_ieListSum a b ps hnd.2 (d * p) (-sgn)]; rfl
private theorem pulse_int_eq_ite {m d : ℕ} (hm : 1 ≤ m) (hd : 0 < d) :
    ((m / d : ℕ) : ℤ) - (((m - 1) / d : ℕ) : ℤ) = if d ∣ m then 1 else 0 := by
  have hIoc : Finset.Ioc (m - 1) m = {m} := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; have := Nat.sub_add_cancel hm
    exact ⟨fun ⟨h1, h2⟩ => by linarith, fun h => by subst h; exact ⟨by linarith, le_rfl⟩⟩
  have hcard := divisible_Ioc_card_eq (m - 1) m d (Nat.sub_le m 1) hd; rw [hIoc] at hcard
  rw [← Nat.cast_sub (Nat.div_le_div_right (Nat.sub_le m 1)), ← hcard, Finset.filter_singleton]
  by_cases hdm : d ∣ m <;> simp [hdm]
private theorem sieveDensity_pos_lt_one {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (hne : S.Nonempty) :
    0 < sieveDensity S ∧ sieveDensity S < 1 := by
  have hfac : ∀ p ∈ S, (0 : ℚ) < 1 - (1 : ℚ) / (p : ℚ) ∧ 1 - (1 : ℚ) / (p : ℚ) < 1 := fun p hp => by
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hp).two_le
    have hp0 : (0 : ℚ) < (p : ℚ) := by linarith
    exact ⟨sub_pos.mpr ((div_lt_one hp0).mpr (by linarith)), sub_lt_self 1 (div_pos one_pos hp0)⟩
  obtain ⟨p₀, hp₀⟩ := hne; refine ⟨Finset.prod_pos fun p hp => (hfac p hp).1, ?_⟩
  unfold sieveDensity; rw [← Finset.mul_prod_erase S _ hp₀]
  have hble : ∏ p ∈ S.erase p₀, (1 - (1 : ℚ) / (p : ℚ)) ≤ 1 := Finset.prod_le_one₀
    (fun p hp => le_of_lt (hfac p (Finset.mem_of_mem_erase hp)).1) (fun p hp => le_of_lt (hfac p (Finset.mem_of_mem_erase hp)).2)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hble (le_of_lt (hfac p₀ hp₀).1)) (by linarith [(hfac p₀ hp₀).2])

-- SECTION 1: DIVISIBLE-ANCHOR ZERO-SUM, INVERSE FLICKER CONSERVATION & `720 / 2310` WITNESS

/-- `S`-rough indicator (`1` when coprime to every prime in `S`, else `0`). -/
def roughIndicator (S : Finset ℕ) (x : ℕ) : ℚ := if ∀ p ∈ S, ¬ p ∣ x then 1 else 0
/-- Periodic zero-mean wave residual weight `A_W(x) = r_W(x) - Φ_W` for anchor alphabet `S`. -/
def waveResidualWeight (S : Finset ℕ) (x : ℕ) : ℚ := roughIndicator S x - sieveDensity S
/-- Uncaptured composites in `shellIoc N` surviving anchor alphabet `S`. -/
def uncapturedShellComposites (S : Finset ℕ) (N : ℕ) : Finset ℕ := (shellIoc N).filter (fun x => ¬ Nat.Prime x ∧ ∀ p ∈ S, ¬ p ∣ x)

/-- **Wave Residual Sum Identity:** exact equality between `∑_{shellIoc N} A_W`, `r_W - 2N Φ_W`, and `21-M2` powerset remainders. -/
theorem waveResidualSum_eq_centered_powerset (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    ∑ x ∈ shellIoc N, waveResidualWeight S x = (sieveCoprimeCount S (N * N) (shellTop N) : ℚ) - sieveDensity S * ((2 * N : ℕ) : ℚ) ∧
    ∑ x ∈ shellIoc N, waveResidualWeight S x = ∑ s ∈ S.powerset, (-1 : ℚ) ^ s.card *
      (((N * N % ∏ p ∈ s, p : ℕ) : ℚ) / (∏ p ∈ s, (p : ℚ)) - ((shellTop N % ∏ p ∈ s, p : ℕ) : ℚ) / (∏ p ∈ s, (p : ℚ))) := by
  have hrough : ∑ x ∈ shellIoc N, roughIndicator S x = (sieveCoprimeCount S (N * N) (shellTop N) : ℚ) := by
    unfold roughIndicator sieveCoprimeCount; change ∑ x ∈ Finset.Ioc (N * N) (shellTop N), _ = _; rw [Finset.sum_boole]
  have hsum : ∑ x ∈ shellIoc N, waveResidualWeight S x = (sieveCoprimeCount S (N * N) (shellTop N) : ℚ) - sieveDensity S * ((2 * N : ℕ) : ℚ) := by
    unfold waveResidualWeight; rw [Finset.sum_sub_distrib, hrough, Finset.sum_const, shellIoc_card_eq, nsmul_eq_mul]; ring
  have hpow := sieveCoprimeCount_centered_divisor_identity S hS (N * N) (shellTop N) (by rw [shellTop_eq_sq_add_two_mul]; exact Nat.le_add_right _ _)
  rw [shellTop_eq_sq_add_two_mul, Nat.add_sub_cancel_left, ← shellTop_eq_sq_add_two_mul] at hpow; exact ⟨hsum, hsum.trans hpow⟩

/-- **Divisible-Anchor Zero-Sum (`V3-LEG-01`):** `W ∣ 2N` (and in particular `W ∣ N`) forces `∑_{I_N} A_W = 0` identically. -/
theorem divisible_anchor_waveResidualSum_eq_zero (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {W N : ℕ} (hW : ∀ p ∈ S, p ∣ W) :
    (W ∣ 2 * N → ∑ x ∈ shellIoc N, waveResidualWeight S x = 0 ∧ (sieveCoprimeCount S (N * N) (shellTop N) : ℚ) = sieveDensity S * ((2 * N : ℕ) : ℚ)) ∧
    (W ∣ N → ∑ x ∈ shellIoc N, waveResidualWeight S x = 0) ∧
    (W ∣ N → S.Nonempty → ∑ x ∈ Finset.Icc (N * N) (shellTop N), waveResidualWeight S x = -sieveDensity S ∧
      |∑ x ∈ Finset.Icc (N * N) (shellTop N), waveResidualWeight S x| < 1) := by
  have h2N : W ∣ 2 * N → ∑ x ∈ shellIoc N, waveResidualWeight S x = 0 ∧
      (sieveCoprimeCount S (N * N) (shellTop N) : ℚ) = sieveDensity S * ((2 * N : ℕ) : ℚ) := fun hW2N => by
    obtain ⟨hsum, hpow⟩ := waveResidualSum_eq_centered_powerset S hS N
    have haw0 : ∑ x ∈ shellIoc N, waveResidualWeight S x = 0 := hpow.trans (Finset.sum_eq_zero fun s hs => by
      obtain ⟨k, hk⟩ := dvd_trans (prod_dvd_of_mem_dvd hS hW (Finset.mem_powerset.mp hs)) hW2N
      rw [shellTop_eq_sq_add_two_mul, hk, mul_comm _ k, Nat.add_mul_mod_self_right, sub_self, mul_zero])
    exact ⟨haw0, sub_eq_zero.mp (hsum.symm.trans haw0)⟩
  refine ⟨h2N, fun hWN => (h2N (dvd_mul_of_dvd_right hWN 2)).1, fun hWN hne => ?_⟩
  have hIcc : Finset.Icc (N * N) (shellTop N) = insert (N * N) (shellIoc N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, shellIoc, Finset.mem_Ioc]
    change (N * N ≤ x ∧ x ≤ shellTop N) ↔ x = N * N ∨ (N * N < x ∧ x ≤ shellTop N)
    exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h1).elim (fun e => Or.inl e.symm) (fun lt => Or.inr ⟨lt, h2⟩),
      fun h => h.elim (fun e => ⟨e ▸ le_rfl, e ▸ (by rw [shellTop_eq_sq_add_two_mul]; exact Nat.le_add_right _ _)⟩) (fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩)⟩
  obtain ⟨p₀, hp₀⟩ := hne
  have hpt : waveResidualWeight S (N * N) = -sieveDensity S := by
    unfold waveResidualWeight roughIndicator; rw [ite_eq_right (fun hall => hall p₀ hp₀ (dvd_mul_of_dvd_left (dvd_trans (hW p₀ hp₀) hWN) N)), zero_sub]
  have htot : ∑ x ∈ Finset.Icc (N * N) (shellTop N), waveResidualWeight S x = -sieveDensity S := by
    rw [hIcc, Finset.sum_insert (by change N * N ∉ Finset.Ioc (N * N) (shellTop N); simp), hpt, (h2N (dvd_mul_of_dvd_right hWN 2)).1, add_zero]
  obtain ⟨hpos, hlt1⟩ := sieveDensity_pos_lt_one hS ⟨p₀, hp₀⟩; exact ⟨htot, by rw [htot, abs_neg, abs_of_pos hpos]; exact hlt1⟩

/-- **Exact Inverse Flicker Pointwise & Shell Conservation:** `1_prime = Φ_W + A_W - 1_S` on `shellIoc N`. -/
theorem legendre_inverse_flicker_pointwise_and_shell_conservation (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {N : ℕ} (hle : ∀ p ∈ S, p ≤ N) :
    (∀ x ∈ shellIoc N, (if Nat.Prime x then (1 : ℚ) else 0) =
      sieveDensity S + waveResidualWeight S x - (if ¬ Nat.Prime x ∧ ∀ p ∈ S, ¬ p ∣ x then (1 : ℚ) else 0)) ∧
    ((shellPrimes N).card : ℚ) = sieveDensity S * ((2 * N : ℕ) : ℚ) + (∑ x ∈ shellIoc N, waveResidualWeight S x) - ((uncapturedShellComposites S N).card : ℚ) ∧
    (∀ W : ℕ, (∀ p ∈ S, p ∣ W) → W ∣ N → ((shellPrimes N).card : ℚ) + ((uncapturedShellComposites S N).card : ℚ) = sieveDensity S * ((2 * N : ℕ) : ℚ)) := by
  have hpt : ∀ x ∈ shellIoc N, (if Nat.Prime x then (1 : ℚ) else 0) =
      sieveDensity S + waveResidualWeight S x - (if ¬ Nat.Prime x ∧ ∀ p ∈ S, ¬ p ∣ x then (1 : ℚ) else 0) := fun x hx => by
    have hprime_clr : Nat.Prime x → ∀ p ∈ S, ¬ p ∣ x := fun hpx p hp hpd => (hpx.eq_one_or_self_of_dvd p hpd).elim
      (hS p hp).ne_one (ne_of_lt (lt_of_le_of_lt (le_trans (hle p hp) (Nat.le_mul_self N)) (Finset.mem_Ioc.mp hx).1))
    unfold waveResidualWeight roughIndicator
    by_cases hpx : Nat.Prime x
    · simp only [ite_eq_left hpx, ite_eq_left (hprime_clr hpx), ite_eq_right (fun h : ¬ Nat.Prime x ∧ _ => h.1 hpx)]; ring
    · by_cases hclr : ∀ p ∈ S, ¬ p ∣ x
      · simp only [ite_eq_right hpx, ite_eq_left hclr, ite_eq_left (And.intro hpx hclr)]; ring
      · simp only [ite_eq_right hpx, ite_eq_right hclr, ite_eq_right (fun h : ¬ Nat.Prime x ∧ _ => hclr h.2)]; ring
  have hsum : ((shellPrimes N).card : ℚ) = sieveDensity S * ((2 * N : ℕ) : ℚ) + (∑ x ∈ shellIoc N, waveResidualWeight S x) - ((uncapturedShellComposites S N).card : ℚ) := by
    rw [show ((shellPrimes N).card : ℚ) = ∑ x ∈ shellIoc N, (if Nat.Prime x then (1 : ℚ) else 0) by unfold shellPrimes; rw [Finset.sum_boole],
      show ((uncapturedShellComposites S N).card : ℚ) = ∑ x ∈ shellIoc N, (if ¬ Nat.Prime x ∧ ∀ p ∈ S, ¬ p ∣ x then (1 : ℚ) else 0) by unfold uncapturedShellComposites; rw [Finset.sum_boole],
      Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, shellIoc_card_eq, nsmul_eq_mul, mul_comm]
  refine ⟨hpt, hsum, fun W hW hWN => ?_⟩; rw [(divisible_anchor_waveResidualSum_eq_zero S hS hW).2.1 hWN, add_zero] at hsum; linarith

/-- **Necessity Counterexample `N = 720, W = 2310` (`R35-GUARD-W3-02` / `#349`):** pure-`ℕ`/`ℤ`/`ℚ` proof (`0` forbidden tactics). -/
theorem nondivisible_anchor_counterexample_720_2310 :
    let S : Finset ℕ := ({2, 3, 5, 7, 11} : Finset ℕ)
    2 * 3 * 5 * 7 * 11 = 2310 ∧ ¬ (2310 ∣ 720) ∧ ¬ (2310 ∣ 2 * 720) ∧ sieveDensity S = (16 : ℚ) / 77 ∧
    sieveCoprimeCount S (720 * 720) (shellTop 720) = 301 ∧ ∑ x ∈ shellIoc 720, waveResidualWeight S x = (137 : ℚ) / 77 ∧
    (1 : ℚ) < |∑ x ∈ shellIoc 720, waveResidualWeight S x| := by
  dsimp only; set S : Finset ℕ := ({2, 3, 5, 7, 11} : Finset ℕ)
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hphi : sieveDensity S = (16 : ℚ) / 77 := by
    unfold sieveDensity; rw [show S = insert 2 (insert 3 (insert 5 (insert 7 {11}))) from rfl, Finset.prod_insert (by norm_num),
      Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]; norm_num
  have hie := sieveCoprimeCount_eq_inclusionExclusion S hS (720 * 720) (shellTop 720) (by rw [shellTop_eq_sq_add_two_mul]; exact Nat.le_add_right _ _)
  have hL : ([2, 3, 5, 7, 11] : List ℕ).toFinset = S := by simp only [List.toFinset_cons, List.toFinset_nil]; rfl
  rw [← hL] at hie; have hie2 := powerset_sum_eq_ieListSum (720 * 720) (shellTop 720) [2, 3, 5, 7, 11] (by simp) 1 1; simp only [one_mul] at hie2
  have hcnt : sieveCoprimeCount S (720 * 720) (shellTop 720) = 301 := by exact_mod_cast (hie.trans (hie2.trans (by norm_num [ieListSum, shellTop] : ieListSum (720 * 720) (shellTop 720) [2, 3, 5, 7, 11] 1 1 = 301)))
  have hwave : ∑ x ∈ shellIoc 720, waveResidualWeight S x = (137 : ℚ) / 77 := by rw [(waveResidualSum_eq_centered_powerset S hS 720).1, hcnt, hphi]; norm_num
  exact ⟨rfl, fun h => by have := Nat.le_of_dvd (by norm_num) h; linarith, fun h => by have := Nat.le_of_dvd (by norm_num) h; linarith, hphi, hcnt, hwave, by rw [hwave]; norm_num⟩

-- SECTION 2: PERFECT-FRAME `[p_k^2, p_{k+1}^2)` FROZEN-ALPHABET MULTI-SHELL TELESCOPING (`24-M2` & `25-M3a`)

/-- **Squarefree Open-Shell Multi-Shell Telescoping (`24-M2` Weld):** exact `Finset.Ico A B` owner count. -/
theorem squarefree_openShell_multiShell_telescope {A B d : ℕ} (hAB : A ≤ B) (hsq : Squarefree d) :
    (∑ N ∈ Finset.Ico A B, ((((shellTop N / d : ℕ) : ℤ) - ((N * N / d : ℕ) : ℤ)))) =
      (((B ^ 2 / d : ℕ) : ℤ) - ((A ^ 2 / d : ℕ) : ℤ)) - (((B / d : ℕ) : ℤ) - ((A / d : ℕ) : ℤ)) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hterm : ∀ N : ℕ, (((shellTop N / d : ℕ) : ℤ) - ((N * N / d : ℕ) : ℤ)) = ((((N + 1) ^ 2 / d : ℕ) : ℤ) - ((N ^ 2 / d : ℕ) : ℤ)) - ((((N + 1) / d : ℕ) : ℤ) - ((N / d : ℕ) : ℤ)) := fun N => by
    have hp1 := pulse_int_eq_ite (m := (N + 1) ^ 2) (Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)) hd_pos; have hp2 := pulse_int_eq_ite (m := N + 1) (Nat.succ_pos N) hd_pos
    rw [← shellTop_eq_pow_sub] at hp1; rw [Nat.add_sub_cancel] at hp2; simp only [hsq.dvd_pow_iff_dvd (by norm_num : (2 : ℕ) ≠ 0)] at hp1; rw [← hp2] at hp1; rw [← sq N]; linarith
  have hlin : ∑ N ∈ Finset.Ico A B, ((((N + 1) / d : ℕ) : ℤ) - ((N / d : ℕ) : ℤ)) = ((B / d : ℕ) : ℤ) - ((A / d : ℕ) : ℤ) := by
    induction B, hAB using Nat.le_induction with | base => simp | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
  rw [Finset.sum_congr rfl fun N _ => hterm N, Finset.sum_sub_distrib, (consecutive_shell_square_boundary_telescope hAB d).1, hlin]

/-- **Perfect-Frame Multi-Shell Discrepancy Bound:** for squarefree `d > 0`, `|∑_{A ≤ N < B} e_d(N)| < 2` for all `A ≤ B`. -/
theorem perfectFrame_owner_discrepancy_telescope_bound {A B d : ℕ} (hAB : A ≤ B) (hsq : Squarefree d) :
    ∑ N ∈ Finset.Ico A B, centeredShellDiscrepancy N d =
      (((A ^ 2 % d : ℕ) : ℚ) - ((B ^ 2 % d : ℕ) : ℚ) - (((A % d : ℕ) : ℚ) - ((B % d : ℕ) : ℚ))) / (d : ℚ) ∧
    |∑ N ∈ Finset.Ico A B, centeredShellDiscrepancy N d| < 2 := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero; have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have hdm : ∀ x : ℕ, (d : ℚ) * ((x / d : ℕ) : ℚ) + ((x % d : ℕ) : ℚ) = (x : ℚ) := fun x => by exact_mod_cast Nat.div_add_mod x d
  have hpt : ∀ N : ℕ, centeredShellDiscrepancy N d = ((((shellTop N / d : ℕ) : ℚ) - ((N ^ 2 / d : ℕ) : ℚ)) - (2 * (N : ℚ)) / (d : ℚ)) := fun N => by
    unfold centeredShellDiscrepancy; rw [← shellTop_eq_pow_sub]
    have htop : (shellTop N : ℚ) = (N : ℚ) ^ 2 + 2 * (N : ℚ) := by exact_mod_cast (by rw [shellTop_eq_sq_add_two_mul, sq] : shellTop N = N ^ 2 + 2 * N)
    have hN2 := hdm (N ^ 2); rw [Nat.cast_pow] at hN2
    rw [show 2 * (N : ℚ) = (shellTop N : ℚ) - (N : ℚ) ^ 2 by linarith [htop], ← hdm (shellTop N), ← hN2]; field_simp [hdq.ne']; ring
  have hwidth : ∑ N ∈ Finset.Ico A B, (2 * (N : ℚ)) = (B : ℚ) ^ 2 - (A : ℚ) ^ 2 - ((B : ℚ) - (A : ℚ)) := by
    induction B, hAB using Nat.le_induction with | base => simp | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; push_cast; ring
  have hteleQ : ∑ N ∈ Finset.Ico A B, (((shellTop N / d : ℕ) : ℚ) - ((N ^ 2 / d : ℕ) : ℚ)) = (((B ^ 2 / d : ℕ) : ℚ) - ((A ^ 2 / d : ℕ) : ℚ)) - (((B / d : ℕ) : ℚ) - ((A / d : ℕ) : ℚ)) := by
    have hZ := congrArg (Int.cast (R := ℚ)) (squarefree_openShell_multiShell_telescope hAB hsq)
    simp only [Int.cast_sum, Int.cast_sub, Int.cast_natCast, ← sq] at hZ; exact hZ
  have heq : ∑ N ∈ Finset.Ico A B, centeredShellDiscrepancy N d = (((A ^ 2 % d : ℕ) : ℚ) - ((B ^ 2 % d : ℕ) : ℚ) - (((A % d : ℕ) : ℚ) - ((B % d : ℕ) : ℚ))) / (d : ℚ) := by
    rw [Finset.sum_congr rfl fun N _ => hpt N, Finset.sum_sub_distrib, hteleQ, show ∑ N ∈ Finset.Ico A B, (2 * (N : ℚ)) / (d : ℚ) = (∑ N ∈ Finset.Ico A B, 2 * (N : ℚ)) / (d : ℚ) by simp_rw [div_eq_mul_inv, ← Finset.sum_mul], hwidth]
    have hA2 : (d : ℚ) * ((A ^ 2 / d : ℕ) : ℚ) + ((A ^ 2 % d : ℕ) : ℚ) = (A : ℚ) ^ 2 := by exact_mod_cast Nat.div_add_mod (A ^ 2) d
    have hB2 : (d : ℚ) * ((B ^ 2 / d : ℕ) : ℚ) + ((B ^ 2 % d : ℕ) : ℚ) = (B : ℚ) ^ 2 := by exact_mod_cast Nat.div_add_mod (B ^ 2) d
    rw [← hA2, ← hB2, ← hdm A, ← hdm B]; field_simp [hdq.ne']; ring
  have hmod_lt : ∀ x : ℕ, (0 : ℚ) ≤ ((x % d : ℕ) : ℚ) ∧ ((x % d : ℕ) : ℚ) < (d : ℚ) := fun x => ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (Nat.mod_lt x hd_pos)⟩
  refine ⟨heq, ?_⟩; rw [heq, abs_lt, lt_div_iff₀ hdq, div_lt_iff₀ hdq]
  exact ⟨by linarith [(hmod_lt (A ^ 2)).1, (hmod_lt (B ^ 2)).2, (hmod_lt A).2, (hmod_lt B).1], by linarith [(hmod_lt (A ^ 2)).2, (hmod_lt (B ^ 2)).1, (hmod_lt A).1, (hmod_lt B).2]⟩

/-- **Perfect-Frame Frozen-Alphabet & Species Margin Weld (`24-M2` + `25-M3a`):** -/
theorem perfectFrame_frozen_alphabet_conservation_and_telescope (E : PnPlusOneEvolutionStep) :
    let S : Finset ℕ := (Finset.Icc 2 E.p_next).filter Nat.Prime
    (∀ N ∈ Finset.Ico E.p_next E.p_after, (Finset.Icc 2 N).filter Nat.Prime = S ∧ (N + 1) ^ 2 ≤ E.p_after ^ 2 ∧ (∀ x ∈ shellIoc N, ∀ T : ℕ, x ≠ T ^ 2)) ∧
    ∑ N ∈ Finset.Ico E.p_next E.p_after, ∑ x ∈ shellIoc N, waveResidualWeight S x =
      ∑ s ∈ S.powerset, (-1 : ℚ) ^ s.card * ∑ N ∈ Finset.Ico E.p_next E.p_after, centeredShellDiscrepancy N (∏ p ∈ s, p) ∧
    |∑ N ∈ Finset.Ico E.p_next E.p_after, ∑ x ∈ shellIoc N, waveResidualWeight S x| ≤ 2 * ((2 : ℚ) ^ S.card - 1) ∧
    (∀ N ∈ Finset.Ico E.p_next E.p_after, 1 ≤ N →
      (repeatedNoncubeSurvivors N N.sqrt).card + 2 * (sqfreeTriprimeSurvivors N N.sqrt).card + (quadrupleRows N).card < (shellPrimes N).card →
      ∃ p ∈ shellIoc N, Nat.Prime p) := by
  dsimp only; set S : Finset ℕ := (Finset.Icc 2 E.p_next).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hterm : ∀ N : ℕ, ∑ x ∈ shellIoc N, waveResidualWeight S x = ∑ s ∈ S.powerset, (-1 : ℚ) ^ s.card * centeredShellDiscrepancy N (∏ p ∈ s, p) := fun N => by
    rw [(waveResidualSum_eq_centered_powerset S hS N).2]; exact Finset.sum_congr rfl fun s _ => by unfold centeredShellDiscrepancy; rw [Nat.cast_prod, sq N, ← shellTop_eq_pow_sub]
  have hcomm : ∑ N ∈ Finset.Ico E.p_next E.p_after, ∑ x ∈ shellIoc N, waveResidualWeight S x = ∑ s ∈ S.powerset, (-1 : ℚ) ^ s.card * ∑ N ∈ Finset.Ico E.p_next E.p_after, centeredShellDiscrepancy N (∏ p ∈ s, p) := by
    rw [Finset.sum_congr rfl fun N _ => hterm N, Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
  have hbound : |∑ N ∈ Finset.Ico E.p_next E.p_after, ∑ x ∈ shellIoc N, waveResidualWeight S x| ≤ 2 * ((2 : ℚ) ^ S.card - 1) := by
    rw [hcomm]
    have hle : ∑ s ∈ S.powerset, |(-1 : ℚ) ^ s.card * ∑ N ∈ Finset.Ico E.p_next E.p_after, centeredShellDiscrepancy N (∏ p ∈ s, p)| ≤
        ∑ s ∈ S.powerset, (if s = ∅ then (0 : ℚ) else (2 : ℚ)) := Finset.sum_le_sum fun s hs => by
      by_cases hs0 : s = ∅
      · subst hs0; simp only [centeredShellDiscrepancy, Finset.prod_empty, Finset.card_empty, pow_zero, one_mul, Nat.mod_one, Nat.cast_zero, zero_div, sub_self, Finset.sum_const_zero, abs_zero, ite_true, le_rfl]
      · rw [ite_eq_right hs0, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact le_of_lt (perfectFrame_owner_discrepancy_telescope_bound (le_of_lt E.h_lt) (squarefree_prod_of_primes fun p hp => hS p (Finset.mem_powerset.mp hs hp))).2
    have hconst : ∑ s ∈ S.powerset, (if s = ∅ then (0 : ℚ) else (2 : ℚ)) = 2 * ((2 : ℚ) ^ S.card - 1) := by
      rw [← Finset.sum_erase_add S.powerset (fun s => if s = ∅ then (0 : ℚ) else (2 : ℚ)) (Finset.mem_powerset.mpr (Finset.empty_subset S))]
      simp only [↓reduceIte, add_zero]; rw [Finset.sum_congr rfl (fun s hs => ite_eq_right (Finset.ne_of_mem_erase hs)), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset S)), Finset.card_powerset, nsmul_eq_mul, Nat.cast_sub (Nat.one_le_pow S.card 2 (by norm_num))]; push_cast; ring
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hle.trans_eq hconst)
  refine ⟨fun N hN => ?_, hcomm, hbound, fun _ _ hN1 hm => prime_of_species_margin hN1 hm⟩
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hN; have hpf := pnPlusOne_perfect_frame_frozen_owner_alphabet E hlo hhi
  refine ⟨hpf.1, hpf.2, fun x hx T => (legendre_open_shell_two_N_tiles_partition N).2.2.2.2.2 x ?_ T⟩
  change x ∈ Finset.Ioc (N * N) (shellTop N) at hx; rw [Finset.mem_Ioc, shellTop_eq_sq_add_two_mul, ← sq] at hx
  exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hx.1, hx.2⟩

-- SECTION 3: FINITE-ALPHABET SET-PULLBACK CONSERVATION & `#013` CARRIER CONSERVATION

/-- Count of elements in finite window `U` clearing every divisor in `P`. -/
def windowClearCount (P U : Finset ℕ) : ℕ := (U.filter (fun x => ∀ p ∈ P, ¬ p ∣ x)).card
/-- Disjoint first-owner slice `H_d` on finite window `U` for new alphabet `D_new` relative to base `P₁`. -/
def firstOwnerSlice (P₁ D_new : Finset ℕ) (d : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter (fun x => (∀ p ∈ P₁, ¬ p ∣ x) ∧ d ∣ x ∧ ∀ q ∈ D_new, q < d → ¬ q ∣ x)
private theorem div_mem_pullback_filter {P₁ D_new : Finset ℕ} {d a b x : ℕ} (hd_pos : 0 < d)
    (hx : x ∈ firstOwnerSlice P₁ D_new d (Finset.Ioc a b)) :
    x / d ∈ (Finset.Ioc (a / d) (b / d)).filter (fun u => ∀ p ∈ P₁ ∪ D_new.filter (· < d), ¬ p ∣ u) := by
  obtain ⟨hxIoc, hP, hdvd, hlt⟩ := Finset.mem_filter.mp hx; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hxIoc
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
    ⟨(Nat.div_lt_iff_lt_mul hd_pos).mpr ((Nat.div_mul_cancel hdvd).symm ▸ hlo), Nat.div_le_div_right hhi⟩,
    fun p hp hpu => (Finset.mem_union.mp hp).elim (fun hp₁ => hP p hp₁ (dvd_trans hpu ⟨d, (Nat.div_mul_cancel hdvd).symm⟩))
      (fun hpD => hlt p (Finset.mem_filter.mp hpD).1 (Finset.mem_filter.mp hpD).2 (dvd_trans hpu ⟨d, (Nat.div_mul_cancel hdvd).symm⟩))⟩

/-- **Finite-Alphabet Set-Pullback Partition & Conservation (`R35-POS-W3-06`):** `r_{W_1} - ∑ H_d = r_{W_2}`. -/
theorem finite_alphabet_pullback_partition_and_conservation (P₁ D_new U : Finset ℕ) :
    (D_new : Set ℕ).PairwiseDisjoint (fun d => firstOwnerSlice P₁ D_new d U) ∧
    Disjoint (U.filter (fun x => ∀ p ∈ P₁ ∪ D_new, ¬ p ∣ x)) (D_new.biUnion (fun d => firstOwnerSlice P₁ D_new d U)) ∧
    U.filter (fun x => ∀ p ∈ P₁, ¬ p ∣ x) =
      U.filter (fun x => ∀ p ∈ P₁ ∪ D_new, ¬ p ∣ x) ∪ D_new.biUnion (fun d => firstOwnerSlice P₁ D_new d U) ∧
    windowClearCount P₁ U = windowClearCount (P₁ ∪ D_new) U + ∑ d ∈ D_new, (firstOwnerSlice P₁ D_new d U).card ∧
    (windowClearCount P₁ U : ℤ) - ∑ d ∈ D_new, ((firstOwnerSlice P₁ D_new d U).card : ℤ) = (windowClearCount (P₁ ∪ D_new) U : ℤ) := by
  have hpair : (D_new : Set ℕ).PairwiseDisjoint (fun d => firstOwnerSlice P₁ D_new d U) := fun d₁ hd₁ d₂ hd₂ hne =>
    Finset.disjoint_left.mpr fun x hx₁ hx₂ => (lt_or_gt_of_ne hne).elim
      (fun hlt => (Finset.mem_filter.mp hx₂).2.2.2 d₁ hd₁ hlt (Finset.mem_filter.mp hx₁).2.2.1)
      (fun hgt => (Finset.mem_filter.mp hx₁).2.2.2 d₂ hd₂ hgt (Finset.mem_filter.mp hx₂).2.2.1)
  have hdisj : Disjoint (U.filter (fun x => ∀ p ∈ P₁ ∪ D_new, ¬ p ∣ x)) (D_new.biUnion (fun d => firstOwnerSlice P₁ D_new d U)) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ => let ⟨d, hd, hxd⟩ := Finset.mem_biUnion.mp hx₂
      (Finset.mem_filter.mp hx₁).2 d (Finset.mem_union_right _ hd) (Finset.mem_filter.mp hxd).2.2.1
  have hunion : U.filter (fun x => ∀ p ∈ P₁, ¬ p ∣ x) =
      U.filter (fun x => ∀ p ∈ P₁ ∪ D_new, ¬ p ∣ x) ∪ D_new.biUnion (fun d => firstOwnerSlice P₁ D_new d U) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, firstOwnerSlice]
    refine ⟨?_, fun h => h.elim (fun ⟨hxU, hP⟩ => ⟨hxU, fun p hp => hP p (Or.inl hp)⟩) (fun ⟨_, _, hxU, hP₁, _⟩ => ⟨hxU, hP₁⟩)⟩
    rintro ⟨hxU, hP₁⟩
    by_cases hD : ∀ q ∈ D_new, ¬ q ∣ x
    · exact Or.inl ⟨hxU, fun p hp => hp.elim (hP₁ p) (hD p)⟩
    · right; have hne : (D_new.filter (fun q => q ∣ x)).Nonempty :=
        Finset.filter_nonempty_iff.mpr (by by_contra hn; exact hD fun q hq hqd => hn ⟨q, hq, hqd⟩)
      set d := (D_new.filter (fun q => q ∣ x)).min' hne; have hdm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      exact ⟨d, hdm.1, hxU, hP₁, hdm.2, fun q hq hqd hdv => not_le_of_gt hqd (Finset.min'_le _ q (Finset.mem_filter.mpr ⟨hq, hdv⟩))⟩
  have hcard : windowClearCount P₁ U = windowClearCount (P₁ ∪ D_new) U + ∑ d ∈ D_new, (firstOwnerSlice P₁ D_new d U).card := by
    unfold windowClearCount; rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
  exact ⟨hpair, hdisj, hunion, hcard, by rw [hcard]; push_cast; ring⟩

/-- **Shell Pullback Conservation (`r_{W_1} - ∑_{d ∈ (B_1, B_2]} H_d = r_{W_2}`):** on `shellIoc N`. -/
theorem shellIoc_pullback_conservation_sub (B₁ B₂ N : ℕ) :
    let P₁ := (Finset.Icc 2 B₁).filter Nat.Prime; let D_new := (Finset.Ioc B₁ B₂).filter Nat.Prime
    sieveCoprimeCount P₁ (N * N) (shellTop N) - ∑ d ∈ D_new, (firstOwnerSlice P₁ D_new d (shellIoc N)).card =
      sieveCoprimeCount (P₁ ∪ D_new) (N * N) (shellTop N) ∧
    (sieveCoprimeCount P₁ (N * N) (shellTop N) : ℤ) - ∑ d ∈ D_new, ((firstOwnerSlice P₁ D_new d (shellIoc N)).card : ℤ) =
      (sieveCoprimeCount (P₁ ∪ D_new) (N * N) (shellTop N) : ℤ) := by
  dsimp only; set P₁ := (Finset.Icc 2 B₁).filter Nat.Prime; set D_new := (Finset.Ioc B₁ B₂).filter Nat.Prime
  have hcons := finite_alphabet_pullback_partition_and_conservation P₁ D_new (shellIoc N)
  rw [show windowClearCount P₁ (shellIoc N) = sieveCoprimeCount P₁ (N * N) (shellTop N) from rfl,
    show windowClearCount (P₁ ∪ D_new) (shellIoc N) = sieveCoprimeCount (P₁ ∪ D_new) (N * N) (shellTop N) from rfl] at hcons
  exact ⟨by rw [hcons.2.2.2.1, Nat.add_sub_cancel], hcons.2.2.2.2⟩

/-- **Zero-Allocation `(a/d, b/d]` Pullback Bijection:** reduces `H_d` on `(a, b]` to `sieveCoprimeCount` on `(a/d, b/d]`. -/
theorem firstOwnerSlice_Ioc_pullback_bijection {P₁ D_new : Finset ℕ}
    (hP₁ : ∀ p ∈ P₁, Nat.Prime p) (hD : ∀ q ∈ D_new, Nat.Prime q) (hDisj : Disjoint P₁ D_new) {d a b : ℕ} (hd : d ∈ D_new) :
    (firstOwnerSlice P₁ D_new d (Finset.Ioc a b)).card = sieveCoprimeCount (P₁ ∪ D_new.filter (· < d)) (a / d) (b / d) := by
  have hd_pr : Nat.Prime d := hD d hd
  have hcop : ∀ p ∈ P₁ ∪ D_new.filter (· < d), Nat.Coprime p d := fun p hp => (Finset.mem_union.mp hp).elim
    (fun hp₁ => (Nat.coprime_primes (hP₁ p hp₁) hd_pr).mpr fun e => Finset.disjoint_left.mp hDisj hp₁ (e ▸ hd))
    (fun hpD => (Nat.coprime_primes (hD p (Finset.mem_filter.mp hpD).1) hd_pr).mpr (Nat.ne_of_lt (Finset.mem_filter.mp hpD).2))
  unfold firstOwnerSlice sieveCoprimeCount
  refine Finset.card_bij (fun x _ => x / d) (fun _ hx => div_mem_pullback_filter hd_pr.pos hx)
    (fun _ hx₁ _ hx₂ e => by rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hx₁).2.2.1, e, Nat.div_mul_cancel (Finset.mem_filter.mp hx₂).2.2.1])
    (fun u hu => ?_)
  obtain ⟨huIoc, hclear⟩ := Finset.mem_filter.mp hu; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp huIoc
  have hclr : ∀ p ∈ P₁ ∪ D_new.filter (· < d), ¬ p ∣ u * d := fun p hp hpd => hclear p hp ((hcop p hp).dvd_of_dvd_mul_right hpd)
  exact ⟨u * d, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd_pr.pos).mp hlo, (Nat.le_div_iff_mul_le hd_pr.pos).mp hhi⟩,
    fun p hp => hclr p (Finset.mem_union_left _ hp), dvd_mul_left d u,
    fun q hq hlt => hclr q (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hlt⟩))⟩, Nat.mul_div_cancel u hd_pr.pos⟩

/-- **`#013` `(t_wave, r_slot, u_cof, rem)` Carrier Conservation:** exact WaveShear witness & cofactor shift on `H_d`. -/
theorem pullback_waveShear_carrier_conservation {P₁ D_new : Finset ℕ} (hD : ∀ q ∈ D_new, Nat.Prime q) {A d a b x : ℕ}
    (hA : 1 ≤ A) (hd : d ∈ D_new) (hx : x ∈ firstOwnerSlice P₁ D_new d (Finset.Ioc a b)) :
    ∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = d ∧ W.cardinal = x ∧ W.isZeroFiberHit ∧ W.rem = 0 ∧
      A * W.t_wave + W.r_slot = d * W.u_cof ∧
      W.u_cof ∈ (Finset.Ioc (a / d) (b / d)).filter (fun u => ∀ p ∈ P₁ ∪ D_new.filter (· < d), ¬ p ∣ u) ∧
      (∀ k : ℕ, (x + k * (d * A)) / A = W.t_wave + d * k ∧ (x + k * (d * A)) % A = W.r_slot ∧
        (x + k * (d * A)) / d = W.u_cof + k * A ∧ (x + k * (d * A)) % d = 0) := by
  have hd_pr : Nat.Prime d := hD d hd
  obtain ⟨W, hWA, hWd, hcard, hqr⟩ := mkWaveShearQuotientWitness A hA d hd_pr.pos x
  have hzero : W.isZeroFiberHit := (zeroFiberHit_iff_dvd W).mpr (hcard ▸ hWd ▸ (Finset.mem_filter.mp hx).2.2.1)
  have hu_eq : W.u_cof = x / d := (Prod.ext_iff.mp hqr).1
  refine ⟨W, hWA, hWd, hcard, hzero, hzero.1, by rw [← hWA, ← hWd, W.h_grid_eq, hzero.1, add_zero], hu_eq ▸ div_mem_pullback_filter hd_pr.pos hx, fun k => ?_⟩
  have hA_rew : x + k * (d * A) = W.r_slot + (W.t_wave + d * k) * A := by rw [← hcard]; unfold WaveShearQuotientWitness.cardinal; rw [hWA]; ring
  have hd_rew : x + k * (d * A) = (W.u_cof + k * A) * d := by rw [← hcard, hzero.2, hWd]; ring
  exact ⟨by rw [hA_rew, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt (hWA ▸ W.hr_lt), zero_add], by rw [hA_rew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hWA ▸ W.hr_lt)],
    by rw [hd_rew, Nat.mul_div_cancel _ hd_pr.pos], by rw [hd_rew, Nat.mul_mod_left]⟩

-- SECTION 4: `V3-LEG-01` EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact `V3-LEG-01` bundle for Pillar 17 (`def`, not `abbrev`). -/
def LegendreDivisiblePerfectFramePullbackBundle : Prop :=
  (∀ (S : Finset ℕ) (_hS : ∀ p ∈ S, Nat.Prime p) (W N : ℕ), (∀ p ∈ S, p ∣ W) → W ∣ N → ∑ x ∈ shellIoc N, waveResidualWeight S x = 0) ∧
  (¬ (2310 ∣ 720) ∧ (1 : ℚ) < |∑ x ∈ shellIoc 720, waveResidualWeight {2, 3, 5, 7, 11} x|) ∧
  (∀ E : PnPlusOneEvolutionStep, |∑ N ∈ Finset.Ico E.p_next E.p_after, ∑ x ∈ shellIoc N, waveResidualWeight ((Finset.Icc 2 E.p_next).filter Nat.Prime) x| ≤
      2 * ((2 : ℚ) ^ ((Finset.Icc 2 E.p_next).filter Nat.Prime).card - 1)) ∧
  (∀ B₁ B₂ N : ℕ, let P₁ := (Finset.Icc 2 B₁).filter Nat.Prime; let D_new := (Finset.Ioc B₁ B₂).filter Nat.Prime
      sieveCoprimeCount P₁ (N * N) (shellTop N) - ∑ d ∈ D_new, (firstOwnerSlice P₁ D_new d (shellIoc N)).card =
        sieveCoprimeCount (P₁ ∪ D_new) (N * N) (shellTop N))

/-- Unconditional proof of `LegendreDivisiblePerfectFramePullbackBundle`. -/
theorem legendreDivisiblePerfectFramePullbackBundle_holds : LegendreDivisiblePerfectFramePullbackBundle :=
  ⟨fun S hS _W _N hW hWN => (divisible_anchor_waveResidualSum_eq_zero S hS hW).2.1 hWN,
   ⟨nondivisible_anchor_counterexample_720_2310.2.1, nondivisible_anchor_counterexample_720_2310.2.2.2.2.2.2⟩,
   fun E => (perfectFrame_frozen_alphabet_conservation_and_telescope E).2.2.1,
   fun B₁ B₂ N => (shellIoc_pullback_conservation_sub B₁ B₂ N).1⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDivisibleAnchorAndPerfectFramePullbackBridge
