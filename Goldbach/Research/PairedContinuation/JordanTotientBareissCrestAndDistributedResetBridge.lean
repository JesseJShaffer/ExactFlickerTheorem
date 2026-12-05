module

public import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
public import Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
public import Goldbach.Research.PairedContinuation.LegendreDivisibleAnchorAndPerfectFramePullbackBridge
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.JordanTotientBareissCrestAndDistributedResetBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge (crest30)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge (crest_stationary_variation)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDivisibleAnchorAndPerfectFramePullbackBridge
  (waveResidualWeight divisible_anchor_waveResidualSum_eq_zero)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)

@[expose] public section

/-!
# `26-M3c` — Jordan-Totient `J_2`, Bareiss Pivot Invariance & Distributed Primorial Reset Bridge (`V3.1-LEG-01`)
Pure discrete `ℕ / ℤ / ℚ` constructive bridge (`LAW-4` & `LAW-5` clean):
`J_2(f)` divisor-Gram diagonalization, fraction-free Bareiss `3×3`/`2×2` pivot invariance, divisible-anchor
`{U/d}` cancellation, Saito's distributed primorial reset (`reset.md`), and Period-`30` `L^2` optimality (`77/150 < 8/15`).
-/

-- SECTION 1: JORDAN-TOTIENT `J_2(f)` DIVISOR-GRAM DIAGONALIZATION & NONNEGATIVE CREST ENERGY

/-- Pure-discrete Möbius function `μ(n)` over `ℕ`/`ℤ` (`LAW-4` self-contained). -/
def mobiusZ (n : ℕ) : ℤ :=
  if n ≠ 0 ∧ ∏ p ∈ n.primeFactors, p = n then (-1 : ℤ) ^ n.primeFactors.card else 0
/-- Second Jordan totient `J_2(n) = ∑_{d ∣ n} μ(n / d) d^2`. -/
def jordanTotient2 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, mobiusZ (n / d) * ((d : ℤ) ^ 2)
/-- Upper divisor tail sum `z_f = ∑_{f ∣ d, d ∣ W} x_d`. -/
def divisorTailSum (W : ℕ) (x : ℕ → ℚ) (f : ℕ) : ℚ := ∑ d ∈ W.divisors, if f ∣ d then x d else 0

private theorem mobiusZ_one : mobiusZ 1 = 1 := by simp [mobiusZ]
private theorem mobiusZ_prime {p : ℕ} (hp : Nat.Prime p) : mobiusZ p = -1 := by simp [mobiusZ, hp.ne_zero, hp.primeFactors]

private theorem mobiusZ_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) : mobiusZ (a * b) = mobiusZ a * mobiusZ b := by
  by_cases ha : a = 0; · subst ha; simp [mobiusZ]
  by_cases hb : b = 0; · subst hb; simp [mobiusZ]
  have hdisj := hab.disjoint_primeFactors; have ha0 := Nat.pos_of_ne_zero ha; have hb0 := Nat.pos_of_ne_zero hb
  have hprod : ∏ p ∈ (a * b).primeFactors, p = (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := by rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
  have hle_a := Nat.le_of_dvd ha0 (Nat.prod_primeFactors_dvd a); have hle_b := Nat.le_of_dvd hb0 (Nat.prod_primeFactors_dvd b)
  have hiff : (∏ p ∈ (a * b).primeFactors, p = a * b) ↔ (∏ p ∈ a.primeFactors, p = a ∧ ∏ p ∈ b.primeFactors, p = b) := by
    rw [hprod]; refine ⟨fun h => ⟨le_antisymm hle_a (le_of_not_gt fun hlt => ne_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle_b) (Nat.mul_lt_mul_of_pos_right hlt hb0)) h),
      le_antisymm hle_b (le_of_not_gt fun hlt => ne_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hle_a) (Nat.mul_lt_mul_of_pos_left hlt ha0)) h)⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  simp only [mobiusZ, ha, hb, mul_ne_zero ha hb, ne_eq, not_false_eq_true, true_and, hiff]
  by_cases hsa : ∏ p ∈ a.primeFactors, p = a <;> by_cases hsb : ∏ p ∈ b.primeFactors, p = b
  · simp only [hsa, hsb, and_self, ↓reduceIte, Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hdisj, pow_add]
  · simp [hsa, hsb]
  · simp [hsa, hsb]
  · simp [hsa, hsb]
private theorem primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : (∏ p ∈ s, p) ≠ 0 ∧ (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
    have hp_pr := hs p (Finset.mem_insert_self p t); obtain ⟨ht0, htpf⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]; exact ⟨mul_ne_zero hp_pr.ne_zero ht0, by rw [Nat.primeFactors_mul hp_pr.ne_zero ht0, hp_pr.primeFactors, htpf, Finset.singleton_union]⟩
private theorem sum_divisors_mobiusZ {n : ℕ} (hn : 1 ≤ n) : ∑ d ∈ n.divisors, mobiusZ d = if n = 1 then 1 else 0 := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hps : ∀ S : Finset ℕ, ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card = if S = ∅ then 1 else 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha _ =>
      rw [Finset.powerset_insert, Finset.sum_union, ite_eq_right (Finset.insert_ne_empty a t)]
      · rw [Finset.sum_image (fun s₁ hs₁ s₂ hs₂ h => by have he := congrArg (fun u => u.erase a) h; rwa [Finset.erase_insert (fun hm => ha (Finset.mem_powerset.mp hs₁ hm)), Finset.erase_insert (fun hm => ha (Finset.mem_powerset.mp hs₂ hm))] at he)]
        have hterm : ∑ s ∈ t.powerset, (-1 : ℤ) ^ (insert a s).card = - ∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s hs => by rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_powerset.mp hs hm)), pow_succ]; ring
        rw [hterm]; ring
      · rw [Finset.disjoint_left]; intro _ hs1 hs2; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs2; exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a u))
  have hfilt : ∑ d ∈ n.divisors, mobiusZ d = ∑ d ∈ n.divisors.filter (fun d => ∏ p ∈ d.primeFactors, p = d), (-1 : ℤ) ^ d.primeFactors.card := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun d hd => by simp [mobiusZ, Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)]
  have hbij : ∑ d ∈ n.divisors.filter (fun d => ∏ p ∈ d.primeFactors, p = d), (-1 : ℤ) ^ d.primeFactors.card = ∑ s ∈ n.primeFactors.powerset, (-1 : ℤ) ^ s.card :=
    (Finset.sum_bij (fun s _ => ∏ p ∈ s, p)
      (fun s hs => Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs)) (Nat.prod_primeFactors_dvd n), hn0⟩,
        by rw [(primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)).2]⟩)
      (fun s₁ hs₁ s₂ hs₂ h => by rw [← (primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₁ hp)).2, h, (primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₂ hp)).2])
      (fun d hd => ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn0), (Finset.mem_filter.mp hd).2⟩)
      (fun s hs => by rw [(primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)).2])).symm
  rw [hfilt, hbij, hps]; by_cases h1 : n = 1
  · subst h1; simp
  · rw [ite_eq_right h1, ite_eq_right (fun he => h1 ((Nat.primeFactors_eq_empty.mp he).resolve_left hn0))]
private theorem mobiusZ_inversion_on {R : Type*} [CommRing R] {W : ℕ} (hW : 1 ≤ W) (b c : ℕ → R) :
    (∀ g ∈ W.divisors, c g = ∑ d ∈ g.divisors, b d) ↔ (∀ d ∈ W.divisors, b d = ∑ e ∈ d.divisors, (mobiusZ (d / e) : R) * c e) := by
  have hcast : ∀ m : ℕ, 1 ≤ m → ∑ q ∈ m.divisors, (mobiusZ q : R) = if m = 1 then 1 else 0 := fun m hm => by
    have h := congrArg (Int.cast (R := R)) (sum_divisors_mobiusZ hm); simp only [Int.cast_sum] at h; rw [h]; split_ifs <;> simp
  have htail : ∀ (m k : ℕ), 1 ≤ m → k ∈ m.divisors → ∑ q ∈ (m / k).divisors, (mobiusZ q : R) = if k = m then 1 else 0 := fun m k hm hk => by
    have hkm := Nat.dvd_of_mem_divisors hk; rw [hcast (m / k) (Nat.div_pos (Nat.le_of_dvd hm hkm) (Nat.pos_of_mem_divisors hk))]
    by_cases he : k = m; · subst he; simp [Nat.div_self hm]
    · simp [he, show m / k ≠ 1 from fun h1 => he (by rw [← Nat.mul_div_cancel' hkm, h1, mul_one])]
  have hswap : ∀ (m : ℕ) (hm : 1 ≤ m) (f : ℕ → R),
      ∑ u ∈ m.divisors, ∑ v ∈ u.divisors, (mobiusZ (m / u) : R) * f v = f m ∧
      ∑ u ∈ m.divisors, ∑ v ∈ u.divisors, (mobiusZ (u / v) : R) * f v = f m := fun m hm f => by
    have hred : ∀ (F : ℕ → ℕ → R), (∀ k ∈ m.divisors, ∑ u ∈ m.divisors.filter (k ∣ ·), F u k = if k = m then 1 else 0) →
        ∑ u ∈ m.divisors, ∑ v ∈ u.divisors, F u v * f v = f m := fun F hF => by
      have heq : ∑ u ∈ m.divisors, ∑ v ∈ u.divisors, F u v * f v = ∑ u ∈ m.divisors, ∑ v ∈ m.divisors, if v ∣ u then F u v * f v else 0 :=
        Finset.sum_congr rfl fun u hu => by rw [← Finset.sum_filter]; congr 1; ext v; simp only [Finset.mem_filter, Nat.mem_divisors]; exact ⟨fun ⟨hvu, _⟩ => ⟨⟨dvd_trans hvu (Nat.dvd_of_mem_divisors hu), Nat.ne_of_gt hm⟩, hvu⟩, fun ⟨_, hvu⟩ => ⟨hvu, Nat.ne_of_gt (Nat.pos_of_mem_divisors hu)⟩⟩
      rw [heq, Finset.sum_comm, Finset.sum_congr rfl fun v hv => by rw [← Finset.sum_filter, ← Finset.sum_mul, hF v hv, ite_mul, one_mul, zero_mul],
        Finset.sum_ite_eq' m.divisors m, ite_eq_left (Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hm⟩)]
    refine ⟨hred (fun u _ => (mobiusZ (m / u) : R)) fun k hk => ?_, hred (fun u v => (mobiusZ (u / v) : R)) fun k hk => ?_⟩
    · have hkm := Nat.dvd_of_mem_divisors hk; have hmk_pos : 1 ≤ m / k := Nat.div_pos (Nat.le_of_dvd hm hkm) (Nat.pos_of_mem_divisors hk)
      rw [← htail m k hm hk]
      refine Finset.sum_bij (fun u _ => m / u) (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ h => ?_) (fun q hq => ?_) (fun _ _ => rfl)
      · obtain ⟨hum, hku⟩ := Finset.mem_filter.mp hu; obtain ⟨r, hr⟩ := hku
        exact Nat.mem_divisors.mpr ⟨⟨r, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hk)
          (by rw [Nat.mul_div_cancel' hkm, mul_comm (m / u) r, ← mul_assoc, ← hr, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hum)])⟩, Nat.ne_of_gt hmk_pos⟩
      · have h1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu₁).1; have h2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu₂).1
        exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hm h1) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hu₁).1)) (by rw [Nat.div_mul_cancel h1, h, Nat.div_mul_cancel h2])
      · have hqd : q ∣ m := dvd_trans (Nat.dvd_of_mem_divisors hq) (Nat.div_dvd_of_dvd hkm); obtain ⟨r, hr⟩ := Nat.dvd_of_mem_divisors hq
        exact ⟨m / q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hqd, Nat.ne_of_gt hm⟩, ⟨r, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hq) (by rw [Nat.mul_div_cancel' hqd, ← mul_assoc, mul_comm q k, mul_assoc, ← hr, Nat.mul_div_cancel' hkm])⟩⟩, Nat.div_div_self hqd (Nat.ne_of_gt hm)⟩
    · have hkm := Nat.dvd_of_mem_divisors hk; have hk_pos := Nat.pos_of_mem_divisors hk; have hmk_pos : 1 ≤ m / k := Nat.div_pos (Nat.le_of_dvd hm hkm) hk_pos
      rw [← htail m k hm hk]; exact Finset.sum_bij (fun u _ => u / k)
        (fun u hu => Nat.mem_divisors.mpr ⟨(Nat.div_dvd_iff_dvd_mul (Finset.mem_filter.mp hu).2 hk_pos).mpr (by rw [Nat.mul_div_cancel' hkm]; exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu).1), Nat.ne_of_gt hmk_pos⟩)
        (fun u₁ hu₁ u₂ hu₂ h => by rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2, h, Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2])
        (fun q hq => ⟨k * q, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [← Nat.mul_div_cancel' hkm]; exact mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hq), Nat.ne_of_gt hm⟩, dvd_mul_right k q⟩, Nat.mul_div_right q hk_pos⟩) (fun _ _ => rfl)
  exact ⟨fun hc d hd => by rw [← (hswap d (Nat.pos_of_mem_divisors hd) b).1]; exact Finset.sum_congr rfl fun e he => by rw [hc e (Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors he) (Nat.dvd_of_mem_divisors hd), Nat.ne_of_gt hW⟩), Finset.mul_sum],
    fun hb g hg => by rw [← (hswap g (Nat.pos_of_mem_divisors hg) c).2]; exact (Finset.sum_congr rfl fun d hd => hb d (Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hg), Nat.ne_of_gt hW⟩)).symm⟩

private theorem jordanTotient2_one : jordanTotient2 1 = 1 := by simp [jordanTotient2, mobiusZ_one]
private theorem jordanTotient2_prime {p : ℕ} (hp : Nat.Prime p) : jordanTotient2 p = (p : ℤ) ^ 2 - 1 := by
  unfold jordanTotient2; rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos, mobiusZ_prime hp, mobiusZ_one]; ring

/-- **Möbius Sum of `J_2` (`V3.1-LEG-01`):** `∑_{f ∣ n} J_2(f) = n^2` for all `n ≥ 1`. -/
theorem sum_divisors_jordanTotient2 (n : ℕ) (hn : 1 ≤ n) : ∑ f ∈ n.divisors, jordanTotient2 f = (n : ℤ) ^ 2 :=
  (((mobiusZ_inversion_on (R := ℤ) hn jordanTotient2 (fun m => (m : ℤ) ^ 2)).mpr
    fun _ _ => by unfold jordanTotient2; simp only [Int.cast_id]) n (Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hn⟩)).symm

/-- **Coprime Multiplicativity of `J_2`:** `J_2(a b) = J_2(a) J_2(b)` whenever `Nat.Coprime a b`. -/
theorem jordanTotient2_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    jordanTotient2 (a * b) = jordanTotient2 a * jordanTotient2 b := by
  by_cases ha : a = 0; · subst ha; simp [jordanTotient2]
  by_cases hb : b = 0; · subst hb; simp [jordanTotient2]
  unfold jordanTotient2; rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => p.1 * p.2)
    (fun p hp => Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hp).1) (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hp).2), mul_ne_zero ha hb⟩)
    (fun p₁ hp₁ p₂ hp₂ h => by
      obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp hp₁; obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hp₂
      have he1 : p₁.1 = p₂.1 := Nat.dvd_antisymm
        ((hab.coprime_dvd_left (Nat.dvd_of_mem_divisors h1a) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors h2b)).dvd_of_dvd_mul_right (h ▸ dvd_mul_right p₁.1 p₁.2))
        ((hab.coprime_dvd_left (Nat.dvd_of_mem_divisors h2a) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors h1b)).dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right p₂.1 p₂.2))
      exact Prod.ext he1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors h1a) (he1 ▸ h)))
    (fun d hd => by
      have hdab := Nat.dvd_of_mem_divisors hd; have hgpos : 0 < Nat.gcd d a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
      have hdiv_ab : d / Nat.gcd d a ∣ (a / Nat.gcd d a) * b :=
        (mul_dvd_mul_iff_left (Nat.ne_of_gt hgpos)).mp (by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a), ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]; exact hdab)
      have h1 : d / Nat.gcd d a ∣ b := (Nat.coprime_div_gcd_div_gcd hgpos).dvd_of_dvd_mul_left hdiv_ab
      have hgd : Nat.gcd d a * Nat.gcd d b = d := Nat.dvd_antisymm
        (((hab.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b))
        (by simpa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)] using mul_dvd_mul_left (Nat.gcd d a) (Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)) h1))
      exact ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩, hgd⟩)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp; have hd1 := Nat.dvd_of_mem_divisors h1; have hd2 := Nat.dvd_of_mem_divisors h2
      have hdiv : a * b / (p.1 * p.2) = (a / p.1) * (b / p.2) := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pos_of_mem_divisors h1) (Nat.pos_of_mem_divisors h2))
        (by rw [Nat.mul_div_cancel' (mul_dvd_mul hd1 hd2), show p.1 * p.2 * (a / p.1 * (b / p.2)) = (p.1 * (a / p.1)) * (p.2 * (b / p.2)) by ring, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2])
      rw [hdiv, mobiusZ_mul_of_coprime ((hab.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2))]; push_cast; ring)).symm

/-- **Squarefree Euler Product & Strict Positivity of `J_2`:** `J_2(n) = ∏_{p ∣ n} (p^2 - 1) > 0`. -/
theorem jordanTotient2_eq_prod_prime_sq_sub_one {n : ℕ} (hn : Squarefree n) :
    jordanTotient2 n = ∏ p ∈ n.primeFactors, ((p : ℤ) ^ 2 - 1) ∧ 0 < jordanTotient2 n := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → jordanTotient2 (∏ p ∈ s, p) = ∏ p ∈ s, ((p : ℤ) ^ 2 - 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp [jordanTotient2_one]
    | insert p s hp ih =>
      intro hs; have hp_pr := hs p (Finset.mem_insert_self p s); have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop := Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr fun e => hp (e ▸ hq)
      rw [Finset.prod_insert hp, Finset.prod_insert hp, jordanTotient2_mul_of_coprime hcop, jordanTotient2_prime hp_pr, ih hs_pr]
  have heq : jordanTotient2 n = ∏ p ∈ n.primeFactors, ((p : ℤ) ^ 2 - 1) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]; exact hprod n.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  exact ⟨heq, heq ▸ Finset.prod_pos fun p hp => by have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le); nlinarith⟩

/-- **Divisor-Pair `gcd^2 - 1` Jordan Expansion:** exact sum over `f > 1` dividing `gcd d e`. -/
theorem gcd_sq_sub_one_eq_sum_jordanTotient2 {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ((Nat.gcd d e : ℤ) ^ 2 - 1) = ∑ f ∈ (Nat.gcd d e).divisors.erase 1, jordanTotient2 f ∧
    ∀ W : ℕ, 1 ≤ W → d ∣ W → e ∣ W →
      ((Nat.gcd d e : ℤ) ^ 2 - 1) = ∑ f ∈ W.divisors.erase 1, if f ∣ d ∧ f ∣ e then jordanTotient2 f else 0 := by
  have hgcd_pos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_right d (Nat.lt_of_lt_of_le Nat.zero_lt_one he)
  have hsum := sum_divisors_jordanTotient2 (Nat.gcd d e) hgcd_pos
  rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hgcd_pos⟩), jordanTotient2_one] at hsum
  have hbase : ((Nat.gcd d e : ℤ) ^ 2 - 1) = ∑ f ∈ (Nat.gcd d e).divisors.erase 1, jordanTotient2 f := by linarith
  refine ⟨hbase, fun W hW hdW _ => ?_⟩
  rw [hbase, ← Finset.sum_filter]; congr 1; ext f; simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨hf1, hfg, _⟩ => ⟨⟨hf1, dvd_trans (dvd_trans hfg (Nat.gcd_dvd_left d e)) hdW, Nat.ne_of_gt hW⟩, dvd_trans hfg (Nat.gcd_dvd_left d e), dvd_trans hfg (Nat.gcd_dvd_right d e)⟩,
    fun ⟨⟨hf1, _, _⟩, hfd, hfe⟩ => ⟨hf1, Nat.dvd_gcd hfd hfe, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left e (Nat.lt_of_lt_of_le Nat.zero_lt_one hd))⟩⟩

/-- **Jordan-Totient Divisor-Gram Diagonalization & Nonnegative Crest Energy (`V3.1-LEG-01`):** -/
theorem divisor_gram_jordanTotient2_diagonal_nonneg {W : ℕ} (hW1 : 1 ≤ W) (hWsq : Squarefree W) (x : ℕ → ℚ) :
    (∑ d ∈ W.divisors, ∑ e ∈ W.divisors, x d * x e * ((Nat.gcd d e : ℚ) ^ 2 - 1)) =
      ∑ f ∈ W.divisors.erase 1, (jordanTotient2 f : ℚ) * (divisorTailSum W x f) ^ 2 ∧
    0 ≤ ∑ f ∈ W.divisors.erase 1, (jordanTotient2 f : ℚ) * (divisorTailSum W x f) ^ 2 := by
  have hterm : ∀ d ∈ W.divisors, ∀ e ∈ W.divisors, x d * x e * ((Nat.gcd d e : ℚ) ^ 2 - 1) =
      ∑ f ∈ W.divisors.erase 1, (jordanTotient2 f : ℚ) * ((if f ∣ d then x d else 0) * (if f ∣ e then x e else 0)) := fun d hd e he => by
    have hc := congrArg (Int.cast (R := ℚ)) ((gcd_sq_sub_one_eq_sum_jordanTotient2
      (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)).2 W hW1 (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he))
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, Int.cast_sum, Int.cast_ite, Int.cast_zero] at hc
    rw [hc, Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hfd : f ∣ d <;> by_cases hfe : f ∣ e <;> simp [hfd, hfe, mul_comm]
  refine ⟨?_, Finset.sum_nonneg fun f hf => mul_nonneg (by exact_mod_cast le_of_lt (jordanTotient2_eq_prod_prime_sq_sub_one
      (hWsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hf)))).2) (sq_nonneg _)⟩
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hterm d hd e he,
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← sq]; rfl

-- SECTION 2: FRACTION-FREE BAREISS PIVOT INVARIANCE (`0 gcd`) & DIVISIBLE-ANCHOR `{U / d}` CANCELLATION

/-- Exact `2 × 2` determinant over any commutative ring. -/
def det2 {R : Type*} [CommRing R] (a00 a01 a10 a11 : R) : R := a00 * a11 - a01 * a10
/-- Exact `3 × 3` determinant over any commutative ring. -/
def det3 {R : Type*} [CommRing R] (a : Fin 3 → Fin 3 → R) : R :=
  a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) - a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0) + a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)

/-- **Fraction-Free Bareiss Elimination Pivot Invariance (`0 gcd`):** `3 × 3` Sylvester/Desnanot-Jacobi
identity (exact quotient `det3 a`) and exact `2 × 2` fraction-free linear solve. -/
theorem bareiss_sylvester_2x2_and_3x3_invariance {R : Type*} [CommRing R] :
    (∀ a : Fin 3 → Fin 3 → R, a 0 0 * det3 a = det2 (a 0 0) (a 0 1) (a 1 0) (a 1 1) * det2 (a 0 0) (a 0 2) (a 2 0) (a 2 2) - det2 (a 0 0) (a 0 2) (a 1 0) (a 1 2) * det2 (a 0 0) (a 0 1) (a 2 0) (a 2 1)) ∧
    (∀ a : Fin 3 → Fin 3 → R, a 0 0 ∣ (det2 (a 0 0) (a 0 1) (a 1 0) (a 1 1) * det2 (a 0 0) (a 0 2) (a 2 0) (a 2 2) - det2 (a 0 0) (a 0 2) (a 1 0) (a 1 2) * det2 (a 0 0) (a 0 1) (a 2 0) (a 2 1))) ∧
    (∀ a00 a01 a10 a11 b0 b1 x0 x1 : R, a00 * x0 + a01 * x1 = b0 → a10 * x0 + a11 * x1 = b1 → det2 a00 a01 a10 a11 * x0 = det2 b0 a01 b1 a11 ∧ det2 a00 a01 a10 a11 * x1 = det2 a00 b0 a10 b1) := by
  have h3 := fun a : Fin 3 → Fin 3 → R => (by unfold det2 det3; ring : a 0 0 * det3 a = det2 (a 0 0) (a 0 1) (a 1 0) (a 1 1) * det2 (a 0 0) (a 0 2) (a 2 0) (a 2 2) - det2 (a 0 0) (a 0 2) (a 1 0) (a 1 2) * det2 (a 0 0) (a 0 1) (a 2 0) (a 2 1))
  exact ⟨h3, fun a => ⟨det3 a, (h3 a).symm⟩, fun _ _ _ _ _ _ _ _ h0 h1 => by rw [← h0, ← h1]; unfold det2; exact ⟨by ring, by ring⟩⟩
/-- **Divisible-Anchor `{U / d}` Floor Cancellation & Period-`W` Invariance:** balanced divisor banks vanish at `W ∣ U` and are `W`-periodic. -/
theorem divisible_anchor_floor_cancellation {W U : ℕ} (hW : 1 ≤ W) (hWU : W ∣ U) (b : ℕ → ℚ) (hbal : ∑ d ∈ W.divisors, b d / (d : ℚ) = 0) :
    (∑ d ∈ W.divisors, b d * ((U / d : ℕ) : ℚ) = 0) ∧
    (∀ m : ℕ, ∑ d ∈ W.divisors, b d * ((m / d : ℕ) : ℚ) = - ∑ d ∈ W.divisors, b d * (((m % d : ℕ) : ℚ) / (d : ℚ))) ∧
    (∀ m : ℕ, ∑ d ∈ W.divisors, b d * (((m + W) / d : ℕ) : ℚ) = ∑ d ∈ W.divisors, b d * ((m / d : ℕ) : ℚ)) := by
  have hfrac : ∀ m : ℕ, ∑ d ∈ W.divisors, b d * ((m / d : ℕ) : ℚ) = - ∑ d ∈ W.divisors, b d * (((m % d : ℕ) : ℚ) / (d : ℚ)) := fun m => by
    have hterm : ∀ d ∈ W.divisors, b d * ((m / d : ℕ) : ℚ) = (m : ℚ) * (b d / (d : ℚ)) - b d * (((m % d : ℕ) : ℚ) / (d : ℚ)) := fun d hd => by
      have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
      have hdm : (d : ℚ) * ((m / d : ℕ) : ℚ) + ((m % d : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Nat.div_add_mod m d
      rw [show ((m / d : ℕ) : ℚ) = ((m : ℚ) - ((m % d : ℕ) : ℚ)) / (d : ℚ) by rw [eq_div_iff hdq]; linarith]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hbal, mul_zero, zero_sub]
  refine ⟨by rw [hfrac U, Finset.sum_eq_zero fun d hd => by rw [Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mem_divisors hd) hWU), Nat.cast_zero, zero_div, mul_zero], neg_zero], hfrac, fun m => ?_⟩
  rw [hfrac (m + W), hfrac m]; congr 1; exact Finset.sum_congr rfl fun d hd => by obtain ⟨k, hk⟩ := Nat.dvd_of_mem_divisors hd; have _ := hW; rw [hk, Nat.add_mul_mod_self_left]

-- SECTION 3: SAITO'S DISTRIBUTED PRIMORIAL RESET & PERIOD-`30` OPTIMAL JUMP-`L^2` BANK

private theorem coprime_div_of_squarefree {W d : ℕ} (hW : Squarefree W) (hd : d ∣ W) : Nat.Coprime d (W / d) := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  have hpp := mul_dvd_mul (dvd_trans (Nat.minFac_dvd (Nat.gcd d (W / d))) (Nat.gcd_dvd_left d (W / d))) (dvd_trans (Nat.minFac_dvd (Nat.gcd d (W / d))) (Nat.gcd_dvd_right d (W / d)))
  rw [Nat.mul_div_cancel' hd] at hpp; exact (Nat.squarefree_iff_prime_squarefree.mp hW _ (Nat.minFac_prime hne)) hpp
private theorem card_Icc_coprime (n : ℕ) (hn : 1 ≤ n) : ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m n)).card = n.totient := by
  rw [Nat.totient_eq_card_coprime]; rcases eq_or_lt_of_le hn with rfl | hgt
  · simp [Finset.Icc_self]
  · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨⟨_, hmn⟩, hc⟩ => ⟨lt_of_le_of_ne hmn fun e => by subst e; have hm1 : m = 1 := (by simpa [Nat.Coprime] using hc); linarith, hc.symm⟩,
      fun ⟨hmn, hc⟩ => ⟨⟨Nat.pos_of_ne_zero fun e => by subst e; have hn1 : n = 1 := (by simpa [Nat.Coprime] using hc); linarith, le_of_lt hmn⟩, hc.symm⟩⟩
private theorem period_gcd_sum_eq_totient_sum {W : ℕ} (hW : 1 ≤ W) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 1 W, f (Nat.gcd j W) = ∑ d ∈ W.divisors, ((Nat.totient (W / d) : ℕ) : ℚ) * f d := by
  rw [← Finset.sum_fiberwise_of_maps_to fun j _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right j W, Nat.ne_of_gt hW⟩]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdW := Nat.dvd_of_mem_divisors hd; have hd_pos := Nat.pos_of_mem_divisors hd
  have hcard : ((Finset.Icc 1 W).filter (fun j => Nat.gcd j W = d)).card = (W / d).totient := by
    rw [← card_Icc_coprime (W / d) (Nat.div_pos (Nat.le_of_dvd hW hdW) hd_pos)]
    refine Finset.card_bij (fun j _ => j / d) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ e => ?_) (fun m hm => ?_)
    · obtain ⟨hjI, hgcd⟩ := Finset.mem_filter.mp hj; obtain ⟨hj1, hjW⟩ := Finset.mem_Icc.mp hjI; have hdj : d ∣ j := hgcd ▸ Nat.gcd_dvd_left j W
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj1 hdj) hd_pos, Nat.div_le_div_right hjW⟩, by rw [Nat.Coprime]; apply Nat.eq_of_mul_eq_mul_left hd_pos; rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hdj, Nat.mul_div_cancel' hdW, hgcd, mul_one]⟩
    · have h1 : d ∣ j₁ := (Finset.mem_filter.mp hj₁).2 ▸ Nat.gcd_dvd_left j₁ W; have h2 : d ∣ j₂ := (Finset.mem_filter.mp hj₂).2 ▸ Nat.gcd_dvd_left j₂ W
      rw [← Nat.mul_div_cancel' h1, e, Nat.mul_div_cancel' h2]
    · obtain ⟨hmI, hcop⟩ := Finset.mem_filter.mp hm; obtain ⟨hm1, hmW⟩ := Finset.mem_Icc.mp hmI
      exact ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm1, (Nat.mul_le_mul_left d hmW).trans_eq (Nat.mul_div_cancel' hdW)⟩, by conv_lhs => rw [← Nat.mul_div_cancel' hdW]; rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]⟩, Nat.mul_div_right m hd_pos⟩
  rw [Finset.sum_congr rfl fun j hj => congrArg f (Finset.mem_filter.mp hj).2, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Saito's distributed reset jump function on divisor states `d ∣ W`. -/
def distributedResetJump (K : ℕ) (g : Fin K → ℕ) (d : ℕ) : ℚ :=
  if d = 1 then 1 else ∑ i : Fin K, if d = g i then -(Nat.totient (g i) : ℚ) / (K : ℚ) else 0
/-- Jump `c_g = ∑_{d ∣ g} b_d` associated with divisor weight bank `b`. -/
def divisorJump (b : ℕ → ℚ) (g : ℕ) : ℚ := ∑ d ∈ g.divisors, b d
/-- Period-`W` uniform jump second moment `E[c(gcd(J, W))^2]`. -/
def periodMeanSq (W : ℕ) (c : ℕ → ℚ) : ℚ := ∑ g ∈ W.divisors, ((Nat.totient (W / g) : ℚ) / (W : ℚ)) * (c g) ^ 2

/-- **Divisor-Jump Möbius Inversion (`reset.md`):** exact bijection between `c_g` and `b_d` on `W.divisors`. -/
theorem divisor_jump_moebius_inversion {W : ℕ} (hW : 1 ≤ W) (b c : ℕ → ℚ) :
    (∀ g ∈ W.divisors, c g = ∑ d ∈ g.divisors, b d) ↔
    (∀ d ∈ W.divisors, b d = ∑ e ∈ d.divisors, (mobiusZ (d / e) : ℚ) * c e) :=
  mobiusZ_inversion_on (R := ℚ) hW b c

/-- **Saito's Distributed Primorial Reset Centering & Optimal `L^1` Mean Absolute Jump (`reset.md`):**
proves target-state values, exact zero-mean centering, exact mean absolute jump `2 φ(W) / W`,
and global `L^1` optimality over all centered banks with `c(1) = 1`. -/
theorem distributed_reset_exact_centering_and_L1_norm {W K : ℕ} (hW1 : 1 ≤ W) (hWsq : Squarefree W)
    (hK : 1 ≤ K) (g : Fin K → ℕ) (hg_inj : Function.Injective g) (hg_dvd : ∀ i, g i ∣ W ∧ 1 < g i) :
    (∀ i : Fin K, distributedResetJump K g (g i) = -(Nat.totient (g i) : ℚ) / (K : ℚ)) ∧
    ((1 : ℚ) * (Nat.totient W : ℚ) / (W : ℚ) + ∑ i : Fin K, (-(Nat.totient (g i) : ℚ) / (K : ℚ)) * ((Nat.totient (W / g i) : ℚ) / (W : ℚ)) = 0) ∧
    (∑ d ∈ W.divisors, distributedResetJump K g d * ((Nat.totient (W / d) : ℚ) / (W : ℚ)) = 0) ∧
    ((∑ j ∈ Finset.Icc 1 W, |distributedResetJump K g (Nat.gcd j W)|) / (W : ℚ) = 2 * (Nat.totient W : ℚ) / (W : ℚ)) ∧
    (∀ c : ℕ → ℚ, c 1 = 1 → ∑ d ∈ W.divisors, c d * ((Nat.totient (W / d) : ℚ) / (W : ℚ)) = 0 →
      2 * (Nat.totient W : ℚ) / (W : ℚ) ≤ ∑ d ∈ W.divisors, |c d| * ((Nat.totient (W / d) : ℚ) / (W : ℚ))) := by
  set ρ : ℕ → ℚ := fun d => (Nat.totient (W / d) : ℚ) / (W : ℚ)
  have hKq : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK); have hWq : (W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hW1)
  have h1rho : (1 : ℚ) * ρ 1 = (1 : ℚ) * (Nat.totient W : ℚ) / (W : ℚ) := by simp only [ρ, Nat.div_one]; ring
  have h2rho : (2 : ℚ) * (Nat.totient W : ℚ) / (W : ℚ) = 2 * ρ 1 := by simp only [ρ, Nat.div_one]; ring
  have hgi_eval : ∀ i : Fin K, distributedResetJump K g (g i) = -(Nat.totient (g i) : ℚ) / (K : ℚ) := fun i => by
    unfold distributedResetJump; rw [ite_eq_right (Nat.ne_of_gt (hg_dvd i).2), Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hg_inj h.symm)) (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl]
  have htot_prod : ∀ i : Fin K, (Nat.totient (g i) : ℚ) * (Nat.totient (W / g i) : ℚ) = (Nat.totient W : ℚ) := fun i => by
    exact_mod_cast (show (g i).totient * (W / g i).totient = W.totient by rw [← Nat.totient_mul (coprime_div_of_squarefree hWsq (hg_dvd i).1), Nat.mul_div_cancel' (hg_dvd i).1])
  have hcenter_direct : (1 : ℚ) * (Nat.totient W : ℚ) / (W : ℚ) + ∑ i : Fin K, (-(Nat.totient (g i) : ℚ) / (K : ℚ)) * ρ (g i) = 0 := by
    have hsum : ∑ i : Fin K, (-(Nat.totient (g i) : ℚ) / (K : ℚ)) * ρ (g i) = -((Nat.totient W : ℚ) / (W : ℚ)) := by
      rw [Finset.sum_congr rfl fun i _ => by rw [show (-(Nat.totient (g i) : ℚ) / (K : ℚ)) * ρ (g i) = -((Nat.totient (g i) : ℚ) * (Nat.totient (W / g i) : ℚ)) / ((K : ℚ) * (W : ℚ)) by dsimp only [ρ]; ring, htot_prod i],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hKq, hWq]
    rw [hsum]; ring
  have h1mem : 1 ∈ W.divisors := Nat.mem_divisors.mpr ⟨one_dvd W, Nat.ne_of_gt hW1⟩
  have hg_mem : ∀ i : Fin K, g i ∈ W.divisors.erase 1 := fun i => Finset.mem_erase.mpr ⟨Nat.ne_of_gt (hg_dvd i).2, Nat.mem_divisors.mpr ⟨(hg_dvd i).1, Nat.ne_of_gt hW1⟩⟩
  have hje : ∀ d ∈ W.divisors.erase 1, distributedResetJump K g d = ∑ i : Fin K, if d = g i then -(Nat.totient (g i) : ℚ) / (K : ℚ) else 0 := fun _ hd => ite_eq_right (Finset.ne_of_mem_erase hd)
  have hdiv_center : ∑ d ∈ W.divisors, distributedResetJump K g d * ρ d = 0 := by
    rw [← Finset.add_sum_erase _ _ h1mem, show distributedResetJump K g 1 = 1 by simp [distributedResetJump]]
    have herase : ∑ d ∈ W.divisors.erase 1, distributedResetJump K g d * ρ d = ∑ i : Fin K, (-(Nat.totient (g i) : ℚ) / (K : ℚ)) * ρ (g i) := by
      rw [Finset.sum_congr rfl fun d hd => by rw [hje d hd, Finset.sum_mul], Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by simp_rw [ite_mul, zero_mul]; rw [Finset.sum_ite_eq' (W.divisors.erase 1) (g i), ite_eq_left (hg_mem i)]
    rw [herase, h1rho]; exact hcenter_direct
  have habs_div : ∑ d ∈ W.divisors, |distributedResetJump K g d| * ρ d = 2 * (Nat.totient W : ℚ) / (W : ℚ) := by
    rw [← Finset.add_sum_erase _ _ h1mem, show distributedResetJump K g 1 = 1 by simp [distributedResetJump], abs_one]
    have hsplit := hdiv_center; rw [← Finset.add_sum_erase _ _ h1mem, show distributedResetJump K g 1 = 1 by simp [distributedResetJump]] at hsplit
    have herase_abs : ∑ d ∈ W.divisors.erase 1, |distributedResetJump K g d| * ρ d = -(∑ d ∈ W.divisors.erase 1, distributedResetJump K g d * ρ d) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun d hd => by
        rw [abs_of_nonpos (by rw [hje d hd]; exact Finset.sum_nonpos fun i _ => if hEq : d = g i then by rw [ite_eq_left hEq]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _) else by rw [ite_eq_right hEq])]; ring
    rw [herase_abs, h2rho]; linarith
  have hL1 : (∑ j ∈ Finset.Icc 1 W, |distributedResetJump K g (Nat.gcd j W)|) / (W : ℚ) = 2 * (Nat.totient W : ℚ) / (W : ℚ) := by
    rw [period_gcd_sum_eq_totient_sum hW1 (fun d => |distributedResetJump K g d|), div_eq_mul_inv, Finset.sum_mul, Finset.sum_congr rfl fun d _ => show ((Nat.totient (W / d) : ℕ) : ℚ) * |distributedResetJump K g d| * (W : ℚ)⁻¹ = |distributedResetJump K g d| * ρ d by dsimp only [ρ]; ring]; exact habs_div
  refine ⟨hgi_eval, hcenter_direct, hdiv_center, hL1, fun c hc1 hcbal => ?_⟩
  rw [← Finset.add_sum_erase _ _ h1mem, hc1, abs_one]; rw [← Finset.add_sum_erase _ _ h1mem, hc1] at hcbal
  have hge : -(∑ d ∈ W.divisors.erase 1, c d * ρ d) ≤ ∑ d ∈ W.divisors.erase 1, |c d| * ρ d := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun d _ => by have hrho : (0 : ℚ) ≤ ρ d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _); have hle : -c d ≤ |c d| := neg_le_abs (c d); nlinarith
  rw [h2rho]; linarith

/-- **Distributed Reset `100%` Head Silence (`reset.md`):** every `2 ≤ j ≤ z < min_g` avoids `1` and all `g i`. -/
theorem distributed_reset_head_silence {W K z min_g : ℕ} (hW : 1 ≤ W) (g : Fin K → ℕ)
    (hhead : ∀ j, 2 ≤ j → j ≤ z → 1 < Nat.gcd j W) (hz : z < min_g) (hmin : ∀ i, min_g ≤ g i) :
    ∀ j, 2 ≤ j → j ≤ z → Nat.gcd j W ≠ 1 ∧ (∀ i, Nat.gcd j W ≠ g i) ∧ distributedResetJump K g (Nat.gcd j W) = 0 := by
  intro j hj2 hjz; have _ := hW; have hne1 : Nat.gcd j W ≠ 1 := Nat.ne_of_gt (hhead j hj2 hjz)
  have hneg : ∀ i, Nat.gcd j W ≠ g i := fun i =>
    Nat.ne_of_lt (lt_of_le_of_lt (le_trans (Nat.gcd_le_left W (Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hj2)) hjz) (lt_of_lt_of_le hz (hmin i)))
  exact ⟨hne1, hneg, by unfold distributedResetJump; rw [ite_eq_right hne1]; exact Finset.sum_eq_zero fun i _ => ite_eq_right (hneg i)⟩

-- SECTION 4: PERIOD-`30` OPTIMAL JUMP-`L^2` BANK CERTIFICATE (`Research_report.md`)

/-- Canonical Period-`30` Chebyshev/crest divisor bank `(1, -1, -1, -1, 0, 0, 0, 1)`. -/
def bCan30 (d : ℕ) : ℚ := if d = 1 then 1 else if d = 2 then -1 else if d = 3 then -1 else if d = 5 then -1 else if d = 30 then 1 else 0
/-- Optimal Period-`30` jump-`L^2` divisor bank `(20, -21, -21, -20, 5, 5, 5, -5) / 20`. -/
def bOpt30 (d : ℕ) : ℚ :=
  if d = 1 then 1 else if d = 2 then -21 / 20 else if d = 3 then -21 / 20 else if d = 5 then -1
  else if d = 6 then 1 / 4 else if d = 10 then 1 / 4 else if d = 15 then 1 / 4 else if d = 30 then -1 / 4 else 0

private theorem divisors_prime_mul {p m : ℕ} (hp : Nat.Prime p) (hm : m ≠ 0) : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
  ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  exact ⟨fun ⟨hd, _⟩ => if hpd : p ∣ d then Or.inr (let ⟨k, hk⟩ := hpd; ⟨k, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp (hk ▸ hd), hm⟩, hk.symm⟩) else Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm⟩,
    fun h => h.elim (fun ⟨hd, _⟩ => ⟨dvd_mul_of_dvd_right hd p, mul_ne_zero hp.ne_zero hm⟩) (fun ⟨_, ⟨hk, _⟩, hEq⟩ => ⟨hEq ▸ mul_dvd_mul_left p hk, mul_ne_zero hp.ne_zero hm⟩)⟩
private theorem divisors_30_eq : (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} ∧ (6 : ℕ).divisors = {1, 2, 3, 6} ∧ (10 : ℕ).divisors = {1, 2, 5, 10} ∧ (15 : ℕ).divisors = {1, 3, 5, 15} := by
  have h3 : (3 : ℕ).divisors = {1, 3} := Nat.Prime.divisors (by norm_num); have h5 : (5 : ℕ).divisors = {1, 5} := Nat.Prime.divisors (by norm_num)
  have h15 : (15 : ℕ).divisors = {1, 3, 5, 15} := by rw [show (15 : ℕ) = 3 * 5 by norm_num, divisors_prime_mul (by norm_num) (by norm_num), h5]; simp only [Finset.image_insert, Finset.image_singleton]; norm_num; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  exact ⟨by rw [show (30 : ℕ) = 2 * 15 by norm_num, divisors_prime_mul (by norm_num) (by norm_num), h15]; simp only [Finset.image_insert, Finset.image_singleton]; norm_num; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
    by rw [show (6 : ℕ) = 2 * 3 by norm_num, divisors_prime_mul (by norm_num) (by norm_num), h3]; simp only [Finset.image_insert, Finset.image_singleton]; norm_num; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
    by rw [show (10 : ℕ) = 2 * 5 by norm_num, divisors_prime_mul (by norm_num) (by norm_num), h5]; simp only [Finset.image_insert, Finset.image_singleton]; norm_num; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h15⟩
private theorem sum_divisors30 (f : ℕ → ℚ) : ∑ d ∈ (30 : ℕ).divisors, f d = f 1 + f 2 + f 3 + f 5 + f 6 + f 10 + f 15 + f 30 := by
  rw [divisors_30_eq.1, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]; ring
private theorem totient_30_vals : Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧ Nat.totient 3 = 2 ∧ Nat.totient 5 = 4 ∧ Nat.totient 6 = 2 ∧ Nat.totient 10 = 4 ∧ Nat.totient 15 = 8 ∧ Nat.totient 30 = 8 := by
  have t2 : Nat.totient 2 = 1 := Nat.totient_prime (by norm_num); have t3 : Nat.totient 3 = 2 := Nat.totient_prime (by norm_num); have t5 : Nat.totient 5 = 4 := Nat.totient_prime (by norm_num)
  have t15 : Nat.totient 15 = 8 := by rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.totient_mul (by norm_num), t3, t5]
  exact ⟨Nat.totient_one, t2, t3, t5, by rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.totient_mul (by norm_num), t2, t3], by rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.totient_mul (by norm_num), t2, t5], t15, by rw [show (30 : ℕ) = 2 * 15 by norm_num, Nat.totient_mul (by norm_num), t2, t15]⟩
private theorem divisorJump_30_eval (b : ℕ → ℚ) :
    divisorJump b 1 = b 1 ∧ divisorJump b 2 = b 1 + b 2 ∧ divisorJump b 3 = b 1 + b 3 ∧ divisorJump b 5 = b 1 + b 5 ∧
    divisorJump b 6 = b 1 + b 2 + b 3 + b 6 ∧ divisorJump b 10 = b 1 + b 2 + b 5 + b 10 ∧ divisorJump b 15 = b 1 + b 3 + b 5 + b 15 ∧ divisorJump b 30 = b 1 + b 2 + b 3 + b 5 + b 6 + b 10 + b 15 + b 30 :=
  ⟨by simp [divisorJump], by unfold divisorJump; rw [Nat.Prime.divisors (by norm_num), Finset.sum_pair (by norm_num)], by unfold divisorJump; rw [Nat.Prime.divisors (by norm_num), Finset.sum_pair (by norm_num)],
   by unfold divisorJump; rw [Nat.Prime.divisors (by norm_num), Finset.sum_pair (by norm_num)],
   by unfold divisorJump; rw [divisors_30_eq.2.1, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]; ring,
   by unfold divisorJump; rw [divisors_30_eq.2.2.1, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]; ring,
   by unfold divisorJump; rw [divisors_30_eq.2.2.2, Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]; ring, by unfold divisorJump; exact sum_divisors30 b⟩

/-- **Period-`30` Optimal Jump-`L^2` Bank Certificate (`Research_report.md`):**
proves normalization, zero-mean centering, identical `{2, 3, 5}` drift projections, exact second
moments `E[a_Opt^2] = 77 / 150 < 8 / 15 = E[a_Can^2]`, `crest30` equality, and global `L^2`
optimality over all Period-`30` banks matching canonical drift via `crest_stationary_variation`. -/
theorem period30_optimal_jump_L2_bank_cert :
    bCan30 1 = 1 ∧ bOpt30 1 = 1 ∧ (∑ d ∈ (30 : ℕ).divisors, bCan30 d / (d : ℚ) = 0) ∧ (∑ d ∈ (30 : ℕ).divisors, bOpt30 d / (d : ℚ) = 0) ∧
    (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∑ d ∈ (30 : ℕ).divisors.filter (p ∣ ·), bOpt30 d / (d : ℚ) = ∑ d ∈ (30 : ℕ).divisors.filter (p ∣ ·), bCan30 d / (d : ℚ)) ∧
    periodMeanSq 30 (divisorJump bCan30) = (8 : ℚ) / 15 ∧ periodMeanSq 30 (divisorJump bOpt30) = (77 : ℚ) / 150 ∧
    periodMeanSq 30 (divisorJump bOpt30) < periodMeanSq 30 (divisorJump bCan30) ∧
    (∀ j : ℕ, ((crest30 j : ℤ) : ℚ) = ∑ d ∈ (30 : ℕ).divisors, bCan30 d * ((j / d : ℕ) : ℚ)) ∧
    (∀ b : ℕ → ℚ, b 1 = 1 → (∑ d ∈ (30 : ℕ).divisors, b d / (d : ℚ) = 0) →
      (∀ p ∈ ({2, 3, 5} : Finset ℕ), ∑ d ∈ (30 : ℕ).divisors.filter (p ∣ ·), b d / (d : ℚ) = ∑ d ∈ (30 : ℕ).divisors.filter (p ∣ ·), bCan30 d / (d : ℚ)) →
      (77 : ℚ) / 150 ≤ periodMeanSq 30 (divisorJump b)) := by
  have hfilt : ∀ (p : ℕ) (f : ℕ → ℚ), ∑ d ∈ (30 : ℕ).divisors.filter (p ∣ ·), f d = (if p ∣ 1 then f 1 else 0) + (if p ∣ 2 then f 2 else 0) + (if p ∣ 3 then f 3 else 0) + (if p ∣ 5 then f 5 else 0) + (if p ∣ 6 then f 6 else 0) + (if p ∣ 10 then f 10 else 0) + (if p ∣ 15 then f 15 else 0) + (if p ∣ 30 then f 30 else 0) := fun _ _ => by rw [Finset.sum_filter, sum_divisors30]
  have hmsq : ∀ c : ℕ → ℚ, periodMeanSq 30 c = ((8 : ℚ) * (c 1) ^ 2 + 8 * (c 2) ^ 2 + 4 * (c 3) ^ 2 + 2 * (c 5) ^ 2 + 4 * (c 6) ^ 2 + 2 * (c 10) ^ 2 + (c 15) ^ 2 + (c 30) ^ 2) / 30 := fun _ => by unfold periodMeanSq; rw [sum_divisors30]; norm_num [totient_30_vals]; ring
  have hCanSq : periodMeanSq 30 (divisorJump bCan30) = (8 : ℚ) / 15 := by rw [hmsq]; simp only [divisorJump_30_eval]; norm_num [bCan30]
  have hOptSq : periodMeanSq 30 (divisorJump bOpt30) = (77 : ℚ) / 150 := by rw [hmsq]; simp only [divisorJump_30_eval]; norm_num [bOpt30]
  refine ⟨by norm_num [bCan30], by norm_num [bOpt30], by rw [sum_divisors30]; norm_num [bCan30], by rw [sum_divisors30]; norm_num [bOpt30], fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> (rw [hfilt, hfilt]; norm_num [bOpt30, bCan30]), hCanSq, hOptSq, by rw [hCanSq, hOptSq]; norm_num, fun j => by rw [sum_divisors30]; unfold crest30; simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; norm_num [bCan30]; ring, fun b hb1 hbbal hbdrift => ?_⟩
  have hEq1 : b 1 + b 2 / 2 + b 3 / 3 + b 5 / 5 + b 6 / 6 + b 10 / 10 + b 15 / 15 + b 30 / 30 = 0 := by rw [sum_divisors30] at hbbal; norm_num at hbbal; linarith
  have hEq2 : b 2 / 2 + b 6 / 6 + b 10 / 10 + b 30 / 30 = -7 / 15 := by have h := hbdrift 2 (by simp); rw [hfilt, hfilt] at h; norm_num [bCan30] at h; linarith
  have hEq3 : b 3 / 3 + b 6 / 6 + b 15 / 15 + b 30 / 30 = -3 / 10 := by have h := hbdrift 3 (by simp); rw [hfilt, hfilt] at h; norm_num [bCan30] at h; linarith
  have hEq5 : b 5 / 5 + b 10 / 10 + b 15 / 15 + b 30 / 30 = -1 / 6 := by have h := hbdrift 5 (by simp); rw [hfilt, hfilt] at h; norm_num [bCan30] at h; linarith
  let hfn : ℕ → ℚ := fun j => divisorJump bOpt30 (Nat.gcd j 30); let vfn : ℕ → ℚ := fun j => divisorJump b (Nat.gcd j 30) - divisorJump bOpt30 (Nat.gcd j 30)
  have horth : ∑ j ∈ Finset.Icc 1 30, hfn j * vfn j = 0 := by rw [period_gcd_sum_eq_totient_sum (by norm_num : 1 ≤ 30) (fun g => divisorJump bOpt30 g * (divisorJump b g - divisorJump bOpt30 g)), sum_divisors30]; simp only [divisorJump_30_eval]; norm_num [totient_30_vals, bOpt30, hb1]; linarith [hEq1, hEq2, hEq3, hEq5]
  have hvar := crest_stationary_variation (Finset.Icc 1 30) hfn vfn horth
  have hsum_eq : ∑ j ∈ Finset.Icc 1 30, (hfn j + vfn j) ^ 2 = 30 * periodMeanSq 30 (divisorJump b) := by rw [Finset.sum_congr rfl fun j _ => show (hfn j + vfn j) ^ 2 = (divisorJump b (Nat.gcd j 30)) ^ 2 by dsimp only [hfn, vfn]; ring, period_gcd_sum_eq_totient_sum (by norm_num : 1 ≤ 30) (fun g => (divisorJump b g) ^ 2), hmsq, sum_divisors30]; norm_num [totient_30_vals]; ring
  have hopt_eq : ∑ j ∈ Finset.Icc 1 30, (hfn j) ^ 2 = 30 * periodMeanSq 30 (divisorJump bOpt30) := by rw [period_gcd_sum_eq_totient_sum (by norm_num : 1 ≤ 30) (fun g => (divisorJump bOpt30 g) ^ 2), hmsq, sum_divisors30]; norm_num [totient_30_vals]; ring
  have hv_nonneg : (0 : ℚ) ≤ ∑ j ∈ Finset.Icc 1 30, (vfn j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsum_eq, hopt_eq, hOptSq] at hvar; linarith

-- SECTION 5: `V3.1-LEG-01` MASTER SUMMARY BUNDLE

/-- **Master `V3.1-LEG-01` Bundle (`26-M3c`):** unifies Jordan-totient `J_2`, Bareiss, divisible-anchor, distributed reset, and Period-`30` `L^2`. -/
theorem v3_1_leg_jordanTotient_bareiss_distributed_reset_bundle :
    (∀ W : ℕ, 1 ≤ W → Squarefree W → ∀ x : ℕ → ℚ, (∑ d ∈ W.divisors, ∑ e ∈ W.divisors, x d * x e * ((Nat.gcd d e : ℚ) ^ 2 - 1)) = ∑ f ∈ W.divisors.erase 1, (jordanTotient2 f : ℚ) * (divisorTailSum W x f) ^ 2 ∧ 0 ≤ ∑ f ∈ W.divisors.erase 1, (jordanTotient2 f : ℚ) * (divisorTailSum W x f) ^ 2) ∧
    (∀ a : Fin 3 → Fin 3 → ℤ, a 0 0 * det3 a = det2 (a 0 0) (a 0 1) (a 1 0) (a 1 1) * det2 (a 0 0) (a 0 2) (a 2 0) (a 2 2) - det2 (a 0 0) (a 0 2) (a 1 0) (a 1 2) * det2 (a 0 0) (a 0 1) (a 2 0) (a 2 1)) ∧
    (∀ W U : ℕ, 1 ≤ W → W ∣ U → ∀ b : ℕ → ℚ, (∑ d ∈ W.divisors, b d / (d : ℚ) = 0) → ∑ d ∈ W.divisors, b d * ((U / d : ℕ) : ℚ) = 0) ∧
    (∀ (S : Finset ℕ) (_hS : ∀ p ∈ S, Nat.Prime p) (W N : ℕ), (∀ p ∈ S, p ∣ W) → W ∣ N → ∑ x ∈ shellIoc N, waveResidualWeight S x = 0) ∧
    (∀ W K : ℕ, 1 ≤ W → Squarefree W → 1 ≤ K → ∀ g : Fin K → ℕ, Function.Injective g → (∀ i, g i ∣ W ∧ 1 < g i) → (∑ d ∈ W.divisors, distributedResetJump K g d * ((Nat.totient (W / d) : ℚ) / (W : ℚ)) = 0) ∧ ((∑ j ∈ Finset.Icc 1 W, |distributedResetJump K g (Nat.gcd j W)|) / (W : ℚ) = 2 * (Nat.totient W : ℚ) / (W : ℚ))) ∧
    (periodMeanSq 30 (divisorJump bOpt30) = (77 : ℚ) / 150 ∧ periodMeanSq 30 (divisorJump bOpt30) < periodMeanSq 30 (divisorJump bCan30)) :=
  ⟨fun _ hW1 hWsq x => divisor_gram_jordanTotient2_diagonal_nonneg hW1 hWsq x, fun a => (bareiss_sylvester_2x2_and_3x3_invariance (R := ℤ)).1 a, fun _ _ hW hWU b hbal => (divisible_anchor_floor_cancellation hW hWU b hbal).1, fun S hS _ _ hW hWN => (divisible_anchor_waveResidualSum_eq_zero S hS hW).2.1 hWN, fun _ _ hW1 hWsq hK g hinj hdvd => ⟨(distributed_reset_exact_centering_and_L1_norm hW1 hWsq hK g hinj hdvd).2.2.1, (distributed_reset_exact_centering_and_L1_norm hW1 hWsq hK g hinj hdvd).2.2.2.1⟩, ⟨period30_optimal_jump_L2_bank_cert.2.2.2.2.2.2.1, period30_optimal_jump_L2_bank_cert.2.2.2.2.2.2.2.1⟩⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.JordanTotientBareissCrestAndDistributedResetBridge
