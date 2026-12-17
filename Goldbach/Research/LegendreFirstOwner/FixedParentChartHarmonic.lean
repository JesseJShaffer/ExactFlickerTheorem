import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.LegendreFirstOwner.BandwiseHarmonicInversion
import Goldbach.Research.LegendreFirstOwner.HarmonicJump
import Goldbach.Research.LegendreFirstOwner.OwnerReturn
import Goldbach.Research.LegendreFirstOwner.OwnerScale
import Goldbach.Research.LegendreKorialRows.KorialContacts
import Goldbach.Research.LegendreKorialRows.KorialRows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset PowerBitmapAndBackfillClock CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

variable {N b p x y a d P L M : ℕ}

/-!
# Fixed-Parent Single-Chart Full Quadratic Carriers (Gaussian `C_5` & Full Eisenstein `C_3`)

Pure-discrete (`ℕ` / `ℚ` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`) formalization of the
single-chart full quadratic carriers validated in `LegendreHardeningLab_v364`:

1. **Unified Multiplicative Carrier (`quadCarrier P_acc N b`):**
   Filters `bundleRows N b` to integers whose every prime factor satisfies `P_acc q`, excluding
   all mixed-rail composites (such as Astra's `N = 31, x = 1003 = 17 * 59` witness) while keeping
   100% of shell primes satisfying `P_acc`.
2. **Exact First-Owner Partition & Unaccepted-Prime Skip (`quad_rung_tick` & `quad_rung_skip`):**
   Every unaccepted prime `¬ P_acc p` leaves `quadCarrier` unchanged, so `quad_telescope` sums
   strictly over the half-bank `quadPrimes P_acc b P` (`ρ ≈ 0.49`).
3. **Full Chart Spacing & Depleted-Column Open-Pair Extinction:**
   - **Gaussian `C_5` (`q % 4 = 1`):** `4 * p ∣ y - x` and open returns vanish identically for
     all `p` with `N ≤ 2 * p * (L + 1)` (`p ≥ N / 10` at `L = 4`).
   - **Full Eisenstein `C_3` (`q % 3 = 1`):** `6 * p ∣ y - x` (for `2 ≤ b`) and open returns
     vanish identically for all `p` with `N ≤ 3 * p * (L + 1)` (`p ≥ N / 15` at `L = 4`).
4. **3.66× Upgraded Unconditional Prime-Free Contradiction Wall:**
   At `heightRate (quadPrimes P_acc b P) ≤ 52 / 100`, `quadCount P_acc N P = 0` forces
   `1744 / 10 ≤ quadEnergy` (all `M ≥ 1`) and `1797 / 10 ≤ quadEnergy` (`M ≥ 100`), directly
   yielding `0 < ((shellSet N).filter Nat.Prime).card` whenever `quadEnergy < 1744 / 10`.
-/

/-- Unified multiplicative single-chart carrier: `b`-rough shell rows all of whose prime
divisors satisfy `P_acc`. -/
def quadCarrier (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b : ℕ) : Finset ℕ :=
  (bundleRows N b).filter fun x => ∀ q ∈ x.primeFactors, P_acc q

/-- Active accepted primes in `(a, d]`. -/
def quadPrimes (P_acc : ℕ → Prop) [DecidablePred P_acc] (a d : ℕ) : Finset ℕ :=
  (gapPrimes a d).filter P_acc

/-- First-owner composite fiber of accepted prime `p` on `quadCarrier P_acc N`. -/
def quadFiber (P_acc : ℕ → Prop) [DecidablePred P_acc] (N p : ℕ) : Finset ℕ :=
  (quadCarrier P_acc N (p - 1)).filter (p ∣ ·)

/-- Carrier cardinality at screen depth `b`. -/
def quadCount (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b : ℕ) : ℕ :=
  (quadCarrier P_acc N b).card

/-- Harmonic rung at screen depth `p` on `quadCarrier`. -/
def quadCut (P_acc : ℕ → Prop) [DecidablePred P_acc] (N M p : ℕ) : ℕ :=
  liveRung M (quadCount P_acc N p)

/-- Per-column squared reciprocal gauge on `quadCarrier`. -/
def quadGauge (P_acc : ℕ → Prop) [DecidablePred P_acc] (N M p : ℕ) : ℚ :=
  liveWeight M (quadCount P_acc N (p - 1)) (quadCount P_acc N p)

/-- Bandwise first-owner harmonic energy on `quadCarrier P_acc N b` over accepted primes `(a, d]`. -/
def quadBandEnergy (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b a d : ℕ) : ℚ :=
  ∑ p ∈ quadPrimes P_acc a d,
    (p : ℚ) * (quadGauge P_acc N (quadCount P_acc N b) p * ((quadFiber P_acc N p).card : ℚ) ^ 2)

/-- Full single-chart first-owner harmonic energy over accepted primes `(b, P]`. -/
def quadEnergy (P_acc : ℕ → Prop) [DecidablePred P_acc] (N b P : ℕ) : ℚ :=
  quadBandEnergy P_acc N b b P

/-- Gaussian prime acceptance predicate (`q ≡ 1 mod 4`, covering both `1` and `5 mod 12`). -/
def gaussAccept (q : ℕ) : Prop := q % 4 = 1

instance (q : ℕ) : Decidable (gaussAccept q) := by unfold gaussAccept; infer_instance

/-- Full Eisenstein prime acceptance predicate (`q ≡ 1 mod 3`, covering both `1` and `7 mod 12`). -/
def eisenAccept (q : ℕ) : Prop := q % 3 = 1

instance (q : ℕ) : Decidable (eisenAccept q) := by unfold eisenAccept; infer_instance

/-- Mandatory Astra Guardrail #3 regression lock: `1003 = 17 * 59` is excluded from BOTH
Gaussian `C_5` (`59 % 4 = 3`) and Full Eisenstein `C_3` (`17 % 3 = 2`). -/
theorem witness_1003_excluded_gauss_and_eisen (b : ℕ) :
    1003 ∉ quadCarrier gaussAccept 31 b ∧ 1003 ∉ quadCarrier eisenAccept 31 b := by
  constructor
  · intro h
    have hacc := (mem_filter.mp h).2 59 (Nat.mem_primeFactors.mpr
      ⟨by norm_num, ⟨17, by norm_num⟩, by norm_num⟩)
    norm_num [gaussAccept] at hacc
  · intro h
    have hacc := (mem_filter.mp h).2 17 (Nat.mem_primeFactors.mpr
      ⟨by norm_num, ⟨59, by norm_num⟩, by norm_num⟩)
    norm_num [eisenAccept] at hacc

/-- Every element surviving `quadCarrier P_acc N N` (for `1 < N`) is a genuine shell prime. -/
theorem quadCarrier_at_N_subset_shellPrimes (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hn : 1 < N) :
    quadCarrier P_acc N N ⊆ (shellSet N).filter Nat.Prime := by
  intro x hx
  have hrow := (mem_filter.mp hx).1
  obtain ⟨hs, hrough⟩ := mem_filter.mp hrow
  refine mem_filter.mpr ⟨hs, ?_⟩
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hs
  have hx1 : 1 < x := by nlinarith
  by_contra hnp
  have hmin_p : x.minFac.Prime := Nat.minFac_prime hx1.ne'
  have hgt : N < x.minFac := above_bank_iff.mp hrough x.minFac hmin_p (Nat.minFac_dvd x)
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by linarith) hnp
  have hN1 : (N + 1) ^ 2 ≤ x.minFac ^ 2 := Nat.pow_le_pow_left hgt 2
  nlinarith

/-- Nonempty survival on `quadCarrier P_acc N N` directly certifies a prime in `(N^2, N^2 + 2N]`. -/
theorem shell_prime_pos_of_quadCount_pos (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hn : 1 < N) (hpos : 0 < quadCount P_acc N N) :
    0 < ((shellSet N).filter Nat.Prime).card :=
  hpos.trans_le (card_le_card (quadCarrier_at_N_subset_shellPrimes P_acc hn))

/-- Every shell prime satisfying `P_acc` survives inside `quadCarrier P_acc N N`. -/
theorem shell_prime_mem_quadCarrier (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hx : x ∈ shellSet N) (hp : x.Prime) (hacc : P_acc x) :
    x ∈ quadCarrier P_acc N N := by
  have hlo := (mem_Ioc.mp hx).1
  have hxN : N < x := by
    have hsq : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
    linarith
  have hrow : x ∈ bundleRows N N := by
    refine mem_filter.mpr ⟨hx, above_bank_iff.mpr fun q hq hd => ?_⟩
    have hqx : q = x := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    rwa [hqx]
  refine mem_filter.mpr ⟨hrow, fun q hq => ?_⟩
  obtain ⟨hq_p, hq_d, _⟩ := Nat.mem_primeFactors.mp hq
  have hqx : q = x := (Nat.prime_dvd_prime_iff_eq hq_p hp).mp hq_d
  rwa [hqx]

/-- Exact single-prime rung tick on `quadCarrier` for any prime `p`. -/
theorem quad_rung_tick (P_acc : ℕ → Prop) [DecidablePred P_acc] (hp : p.Prime) :
    quadCount P_acc N p + (quadFiber P_acc N p).card = quadCount P_acc N (p - 1) := by
  have he : quadCarrier P_acc N p = (quadCarrier P_acc N (p - 1)).filter (fun x => ¬ p ∣ x) := by
    ext x
    simp only [quadCarrier, bundleRows, mem_filter, above_bank_iff]
    constructor
    · rintro ⟨⟨hs, hrough⟩, hacc⟩
      exact ⟨⟨⟨hs, fun q hq hd => (Nat.sub_le ..).trans_lt (hrough q hq hd)⟩, hacc⟩,
        fun hd => lt_irrefl p (hrough p hp hd)⟩
    rintro ⟨⟨⟨hs, hrough⟩, hacc⟩, hnd⟩
    refine ⟨⟨hs, fun q hq hd => ?_⟩, hacc⟩
    have hle : p ≤ q := le_of_not_gt fun hlt =>
      (hrough q hq hd).not_ge (Nat.le_sub_one_of_lt hlt)
    exact lt_of_le_of_ne hle fun heq => hnd (heq ▸ hd)
  unfold quadCount quadFiber
  rw [he, add_comm, card_filter_add_card_filter_not]

/-- Both non-primes AND unaccepted primes leave `quadCarrier` unchanged (`0` cost in telescope!). -/
theorem quad_rung_skip (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hskip : ¬ (p.Prime ∧ P_acc p)) :
    quadCarrier P_acc N (p - 1) = quadCarrier P_acc N p := by
  by_cases hp : p.Prime
  · have hna : ¬ P_acc p := fun ha => hskip ⟨hp, ha⟩
    ext x
    simp only [quadCarrier, bundleRows, mem_filter, above_bank_iff]
    constructor
    · rintro ⟨⟨hs, hrough⟩, hacc⟩
      refine ⟨⟨hs, fun q hq hd => ?_⟩, hacc⟩
      have hle : p ≤ q := le_of_not_gt fun hlt =>
        (hrough q hq hd).not_ge (Nat.le_sub_one_of_lt hlt)
      refine lt_of_le_of_ne hle fun heq => hna ?_
      have hx0 : x ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp hs).1).ne'
      exact hacc p (Nat.mem_primeFactors.mpr ⟨hp, heq ▸ hd, hx0⟩)
    rintro ⟨⟨hs, hrough⟩, hacc⟩
    exact ⟨⟨hs, fun q hq hd => (Nat.sub_le ..).trans_lt (hrough q hq hd)⟩, hacc⟩
  · ext x
    simp only [quadCarrier, mem_filter]
    rw [live_rung_skip (N := N) hp]

/-- Exact single-chart telescope summing strictly over accepted primes `quadPrimes P_acc a d`. -/
theorem quad_telescope (P_acc : ℕ → Prop) [DecidablePred P_acc] (had : a ≤ d) (f : ℕ → ℚ) :
    ∑ p ∈ quadPrimes P_acc a d,
      (f (quadCount P_acc N (p - 1)) - f (quadCount P_acc N p)) =
      f (quadCount P_acc N a) - f (quadCount P_acc N d) := by
  have hflt : quadPrimes P_acc a d = (Ioc a d).filter (fun p => p.Prime ∧ P_acc p) := by
    ext p
    simp [quadPrimes, gapPrimes, and_assoc]
  rw [hflt, sum_filter]
  clear hflt
  induction d, had using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [sum_Ioc_succ_top hd, ih, Nat.add_sub_cancel]
    split
    · ring
    next hskip =>
      have he := quad_rung_skip (N := N) P_acc hskip
      rw [Nat.add_sub_cancel] at he
      simp only [quadCount, he, add_zero]

/-- Product-of-residues lemma: if every prime factor of `x > 0` satisfies `q % m = 1`,
then `x % m = 1` (for any `m ≥ 2`). -/
theorem mod_eq_one_of_primeFactors_mod_eq_one {m x : ℕ} (hm : 2 ≤ m) (hx : 0 < x)
    (hacc : ∀ q ∈ x.primeFactors, q % m = 1) : x % m = 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h1 : x = 1
    · rw [h1]; exact Nat.mod_eq_of_lt hm
    have hmin_p : x.minFac.Prime := Nat.minFac_prime h1
    have hmin_d : x.minFac ∣ x := Nat.minFac_dvd x
    have hmin_acc : x.minFac % m = 1 :=
      hacc x.minFac (Nat.mem_primeFactors.mpr ⟨hmin_p, hmin_d, hx.ne'⟩)
    obtain ⟨u, hu⟩ := hmin_d
    have hu_pos : 0 < u := by
      by_contra h0
      have hz : u = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, mul_zero] at hu
      linarith
    have hu_lt : u < x := by
      have h2 : 2 ≤ x.minFac := hmin_p.two_le
      nlinarith
    have hu_acc : ∀ q ∈ u.primeFactors, q % m = 1 := by
      intro q hq
      obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      exact hacc q (Nat.mem_primeFactors.mpr ⟨hqp, hu ▸ dvd_mul_of_dvd_right hqd _, hx.ne'⟩)
    have hu_mod : u % m = 1 := ih u hu_lt hu_pos hu_acc
    rw [hu, Nat.mul_mod, hmin_acc, hu_mod, mul_one]
    exact Nat.mod_eq_of_lt hm

/-- Every Gaussian carrier element satisfies `x % 4 = 1`. -/
theorem gauss_carrier_mod4 (hx : x ∈ quadCarrier gaussAccept N b) : x % 4 = 1 := by
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  exact mod_eq_one_of_primeFactors_mod_eq_one (by norm_num) hx_pos (mem_filter.mp hx).2

/-- Every Full Eisenstein carrier element (with `2 ≤ b`) satisfies `x % 6 = 1`. -/
theorem eisen_carrier_mod6 (hb : 2 ≤ b) (hx : x ∈ quadCarrier eisenAccept N b) : x % 6 = 1 := by
  have hrow := (mem_filter.mp hx).1
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hrow).1).1
  have h3 : x % 3 = 1 := mod_eq_one_of_primeFactors_mod_eq_one (by norm_num) hx_pos (mem_filter.mp hx).2
  have hodd : Odd x := live_odd hb hrow
  obtain ⟨t, ht⟩ := hodd
  have h2 : x % 2 = 1 := by
    rw [ht, Nat.add_mod, Nat.mul_mod]
    norm_num
  have hrlt : x % 6 < 6 := Nat.mod_lt x (by norm_num)
  have hr2 : (x % 6) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 6)]
    exact h2
  have hr3 : (x % 6) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd x (by norm_num : 3 ∣ 6)]
    exact h3
  interval_cases h6 : x % 6
  · norm_num at hr2
  · rfl
  · norm_num at hr2
  · norm_num at hr3
  · norm_num at hr2
  · norm_num at hr3

/-- Exact `4 * p` chart spacing on Gaussian `C_5` first-owner fibers. -/
theorem gauss_fiber_spacing (hp : p ∈ quadPrimes gaussAccept b N)
    (hx : x ∈ quadFiber gaussAccept N p) (hy : y ∈ quadFiber gaussAccept N p) (hlt : x < y) :
    4 * p ∣ y - x ∧ y - x < 2 * N := by
  obtain ⟨hxc, hxp⟩ := mem_filter.mp hx
  obtain ⟨hyc, hyp⟩ := mem_filter.mp hy
  have hp_acc : p % 4 = 1 := (mem_filter.mp hp).2
  have h4 : 4 ∣ y - x := (Nat.modEq_iff_dvd' hlt.le).mp
    ((gauss_carrier_mod4 hxc).trans (gauss_carrier_mod4 hyc).symm)
  have hcop : Nat.Coprime 4 p := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hp_acc]
    norm_num
  have hdvd : 4 * p ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd h4 (Nat.dvd_sub hyp hxp)
  have hlo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hxc).1).1).1
  have hhi := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hyc).1).1).2
  exact ⟨hdvd, by linarith [Nat.sub_add_cancel hlt.le]⟩

/-- **Gaussian `C_5` Depleted-Column Open-Pair Extinction:**
For every `p ∈ quadPrimes gaussAccept b N` with `N ≤ 2 * p * (L + 1)` (`p ≥ N / 10` at `L = 4`),
NO pair `x < y` in `quadFiber gaussAccept N p` can have lag exceeding `L` (`y > x + 4 * p * L`)! -/
theorem gauss_open_empty_of_large_prime (hp : p ∈ quadPrimes gaussAccept b N)
    (hx : x ∈ quadFiber gaussAccept N p) (hy : y ∈ quadFiber gaussAccept N p)
    (hcut : N ≤ 2 * p * (L + 1)) : ¬ (x + 4 * p * L < y) := by
  intro hgt
  have hlt : x < y := lt_of_le_of_lt (Nat.le_add_right x (4 * p * L)) hgt
  obtain ⟨⟨k, hk⟩, hwidth⟩ := gauss_fiber_spacing hp hx hy hlt
  have hk_gt : L < k := by
    have h1 : 4 * p * L < 4 * p * k := by linarith [Nat.sub_add_cancel hlt.le]
    exact Nat.lt_of_mul_lt_mul_left h1
  have hlow : 4 * p * (L + 1) ≤ y - x := by
    rw [hk]
    exact Nat.mul_le_mul_left (4 * p) hk_gt
  linarith

/-- Exact `6 * p` chart spacing on Full Eisenstein `C_3` first-owner fibers (for `2 ≤ b`). -/
theorem eisen_fiber_spacing (hb : 2 ≤ b) (hp : p ∈ quadPrimes eisenAccept b N)
    (hx : x ∈ quadFiber eisenAccept N p) (hy : y ∈ quadFiber eisenAccept N p) (hlt : x < y) :
    6 * p ∣ y - x ∧ y - x < 2 * N := by
  obtain ⟨hxc, hxp⟩ := mem_filter.mp hx
  obtain ⟨hyc, hyp⟩ := mem_filter.mp hy
  have hp_gap := (mem_filter.mp hp).1
  have hp_prime : p.Prime := (mem_filter.mp hp_gap).2
  have hp_gt_b : b < p := (mem_Ioc.mp (mem_filter.mp hp_gap).1).1
  have hbp1 : 2 ≤ p - 1 := by
    have h3 : 3 ≤ p := by linarith
    exact Nat.le_sub_one_of_lt (by linarith)
  have h6 : 6 ∣ y - x := (Nat.modEq_iff_dvd' hlt.le).mp
    ((eisen_carrier_mod6 hbp1 hxc).trans (eisen_carrier_mod6 hbp1 hyc).symm)
  have hp_acc : p % 3 = 1 := (mem_filter.mp hp).2
  have hp_gt3 : 3 < p := by
    have h3le : 3 ≤ p := by linarith
    refine lt_of_le_of_ne h3le fun heq => ?_
    rw [← heq] at hp_acc
    norm_num at hp_acc
  have hcop : Nat.Coprime 6 p := by
    refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hdiv
    have h6_eq : 6 = 2 * 3 := by norm_num
    rw [h6_eq] at hdiv
    rcases hp_prime.dvd_mul.mp hdiv with h2 | h3
    · exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_two (by linarith) h2
    · exact Nat.not_dvd_of_pos_of_lt (by norm_num) hp_gt3 h3
  have hdvd : 6 * p ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd h6 (Nat.dvd_sub hyp hxp)
  have hlo := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hxc).1).1).1
  have hhi := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hyc).1).1).2
  exact ⟨hdvd, by linarith [Nat.sub_add_cancel hlt.le]⟩

/-- **Full Eisenstein `C_3` Depleted-Column Open-Pair Extinction:**
For every `p ∈ quadPrimes eisenAccept b N` (`2 ≤ b`) with `N ≤ 3 * p * (L + 1)` (`p ≥ N / 15`
at `L = 4`), NO pair `x < y` in `quadFiber eisenAccept N p` can have lag exceeding `L`! -/
theorem eisen_open_empty_of_large_prime (hb : 2 ≤ b) (hp : p ∈ quadPrimes eisenAccept b N)
    (hx : x ∈ quadFiber eisenAccept N p) (hy : y ∈ quadFiber eisenAccept N p)
    (hcut : N ≤ 3 * p * (L + 1)) : ¬ (x + 6 * p * L < y) := by
  intro hgt
  have hlt : x < y := lt_of_le_of_lt (Nat.le_add_right x (6 * p * L)) hgt
  obtain ⟨⟨k, hk⟩, hwidth⟩ := eisen_fiber_spacing hb hp hx hy hlt
  have hk_gt : L < k := by
    have h1 : 6 * p * L < 6 * p * k := by linarith [Nat.sub_add_cancel hlt.le]
    exact Nat.lt_of_mul_lt_mul_left h1
  have hlow : 6 * p * (L + 1) ≤ y - x := by
    rw [hk]
    exact Nat.mul_le_mul_left (6 * p) hk_gt
  linarith

/-- Single-chart pure-`ℚ` bandwise harmonic drop bound on any sub-interval `a ≤ d`. -/
theorem quad_band_harmonic_drop (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (had : a ≤ d) (lam : ℚ) (hlam : 0 < lam) :
    harmonicQ (quadCut P_acc N (quadCount P_acc N b) a) -
      harmonicQ (quadCut P_acc N (quadCount P_acc N b) d) ≤
      (quadBandEnergy P_acc N b a d + lam ^ 2 * heightRate (quadPrimes P_acc a d)) / (2 * lam) := by
  let m := quadCount P_acc N b
  have h2lam : (0 : ℚ) < 2 * lam := by linarith
  rw [le_div_iff₀ h2lam]
  have htel := quad_telescope (N := N) P_acc had (fun t => harmonicQ (liveRung m t))
  rw [show (harmonicQ (quadCut P_acc N m a) - harmonicQ (quadCut P_acc N m d)) * (2 * lam) =
      2 * lam * (harmonicQ (quadCut P_acc N m a) - harmonicQ (quadCut P_acc N m d)) by ring]
  change 2 * lam * (harmonicQ (liveRung m (quadCount P_acc N a)) -
      harmonicQ (liveRung m (quadCount P_acc N d))) ≤ _
  rw [← htel, quadBandEnergy, heightRate, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  exact live_energy_tick_param hm (quad_rung_tick P_acc hpr) hpr.pos lam hlam

/-- **3.56× Upgraded Single-Chart All-`N` Prime-Free Wall (ALL `M ≥ 1`):**
For either Gaussian `C_5` or Full Eisenstein `C_3`, at `heightRate (quadPrimes P_acc b P) ≤ 52 / 100`,
`quadCount P_acc N P = 0` forces `1744 / 10 ≤ quadEnergy P_acc N b P`! -/
theorem quad_prime_free_wall_174_allM (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 0 < quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ 52 / 100) :
    (1744 / 10 : ℚ) ≤ quadEnergy P_acc N b P := by
  have hdrop := quad_band_harmonic_drop P_acc hm hb (37 / 2) (by norm_num)
  have hcutP : quadCut P_acc N (quadCount P_acc N b) P = liveRung (quadCount P_acc N b) 0 := by
    unfold quadCut; rw [hzero]
  have hcutb : quadCut P_acc N (quadCount P_acc N b) b =
      liveRung (quadCount P_acc N b) (quadCount P_acc N b) := rfl
  rw [hcutb, hcutP] at hdrop
  have hlow := jump_zero_quarter_allM hm
  unfold quadEnergy
  norm_num at hdrop
  linarith

/-- **3.66× Upgraded Single-Chart All-`N` Prime-Free Wall (`M ≥ 100`):**
For either Gaussian `C_5` or Full Eisenstein `C_3`, at `heightRate (quadPrimes P_acc b P) ≤ 52 / 100`,
`quadCount P_acc N P = 0` forces `1797 / 10 ≤ quadEnergy P_acc N b P`! -/
theorem quad_prime_free_wall_179_ge100 (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hm : 100 ≤ quadCount P_acc N b) (hb : b ≤ P)
    (hzero : quadCount P_acc N P = 0)
    (hrho : heightRate (quadPrimes P_acc b P) ≤ 52 / 100) :
    (1797 / 10 : ℚ) ≤ quadEnergy P_acc N b P := by
  have hm0 : 0 < quadCount P_acc N b := by linarith
  have hdrop := quad_band_harmonic_drop P_acc hm0 hb (186 / 10) (by norm_num)
  have hcutP : quadCut P_acc N (quadCount P_acc N b) P = liveRung (quadCount P_acc N b) 0 := by
    unfold quadCut; rw [hzero]
  have hcutb : quadCut P_acc N (quadCount P_acc N b) b =
      liveRung (quadCount P_acc N b) (quadCount P_acc N b) := rfl
  rw [hcutb, hcutP] at hdrop
  have hlow := jump_zero_quarter_ge100 hm
  unfold quadEnergy
  norm_num at hdrop
  linarith

/-- Direct single-chart Legendre prime-existence receiver (`C_5` or `C_3`):
any shell with `quadEnergy < 1744 / 10` at `heightRate ≤ 52 / 100` unconditionally contains a prime! -/
theorem shell_prime_of_quadEnergy_lt_wall (P_acc : ℕ → Prop) [DecidablePred P_acc]
    (hn : 1 < N) (hm : 0 < quadCount P_acc N b) (hb : b ≤ N)
    (hrho : heightRate (quadPrimes P_acc b N) ≤ 52 / 100)
    (hlt : quadEnergy P_acc N b N < 1744 / 10) :
    0 < ((shellSet N).filter Nat.Prime).card := by
  apply shell_prime_pos_of_quadCount_pos P_acc hn
  by_contra h0
  have hzero : quadCount P_acc N N = 0 := Nat.eq_zero_of_not_pos h0
  have hge := quad_prime_free_wall_174_allM P_acc hm hb hzero hrho
  linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
