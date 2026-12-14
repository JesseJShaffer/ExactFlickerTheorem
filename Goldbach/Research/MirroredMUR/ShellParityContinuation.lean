import Goldbach.Research.MirroredMUR.RailCofactorPrefix
import Operations.OMC.NativeOmegaV4_OSPBridge

/-! Predict the factor-count sign from the already known prime sources.
The guard on each pulse retains prime seeds and owns squares exactly at onset.
The subcubic clip may cross any number of square-shell boundaries. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone (bp2Primes)
open LegendreClosure.KorialFTDMFilterBank (wOrthZ wOrthZ_eq_ite_dvd)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP bigOmega5UP_mul)
open LimitsAndBounds.GPFownershipRules (bigOmega_prime_eq_one bigOmega_eq_one_imp_prime)
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)

/-- All species, including higher powers. The transmitted small-prime
bands recover every depth, with the remaining quotient as the final source. -/
theorem factor_count_from_transmitted_depths {W j b : ℕ} (two : 2 ≤ W*j+b) :
    let n := W*j+b
    let f := FlickerFTDMTransmission.transmit W j b
    let tail := n/f.peeledDivisor
    (∑ p ∈ f.support tail, f.depth tail p) = bigOmega5UP n := by
  dsimp only
  obtain ⟨sources, depths⟩ := FlickerFTDMTransmission.transmitted_sources two
  rw [sources]
  exact Finset.sum_congr rfl depths

/-- Retain the physical p-channel only after its own square onset. -/
def onsetPulse (p n : ℕ) : ℤ :=
  if p*p ≤ n then (wOrthZ p n + 1) / (p : ℤ) else 0

theorem onsetPulse_eq {p : ℕ} (positive : 0 < p) (n : ℕ) :
    onsetPulse p n = if p*p ≤ n ∧ p ∣ n then 1 else 0 := by
  have nz : (p : ℤ) ≠ 0 := by exact_mod_cast positive.ne'
  by_cases onset : p*p ≤ n <;> by_cases hit : p ∣ n <;>
    simp [onsetPulse, wOrthZ_eq_ite_dvd, onset, hit, Int.ediv_self nz]

/-- Before any late source enters, every head-clear row has forecast -1. -/
def parityAfter (sources : Finset ℕ) (n : ℕ) : ℤ :=
  -1 + 2 * ∑ p ∈ sources, onsetPulse p n

theorem parityAfter_insert {p : ℕ} {sources : Finset ℕ} (fresh : p ∉ sources) (n : ℕ) :
    parityAfter (insert p sources) n = parityAfter sources n + 2 * onsetPulse p n := by
  rw [parityAfter, Finset.sum_insert fresh, parityAfter]
  ring

/-- The old period, copy, and slot predict the change before the endpoint
is factored. This holds at every translated copy of a primorial step. -/
theorem parityAfter_next_copy (s : PnPlusOneEvolutionStep) {sources : Finset ℕ}
    (fresh : s.p_next ∉ sources) (j b : ℕ) :
    let n := s.W_n*j+b
    parityAfter (insert s.p_next sources) n = parityAfter sources n +
      (if s.p_next*s.p_next ≤ n ∧ j%s.p_next = uniqueStruckCopyIndex s.W_n s.p_next b
       then 2 else 0) := by
  dsimp only
  rw [parityAfter_insert fresh, onsetPulse_eq s.hp_next.pos]
  simp only [next_source_dvd_at_copy s]
  split <;> norm_num

/-- A complete head through z allows small primes themselves. -/
def headOnsetClear (z n : ℕ) : Prop :=
  ∀ p, p.Prime → p ≤ z → p*p ≤ n → ¬p ∣ n

theorem head_clear_iff_no_scheduled_hit (z n : ℕ) :
    headOnsetClear z n ↔ ∀ p ∈ bp2Primes 0 z, onsetPulse p n = 0 := by
  constructor
  · intro clear p hp
    obtain ⟨bounds, pp⟩ := Finset.mem_filter.mp hp
    rw [onsetPulse_eq pp.pos, ite_eq_right]
    exact fun ⟨onset, hit⟩ => clear p pp (Finset.mem_Ioc.mp bounds).2 onset hit
  · intro silent p pp le onset hit
    have zero := silent p (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pp.pos, le⟩, pp⟩)
    simp [onsetPulse_eq pp.pos, onset, hit] at zero

/-- Finite generator table from the project's first-owner test. -/
def scheduledLateSources (z cap : ℕ) : Finset ℕ :=
  (derivedGeneratorFinset cap).filter (fun p => z < p)

theorem scheduled_sources_eq (z cap : ℕ) : scheduledLateSources z cap = bp2Primes z cap := by
  ext p
  simp only [scheduledLateSources, bp2Primes, Finset.mem_filter, Finset.mem_Ioc,
    mem_derivedGeneratorFinset_iff_prime]
  tauto

/-- The head also runs on the finite generator table. Each row has value 0 or 1. -/
def scheduledHeadHits (z n : ℕ) : Finset ℕ :=
  (scheduledLateSources 0 z).filter (fun p => onsetPulse p n ≠ 0)

theorem scheduled_head_empty (z n : ℕ) : scheduledHeadHits z n = ∅ ↔ headOnsetClear z n := by
  rw [head_clear_iff_no_scheduled_hit, scheduledHeadHits, scheduled_sources_eq,
    Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter, not_and, not_not]

theorem prime_clears_head {n : ℕ} (prime : n.Prime) (z : ℕ) : headOnsetClear z n := by
  intro p pp _ sq hit
  obtain rfl := (Nat.prime_dvd_prime_iff_eq pp prime).mp hit
  nlinarith [prime.two_le]

private theorem positive_factor_count {n : ℕ} (two : 2 ≤ n) : 0 < bigOmega5UP n := by
  have pp := Nat.minFac_prime (Nat.lt_of_succ_le two).ne'
  have product := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have co : 0 < n/n.minFac := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at product
    rw [← product] at two
    exact Nat.not_succ_le_zero 1 two
  have one : bigOmega5UP n.minFac = 1 := bigOmega_prime_eq_one pp
  calc
    0 < bigOmega5UP n.minFac + bigOmega5UP (n/n.minFac) := by
      rw [one]
      exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)
    _ = bigOmega5UP n := (bigOmega5UP_mul pp.pos co).symm.trans (congrArg bigOmega5UP product)

/-- On a subcubic clip each head-clear composite supplies its two actual
prime factors. Equal factors are allowed. -/
theorem subcubic_composite_factors {z n : ℕ} (two : 2 ≤ n) (cube : n < (z+1)^3)
    (clear : headOnsetClear z n) (composite : ¬n.Prime) :
    ∃ q r, q.Prime ∧ r.Prime ∧ z < q ∧ q ≤ r ∧ q*r = n ∧ bigOmega5UP n = 2 := by
  let q := n.minFac
  let r := n/q
  have prime : q.Prime := Nat.minFac_prime (Nat.lt_of_succ_le two).ne'
  have sq : q*q ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (Nat.lt_of_lt_of_le Nat.zero_lt_two two) composite
  have above : z < q := lt_of_not_ge (fun small => clear q prime small sq (Nat.minFac_dvd n))
  have order : q ≤ r := (Nat.le_div_iff_mul_le prime.pos).mpr sq
  have rp : 2 ≤ r := prime.two_le.trans order
  have product : q*r = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have cap := Operations.OMC.NativeOmegaV4_OSPBridge.rough_lower_bound_pow_bigOmega
    (Nat.le_trans (Nat.le_succ 1) two)
    (fun p pp hit => above.trans_le (Nat.minFac_le_of_dvd pp.two_le hit))
  have fewer : bigOmega5UP n < 3 := by
    by_contra! many
    exact cube.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos z : 0 < z+1) many).trans cap)
  have qOne : bigOmega5UP q = 1 := bigOmega_prime_eq_one prime
  have add := bigOmega5UP_mul (m := q) (n := r) prime.pos (Nat.lt_of_lt_of_le Nat.zero_lt_two rp)
  rw [product, qOne] at add
  have positive := positive_factor_count rp
  have rOne : bigOmega5UP r = 1 := by
    have hlt : bigOmega5UP r + 1 < 3 := by rw [Nat.add_comm, ← add]; exact fewer
    exact le_antisymm (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ hlt))
      (Nat.succ_le_of_lt positive)
  have nTwo : bigOmega5UP n = 2 := add.trans (congrArg (1 + ·) rOne)
  exact ⟨q, r, prime, bigOmega_eq_one_imp_prime rp rOne, above, order, product, nTwo⟩

/-- The forecast through the square root equals the native Liouville sign
and decides primality throughout the head-clear subcubic carrier. -/
theorem forecast_factor_parity {z B n : ℕ} (two : 2 ≤ n) (top : n ≤ B)
    (cube : n < (z+1)^3) (clear : headOnsetClear z n) :
    parityAfter (bp2Primes z B.sqrt) n = (-1 : ℤ)^bigOmega5UP n ∧
    parityAfter (bp2Primes z B.sqrt) n = if n.Prime then -1 else 1 := by
  classical
  by_cases prime : n.Prime
  · have zero (p : ℕ) (hp : p ∈ bp2Primes z B.sqrt) : onsetPulse p n = 0 := by
      have pp := (Finset.mem_filter.mp hp).2
      rw [onsetPulse_eq pp.pos, ite_eq_right]
      rintro ⟨sq, hit⟩
      obtain rfl := (Nat.prime_dvd_prime_iff_eq pp prime).mp hit
      nlinarith [prime.two_le]
    have one : bigOmega5UP n = 1 := bigOmega_prime_eq_one prime
    simp [parityAfter, Finset.sum_eq_zero zero, one, prime]
  · obtain ⟨q, r, pq, pr, above, order, product, twoFactors⟩ :=
      subcubic_composite_factors two cube clear prime
    have qsq : q*q ≤ n := product ▸ Nat.mul_le_mul_left q order
    have member : q ∈ bp2Primes z B.sqrt := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨above, Nat.le_sqrt.mpr (qsq.trans top)⟩, pq⟩
    have own : onsetPulse q n = 1 := by
      rw [onsetPulse_eq pq.pos, ite_eq_left ⟨qsq, ⟨r, product.symm⟩⟩]
    have unique (p : ℕ) (hp : p ∈ bp2Primes z B.sqrt) (different : p ≠ q) : onsetPulse p n = 0 := by
      have pp := (Finset.mem_filter.mp hp).2
      rw [onsetPulse_eq pp.pos, ite_eq_right]
      rintro ⟨sq, hit⟩
      rw [← product] at hit sq
      rcases pp.dvd_mul.mp hit with left | right
      · exact different ((Nat.prime_dvd_prime_iff_eq pp pq).mp left)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq pp pr).mp right
        have rev := Nat.le_of_mul_le_mul_right sq pr.pos
        exact different (le_antisymm rev order)
    have sum := Finset.sum_eq_single_of_mem q member unique
    simp [parityAfter, sum, own, prime, twoFactors]

/-- The parity forecast agrees with the complete FTDM receiver at its
actual wave quotient and phase. -/
theorem forecast_received_parity {z B W j b : ℕ} (width : 0 < W)
    (two : 2 ≤ W*j+b) (top : W*j+b ≤ B) (cube : W*j+b < (z+1)^3)
    (clear : headOnsetClear z (W*j+b)) :
    parityAfter (bp2Primes z B.sqrt) (W*j+b) =
      (-1 : ℤ)^(FlickerFTDMTransmission.receive W (FlickerFTDMTransmission.transmit W j b)).bigOmega := by
  rw [FlickerFTDMTransmission.receive_transmit]
  have native := (FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound
    width two).2.2.2.2.2.2.2.1.1
  rw [native]
  exact (forecast_factor_parity two top cube clear).1

/-- Update both wings at the same target. A strike on both arms returns
one full pair unit (four in the unnormalized product). -/
theorem paired_forecast_insert {p : ℕ} {sources : Finset ℕ} (fresh : p ∉ sources) (E a : ℕ) :
    (1-parityAfter (insert p sources) a)*(1-parityAfter (insert p sources) (E-a)) =
      (1-parityAfter sources a)*(1-parityAfter sources (E-a)) -
      2*onsetPulse p a*(1-parityAfter sources (E-a)) -
      2*onsetPulse p (E-a)*(1-parityAfter sources a) + 4*onsetPulse p a*onsetPulse p (E-a) := by
  rw [parityAfter_insert fresh, parityAfter_insert fresh]
  ring

/-- On any oriented physical clip with both arms head-clear, the complete
forecast counts exactly the received Goldbach pairs. The two arms may
use different cube heads and square-root cutoffs. -/
theorem paired_forecast_counts_winners {E width zL zU BL BU : ℕ} (pos : 0 < width) (D : Finset ℕ)
    (oriented : ∀ a ∈ D, 2 ≤ a ∧ a ≤ E/2)
    (lower : ∀ a ∈ D, a ≤ BL ∧ a < (zL+1)^3 ∧ headOnsetClear zL a)
    (upper : ∀ a ∈ D, E-a ≤ BU ∧ E-a < (zU+1)^3 ∧ headOnsetClear zU (E-a)) :
    (∑ a ∈ D, (1-parityAfter (bp2Primes zL BL.sqrt) a)*
      (1-parityAfter (bp2Primes zU BU.sqrt) (E-a))) =
      4 * ((D.filter (fun a => a ∈ FlickerFTDMTransmission.frameWinners width E)).card : ℤ) := by
  classical
  have row (a : ℕ) (ha : a ∈ D) :
      (1-parityAfter (bp2Primes zL BL.sqrt) a)*(1-parityAfter (bp2Primes zU BU.sqrt) (E-a)) =
      if a ∈ FlickerFTDMTransmission.frameWinners width E then (4 : ℤ) else 0 := by
    obtain ⟨lo, half⟩ := oriented a ha
    obtain ⟨tl, cl, hl⟩ := lower a ha
    obtain ⟨tu, cu, hu⟩ := upper a ha
    have hi2 : 2 ≤ E - a := Nat.le_sub_of_add_le (calc
      2 + a ≤ a + a := Nat.add_le_add_right lo a
      _ = 2 * a := by ring
      _ ≤ 2 * (E / 2) := Nat.mul_le_mul_left 2 half
      _ ≤ E := Nat.mul_div_le E 2)
    simp only [(forecast_factor_parity lo tl cl hl).2,
      (forecast_factor_parity hi2 tu cu hu).2,
      ForwardBitmapStepping.mem_frameWinners pos]
    by_cases p : a.Prime <;> by_cases q : (E-a).Prime <;> simp [p, q, lo, half]
  rw [Finset.sum_congr rfl row, ← Finset.sum_filter]
  simp [mul_comm]

/-- Select the physical carrier entirely from the known head-channel schedule. -/
def forecastPairBank (E z : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (E/2)).filter (fun a => scheduledHeadHits z a = ∅ ∧ scheduledHeadHits z (E-a) = ∅)

/-- At a prescribed target one common head and source table predicts the
complete received count. Its only size condition involves E and z. -/
theorem complete_pair_forecast {E z width : ℕ} (pos : 0 < width) (cube : E < (z+1)^3) :
    (∑ a ∈ forecastPairBank E z, (1-parityAfter (scheduledLateSources z E.sqrt) a)*
      (1-parityAfter (scheduledLateSources z E.sqrt) (E-a))) =
      4 * ((FlickerFTDMTransmission.frameWinners width E).card : ℤ) := by
  classical
  let D := forecastPairBank E z
  have oriented {a : ℕ} (ha : a ∈ D) := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have lower (a : ℕ) (ha : a ∈ D) : a ≤ E ∧ a < (z+1)^3 ∧ headOnsetClear z a := by
    have hle : a ≤ E := (oriented ha).2.trans (Nat.div_le_self E 2)
    exact ⟨hle, hle.trans_lt cube, (scheduled_head_empty ..).mp (Finset.mem_filter.mp ha).2.1⟩
  have upper (a : ℕ) (ha : a ∈ D) : E-a ≤ E ∧ E-a < (z+1)^3 ∧ headOnsetClear z (E-a) :=
    ⟨Nat.sub_le .., (Nat.sub_le ..).trans_lt cube, (scheduled_head_empty ..).mp (Finset.mem_filter.mp ha).2.2⟩
  have same : D.filter (fun a => a ∈ FlickerFTDMTransmission.frameWinners width E) =
      FlickerFTDMTransmission.frameWinners width E := by
    ext a
    constructor
    · exact fun ha => (Finset.mem_filter.mp ha).2
    · intro win
      obtain ⟨bounds, l, u⟩ := (ForwardBitmapStepping.mem_frameWinners pos).mp win
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr bounds, (scheduled_head_empty ..).mpr (prime_clears_head l z),
          (scheduled_head_empty ..).mpr (prime_clears_head u z)⟩, win⟩
  simpa only [scheduled_sources_eq, same] using
    paired_forecast_counts_winners pos D (fun _ ha => oriented ha) lower upper

/-- A single arm gives a prime-count forecast for any physical interval
from its source schedule. In particular it applies between consecutive squares. -/
theorem complete_interval_forecast {L H z : ℕ} (bottom : 2 ≤ L) (cube : H < (z+1)^3) :
    let D := (Finset.Icc L H).filter (fun n => scheduledHeadHits z n = ∅)
    (∑ n ∈ D, (1-parityAfter (scheduledLateSources z H.sqrt) n)) =
      2 * (((Finset.Icc L H).filter Nat.Prime).card : ℤ) := by
  classical
  intro D
  rw [scheduled_sources_eq]
  have row (n : ℕ) (hn : n ∈ D) :
      1-parityAfter (bp2Primes z H.sqrt) n = if n.Prime then (2 : ℤ) else 0 := by
    obtain ⟨interval, clear⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp interval
    rw [(forecast_factor_parity (bottom.trans lo) hi (hi.trans_lt cube)
      ((scheduled_head_empty z n).mp clear)).2]
    split <;> norm_num
  have same : D.filter Nat.Prime = (Finset.Icc L H).filter Nat.Prime := by
    ext n
    simp only [D, Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨here, _, prime⟩
      exact ⟨here, prime⟩
    · rintro ⟨here, prime⟩
      exact ⟨here, (scheduled_head_empty z n).mpr (prime_clears_head prime z), prime⟩
  rw [Finset.sum_congr rfl row, ← Finset.sum_filter]
  simp [same, mul_comm]

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
