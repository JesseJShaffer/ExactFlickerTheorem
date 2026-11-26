import Goldbach.Research.MirroredMUR.ShellParityContinuation
import Goldbach.Research.MirroredMUR.ShellIndexSlack

/-! Forward square-shell prediction. A physical late owner is read from
the earlier Goldbach pair table at an explicitly predicted factor midpoint.
The first possible midpoint gives the near-square exclusion across sources. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP bigOmega5UP_mul)
open LimitsAndBounds.GPFownershipRules (bigOmega_prime_eq_one bigOmega_eq_one_imp_prime)

/-- Phase of the shell's first address and the displacement to the next shell. -/
def shellClock (m S : ℕ) : ℕ × ℕ := ((S^2+1)%m, (2*S+1)%m)

theorem shell_clock_advance (m S : ℕ) :
    shellClock m (S+1) = (((shellClock m S).1+(shellClock m S).2)%m,
      ((shellClock m S).2+2)%m) := by
  simp only [shellClock, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  congr 1
  ring

/-- One retained shell phase forecasts every threshold p^e on every
subsequent shell at offset i from its first address. -/
theorem future_shell_depth_pulse {p : ℕ} (pos : 0 < p) (W e S h i : ℕ) :
    PairedFTDMWave.clockPulse W p e ((S+h)^2+1+i) =
      if ((shellClock (p^e) S).1+h*(2*S+h)+i)%(p^e) = 0 then 1 else 0 := by
  rw [PairedFTDMWave.clockPulse_eq pos]
  simp only [Nat.dvd_iff_mod_eq_zero, shellClock, Nat.add_assoc, Nat.mod_add_mod]
  rw [show (S+h)^2+(1+i) = S^2+(1+(h*(2*S+h)+i)) by ring]

theorem head_clear_product_iff_cofactor_prime {z q r : ℕ} (prime : q.Prime)
    (above : z < q) (order : q ≤ r) (cube : q*r < (z+1)^3) :
    headOnsetClear z (q*r) ↔ r.Prime := by
  have r2 := prime.two_le.trans order
  constructor
  · intro clear
    have composite := Nat.not_prime_mul prime.ne_one (by omega : r ≠ 1)
    have size : 2 ≤ q*r := by nlinarith [prime.two_le]
    obtain ⟨_, _, _, _, _, _, _, two⟩ := subcubic_composite_factors size cube clear composite
    have one : bigOmega5UP q = 1 := bigOmega_prime_eq_one prime
    rw [bigOmega5UP_mul prime.pos (by omega), one] at two
    apply bigOmega_eq_one_imp_prime r2
    change bigOmega5UP r = 1
    omega
  · intro rp p pp small _ hit
    rcases pp.dvd_mul.mp hit with l | u
    · have := (Nat.prime_dvd_prime_iff_eq pp prime).mp l
      omega
    · have := (Nat.prime_dvd_prime_iff_eq pp rp).mp u
      omega

/-- The admissible displacements of the factor midpoint above S=q+j. -/
def shellRise (q j h : ℕ) : Prop := j^2 < 2*q*h ∧ 2*q*h ≤ 2*q+j*(j+2)

theorem shell_rise_range {q : ℕ} (pos : 0 < q) (j h : ℕ) :
    shellRise q j h ↔ j^2/(2*q) < h ∧ h ≤ (2*q+j*(j+2))/(2*q) := by
  have p : 0 < 2*q := by omega
  simp only [shellRise, Nat.div_lt_iff_lt_mul p, Nat.le_div_iff_mul_le p, Nat.mul_comm h (2*q)]

theorem shell_rise_iff_physical_clip (q j h : ℕ) :
    shellRise q j h ↔ (q+j)^2 < q*(q+2*j+2*h) ∧ q*(q+2*j+2*h) < (q+j+1)^2 := by
  unfold shellRise
  constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> nlinarith

/-- Each late loss carries a Goldbach pair at twice its factor midpoint,
and its displacement below that midpoint's square is a square. -/
theorem shell_factor_pair_geometry (q j h : ℕ) :
    q+(q+2*j+2*h) = 2*(q+j+h) ∧
    q*(q+2*j+2*h)+(j+h)^2 = (q+j+h)^2 := by
  constructor <;> ring

/-- Odd physical multiples, including higher composite species, have
exactly these possible factor midpoints even before a cube head is chosen. -/
theorem odd_shell_multiple_iff_rises {q j n : ℕ} (oq : q%2 = 1) (on : n%2 = 1) :
    ((q+j)^2 < n ∧ n < (q+j+1)^2 ∧ q ∣ n) ↔
      ∃ h, shellRise q j h ∧ n = q*(q+2*j+2*h) := by
  constructor
  · rintro ⟨lo, hi, ⟨r, rfl⟩⟩
    have ro : r%2 = 1 := by simpa [Nat.mul_mod _ _ 2, oq] using on
    have grows : q+2*j < r := Nat.lt_of_mul_lt_mul_left (by nlinarith : q*(q+2*j) < q*r)
    let h := (r-(q+2*j))/2
    have eq : r = q+2*j+2*h := by dsimp only [h]; omega
    exact ⟨h, (shell_rise_iff_physical_clip q j h).mpr (eq ▸ ⟨lo, hi⟩), congrArg (q*·) eq⟩
  · rintro ⟨h, rank, rfl⟩
    obtain ⟨lo, hi⟩ := (shell_rise_iff_physical_clip q j h).mp rank
    exact ⟨lo, hi, dvd_mul_right ..⟩

/-- Exact remote placement from the smaller cofactor prime table. This
includes all midpoint displacements when additional rows enter the shell. -/
theorem shell_owner_from_earlier_pair {z q j n : ℕ} (prime : q.Prime)
    (oddSource : 3 ≤ q) (above : z < q) (cube : n < (z+1)^3) :
    ((q+j)^2 < n ∧ n < (q+j+1)^2 ∧ headOnsetClear z n ∧ onsetPulse q n = 1) ↔
    ∃ h, shellRise q j h ∧ (q+2*j+2*h).Prime ∧ n = q*(q+2*j+2*h) := by
  constructor
  · rintro ⟨lo, hi, clear, struck⟩
    have hit : q ∣ n := by
      by_contra miss
      simp [onsetPulse_eq prime.pos, miss] at struck
    obtain ⟨r, rfl⟩ := hit
    have front : q*q ≤ (q+j)^2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have order : q ≤ r := Nat.le_of_mul_le_mul_left (front.trans lo.le) prime.pos
    have rp := (head_clear_product_iff_cofactor_prime prime above order cube).mp clear
    have qo := prime.eq_two_or_odd.resolve_left (by omega)
    have ro := rp.eq_two_or_odd.resolve_left (by omega)
    have both : (q*r)%2 = 1 := by rw [Nat.mul_mod, qo, ro]
    obtain ⟨h, rank, physical⟩ := (odd_shell_multiple_iff_rises qo both).mp
      ⟨lo, hi, dvd_mul_right ..⟩
    exact ⟨h, rank, Nat.eq_of_mul_eq_mul_left prime.pos physical ▸ rp, physical⟩
  · rintro ⟨h, rank, rp, rfl⟩
    obtain ⟨lo, hi⟩ := (shell_rise_iff_physical_clip q j h).mp rank
    have order : q ≤ q+2*j+2*h := by omega
    refine ⟨lo, hi, (head_clear_product_iff_cofactor_prime prime above order cube).mpr rp, ?_⟩
    rw [onsetPulse_eq prime.pos, ite_eq_left ⟨Nat.mul_le_mul_left q order, dvd_mul_right ..⟩]

/-- The earlier table is the native two-arm FTDM. Its target is strictly
smaller than the composite address that its two factors predict. -/
theorem shell_owner_iff_earlier_frame {z q j n width : ℕ} (pos : 0 < width)
    (prime : q.Prime) (oddSource : 3 ≤ q) (above : z < q) (cube : n < (z+1)^3) :
    ((q+j)^2 < n ∧ n < (q+j+1)^2 ∧ headOnsetClear z n ∧ onsetPulse q n = 1) ↔
      ∃ h, shellRise q j h ∧ q ∈ FlickerFTDMTransmission.frameWinners width (2*(q+j+h)) ∧
        2*(q+j+h) < n ∧ n = q*(q+2*j+2*h) := by
  rw [shell_owner_from_earlier_pair prime oddSource above cube]
  have companion (h : ℕ) : 2*(q+j+h)-q = q+2*j+2*h := by omega
  constructor
  · rintro ⟨h, rank, rp, rfl⟩
    refine ⟨h, rank, (ForwardBitmapStepping.mem_frameWinners pos).mpr
      ⟨⟨prime.two_le, by omega⟩, prime, companion h ▸ rp⟩, ?_, rfl⟩
    have := Nat.mul_le_mul_right (q+2*j+2*h) oddSource
    omega
  · rintro ⟨h, rank, win, _, eq⟩
    exact ⟨h, rank, companion h ▸ (ForwardBitmapStepping.mem_frameWinners pos |>.mp win).2.2, eq⟩

/-- This is the exact one-midpoint regime j²+4j < 2S, with S=q+j. -/
theorem only_first_shell_rise {q j h : ℕ} (near : j*(j+2) < 2*q) :
    shellRise q j h ↔ h = 1 := by
  constructor
  · rintro ⟨lo, hi⟩
    by_contra diff
    have pos : 0 < h := by
      by_contra! zero
      rw [Nat.eq_zero_of_le_zero zero, Nat.mul_zero] at lo
      omega
    have prod := Nat.mul_le_mul_left (2*q) (by omega : 2 ≤ h)
    omega
  · rintro rfl
    simp only [shellRise, mul_one]
    constructor <;> nlinarith

theorem odd_near_multiple_iff_square {q j n : ℕ} (oq : q%2 = 1) (on : n%2 = 1)
    (near : j*(j+2) < 2*q) :
    ((q+j)^2 < n ∧ n < (q+j+1)^2 ∧ q ∣ n) ↔ n+(j+1)^2 = (q+j+1)^2 := by
  rw [odd_shell_multiple_iff_rises oq on]
  have geom := (shell_factor_pair_geometry q j 1).2
  constructor
  · rintro ⟨h, rank, eq⟩
    obtain rfl := (only_first_shell_rise near).mp rank
    exact eq ▸ geom
  · intro eq
    exact ⟨1, (only_first_shell_rise near).mpr rfl, by omega⟩

/-- The complete near-source bank can strike only square deficits below
the upper square. At the entry shell j=0, this is exactly its last address. -/
theorem near_owner_square_prediction {z q j n : ℕ} (prime : q.Prime)
    (oddSource : 3 ≤ q) (above : z < q) (cube : n < (z+1)^3) (near : j*(j+2) < 2*q) :
    ((q+j)^2 < n ∧ n < (q+j+1)^2 ∧ headOnsetClear z n ∧ onsetPulse q n = 1) ↔
      (q+2*j+2).Prime ∧ n+(j+1)^2 = (q+j+1)^2 := by
  rw [shell_owner_from_earlier_pair prime oddSource above cube]
  have geom := (shell_factor_pair_geometry q j 1).2
  simp only [mul_one] at geom
  constructor
  · rintro ⟨h, rank, rp, eq⟩
    obtain rfl := (only_first_shell_rise near).mp rank
    simpa only [mul_one, eq] using And.intro rp geom
  · rintro ⟨rp, square⟩
    exact ⟨1, (only_first_shell_rise near).mpr rfl, by simpa using rp,
      by simp only [mul_one]; omega⟩

/-- For every near owner at once, any head-clear candidate with a
nonsquare deficit is protected from this entire tail of scheduled sources. -/
theorem nonsquare_deficit_clears_near_owners {z S n : ℕ} (lo : S^2 < n) (hi : n < (S+1)^2)
    (cube : n < (z+1)^3) (clear : headOnsetClear z n)
    (deficit : ∀ k : ℕ, n+k^2 ≠ (S+1)^2) :
    ∀ q j, q.Prime → 3 ≤ q → z < q → S = q+j → j*(j+2) < 2*q → onsetPulse q n = 0 := by
  rintro q j prime oddSource above rfl near
  by_contra fired
  have hit : onsetPulse q n = 1 := by
    rw [onsetPulse_eq prime.pos] at fired ⊢
    split at fired <;> simp_all
  exact deficit (j+1) ((near_owner_square_prediction prime oddSource above cube near).mp
    ⟨lo, hi, clear, hit⟩).2

private theorem proper_square_deficit_composite {m k n : ℕ} (proper : k+1 < m)
    (eq : n+k^2 = m^2) : ¬n.Prime := by
  have prod : (m-k)*(m+k) = n := by
    have sum := Nat.sub_add_cancel (show k ≤ m by omega)
    nlinarith only [eq, congrArg (fun v : ℕ => v*(m+k)) sum]
  exact prod ▸ Nat.not_prime_mul (by omega : m-k ≠ 1) (by omega : m+k ≠ 1)

/-- For S at least three, every square deficit in the shell is a genuine
factorization with both factors at least two. -/
theorem prime_shell_deficit_nonsquare {S n : ℕ} (large : 3 ≤ S) (lo : S^2 < n)
    (prime : n.Prime) (k : ℕ) : n+k^2 ≠ (S+1)^2 := by
  intro eq
  have less : k < S := by
    by_contra! ge
    have le := Nat.pow_le_pow_left ge 2
    nlinarith [Nat.mul_le_mul_left S large]
  exact proper_square_deficit_composite (by omega : k+1 < S+1) eq prime

theorem missed_shell_owner {S t n : ℕ} (large : 3 ≤ S)
    (lo : S^2 < n) (hi : n < (S+1)^2) (odd : n%2 = 1) (comp : ¬n.Prime)
    (head : scheduledHeadHits (S-(t+1)) n = ∅) :
    ∃ q j, q.Prime ∧ q%2 = 1 ∧ q ∣ n ∧ S = q+j ∧ j ≤ t := by
  have three : 3 ≤ n := by nlinarith
  let q := n.minFac
  have prime : q.Prime := Nat.minFac_prime (by omega)
  have hit : q ∣ n := Nat.minFac_dvd n
  have sq : q*q ≤ n := by simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) comp
  have top : q ≤ S := by
    by_contra! past
    have bound := Nat.mul_le_mul (show S+1 ≤ q by omega) (show S+1 ≤ q by omega)
    nlinarith
  have oq : q%2 = 1 := prime.eq_two_or_odd.resolve_left fun eq =>
    (by have even := Nat.dvd_iff_mod_eq_zero.mp (eq ▸ hit : 2 ∣ n); omega)
  have late : S-(t+1) < q := by
    by_contra! early
    exact (scheduled_head_empty ..).mp head q prime early sq hit
  exact ⟨q, S-q, prime, oq, hit, by omega, by omega⟩

/-- A uniform shorter primality test on the full odd shell. The single
square-deficit test eliminates every possible least factor in the omitted
tail. The remaining rows are scanned only through S-(t+1). -/
theorem prime_iff_short_shell_forecast {S t n : ℕ} (large : 3 ≤ S)
    (lo : S^2 < n) (hi : n < (S+1)^2) (band : t*(t+4) < 2*S) :
    n.Prime ↔ n%2 = 1 ∧ (∀ k : ℕ, n+k^2 ≠ (S+1)^2) ∧ scheduledHeadHits (S-(t+1)) n = ∅ := by
  have three : 3 ≤ n := by nlinarith
  constructor
  · intro prime
    exact ⟨prime.eq_two_or_odd.resolve_left (by omega), prime_shell_deficit_nonsquare large lo prime,
      (scheduled_head_empty ..).mpr (prime_clears_head prime _)⟩
  · rintro ⟨odd, deficit, head⟩
    by_contra comp
    obtain ⟨q, j, _, oq, hit, center, small⟩ := missed_shell_owner large lo hi odd comp head
    have monotone := Nat.mul_le_mul small (by omega : j+4 ≤ t+4)
    have near : j*(j+2) < 2*q := by nlinarith only [center, monotone, band]
    exact deficit (j+1) (center ▸ (odd_near_multiple_iff_square oq odd near).mp
      ⟨center ▸ lo, center ▸ hi, hit⟩)

/-- H consecutive square centers replace a uniformly bounded tail of
source rows. The proper-factor guard permits arbitrary H, even when the
center reaches the trivial representation of a prime as a difference of squares. -/
theorem prime_iff_square_window {S t H n : ℕ} (large : 3 ≤ S)
    (lo : S^2 < n) (hi : n < (S+1)^2) (band : t*(t+2+2*H) < 2*S*H) :
    n.Prime ↔ n%2 = 1 ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ k, k+1 < S+h → n+k^2 ≠ (S+h)^2) ∧
      scheduledHeadHits (S-(t+1)) n = ∅ := by
  constructor
  · intro prime
    have three : 3 ≤ n := by nlinarith
    exact ⟨prime.eq_two_or_odd.resolve_left (by omega), fun _ _ _ _ proper eq =>
      proper_square_deficit_composite proper eq prime, (scheduled_head_empty ..).mpr (prime_clears_head prime _)⟩
  · rintro ⟨odd, squareFree, head⟩
    by_contra comp
    obtain ⟨q, j, pq, oq, hit, center, small⟩ := missed_shell_owner large lo hi odd comp head
    subst S
    obtain ⟨h, rank, physical⟩ := (odd_shell_multiple_iff_rises oq odd).mp ⟨lo, hi, hit⟩
    obtain ⟨above, below⟩ := rank
    have positive : 1 ≤ h := by
      by_contra! no
      rw [show h = 0 by omega, Nat.mul_zero] at above
      omega
    have monotone := Nat.mul_le_mul small (by omega : j+2+2*H ≤ t+2+2*H)
    have near : j*(j+2) < 2*q*H := by nlinarith only [monotone, band]
    have inside : h ≤ H := by
      by_contra! after
      have missing := Nat.mul_le_mul_left (2*q) (show H+1 ≤ h by omega)
      nlinarith only [near, below, missing]
    have geom := (shell_factor_pair_geometry q j h).2
    exact squareFree h positive inside (j+h) (by have := pq.two_le; omega) (physical ▸ geom)

/-- Both wings of the native Goldbach read can independently omit their
near-square source tails. The tests depend only on the two physical clips. -/
theorem paired_short_shell_forecast {E a width L U t v : ℕ} (pos : 0 < width)
    (oriented : 2 ≤ a ∧ a ≤ E/2) (l3 : 3 ≤ L) (u3 : 3 ≤ U)
    (lower : L^2 < a ∧ a < (L+1)^2) (upper : U^2 < E-a ∧ E-a < (U+1)^2)
    (lb : t*(t+4) < 2*L) (ub : v*(v+4) < 2*U) :
    a ∈ FlickerFTDMTransmission.frameWinners width E ↔
      (a%2 = 1 ∧ (∀ k : ℕ, a+k^2 ≠ (L+1)^2) ∧ scheduledHeadHits (L-(t+1)) a = ∅) ∧
      ((E-a)%2 = 1 ∧ (∀ k : ℕ, (E-a)+k^2 ≠ (U+1)^2) ∧ scheduledHeadHits (U-(v+1)) (E-a) = ∅) := by
  rw [ForwardBitmapStepping.mem_frameWinners pos, prime_iff_short_shell_forecast l3 lower.1 lower.2 lb,
    prime_iff_short_shell_forecast u3 upper.1 upper.2 ub, and_iff_right oriented]

/-- Choose the largest t in the proved one-midpoint range. -/
def shellSourceCutoff (S : ℕ) : ℕ := S+1-(2*S+3).sqrt

theorem canonical_shell_band {S : ℕ} (large : 3 ≤ S) :
    let t := (2*S+3).sqrt-2
    t*(t+4) < 2*S ∧ shellSourceCutoff S = S-(t+1) := by
  intro t
  have enough : 2 ≤ (2*S+3).sqrt := Nat.le_sqrt.mpr (by omega)
  have cap := Nat.sqrt_le (2*S+3)
  have eq : (2*S+3).sqrt = t+2 := by dsimp only [t]; omega
  constructor
  · rw [eq] at cap
    nlinarith
  · unfold shellSourceCutoff
    omega

/-- Compute the square exclusion with a single integer square root.
All remaining sources are generated at or below the shortened cutoff. -/
def shortShellForecast (S : ℕ) : Finset ℕ :=
  (Finset.Ioo (S^2) ((S+1)^2)).filter (fun n =>
    let d := (S+1)^2-n
    n%2 = 1 ∧ d.sqrt^2 ≠ d ∧ scheduledHeadHits (shellSourceCutoff S) n = ∅)

/-- Exact forward prime set on the complete open square shell, for every
S at least three. The construction reads no endpoint prime labels. -/
theorem short_shell_forecast_eq_primes {S : ℕ} (large : 3 ≤ S) :
    shortShellForecast S = (Finset.Ioo (S^2) ((S+1)^2)).filter Nat.Prime := by
  obtain ⟨band, cap⟩ := canonical_shell_band large
  ext n
  simp only [shortShellForecast, Finset.mem_filter, Finset.mem_Ioo]
  apply and_congr_right
  rintro ⟨lo, hi⟩
  rw [prime_iff_short_shell_forecast large lo hi band, cap]
  have square : ((S+1)^2-n).sqrt^2 ≠ (S+1)^2-n ↔ ∀ k : ℕ, n+k^2 ≠ (S+1)^2 := by
    constructor
    · intro off k eq
      have d : (S+1)^2-n = k^2 := by omega
      apply off
      rw [d, Nat.sqrt_eq']
    · intro no eq
      exact no ((S+1)^2-n).sqrt (by omega)
  rw [square]

/-- Reflect the two executable forecasts at a prescribed target. -/
theorem short_forecasts_match_iff_pair {E a width L U : ℕ} (pos : 0 < width)
    (oriented : 2 ≤ a ∧ a ≤ E/2) (l3 : 3 ≤ L) (u3 : 3 ≤ U)
    (lower : L^2 < a ∧ a < (L+1)^2) (upper : U^2 < E-a ∧ E-a < (U+1)^2) :
    a ∈ shortShellForecast L ∧ E-a ∈ shortShellForecast U ↔
      a ∈ FlickerFTDMTransmission.frameWinners width E := by
  simp only [short_shell_forecast_eq_primes l3, short_shell_forecast_eq_primes u3,
    Finset.mem_filter, Finset.mem_Ioo, lower, upper, ForwardBitmapStepping.mem_frameWinners pos,
    oriented, true_and]

theorem legendre_iff_short_forecast_nonempty :
    LegendreClosure.LegendreSingleSquareShellCapstone.LegendreConjectureTarget ↔
      ∀ S ≥ 3, (shortShellForecast S).Nonempty := by
  constructor
  · intro hypothesis S large
    obtain ⟨p, lo, hi, prime⟩ := hypothesis S (by omega)
    rw [short_shell_forecast_eq_primes large]
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by simpa only [sq] using And.intro lo hi),
      prime⟩⟩
  · intro supply S pos
    by_cases large : 3 ≤ S
    · obtain ⟨p, hp⟩ := supply S large
      rw [short_shell_forecast_eq_primes large] at hp
      obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp hp
      obtain ⟨lo, hi⟩ := Finset.mem_Ioo.mp bounds
      exact ⟨p, by simpa only [sq] using lo, by simpa only [sq] using hi, prime⟩
    · rcases (show S = 1 ∨ S = 2 by omega) with rfl | rfl
      · exact ⟨2, by norm_num, by norm_num, Nat.prime_two⟩
      · exact ⟨5, by norm_num, by norm_num, by norm_num⟩

/-- This score uses the prospective generator table, square onsets and
head-clear physical addresses in the current open shell. -/
def shellForecastScore (S z : ℕ) : ℤ :=
  ∑ n ∈ (Finset.Icc (S^2+1) (shellTop S)).filter (fun n => scheduledHeadHits z n = ∅),
    (1-parityAfter (scheduledLateSources z (shellTop S).sqrt) n)

theorem shell_forecast_positive_iff {S z : ℕ} (pos : 1 ≤ S) (cube : shellTop S < (z+1)^3) :
    0 < shellForecastScore S z ↔ ∃ p, p.Prime ∧ S^2 < p ∧ p < (S+1)^2 := by
  have cap := complete_interval_forecast (L := S^2+1) (by nlinarith : 2 ≤ S^2+1) cube
  change shellForecastScore S z = _ at cap
  rw [cap]
  have limit : shellTop S + 1 = (S+1)^2 := by unfold shellTop; ring
  constructor
  · intro score
    have enough : 0 < ((Finset.Icc (S^2+1) (shellTop S)).filter Nat.Prime).card := by omega
    obtain ⟨p, here⟩ := Finset.card_pos.mp enough
    obtain ⟨clip, prime⟩ := Finset.mem_filter.mp here
    obtain ⟨lo, high⟩ := Finset.mem_Icc.mp clip
    exact ⟨p, prime, lo, by omega⟩
  · rintro ⟨p, prime, lo, hi⟩
    have here : p ∈ (Finset.Icc (S^2+1) (shellTop S)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, by omega⟩, prime⟩
    have := Finset.card_pos.mpr ⟨p, here⟩
    omega

/-- The forward phase score controls the previously recorded backward
slack, at every successor, with no previous prime as input to the score. -/
theorem shell_slack_from_forecast {S z : ℕ} (pos : 1 ≤ S) (cube : shellTop (S+1) < (z+1)^3) :
    backwardShellSlack (S+1) =
      if 0 < shellForecastScore (S+1) z then 0 else backwardShellSlack S+1 := by
  have equiv := shell_forecast_positive_iff (S := S+1) (by omega) cube
  split
  · rename_i success
    exact (zero_shell_slack_iff (by omega)).mpr (equiv.mp success)
  · rename_i empty
    exact shell_slack_step_of_empty pos (fun present => empty (equiv.mpr present))

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
