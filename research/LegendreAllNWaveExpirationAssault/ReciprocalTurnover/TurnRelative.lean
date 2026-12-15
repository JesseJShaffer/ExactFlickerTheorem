import TurnSingleton
import TurnProjected
import TurnResidual
import TurnCompensation
import TurnHeadOnly
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {A : Finset ℕ} {N W x b p q r : ℕ}

def singleReturn (N p x : ℕ) : ℤ :=
  if shellBank N x = p then ((outerBand N x).card:ℤ) else 0

theorem short_owner_iff (hx : x ∈ shellSet N) (hr : isZRough b x) (hb : N < (b+1)^3)
    (hp : p ∈ gapPrimes b N.sqrt) (hd : p ∣ x) :
    shellBank N x ≤ N.sqrt ↔ shellBank N x = p := by
  obtain ⟨hi,pp⟩ := mem_filter.mp hp
  have hl := (mem_Ioc.mp hi).2
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have he : p ∣ shellBank N x := (bank_support h0 pp).mpr ⟨hd,hl.trans (outer_cut_ge N)⟩
  have hgt := pp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos
    (bank_dvd _ h0) h0) he)
  exact ⟨fun h => ((Nat.prime_dvd_prime_iff_eq pp
    (small_bank_prime hx hr hb hgt (h.trans (outer_cut_ge N)))).mp he).symm,fun h => h.symm ▸ hl⟩

theorem single_return_bound (ha : A ⊆ pulse1Survivors W N b)
    (hb : N < (b+1)^3) (hp : p ∈ gapPrimes b N.sqrt) :
    0 ≤ strikeMass (singleReturn N p) A p ∧
    strikeMass (singleReturn N p) A p ≤
      2 * (((strikeOn A p).filter fun x => shellBank N x = p).card:ℤ) := by
  constructor
  · apply sum_nonneg
    intro x _
    unfold singleReturn
    split <;> simp
  rw [strikeMass,←sum_boole,mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨h,hd⟩ := mem_filter.mp hx
  obtain ⟨hu,hr⟩ := mem_filter.mp (ha h)
  unfold singleReturn
  split
  · rename_i he
    have hl := (short_owner_iff (mem_filter.mp hu).1 hr hb hp hd).mpr he
    rw [mul_one]
    exact_mod_cast projected_at_most_two (mem_filter.mp hu).1 hr hb hl
  · simp

theorem single_return_exact (ha : A ⊆ pulse1Survivors W N b) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) (hp : p ∈ gapPrimes b N.sqrt) :
    strikeMass (lateValue N) A p + strikeMass (singleReturn N p) A p =
      strikeMass (lowerSign N) A p := by
  rw [strikeMass,strikeMass,strikeMass,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨hu,hr⟩ := mem_filter.mp (ha hx)
  have hs := (mem_filter.mp hu).1
  have he := projected_sign hs hr hb h1 hc
  simpa only [singleReturn,short_owner_iff hs hr hb hp hd] using he

theorem pair_return_exact (ha : A ⊆ pulse1Survivors W N b) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) (hp : p ∈ gapPrimes b N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) (hne : p ≠ q) :
    strikeMass (lateValue N) A (p*q) = strikeMass (lowerSign N) A (p*q) := by
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨hu,hr⟩ := mem_filter.mp (ha hx)
  have hs := (mem_filter.mp hu).1
  have hn : ¬ shellBank N x ≤ N.sqrt := by
    intro hl
    exact hne (((short_owner_iff hs hr hb hp ((dvd_mul_right _ _).trans hd)).mp hl).symm.trans
      ((short_owner_iff hs hr hb hq ((dvd_mul_left _ _).trans hd)).mp hl))
  have he := projected_sign hs hr hb h1 hc
  rwa [ite_eq_right hn,add_zero] at he

/-- The difference between two compensation changes uses no outer labels.
    The physical carrier can already have an arbitrary set of deletions. -/
theorem relative_rebound (ha : A ⊆ pulse1Survivors W N b) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) (hp : p ∈ gapPrimes b N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) (hr : r ∈ gapPrimes b N.sqrt)
    (hpq : p ≠ q) (hpr : p ≠ r) :
    (compensation (lateValue N) (afterStrike A p) q - compensation (lateValue N) A q) -
    (compensation (lateValue N) (afterStrike A p) r - compensation (lateValue N) A r) =
      (q:ℤ)*strikeMass (lowerSign N) A (p*q) -
      (r:ℤ)*strikeMass (lowerSign N) A (p*r) := by
  have pp := (mem_filter.mp hp).2
  rw [compensation_step _ _ ((Nat.coprime_primes pp (mem_filter.mp hq).2).mpr hpq),
      compensation_step _ _ ((Nat.coprime_primes pp (mem_filter.mp hr).2).mpr hpr),
      pair_return_exact ha hb h1 hc hp hq hpq,pair_return_exact ha hb h1 hc hp hr hpr]
  ring

theorem single_return_persists (ha : A ⊆ pulse1Survivors W N b) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) (hp : p ∈ gapPrimes b N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) (hne : p ≠ q) :
    strikeMass (singleReturn N q) (afterStrike A p) q = strikeMass (singleReturn N q) A q := by
  have h := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne
  have hs : afterStrike A p ⊆ A := filter_subset _ _
  have hh := single_return_exact (hs.trans ha) hb h1 hc hq
  have ht := single_return_exact ha hb h1 hc hq
  have hl := strike_cost_step (lateValue N) A h
  have he := strike_cost_step (lowerSign N) A h
  rw [pair_return_exact ha hb h1 hc hp hq hne] at hl
  linarith only [hh,ht,hl,he]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
