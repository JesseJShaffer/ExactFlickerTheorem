import Goldbach.Research.TernaryContinuance.PeanoOffset
import Goldbach.Research.TernaryContinuance.PrimeTranslate
import Goldbach.Research.TernaryContinuance.FactorialDecimalSignature

/-! Fixed third-prime choices and the six even rails. All binary inputs
are placed pairs on the project's full FTDM carrier. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

open PairedFTDMWave (pulsePrimePairs pulsePrimePairs_iff_goldbach)
open TernaryCrossover (IsThreeUnifiedPrimeSum)
open ProofPathChecks.GreatestFactorTransferBand (goldbach_below_13273260)

/-- c and the paired FTDM address together represent the prescribed N. -/
def ThirdAt (A B N c : ℕ) : Prop :=
  c.Prime ∧ c + 4 ≤ N ∧ (pulsePrimePairs A B (N - c)).Nonempty

theorem ternary_of_third {A B N c : ℕ} (h : ThirdAt A B N c) : IsThreeUnifiedPrimeSum N := by
  obtain ⟨hc, hlo, hit⟩ := h
  obtain ⟨w⟩ := (pulsePrimePairs_iff_goldbach ..).mp hit
  exact ⟨c, w.p₁, w.p₂, hc, w.hp₁, w.hp₂, by lia [w.h_sum]⟩

/-- At an off-diagonal physical row the two FD-11 readings supply the
binary part of the ternary representation. -/
theorem factorial_row_to_third {A B c a b : ℕ} (hc : c.Prime) (ha : 2 ≤ a) (hab : a < b)
    (peels : peel (a * b) (a - 1) = 1) (digit : factDigit (a+b) (a*b) b = b-1) :
    ThirdAt A B (c + (a + b)) c := by
  obtain ⟨pa, pb⟩ := (pair_iff_factorial_readings ha hab).mpr ⟨peels, digit⟩
  exact ⟨hc, by lia, (pulsePrimePairs_iff_goldbach ..).mpr ⟨⟨a, b, pa, pb, hab.le, by lia⟩⟩⟩

/-- Exactly the offsets 0, 2, 4 are absorbed by increasing the initial
third prime 3 to a prime at most 7. -/
theorem three_choices_iff_short_offset (A B M : ℕ) :
    (∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B (2*M+3) c) ↔
      ∃ t ≤ 2, OffsetAt A B M t := by
  constructor
  · rintro ⟨c, hc, _, hlo, hit⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨0, by lia, by lia, (by simpa using hit)⟩
    · exact ⟨1, by lia, by lia, (by rwa [show 2*M+3-5 = 2*(M-1) by lia] at hit)⟩
    · exact ⟨2, by lia, by lia, (by rwa [show 2*M+3-7 = 2*(M-2) by lia] at hit)⟩
  · rintro ⟨t, ht, hlo, hit⟩
    refine ⟨3 + 2*t, ?_, ?_, by lia, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      lia
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by lia) with rfl | rfl | rfl <;> norm_num
    · rwa [show 2*M+3-(3+2*t) = 2*(M-t) by lia]

def threevenTernaryPrime (N : ℕ) : ℕ :=
  if N % 6 = 3 then 3 else if N % 6 = 5 then 5 else 7

/-- All odd N ≥ 9 land on E₀ or E₆. The lower bound includes N=9,11,13. -/
theorem threeven_selector {N : ℕ} (hN : 9 ≤ N) (ho : N % 2 = 1) :
    let c := threevenTernaryPrime N
    c ∈ ({3,5,7} : Finset ℕ) ∧ c.Prime ∧ c + 6 ≤ N ∧ (N-c) % 6 = 0 := by
  dsimp only [threevenTernaryPrime]
  split
  · exact ⟨by simp, Nat.prime_three, by lia, by omega⟩
  · split
    · exact ⟨by simp, by norm_num, by omega, by omega⟩
    · exact ⟨by simp, by norm_num, by omega, by omega⟩

/-- Prescribing this deterministic router on all N ≥ 9 is equivalent to
binary coverage on the Threevens. For the converse choose N = E+3. -/
theorem threeven_router_iff (A B : ℕ) :
    (∀ E, 6 ≤ E → E % 6 = 0 → (pulsePrimePairs A B E).Nonempty) ↔
    ∀ N, 9 ≤ N → N % 2 = 1 → ThirdAt A B N (threevenTernaryPrime N) := by
  constructor
  · intro h N hN ho
    obtain ⟨_, hp, hlo, hm⟩ := threeven_selector hN ho
    exact ⟨hp, by lia, h _ (by lia) hm⟩
  · intro h E hE he
    have hit := (h (E+3) (by lia) (by omega)).2.2
    have hs : threevenTernaryPrime (E+3) = 3 := ite_eq_left (by omega)
    simpa only [hs, Nat.add_sub_cancel] using hit

/-- Only the Threevens beyond the checked binary prefix are required. -/
theorem ternary_from_threeven_tail {A B : ℕ}
    (tail : ∀ E, 13273258 < E → E % 6 = 0 → (pulsePrimePairs A B E).Nonempty)
    {N : ℕ} (hn : 7 ≤ N) (ho : N % 2 = 1) :
    ∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B N c := by
  by_cases low : N = 7
  · subst N
    exact ⟨3, by simp, Nat.prime_three, le_rfl,
      (pulsePrimePairs_iff_goldbach ..).mpr ValidGoldbachEvenRules.goldbach_four⟩
  have nine : 9 ≤ N := by omega
  refine ⟨_, (threeven_selector nine ho).1, (threeven_router_iff A B).mp ?_ N nine ho⟩
  intro E hlo hm
  by_cases high : 13273258 < E
  · exact tail E high hm
  · exact (pulsePrimePairs_iff_goldbach ..).mpr (goldbach_below_13273260 (by lia) (by lia) (by omega))

/-- A single even mod-12 rail cannot receive the odd residue nine above it
by subtraction of any prime. -/
theorem prime_mod_twelve_ne_nine {c : ℕ} (hc : c.Prime) : c % 12 ≠ 9 := by
  intro h
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hc).mp
    (Nat.dvd_of_mod_eq_zero (by omega : c % 3 = 0))
  omega

private theorem choose_on_rail {N r : ℕ} (hn : 17 ≤ N) (ho : N%2 = 1)
    (hr : r < 12) (he : r%2 = 0) (good : (N+12-r)%12 ≠ 9) :
    ∃ c ∈ ({3,5,7,11,13} : Finset ℕ), c+4 ≤ N ∧ (N-c)%12 = r := by
  simp only [Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
  omega

/-- In fact any two distinct globally covered even rails suffice using
five fixed primes. The already certified prefix supplies their small inputs. -/
theorem ternary_from_two_rail_tails {A B r s : ℕ} (hr : r < 12) (hs : s < 12)
    (hre : r%2 = 0) (hse : s%2 = 0) (hne : r ≠ s)
    (tails : ∀ E, 13273258 < E → E%12 = r ∨ E%12 = s → (pulsePrimePairs A B E).Nonempty)
    {N : ℕ} (hn : 7 ≤ N) (ho : N%2 = 1) :
    ∃ c ∈ ({3,5,7,11,13} : Finset ℕ), ThirdAt A B N c := by
  by_cases low : N < 17
  · exact ⟨3, by simp, Nat.prime_three, by lia, (pulsePrimePairs_iff_goldbach ..).mpr
      (goldbach_below_13273260 (by lia) (by lia) (by omega))⟩
  have choose : ∃ c ∈ ({3,5,7,11,13} : Finset ℕ),
      c+4 ≤ N ∧ ((N-c)%12 = r ∨ (N-c)%12 = s) := by
    by_cases g : (N+12-r)%12 = 9
    · obtain ⟨c, hc, hlo, h⟩ := choose_on_rail (by lia) ho hs hse (by omega)
      exact ⟨c, hc, hlo, Or.inr h⟩
    · obtain ⟨c, hc, hlo, h⟩ := choose_on_rail (by lia) ho hr hre g
      exact ⟨c, hc, hlo, Or.inl h⟩
  obtain ⟨c, hc, hlo, hm⟩ := choose
  have cp : c.Prime ∧ c%2 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨c, hc, cp.1, hlo, ?_⟩
  by_cases high : 13273258 < N-c
  · exact tails _ high hm
  · exact (pulsePrimePairs_iff_goldbach ..).mpr (goldbach_below_13273260 (by lia) (by lia)
      (by have h := cp.2; omega))

/-- At these Threevens the midpoint and all three small binary partners
are composite. Membership in the Threeven rail still allows other winners. -/
theorem small_binary_screen_misses (k : ℕ) :
    let E := 462*k+126
    E%6 = 0 ∧ ¬(E/2).Prime ∧ ¬(E-3).Prime ∧ ¬(E-5).Prime ∧ ¬(E-7).Prime := by
  dsimp only
  exact ⟨by omega, Nat.not_prime_of_dvd_of_lt ⟨77*k+21, by omega⟩ (by decide : 2 ≤ 3) (by omega),
    Nat.not_prime_of_dvd_of_lt ⟨154*k+41, by omega⟩ (by decide : 2 ≤ 3) (by omega),
    Nat.not_prime_of_dvd_of_lt ⟨42*k+11, by omega⟩ (by decide : 2 ≤ 11) (by omega),
    Nat.not_prime_of_dvd_of_lt ⟨66*k+17, by omega⟩ (by decide : 2 ≤ 7) (by omega)⟩

/-- An arbitrarily large third-prime search cannot translate a fixed
finite binary prefix to every odd target. Every proposed complement here
has the explicit proper divisor C+3-E. -/
theorem fixed_binary_prefix_gap {C : ℕ} (hC : 4 ≤ C) (he : C%2 = 0) :
    let N := C.factorial + C + 3
    N%2 = 1 ∧ ∀ E, 4 ≤ E → E ≤ C → ¬ (N-E).Prime := by
  dsimp only
  have even := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide : 0 < 2) (by lia : 2 ≤ C))
  refine ⟨by omega, ?_⟩
  intro E hlo hhi
  let d := C + 3 - E
  have h₃ : 3 ≤ d := by dsimp [d]; lia
  have hle : d ≤ C := by dsimp [d]; lia
  rw [show C.factorial + C + 3 - E = C.factorial + d by dsimp [d]; lia]
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_add (Nat.dvd_factorial (by lia : 0 < d) hle) (dvd_refl d))
    (by lia) (by lia [Nat.factorial_pos C])

/-- The difficult smoothed Fourier sample has a direct native prime witness. -/
theorem sample_215985 : threevenTernaryPrime 215985 = 3 ∧ IsThreeUnifiedPrimeSum 215985 :=
  ⟨rfl, 3, 23, 215959, Nat.prime_three, by change Nat.Prime 23; norm_num,
    by change Nat.Prime 215959; norm_num, rfl⟩

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
