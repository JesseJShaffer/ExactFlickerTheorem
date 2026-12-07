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
  have hle : c ≤ N := by linarith
  have hsum : c + w.p₁ + w.p₂ = N := by
    rw [Nat.add_assoc, w.h_sum, Nat.add_sub_of_le hle]
  exact ⟨c, w.p₁, w.p₂, hc, w.hp₁, w.hp₂, hsum⟩

/-- At an off-diagonal physical row the two FD-11 readings supply the
binary part of the ternary representation. -/
theorem factorial_row_to_third {A B c a b : ℕ} (hc : c.Prime) (ha : 2 ≤ a) (hab : a < b)
    (peels : peel (a * b) (a - 1) = 1) (digit : factDigit (a+b) (a*b) b = b-1) :
    ThirdAt A B (c + (a + b)) c := by
  obtain ⟨pa, pb⟩ := (pair_iff_factorial_readings ha hab).mpr ⟨peels, digit⟩
  exact ⟨hc, by linarith, (pulsePrimePairs_iff_goldbach ..).mpr
    ⟨⟨a, b, pa, pb, hab.le, (Nat.add_sub_cancel_left c (a + b)).symm⟩⟩⟩

/-- Exactly the offsets 0, 2, 4 are absorbed by increasing the initial
third prime 3 to a prime at most 7. -/
theorem three_choices_iff_short_offset (A B M : ℕ) :
    (∃ c ∈ ({3,5,7} : Finset ℕ), ThirdAt A B (2*M+3) c) ↔
      ∃ t ≤ 2, OffsetAt A B M t := by
  constructor
  · rintro ⟨c, hc, _, hlo, hit⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨0, by norm_num, by linarith, (by simpa using hit)⟩
    · have hM1 : 1 ≤ M := by linarith
      have hsub : 2 * M + 3 - 5 = 2 * (M - 1) :=
        Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hM1])
      exact ⟨1, by norm_num, by linarith, (by rwa [hsub] at hit)⟩
    · have hM2 : 2 ≤ M := by linarith
      have hsub : 2 * M + 3 - 7 = 2 * (M - 2) :=
        Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hM2])
      exact ⟨2, le_rfl, by linarith, (by rwa [hsub] at hit)⟩
  · rintro ⟨t, ht, hlo, hit⟩
    have htM : t ≤ M := by linarith
    have hsub : 2 * M + 3 - (3 + 2 * t) = 2 * (M - t) :=
      Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel htM])
    refine ⟨3 + 2*t, ?_, ?_, by linarith, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases t <;> norm_num
    · interval_cases t <;> norm_num
    · rwa [hsub]

def threevenTernaryPrime (N : ℕ) : ℕ :=
  if N % 6 = 3 then 3 else if N % 6 = 5 then 5 else 7

/-- All odd N ≥ 9 land on E₀ or E₆. The lower bound includes N=9,11,13. -/
theorem threeven_selector {N : ℕ} (hN : 9 ≤ N) (ho : N % 2 = 1) :
    let c := threevenTernaryPrime N
    c ∈ ({3,5,7} : Finset ℕ) ∧ c.Prime ∧ c + 6 ≤ N ∧ (N-c) % 6 = 0 := by
  have hlt6 := Nat.mod_lt N (by norm_num : 0 < 6)
  have hm2 : (N % 6) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd N (⟨3, rfl⟩ : 2 ∣ 6)]
    exact ho
  have h135 : N % 6 = 1 ∨ N % 6 = 3 ∨ N % 6 = 5 := by
    generalize hr : N % 6 = r at hlt6 hm2
    interval_cases r <;> simp_all
  have hdiv := Nat.div_add_mod N 6
  dsimp only [threevenTernaryPrime]
  rcases h135 with h1 | h3 | h5
  · have hq : 2 ≤ N / 6 := by
      by_contra hlt
      have : N / 6 ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
      linarith
    simp only [h1, show ¬ (1 = 3) by norm_num, show ¬ (1 = 5) by norm_num, ↓reduceIte]
    refine ⟨by simp, by norm_num, by linarith, ?_⟩
    have heq : N - 7 = 6 * (N / 6 - 1) :=
      Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ N / 6)])
    rw [heq, Nat.mul_mod_right]
  · simp only [h3, ↓reduceIte]
    refine ⟨by simp, Nat.prime_three, by linarith, ?_⟩
    have heq : N - 3 = 6 * (N / 6) := Nat.sub_eq_of_eq_add (by linarith)
    rw [heq, Nat.mul_mod_right]
  · have hq : 1 ≤ N / 6 := by
      by_contra hlt
      have : N / 6 ≤ 0 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
      linarith
    simp only [h5, show ¬ (5 = 3) by norm_num, ↓reduceIte]
    refine ⟨by simp, by norm_num, by linarith, ?_⟩
    have heq : N - 5 = 6 * (N / 6) := Nat.sub_eq_of_eq_add (by linarith)
    rw [heq, Nat.mul_mod_right]

/-- Prescribing this deterministic router on all N ≥ 9 is equivalent to
binary coverage on the Threevens. For the converse choose N = E+3. -/
theorem threeven_router_iff (A B : ℕ) :
    (∀ E, 6 ≤ E → E % 6 = 0 → (pulsePrimePairs A B E).Nonempty) ↔
    ∀ N, 9 ≤ N → N % 2 = 1 → ThirdAt A B N (threevenTernaryPrime N) := by
  constructor
  · intro h N hN ho
    obtain ⟨_, hp, hlo, hm⟩ := threeven_selector hN ho
    exact ⟨hp, by linarith, h (N - threevenTernaryPrime N) (Nat.le_sub_of_add_le (by linarith)) hm⟩
  · intro h E hE he
    have hEmod6 : (E + 3) % 6 = 3 := by rw [Nat.add_mod, he]
    have hEodd : (E + 3) % 2 = 1 := by
      rw [← Nat.mod_mod_of_dvd (E + 3) (⟨3, rfl⟩ : 2 ∣ 6), hEmod6]
    have hit := (h (E+3) (by linarith) hEodd).2.2
    have hs : threevenTernaryPrime (E+3) = 3 := ite_eq_left hEmod6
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
  have hne8 : N ≠ 8 := by intro h8; rw [h8] at ho; norm_num at ho
  have h8 : 8 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hn (Ne.symm low))
  have nine : 9 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h8 (Ne.symm hne8))
  refine ⟨_, (threeven_selector nine ho).1, (threeven_router_iff A B).mp ?_ N nine ho⟩
  intro E hlo hm
  by_cases high : 13273258 < E
  · exact tail E high hm
  · have hE2 : E % 2 = 0 := by rw [← Nat.mod_mod_of_dvd E (⟨3, rfl⟩ : 2 ∣ 6), hm]
    exact (pulsePrimePairs_iff_goldbach ..).mpr
      (goldbach_below_13273260 (by linarith) (by linarith [Nat.le_of_not_lt high]) hE2)

/-- A single even mod-12 rail cannot receive the odd residue nine above it
by subtraction of any prime. -/
theorem prime_mod_twelve_ne_nine {c : ℕ} (hc : c.Prime) : c % 12 ≠ 9 := by
  intro h
  have hc3 : c % 3 = 0 := by
    rw [← Nat.mod_mod_of_dvd c (⟨4, rfl⟩ : 3 ∣ 12), h]
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hc).mp
    (Nat.dvd_of_mod_eq_zero hc3)
  rw [← he] at h
  norm_num at h

private theorem sub_mod12_eq {N c r : ℕ} (hcN : c ≤ N)
    (hmod : (N % 12 + 12 - c % 12) % 12 = r) : (N - c) % 12 = r := by
  have hlt1 : (N - c) % 12 < 12 := Nat.mod_lt (N - c) (by norm_num : 0 < 12)
  have hlt3 : c % 12 < 12 := Nat.mod_lt c (by norm_num : 0 < 12)
  have hr : r < 12 := by rw [← hmod]; exact Nat.mod_lt _ (by norm_num)
  have hle : c % 12 ≤ N % 12 + 12 := Nat.le_trans (Nat.le_of_lt hlt3) (Nat.le_add_left 12 (N % 12))
  have h1 : (N - c) % 12 + c % 12 ≡ N [MOD 12] := by
    change ((N - c) % 12 + c % 12) % 12 = N % 12
    rw [← Nat.add_mod, Nat.sub_add_cancel hcN]
  have h2 : r + c % 12 ≡ N [MOD 12] := by
    rw [← hmod]
    change ((N % 12 + 12 - c % 12) % 12 + c % 12) % 12 = N % 12
    rw [Nat.add_mod ((N % 12 + 12 - c % 12) % 12) (c % 12) 12,
      Nat.mod_mod (N % 12 + 12 - c % 12) 12, ← Nat.add_mod, Nat.sub_add_cancel hle,
      Nat.add_mod_right, Nat.mod_mod]
  have har : (N - c) % 12 ≡ r [MOD 12] :=
    Nat.ModEq.add_right_cancel' (c % 12) (h1.trans h2.symm)
  change ((N - c) % 12) % 12 = r % 12 at har
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hr] at har
  exact har

private theorem choose_on_rail {N r : ℕ} (hn : 17 ≤ N) (ho : N%2 = 1)
    (hr : r < 12) (he : r%2 = 0) (good : (N+12-r)%12 ≠ 9) :
    ∃ c ∈ ({3,5,7,11,13} : Finset ℕ), c+4 ≤ N ∧ (N-c)%12 = r := by
  have hr12 : r ≤ N % 12 + 12 := Nat.le_trans (Nat.le_of_lt hr) (Nat.le_add_left 12 (N % 12))
  have hN2 : (N % 12) % 2 = 1 := by rw [Nat.mod_mod_of_dvd N (⟨6, rfl⟩ : 2 ∣ 12)]; exact ho
  have hgood' : (N % 12 + 12 - r) % 12 ≠ 9 := by
    have heq : (N + 12 - r) % 12 = (N % 12 + 12 - r) % 12 := by
      have hdiv := Nat.div_add_mod N 12
      have hsub : N + 12 - r = 12 * (N / 12) + (N % 12 + 12 - r) :=
        Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hr12])
      rw [hsub, Nat.mul_add_mod]
    rwa [← heq]
  set d := (N % 12 + 12 - r) % 12
  have hd_lt : d < 12 := Nat.mod_lt _ (by norm_num)
  have hd_odd : d % 2 = 1 := by
    have : d % 2 = (N % 12 + 12 - r) % 2 := Nat.mod_mod_of_dvd _ (⟨6, rfl⟩ : 2 ∣ 12)
    rw [this]
    have h1 : (N % 12 + 12 - r) + r = N % 12 + 12 := Nat.sub_add_cancel hr12
    have h2 : ((N % 12 + 12 - r) % 2 + r % 2) % 2 = (N % 12 + 12) % 2 := by rw [← Nat.add_mod, h1]
    rw [he, Nat.add_zero, Nat.mod_mod, show (N % 12 + 12) % 2 = (N % 12) % 2 by
      rw [Nat.add_mod]; norm_num, hN2] at h2
    exact h2
  have hd_cases : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 := by
    have hd9 : d ≠ 9 := hgood'
    generalize hx : d = x at hd_lt hd_odd hd9
    interval_cases x <;> simp_all
  have htarget (c : ℕ) (hc12 : c % 12 = d) : (N % 12 + 12 - c % 12) % 12 = r := by
    rw [hc12]
    dsimp only [d]
    have h1 : (N % 12 + 12 - r) % 12 + r ≡ N % 12 + 12 [MOD 12] := by
      change ((N % 12 + 12 - r) % 12 + r) % 12 = (N % 12 + 12) % 12
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hr12]
    have hd_le : (N % 12 + 12 - r) % 12 ≤ N % 12 + 12 :=
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt (N % 12 + 12 - r) (by norm_num : 0 < 12)))
        (Nat.le_add_left 12 (N % 12))
    have hd_sub : N % 12 + 12 - (N % 12 + 12 - r) % 12 ≡ r [MOD 12] := by
      apply Nat.ModEq.add_right_cancel' ((N % 12 + 12 - r) % 12)
      rw [Nat.sub_add_cancel hd_le]
      simpa [Nat.ModEq, Nat.add_comm] using h1.symm
    exact Eq.trans hd_sub (Nat.mod_eq_of_lt hr)
  rcases hd_cases with h1 | h3 | h5 | h7 | h11
  · exact ⟨13, by simp, by linarith, sub_mod12_eq (by linarith) (htarget 13 (by rw [h1]))⟩
  · exact ⟨3, by simp, by linarith, sub_mod12_eq (by linarith) (htarget 3 (by rw [h3]))⟩
  · exact ⟨5, by simp, by linarith, sub_mod12_eq (by linarith) (htarget 5 (by rw [h5]))⟩
  · exact ⟨7, by simp, by linarith, sub_mod12_eq (by linarith) (htarget 7 (by rw [h7]))⟩
  · exact ⟨11, by simp, by linarith, sub_mod12_eq (by linarith) (htarget 11 (by rw [h11]))⟩

/-- In fact any two distinct globally covered even rails suffice using
five fixed primes. The already certified prefix supplies their small inputs. -/
theorem ternary_from_two_rail_tails {A B r s : ℕ} (hr : r < 12) (hs : s < 12)
    (hre : r%2 = 0) (hse : s%2 = 0) (hne : r ≠ s)
    (tails : ∀ E, 13273258 < E → E%12 = r ∨ E%12 = s → (pulsePrimePairs A B E).Nonempty)
    {N : ℕ} (hn : 7 ≤ N) (ho : N%2 = 1) :
    ∃ c ∈ ({3,5,7,11,13} : Finset ℕ), ThirdAt A B N c := by
  by_cases low : N < 17
  · have hN3_even : (N - 3) % 2 = 0 := by
      have hsub := Nat.sub_add_cancel (by linarith : 3 ≤ N)
      have hm : ((N - 3) % 2 + 3 % 2) % 2 = N % 2 := by rw [← Nat.add_mod, hsub]
      rw [ho] at hm
      have hlt := Nat.mod_lt (N - 3) Nat.zero_lt_two
      generalize hx : (N - 3) % 2 = x at hlt hm
      interval_cases x <;> simp_all
    exact ⟨3, by simp, Nat.prime_three, by linarith, (pulsePrimePairs_iff_goldbach ..).mpr
      (goldbach_below_13273260 (Nat.le_sub_of_add_le (by linarith))
        (by linarith [Nat.sub_le N 3]) hN3_even)⟩
  have choose : ∃ c ∈ ({3,5,7,11,13} : Finset ℕ),
      c+4 ≤ N ∧ ((N-c)%12 = r ∨ (N-c)%12 = s) := by
    by_cases g : (N+12-r)%12 = 9
    · have g2 : (N + 12 - s) % 12 ≠ 9 := by
        intro hs9
        have hEq : (N + 12 - r) % 12 = (N + 12 - s) % 12 := g.trans hs9.symm
        have hr_le : r ≤ N + 12 := by linarith
        have hs_le : s ≤ N + 12 := by linarith
        have hm1 : ((N + 12 - r) + r) % 12 = (N + 12) % 12 := by rw [Nat.sub_add_cancel hr_le]
        have hm2 : ((N + 12 - s) + s) % 12 = (N + 12) % 12 := by rw [Nat.sub_add_cancel hs_le]
        rw [Nat.add_mod, hEq] at hm1
        rw [Nat.add_mod] at hm2
        have hmod_rs : 9 + r ≡ 9 + s [MOD 12] := by
          change (9 + r) % 12 = (9 + s) % 12
          rw [Nat.add_mod 9 r, Nat.add_mod 9 s, Nat.mod_eq_of_lt (by norm_num : 9 < 12), ← hs9]
          exact hm1.trans hm2.symm
        have hEq_rs : r % 12 = s % 12 := Nat.ModEq.add_left_cancel' 9 hmod_rs
        rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hEq_rs
        exact hne hEq_rs
      obtain ⟨c, hc, hlo, h⟩ := choose_on_rail (Nat.le_of_not_lt low) ho hs hse g2
      exact ⟨c, hc, hlo, Or.inr h⟩
    · obtain ⟨c, hc, hlo, h⟩ := choose_on_rail (Nat.le_of_not_lt low) ho hr hre g
      exact ⟨c, hc, hlo, Or.inl h⟩
  obtain ⟨c, hc, hlo, hm⟩ := choose
  have cp : c.Prime ∧ c%2 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨c, hc, cp.1, hlo, ?_⟩
  by_cases high : 13273258 < N-c
  · exact tails _ high hm
  · have hNc_even : (N - c) % 2 = 0 := by
      have hsub := Nat.sub_add_cancel (by linarith : c ≤ N)
      have hsum : ((N - c) % 2 + c % 2) % 2 = N % 2 := by rw [← Nat.add_mod, hsub]
      rw [cp.2, ho] at hsum
      have hlt := Nat.mod_lt (N - c) Nat.zero_lt_two
      generalize hx : (N - c) % 2 = x at hlt hsum
      interval_cases x <;> simp_all
    exact (pulsePrimePairs_iff_goldbach ..).mpr
      (goldbach_below_13273260 (Nat.le_sub_of_add_le (by linarith))
        (by linarith [Nat.le_of_not_lt high]) hNc_even)

/-- At these Threevens the midpoint and all three small binary partners
are composite. Membership in the Threeven rail still allows other winners. -/
theorem small_binary_screen_misses (k : ℕ) :
    let E := 462*k+126
    E%6 = 0 ∧ ¬(E/2).Prime ∧ ¬(E-3).Prime ∧ ¬(E-5).Prime ∧ ¬(E-7).Prime := by
  dsimp only
  have hmod6 : (462 * k + 126) % 6 = 0 := by
    rw [show 462 * k + 126 = 6 * (77 * k + 21) by ring, Nat.mul_mod_right]
  have hhalf : (462 * k + 126) / 2 = 231 * k + 63 := by
    rw [show 462 * k + 126 = 2 * (231 * k + 63) by ring, Nat.mul_div_right _ Nat.zero_lt_two]
  have h3 : 462 * k + 126 - 3 = 462 * k + 123 := Nat.sub_eq_of_eq_add (by ring)
  have h5 : 462 * k + 126 - 5 = 462 * k + 121 := Nat.sub_eq_of_eq_add (by ring)
  have h7 : 462 * k + 126 - 7 = 462 * k + 119 := Nat.sub_eq_of_eq_add (by ring)
  exact ⟨hmod6,
    by rw [hhalf]; exact Nat.not_prime_of_dvd_of_lt ⟨77*k+21, by ring⟩ (by norm_num : 2 ≤ 3) (by linarith),
    by rw [h3]; exact Nat.not_prime_of_dvd_of_lt ⟨154*k+41, by ring⟩ (by norm_num : 2 ≤ 3) (by linarith),
    by rw [h5]; exact Nat.not_prime_of_dvd_of_lt ⟨42*k+11, by ring⟩ (by norm_num : 2 ≤ 11) (by linarith),
    by rw [h7]; exact Nat.not_prime_of_dvd_of_lt ⟨66*k+17, by ring⟩ (by norm_num : 2 ≤ 7) (by linarith)⟩

/-- An arbitrarily large third-prime search cannot translate a fixed
finite binary prefix to every odd target. Every proposed complement here
has the explicit proper divisor C+3-E. -/
theorem fixed_binary_prefix_gap {C : ℕ} (hC : 4 ≤ C) (he : C%2 = 0) :
    let N := C.factorial + C + 3
    N%2 = 1 ∧ ∀ E, 4 ≤ E → E ≤ C → ¬ (N-E).Prime := by
  dsimp only
  have even := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial Nat.zero_lt_two (by linarith : 2 ≤ C))
  have hNodd : (C.factorial + C + 3) % 2 = 1 := by
    rw [Nat.add_mod (C.factorial + C) 3, Nat.add_mod C.factorial C, even, he]
  refine ⟨hNodd, ?_⟩
  intro E hlo hhi
  let d := C + 3 - E
  have hd : d + E = C + 3 := Nat.sub_add_cancel (by linarith : E ≤ C + 3)
  have h₃ : 3 ≤ d := by linarith
  have hle : d ≤ C := by linarith
  have hsub : C.factorial + C + 3 - E = C.factorial + d := Nat.sub_eq_of_eq_add (by linarith)
  rw [hsub]
  exact Nat.not_prime_of_dvd_of_lt
    (Nat.dvd_add (Nat.dvd_factorial (by linarith : 0 < d) hle) (dvd_refl d))
    (by linarith) (by linarith [Nat.factorial_pos C])

/-- The difficult smoothed Fourier sample has a direct native prime witness. -/
theorem sample_215985 : threevenTernaryPrime 215985 = 3 ∧ IsThreeUnifiedPrimeSum 215985 :=
  ⟨rfl, 3, 23, 215959, Nat.prime_three, by change Nat.Prime 23; norm_num,
    by change Nat.Prime 215959; norm_num, rfl⟩

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
