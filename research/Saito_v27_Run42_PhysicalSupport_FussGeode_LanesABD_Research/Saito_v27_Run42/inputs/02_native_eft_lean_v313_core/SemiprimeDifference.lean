module

public import Goldbach.Research.PrimorialContinuation
public import Operations.OMC.OMC5iBER_Definition
public import Mathlib.Data.Nat.Totient

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.SemiprimeDifference

@[expose] public section

open LimitsAndBounds.GPFownershipRules
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open Topologies.GeometricTopologies (squareYV4 squareZV4 c06_squareYV4_greatest_le_sqrt)
open Topologies.Domains.PvenDomains (unitYV4 unitZV4 unitProcessionChart
  c03_unitYV4_eq_minFac_and_unitZV4_eq_div)
open Topologies.GeometricTopologies (squaresProcessionChart)

private theorem predecessor_area (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (p - 1) * (q - 1) + p + q = p * q + 1 := by
  nlinarith [congrArg₂ (· * ·) (Nat.sub_add_cancel hp) (Nat.sub_add_cancel hq),
    Nat.sub_add_cancel hp, Nat.sub_add_cancel hq]

/-- Space A's difference identity includes equal factors and does not require primality. -/
theorem product_sub_shifted_predecessors {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    p * q - ((p - 1) * (q - 1) - 1) = p + q := by
  have hprod := predecessor_area p q (by linarith) (by linarith)
  have hpos : 0 < (p - 1) * (q - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt (by linarith)) (Nat.sub_pos_of_lt (by linarith))
  have h : p * q = p + q + ((p - 1) * (q - 1) - 1) := by
    linarith [hprod, Nat.sub_add_cancel hpos]
  rw [h, Nat.add_sub_cancel]

/-- With coprime endpoints, attaining the predecessor product as a totient
    is equivalent to a prime pair at this position. -/
theorem totient_product_iff_prime_endpoints {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : p.Coprime q) :
    (p * q).totient = (p - 1) * (q - 1) ↔ Nat.Prime p ∧ Nat.Prime q := by
  rw [Nat.totient_mul hcop, ← Nat.totient_eq_iff_prime (by linarith : 0 < p),
    ← Nat.totient_eq_iff_prime (by linarith : 0 < q)]
  have hl : p.totient ≤ p - 1 := by
    have := Nat.succ_le_of_lt (Nat.totient_lt p (by linarith))
    linarith [Nat.sub_add_cancel (show 1 ≤ p by linarith)]
  have hr : q.totient ≤ q - 1 := by
    have := Nat.succ_le_of_lt (Nat.totient_lt q (by linarith))
    linarith [Nat.sub_add_cancel (show 1 ≤ q by linarith)]
  constructor
  · intro h
    constructor
    · by_contra! hne
      have strict := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hl hne)
        (Nat.sub_pos_of_lt (by linarith : 1 < q))
      linarith [Nat.mul_le_mul_left p.totient hr]
    · by_contra! hne
      have strict := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hr hne)
        (Nat.sub_pos_of_lt (by linarith : 1 < p))
      linarith [Nat.mul_le_mul_right q.totient hl]
  · rintro ⟨hl', hr'⟩
    rw [hl', hr']

/-- A common prime would divide the totient and neither predecessor.
    Thus equality detects distinct prime endpoints even before a gcd screen. -/
theorem totient_rectangle_iff_distinct_primes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (a * b).totient = (a - 1) * (b - 1) ↔ Nat.Prime a ∧ Nat.Prime b ∧ a ≠ b := by
  constructor
  · intro harea
    have hc : a.Coprime b := by
      by_contra hn
      obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      have hdiv : p * p ∣ a * b := Nat.mul_dvd_mul hpa hpb
      have ht := Nat.totient_dvd_of_dvd hdiv
      rw [← sq, Nat.totient_prime_pow hp (by norm_num : 0 < 2), harea] at ht
      simp only [Nat.reduceSub, pow_one] at ht
      have noPred (n : ℕ) (h2 : 2 ≤ n) (hd : p ∣ n) (hpre : p ∣ n - 1) : False := by
        have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel (by linarith)
        exact hp.not_dvd_one ((Nat.dvd_add_right hpre).mp (hsucc ▸ hd))
      rcases hp.dvd_mul.mp (dvd_trans (dvd_mul_right p (p - 1)) ht) with h | h
      · exact noPred a ha hpa h
      · exact noPred b hb hpb h
    obtain ⟨hpa, hpb⟩ := (totient_product_iff_prime_endpoints ha hb hc).mp harea
    exact ⟨hpa, hpb, fun h => hpa.not_dvd_one
      (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl a) (h ▸ dvd_refl b))⟩
  · rintro ⟨hpa, hpb, hne⟩
    exact (totient_product_iff_prime_endpoints ha hb (hpa.coprime_iff_not_dvd.mpr
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpa hpb).mp hd)))).mpr ⟨hpa, hpb⟩

/-- Among factor rectangles of fixed area, the square procession minimizes
    the sum of the sides and maximizes the area of the predecessor rectangle. -/
theorem square_procession_extremizes_rectangle {n a b : ℕ} (hn : 2 ≤ n)
    (ha : 1 ≤ a) (hab : a ≤ b) (hprod : a * b = n) :
    squareYV4 n + squareZV4 n ≤ a + b ∧
      (a - 1) * (b - 1) ≤ (squareYV4 n - 1) * (squareZV4 n - 1) := by
  obtain ⟨_, _, hyz, harea, hmax⟩ := c06_squareYV4_greatest_le_sqrt hn
  have hasq : a * a ≤ n := hprod ▸ Nat.mul_le_mul_left a hab
  have hbound : a ≤ Topologies.Domains.NaturalNumbers.isqrtExec n := by
    have hu := (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).2
    by_contra! h
    have hs : Topologies.Domains.NaturalNumbers.isqrtExec n + 1 ≤ a := Nat.succ_le_of_lt h
    exact (not_lt_of_ge ((Nat.mul_le_mul hs hs).trans hasq)) hu
  have hay := hmax a ha ⟨b, hprod.symm⟩ hbound
  have haz := hay.trans hyz
  have hsum : squareYV4 n + squareZV4 n ≤ a + b := by
    by_contra! h
    have hlt := Nat.mul_lt_mul_of_pos_left h (show 0 < a by linarith)
    have hmul := Nat.mul_le_mul_left (squareZV4 n - a) hay
    have hdiff := Nat.sub_add_cancel haz
    nlinarith [congrArg (a * ·) hdiff, congrArg (squareYV4 n * ·) hdiff]
  have hinner := predecessor_area a b ha (ha.trans hab)
  have hclosest := predecessor_area _ _ (ha.trans hay) (ha.trans haz)
  exact ⟨hsum, by linarith⟩

/-- On a fixed target the exact loss of outer area from the square is r². -/
theorem fixed_target_rectangle_area {M r : ℕ} (hr : r ≤ M) :
    (M - r) * (M + r) + r ^ 2 = M ^ 2 := by
  nlinarith [congrArg (· * (M + r)) (Nat.sub_add_cancel hr)]

/-- An off-diagonal prime product has its prime endpoints as the canonical
    sides of the Procession of Squares. -/
theorem square_procession_of_prime_product {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hlt : p < q) :
    squareYV4 (p * q) = p ∧ squareZV4 (p * q) = q := by
  have hpin := (Operations.OMC.OMC5iBER_Definition.omc_unrestricted_pincer_and_cube_mod420_classifier
    (p := 3) hp.two_le hlt (show p * q = p * q from rfl) (by norm_num)).1
  have hy := (hpin.mpr ⟨hp, Or.inl hq⟩).2
  have harea := (c06_squareYV4_greatest_le_sqrt
    (show 2 ≤ p * q by nlinarith [hp.two_le, hq.two_le])).2.2.2.1
  rw [hy] at harea
  exact ⟨hy, Nat.eq_of_mul_eq_mul_left hp.pos harea⟩

private theorem same_charts_iff_first_side {n : ℕ} (hn : 2 ≤ n) :
    unitProcessionChart n = squaresProcessionChart n ↔ unitYV4 n = squareYV4 n := by
  obtain ⟨hy, _, hu⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn
  have hs := (c06_squareYV4_greatest_le_sqrt hn).2.2.2.1
  constructor
  · exact fun h => congrArg (fun a : ℕ × ℕ × ℕ => a.2.1) h
  · intro h
    rw [← h] at hs
    have hpos : 0 < unitYV4 n := hy ▸ (Nat.minFac_prime (by linarith : n ≠ 1)).pos
    have hz := Nat.eq_of_mul_eq_mul_left hpos (hu.trans hs.symm)
    change (n, unitYV4 n, unitZV4 n) = (n, squareYV4 n, squareZV4 n)
    rw [h, hz]

/-- Complete ordered-rectangle classification, including prime squares and
    the sole extra species p³. -/
theorem same_processions_iff_semiprime_or_prime_cube {n : ℕ} (hn : 2 ≤ n) :
    unitProcessionChart n = squaresProcessionChart n ↔
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2 ∨
        ∃ p : ℕ, Nat.Prime p ∧ n = p ^ 3 := by
  rw [same_charts_iff_first_side hn]
  obtain ⟨hu, _, _⟩ := c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn
  obtain ⟨_, _, hyz, hprod, _⟩ := c06_squareYV4_greatest_le_sqrt hn
  have hprime := Nat.minFac_prime (by linarith : n ≠ 1)
  constructor
  · intro h
    have hpy : Nat.Prime (squareYV4 n) := (h.symm.trans hu) ▸ hprime
    rcases eq_or_lt_of_le hyz with hdiag | hlt
    · exact Or.inl ((bigOmega_two_factor_unique hn).mpr
        ⟨_, _, hpy, hdiag ▸ hpy, hyz, hprod.symm⟩)
    · obtain ⟨_, hhi⟩ := ((Operations.OMC.OMC5iBER_Definition.omc_unrestricted_pincer_and_cube_mod420_classifier
        (p := 3) hpy.two_le hlt hprod.symm (by norm_num)).1).mp ⟨h, rfl⟩
      rcases hhi with hq | hc
      · exact Or.inl ((bigOmega_two_factor_unique hn).mpr ⟨_, _, hpy, hq, hyz, hprod.symm⟩)
      · exact Or.inr ⟨_, hpy, by nth_rw 1 [← hprod]; rw [hc]; ring⟩
  · rintro (h | ⟨p,hp,rfl⟩)
    · obtain ⟨p, q, hp, hq, hpq, hnprod⟩ := (bigOmega_two_factor_unique hn).mp h
      rw [hu, hnprod, (minFac_and_gpfOf_semiprime hp hq hpq).1]
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · have hdiag := (Topologies.GeometricTopologies.c07_square_diagonal_iff_square hn).1.mpr
            ⟨p, hp.two_le, by simpa only [sq] using hnprod⟩
        rw [← hdiag, hnprod] at hprod
        nlinarith [Nat.mul_self_inj.mp hprod]
      · exact (square_procession_of_prime_product hp hq hlt).1.symm
    · have hlt : p < p * p := by nlinarith [hp.two_le, Nat.mul_le_mul hp.two_le hp.two_le]
      have hpin := (Operations.OMC.OMC5iBER_Definition.omc_unrestricted_pincer_and_cube_mod420_classifier
        (p := 3) hp.two_le hlt (show p ^ 3 = p * (p * p) by ring) (by norm_num)).1
      obtain ⟨hy, hs⟩ := hpin.mpr ⟨hp, Or.inr rfl⟩
      exact hy.trans hs.symm

/-- For the inner area of any two odd sides at least three, changing charts
    changes the rectangle as soon as the side sum is at least ten. -/
theorem predecessor_rectangle_changes_procession {a b : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hoa : Odd a) (hob : Odd b) (hE : 10 ≤ a + b) :
    unitProcessionChart ((a - 1) * (b - 1)) ≠ squaresProcessionChart ((a - 1) * (b - 1)) := by
  obtain ⟨i, hi⟩ := hoa
  obtain ⟨j, hj⟩ := hob
  let c := (a - 1) * (b - 1)
  have hc : c = 4 * (i * j) := by
    dsimp [c]
    rw [show a - 1 = 2 * i by rw [hi]; exact Nat.add_sub_cancel (2 * i) 1,
      show b - 1 = 2 * j by rw [hj]; exact Nat.add_sub_cancel (2 * j) 1]
    ring
  have hij : 3 ≤ i * j := by
    have hi1 : 1 ≤ i := by linarith
    have hj1 : 1 ≤ j := by linarith
    by_cases h : i = 1
    · subst i; simp; linarith
    · by_cases h' : j = 1
      · subst j; simp; linarith
      · have hi2 : 2 ≤ i := Nat.succ_le_of_lt (lt_of_le_of_ne hi1 (Ne.symm h))
        have hj2 : 2 ≤ j := Nat.succ_le_of_lt (lt_of_le_of_ne hj1 (Ne.symm h'))
        nlinarith [Nat.mul_le_mul hi2 hj2]
  have hc2 : 2 ≤ c := by linarith
  have hd2 : 2 ∣ c := ⟨2 * (i*j), by linarith⟩
  have hunit := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hc2).1.trans
    ((Nat.minFac_eq_two_iff c).mpr hd2)
  intro heq
  have hs := ((same_charts_iff_first_side hc2).mp heq).symm.trans hunit
  have hmax := (c06_squareYV4_greatest_le_sqrt hc2).2.2.2.2
  by_cases hsmall : i * j = 3
  · have hc12 : c = 12 := by linarith
    have hroot3 : 3 ≤ Topologies.Domains.NaturalNumbers.isqrtExec c := by
      have hu := (Topologies.Domains.NaturalNumbers.isqrtExec_spec c).2
      by_contra! h
      have hle : Topologies.Domains.NaturalNumbers.isqrtExec c + 1 ≤ 3 := Nat.succ_le_of_lt h
      have hmul := Nat.mul_le_mul hle hle
      linarith
    have h3le := hmax 3 (by norm_num) ⟨4, by linarith⟩ hroot3
    linarith
  · have h16 : 16 ≤ c := by
      have hij4 : 4 ≤ i * j := Nat.succ_le_of_lt (lt_of_le_of_ne hij (Ne.symm hsmall))
      linarith
    have hroot : 4 ≤ Topologies.Domains.NaturalNumbers.isqrtExec c := by
      have hu := (Topologies.Domains.NaturalNumbers.isqrtExec_spec c).2
      by_contra! h
      have hle : Topologies.Domains.NaturalNumbers.isqrtExec c + 1 ≤ 4 := Nat.succ_le_of_lt h
      have hmul := Nat.mul_le_mul hle hle
      linarith
    have h4le := hmax 4 (by norm_num) ⟨i*j, hc⟩ hroot
    linarith

private theorem fixed_rectangle_test {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (unitYV4 (a*b) = a ∧ squareYV4 (a*b) = a) ↔
      Nat.Prime a ∧ (Nat.Prime b ∨ b = a*a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hn : 2 ≤ a*a := by nlinarith [Nat.mul_le_mul ha ha]
    have hunit := (c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn).1
    constructor
    · rintro ⟨hu, _⟩
      have hpa := Nat.minFac_prime (by linarith : a*a ≠ 1)
      rw [← hunit, hu] at hpa
      exact ⟨hpa, Or.inl hpa⟩
    · rintro ⟨hp, _⟩
      have hu := hunit.trans (minFac_and_gpfOf_semiprime hp hp le_rfl).1
      have hs := (same_processions_iff_semiprime_or_prime_cube hn).mpr
        (Or.inl ((bigOmega_two_factor_unique hn).mpr ⟨a,a,hp,hp,le_rfl,rfl⟩))
      exact ⟨hu, ((same_charts_iff_first_side hn).mp hs).symm.trans hu⟩
  · exact (Operations.OMC.OMC5iBER_Definition.omc_unrestricted_pincer_and_cube_mod420_classifier
      (p := 3) ha hlt rfl (by norm_num)).1

/-- Lower coordinates at which both processions give the actual target rectangle. -/
def matchingRectangles (T : Finset ℕ) (E : ℕ) : Finset ℕ :=
  T.filter (fun a => unitYV4 (a*(E-a)) = a ∧ squareYV4 (a*(E-a)) = a)

/-- Exact pair count by geometry at a fixed target. There is at most one
    excess row, at E=p(p+1), and its area is p³. -/
theorem matching_rectangles_count {E : ℕ} (T : Finset ℕ)
    (hT : ∀ a ∈ T, 2 ≤ a ∧ a ≤ E-a) :
    let cubes := T.filter (fun a => Nat.Prime a ∧ E = a*(a+1))
    (matchingRectangles T E).card =
      (T.filter (fun a => Nat.Prime a ∧ Nat.Prime (E-a))).card + cubes.card ∧ cubes.card ≤ 1 := by
  dsimp only
  let wins := T.filter (fun a => Nat.Prime a ∧ Nat.Prime (E-a))
  let cubes := T.filter (fun a => Nat.Prime a ∧ E = a*(a+1))
  have hex (a : ℕ) (ha : a ∈ T) : E-a = a*a ↔ E = a*(a+1) := by
    have he := (hT a ha).2.trans (Nat.sub_le E a)
    have hsum := Nat.sub_add_cancel he
    constructor <;> intro h <;> nlinarith
  have heq : matchingRectangles T E = wins ∪ cubes := by
    ext a
    simp only [matchingRectangles, wins, cubes, Finset.mem_filter, Finset.mem_union]
    by_cases ha : a ∈ T
    · simp only [ha, true_and, fixed_rectangle_test (hT a ha).1 (hT a ha).2, hex a ha]
      tauto
    · simp [ha]
  have disj : Disjoint wins cubes := by
    apply Finset.disjoint_left.mpr
    intro a hw hc
    obtain ⟨ha, _, hp⟩ := Finset.mem_filter.mp hw
    have hcube := (hex a ha).mpr (Finset.mem_filter.mp hc).2.2
    rw [hcube, Nat.prime_mul_iff] at hp
    have := (hT a ha).1
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  refine ⟨heq ▸ Finset.card_union_of_disjoint disj, Finset.card_le_one.mpr ?_⟩
  intro a ha b hb
  have h1 := (Finset.mem_filter.mp ha).2.2
  have h2 := (Finset.mem_filter.mp hb).2.2
  rcases le_total a b with h | h <;> nlinarith [Nat.mul_le_mul h h]

/-- Up to the first possible square of the lower side, the Unit rectangle
    alone detects both prime sides. Equality b = a² is exactly where a
    prime cube can pass this test. -/
theorem unit_rectangle_iff_prime_pair_below_square {a b : ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hcut : b < a*a) :
    unitYV4 (a*b) = a ↔ Nat.Prime a ∧ Nat.Prime b := by
  have hn : 2 ≤ a*b := by nlinarith [Nat.mul_le_mul ha (ha.trans hab)]
  rw [(c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn).1]
  constructor
  · intro h
    have hp : Nat.Prime a := h ▸ Nat.minFac_prime (by linarith : a*b ≠ 1)
    refine ⟨hp, ?_⟩
    by_contra hcomp
    have hleast := Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith : b ≠ 1)).two_le
      (dvd_mul_of_dvd_right (Nat.minFac_dvd b) a)
    rw [h] at hleast
    have hsquare := Nat.minFac_sq_le_self (by linarith : 0 < b) hcomp
    nlinarith [Nat.mul_le_mul hleast hleast]
  · rintro ⟨hp,hq⟩
    exact (minFac_and_gpfOf_semiprime hp hq hab).1

/-- On the project's clipped lower-coordinate window, Unit matches, matches
    in both processions, and true prime pairs give exactly the same set. -/
theorem clipped_rectangle_sets {E : ℕ} (T : Finset ℕ)
    (hT : ∀ a ∈ T, 2 ≤ a ∧ E.sqrt < a ∧ a ≤ E-a) :
    T.filter (fun a => unitYV4 (a*(E-a)) = a) =
        T.filter (fun a => Nat.Prime a ∧ Nat.Prime (E-a)) ∧
    matchingRectangles T E = T.filter (fun a => Nat.Prime a ∧ Nat.Prime (E-a)) := by
  have cut (a : ℕ) (h : a ∈ T) : E-a < a*a :=
    (Nat.sub_le E a).trans_lt (Nat.sqrt_lt.mp (hT a h).2.1)
  constructor
  · ext a
    simp only [Finset.mem_filter]
    by_cases h : a ∈ T
    · simp only [h, true_and, unit_rectangle_iff_prime_pair_below_square
        (hT a h).1 (hT a h).2.2 (cut a h)]
    · simp [h]
  · ext a
    simp only [matchingRectangles, Finset.mem_filter]
    by_cases h : a ∈ T
    · simp only [h, true_and, fixed_rectangle_test (hT a h).1 (hT a h).2.2,
        (cut a h).ne, or_false]
    · simp [h]

/-- No target congruent to one modulo three carries the cubic correction.
    This includes the E4 and E10 rails. -/
theorem no_cube_on_one_mod_three {E p : ℕ} (hE : E % 3 = 1) : E ≠ p*(p+1) := by
  intro he
  rw [he, Nat.mul_mod, Nat.add_mod] at hE
  have hr := Nat.mod_lt p (by norm_num : 0 < 3)
  interval_cases p % 3 <;> norm_num at hE

/-- On E = 2^a s with prime s, a cubic false row at an odd prime p forces
    p = s and s+1 = 2^a. At fixed exponent this leaves one possible core. -/
theorem prime_core_cube_iff {a s p : ℕ} (hs : Nat.Prime s) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    2^a*s = p*(p+1) ↔ p = s ∧ s+1 = 2^a := by
  constructor
  · intro he
    have hd : p ∣ 2^a*s := he ▸ dvd_mul_right p (p+1)
    rcases hp.dvd_mul.mp hd with h | h
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))).elim
    · have heq := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
      subst p
      refine ⟨rfl, ?_⟩
      exact Nat.eq_of_mul_eq_mul_left hs.pos ((Nat.mul_comm s (2^a)).trans he).symm
  · rintro ⟨rfl,he⟩
    rw [he, Nat.mul_comm]

/-- Full target equivalence. The distinct-prime branch uses only the canonical
    rectangle, its side sum, and its totient. The diagonal contributes 2p. -/
theorem goldbach_iff_square_procession_totient {E : ℕ} :
    Nonempty (GoldbachPrimePair E) ↔
      (∃ p : ℕ, Nat.Prime p ∧ p + p = E) ∨
      ∃ n : ℕ, 2 ≤ n ∧ 2 ≤ squareYV4 n ∧ squareYV4 n + squareZV4 n = E ∧
        n.totient = (squareYV4 n - 1) * (squareZV4 n - 1) := by
  constructor
  · rintro ⟨G⟩
    rcases eq_or_lt_of_le G.h_le with h | h
    · exact Or.inl ⟨G.p₁, G.hp₁, by simpa only [← h] using G.h_sum⟩
    · obtain ⟨hy, hz⟩ := square_procession_of_prime_product G.hp₁ G.hp₂ h
      have ha : Nat.Prime G.p₁ := G.hp₁
      have hb : Nat.Prime G.p₂ := G.hp₂
      refine Or.inr ⟨G.p₁ * G.p₂, by nlinarith [ha.two_le, hb.two_le], ?_⟩
      rw [hy, hz]
      exact ⟨ha.two_le, G.h_sum, (totient_rectangle_iff_distinct_primes
        ha.two_le hb.two_le).mpr ⟨ha, hb, h.ne⟩⟩
  · rintro (⟨p, hp, hsum⟩ | ⟨n, hn, hy, hsum, htot⟩)
    · exact ⟨⟨p, p, hp, hp, le_rfl, hsum⟩⟩
    · obtain ⟨_, _, hyz, harea, _⟩ := c06_squareYV4_greatest_le_sqrt hn
      have hh := (totient_rectangle_iff_distinct_primes hy (hy.trans hyz)).mp
        ((congrArg Nat.totient harea).trans htot)
      exact ⟨⟨_, _, hh.1, hh.2.1, hyz, hsum⟩⟩

/-- Multiples of a prime divisor account for at least this many nonunits. -/
theorem cofactor_le_cototient {p k : ℕ} (hp : Nat.Prime p) :
    k ≤ p * k - (p * k).totient := by
  let n := p * k
  let bad := (Finset.range n).filter (fun a => ¬ n.Coprime a)
  have hinj : k ≤ bad.card := by
    rw [← Finset.card_range k]
    apply Finset.card_le_card_of_injOn (fun i => p * i)
    · intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hp.pos), ?_⟩
      intro hc
      exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_right p k) (dvd_mul_right p i))
    · intro i hi j hj heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
  have hsum := (Finset.range n).card_filter_add_card_filter_not (fun a => n.Coprime a)
  change n.totient + bad.card = (Finset.range n).card at hsum
  rw [Finset.card_range] at hsum
  change k ≤ n - n.totient
  nth_rw 1 [← hsum]
  rw [Nat.add_sub_cancel_left]
  exact hinj

/-- In the indicated band a shifted cototient preimage must be the product
    of two distinct primes summing to E. The input does not assume factors,
    a square discriminant, or primality of either endpoint. -/
theorem high_cototient_fiber_iff {E n : ℕ} (hE : 4 ≤ E) (hn : 2 ≤ n)
    (hhigh : (E - 1) ^ 3 < n ^ 2) (hupper : 4 * n ≤ E ^ 2) :
    n + 1 = n.totient + E ↔
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ n = p * q ∧ p + q = E := by
  constructor
  · intro heq
    let d := n.minFac
    let k := n / d
    have hd : Nat.Prime d := Nat.minFac_prime (by linarith)
    have hprod : d * k = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hcost := cofactor_le_cototient (k := k) hd
    rw [hprod] at hcost
    have hk : k ≤ E - 1 := by
      have hsub : n = n.totient + (E - 1) := by
        linarith [heq, Nat.sub_add_cancel (show 1 ≤ E by linarith)]
      nth_rw 1 [hsub] at hcost
      rw [Nat.add_sub_cancel_left] at hcost
      exact hcost
    have hcube : n < d ^ 3 := by
      have hshort : k < d ^ 2 := by
        by_contra! h
        have hlarge : n ^ 2 ≤ k ^ 3 := by
          calc
            n ^ 2 = d ^ 2 * k ^ 2 := by rw [← hprod]; ring
            _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ h
            _ = k ^ 3 := by ring
        exact (not_lt_of_ge (hlarge.trans (Nat.pow_le_pow_left hk 3))) hhigh
      calc
        n = d * k := hprod.symm
        _ < d * d ^ 2 := Nat.mul_lt_mul_of_pos_left hshort hd.pos
        _ = d ^ 3 := by ring
    rcases LimitsAndBounds.PrimeGaps.MaxNextPrimeGap.post_cube_root_omega_ge_three_empty
        (q_next := d) hn le_rfl hcube with hone | htwo
    · rw [Nat.totient_prime (bigOmega_eq_one_imp_prime hn hone)] at heq
      linarith [Nat.sub_add_cancel (show 1 ≤ n by linarith)]
    obtain ⟨p, q, hp, hq, hle, rfl⟩ := (bigOmega_two_factor_unique hn).mp htwo
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [← sq, Nat.totient_prime_pow hp (by norm_num : 0 < 2)] at heq
      simp only [Nat.reduceSub, pow_one] at heq
      have hp1 := Nat.sub_add_cancel (show 1 ≤ p from hp.one_le)
      have hEp : E = p + 1 := by nlinarith [congrArg (p * ·) hp1]
      rw [hEp] at hupper
      nlinarith [hp.two_le, Nat.mul_le_mul hp.two_le hp.two_le]
    · have hcop := hp.coprime_iff_not_dvd.mpr (fun h => hlt.ne
          ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
      rw [(totient_product_iff_prime_endpoints hp.two_le hq.two_le hcop).mpr ⟨hp, hq⟩] at heq
      exact ⟨p, q, hp, hq, hlt, rfl, by linarith [predecessor_area p q hp.one_le hq.one_le]⟩
  · rintro ⟨p, q, hp, hq, hlt, rfl, rfl⟩
    have hcop := hp.coprime_iff_not_dvd.mpr (fun h => hlt.ne
        ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
    rw [(totient_product_iff_prime_endpoints hp.two_le hq.two_le hcop).mpr ⟨hp, hq⟩]
    linarith [predecessor_area p q hp.one_le hq.one_le]

/-- Prime cubes attain equality at the lower boundary for E = p²+1. -/
theorem prime_cube_cototient_boundary {p : ℕ} (hp : Nat.Prime p) :
    p ^ 3 + 1 = (p ^ 3).totient + (p ^ 2 + 1) ∧ (p ^ 3) ^ 2 = (p ^ 2) ^ 3 := by
  rw [Nat.totient_prime_pow hp (by norm_num : 0 < 3)]
  simp only [Nat.reduceSub]
  constructor
  · nlinarith [congrArg (p ^ 2 * ·) (Nat.sub_add_cancel hp.one_le)]
  · ring

/-- Minimum totient deficit at a cube-screened composite. A square pulse of
    side d costs d-1. At distinct prime sides d,r the deficit is d+r-2. -/
def rectangleDefectCost (n : ℕ) : ℕ :=
  if n.sqrt * n.sqrt = n then n.sqrt - 1 else (4 * n).sqrt - 1

theorem rough_composite_rectangle_deficit {n b : ℕ} (hn : 4 ≤ n)
    (hrough : b ≤ n.minFac) (hcube : n < b ^ 3) (hcomp : ¬ Nat.Prime n) :
    1 ≤ (n - 1 - n.totient) / rectangleDefectCost n := by
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hmon := Nat.sqrt_le_sqrt (show n ≤ 4 * n by linarith)
  have hpos : 0 < rectangleDefectCost n := by
    unfold rectangleDefectCost
    split <;> exact Nat.sub_pos_of_lt (by linarith)
  apply (Nat.le_div_iff_mul_le hpos).mpr
  rw [one_mul]
  rcases LimitsAndBounds.PrimeGaps.MaxNextPrimeGap.post_cube_root_omega_ge_three_empty
      (by linarith : 2 ≤ n) hrough hcube with h | h
  · exact False.elim (hcomp (bigOmega_eq_one_imp_prime (by linarith) h))
  obtain ⟨p, q, hp, hq, hle, rfl⟩ := (bigOmega_two_factor_unique (by linarith : 2 ≤ n)).mp h
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hsqrt : (p * p).sqrt = p := by simp
    simp only [rectangleDefectCost, hsqrt, ite_true]
    rw [← sq, Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
    simp only [Nat.reduceSub, pow_one]
    have hG : p ^ 2 = p * (p - 1) + p := by
      nlinarith [congrArg (p * ·) (Nat.sub_add_cancel hp.one_le)]
    have hG1 : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
      have h1 : p ^ 2 = p * (p - 1) + (p - 1) + 1 := by
        linarith [hG, Nat.sub_add_cancel hp.one_le]
      rw [h1, Nat.add_sub_cancel]
    rw [hG1, Nat.add_sub_cancel_left]
  · rw [(totient_rectangle_iff_distinct_primes hp.two_le hq.two_le).mpr ⟨hp, hq, hlt.ne⟩]
    have hsum := predecessor_area p q hp.one_le hq.one_le
    have hltroot : (4 * (p * q)).sqrt < p + q := by
      by_contra! hbad
      have hsq := (Nat.mul_le_mul hbad hbad).trans (Nat.sqrt_le (4 * (p * q)))
      have hdiff := Nat.sub_add_cancel hlt.le
      have hpossq : 0 < (q - p) * (q - p) :=
        Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Nat.sub_pos_of_lt hlt)
      nlinarith [congrArg₂ (· * ·) hdiff hdiff, congrArg (p * ·) hdiff]
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpq2 : p + q - 2 + 2 = p + q := Nat.sub_add_cancel (by linarith)
    have hrhs : p * q - 1 - (p - 1) * (q - 1) = p + q - 2 := by
      have h1 : p * q = (p - 1) * (q - 1) + (p + q - 2) + 1 := by linarith
      rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    rw [hrhs]
    have hroot_le : (4 * (p * q)).sqrt + 1 ≤ p + q := Nat.succ_le_of_lt hltroot
    unfold rectangleDefectCost
    split
    · linarith [Nat.sub_add_cancel (show 1 ≤ (p * q).sqrt by linarith)]
    · linarith [Nat.sub_add_cancel (show 1 ≤ (4 * (p * q)).sqrt by linarith)]

/-- Counts upper obstructions on a known lower-prime supply using only a
    sum of normalized Euler deficits on the reflected, cube-screened integers. -/
theorem prime_source_rectangle_floor {E b : ℕ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 4 ≤ E - p ∧ b ≤ (E - p).minFac ∧ E - p < b ^ 3) :
    S.card ≤ (S.filter (fun p => Nat.Prime p ∧ Nat.Prime (E-p))).card +
      ∑ p ∈ S, ((E-p) - 1 - (E-p).totient) / rectangleDefectCost (E-p) := by
  let win := fun p => Nat.Prime p ∧ Nat.Prime (E-p)
  let charge := fun p => ((E-p) - 1 - (E-p).totient) / rectangleDefectCost (E-p)
  have hcap : (S.filter (fun p => ¬ win p)).card ≤ ∑ p ∈ S, charge p := by
    calc
      _ = ∑ p ∈ S.filter (fun p => ¬ win p), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => ¬ win p), charge p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hmem, hbad⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpprime, hn, hrough, hcube⟩ := hS p hmem
        exact rough_composite_rectangle_deficit hn hrough hcube (fun h => hbad ⟨hpprime,h⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hpartition := S.card_filter_add_card_filter_not win
  change S.card ≤ (S.filter win).card + ∑ p ∈ S, charge p
  linarith

end
end ExactFlickerTheorem.Goldbach.Research.SemiprimeDifference
