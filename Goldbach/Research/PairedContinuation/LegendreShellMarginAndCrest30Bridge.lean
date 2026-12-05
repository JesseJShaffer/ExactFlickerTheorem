module

public import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

@[expose] public section

/-!
# `25-M3a` — Legendre Shell Margin, Repeated-Source Budget & Crest-30 Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`):
1. Exact species margin equivalence (`margin_iff_species`) and prime-existence receiver (`prime_of_species_margin`)
   wired directly onto `22-M4.legendre_zeroCredit_tripleResidual_prime_exists`;
2. Repeated-source two-factor characterization (`two_source_factorization`), upper-quotient square base
   recovery (`square_base_at_upper_quotient`), and `smallSources` prediction budget (`repeated_card_le_twice_cut`);
3. Periodic `crest30` signed factorial valuation (`crest_period`, `crest_values`, `crest_middle_vanishes`) and
   large-square phase-change count (`large_square_phase_count`).
-/

def shellTop (N : ℕ) : ℕ := (N + 1) * (N + 1) - 1

def middleCut (N : ℕ) : ℕ :=
  let candidates := (Finset.Icc 2 N.sqrt).filter (fun p => p.Prime ∧ (N + 1)^3 ≤ p^8)
  if h : candidates.Nonempty then candidates.min' h else N.sqrt

/-- Physical products on the three-distinct-middle-prime chart. -/
noncomputable def quadrupleRows (N : ℕ) : Finset ℕ := by
  classical
  exact (shellIoc N).filter (fun x => ∃ p q r s : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
    middleCut N < p ∧ p < q ∧ q < r ∧ r ≤ N.sqrt ∧ N.sqrt < s ∧ x = p*q*r*s)

theorem margin_iff_species (N : ℕ) (hN : 1 ≤ N) :
    headAlignedDebit N N.sqrt N.sqrt + (quadrupleRows N).card < (headSurvivors N N.sqrt).card ↔
    (repeatedNoncubeSurvivors N N.sqrt).card + 2 * (sqfreeTriprimeSurvivors N N.sqrt).card +
      (quadrupleRows N).card < (shellPrimes N).card := by
  have h := legendre_exact_species_card_identity N hN
  rw [overlapCredit_eq_rep_add_two_mul_sqfree N hN] at h
  constructor <;> intro strict <;> linarith

theorem prime_of_species_margin {N : ℕ} (hN : 1 ≤ N)
    (hm : (repeatedNoncubeSurvivors N N.sqrt).card + 2 * (sqfreeTriprimeSurvivors N N.sqrt).card +
      (quadrupleRows N).card < (shellPrimes N).card) : ∃ p ∈ shellIoc N, Nat.Prime p :=
  legendre_zeroCredit_tripleResidual_prime_exists hN (Nat.le_add_right _ _) (le_refl _)
    ((margin_iff_species N hN).mpr hm)

private theorem top_eq (N : ℕ) : shellTop N = N*N + 2*N := by
  unfold shellTop
  have e : (N+1)*(N+1) = N*N+2*N+1 := by ring
  rw [e, Nat.add_sub_cancel]

private theorem factor_above {N m a : ℕ} (hc : headClearPred N.sqrt m) (ha : 2 ≤ a)
    (hd : a ∣ m) : N.sqrt < a := by
  have hpr := Nat.minFac_prime (show a ≠ 1 by linarith)
  have hp : N.sqrt < a.minFac := by
    by_contra! hs
    exact hc _ hpr hs (dvd_trans (Nat.minFac_dvd a) hd)
  exact lt_of_lt_of_le hp (Nat.le_of_dvd (by linarith) (Nat.minFac_dvd a))

/-- Two incoming source labels force a repeated noncube product on this shell. -/
theorem two_source_factorization {N m : ℕ} (hm : m ∈ repeatedNoncubeSurvivors N N.sqrt) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ N.sqrt < p ∧ N.sqrt < r ∧ p ≠ r ∧ m = p*p*r := by
  obtain ⟨hhead, _, hcard⟩ := Finset.mem_filter.mp hm
  obtain ⟨hmem, hc⟩ := Finset.mem_filter.mp hhead
  let sources := (Finset.Icc 2 N).filter (fun q => Nat.Prime q ∧ q ∣ m)
  change sources.card = 2 at hcard
  obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hcard
  have hp : p ∈ sources := by rw [hs]; simp
  have hq : q ∈ sources := by rw [hs]; simp
  obtain ⟨hpI, pp, pd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqI, qp, qd⟩ := Finset.mem_filter.mp hq
  have pz := factor_above hc pp.two_le pd
  have qz := factor_above hc qp.two_le qd
  obtain ⟨r, hr⟩ := ((Nat.coprime_primes pp qp).mpr hpq).mul_dvd_of_dvd_of_dvd pd qd
  have hlo := (Finset.mem_Ioc.mp hmem).1
  have hhi : m ≤ shellTop N := (Finset.mem_Ioc.mp hmem).2
  have hpqn := Nat.mul_le_mul (Finset.mem_Icc.mp hpI).2 (Finset.mem_Icc.mp hqI).2
  have hr2 : 2 ≤ r := by
    by_contra! hn
    have := Nat.mul_le_mul_left (p*q) (show r ≤ 1 by linarith)
    simp only [Nat.mul_one] at this
    linarith
  have rd : r ∣ m := ⟨p*q, by simpa [Nat.mul_comm] using hr⟩
  have rp : r.Prime := by
    by_contra hn
    obtain ⟨a, b, hal, hbl, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hr2).mp hn
    have ha : 2 ≤ a := by
      by_contra! hh
      have := Nat.mul_le_mul_right b (show a ≤ 1 by linarith)
      simp only [Nat.one_mul] at this
      linarith
    have hb : 2 ≤ b := by
      by_contra! hh
      have := Nat.mul_le_mul_left a (show b ≤ 1 by linarith)
      simp only [Nat.mul_one] at this
      linarith
    have az := factor_above hc ha (dvd_trans (show a ∣ r from ⟨b, hab.symm⟩) rd)
    have bz := factor_above hc hb (dvd_trans (show b ∣ r from ⟨a, by simpa [Nat.mul_comm] using hab.symm⟩) rd)
    apply four_factor_product_not_mem_shellIoc pz qz az bz
    simpa [hr, ← hab, Nat.mul_assoc] using hmem
  have rz := factor_above hc rp.two_le rd
  have hbase : N+1 ≤ p*q :=
    le_trans (Nat.succ_le_of_lt (Nat.lt_succ_sqrt N))
      (Nat.mul_le_mul (Nat.succ_le_of_lt pz) (Nat.succ_le_of_lt qz))
  have rn : r ≤ N := by
    by_contra! h
    have := Nat.mul_le_mul hbase (Nat.succ_le_of_lt h)
    rw [← hr] at this
    rw [top_eq] at hhi
    nlinarith
  have rmem : r ∈ sources := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨rp.two_le, rn⟩, rp, rd⟩
  rw [hs] at rmem
  rcases Finset.mem_insert.mp rmem with h | h
  · exact ⟨p, q, pp, qp, pz, qz, hpq, by rw [hr, h]; ring⟩
  · have h' := Finset.mem_singleton.mp h
    exact ⟨q, p, qp, pp, qz, pz, hpq.symm, by rw [hr, h']; ring⟩

/-- The smaller factor of a repeated row is in this finite source bank. -/
def smallSources (N : ℕ) : Finset ℕ :=
  (Finset.Ioc N.sqrt N).filter (fun s => s.Prime ∧ s*s*s ≤ shellTop N)

def repeatedPrediction (N s : ℕ) : ℕ :=
  s*s * (2 * ((shellTop N / (s*s) - 1) / 2) + 1)

def singletonPrediction (N s : ℕ) : ℕ :=
  let p := (shellTop N / s).sqrt
  p*p*s

private theorem repeated_forecast {N p r : ℕ} (hz : N.sqrt < p) (hr : Odd r)
    (hm : p*p*r ∈ shellIoc N) : p*p*r = repeatedPrediction N p := by
  obtain ⟨_, hi⟩ := Finset.mem_Ioc.mp hm
  change p*p*r ≤ shellTop N at hi
  have hsq := nextPrime_sq_ge_succ N p hz
  rw [pow_two] at hsq
  have pp : 0 < p*p := by linarith
  have upper : shellTop N < (r+2)*(p*p) := by rw [top_eq]; nlinarith
  have hrle := (Nat.le_div_iff_mul_le pp).mpr (by simpa [Nat.mul_comm] using hi : r*(p*p) ≤ shellTop N)
  have hrlt := (Nat.div_lt_iff_lt_mul pp).mpr upper
  obtain ⟨k, hk⟩ := hr
  unfold repeatedPrediction
  rw [hk] at hrle hrlt ⊢
  have sub : shellTop N / (p*p) - 1 + 1 = shellTop N / (p*p) :=
    Nat.sub_add_cancel (by linarith)
  have eq : (shellTop N / (p*p) - 1) / 2 = k := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by linarith)
    · exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  rw [eq]

theorem square_base_at_upper_quotient {N p r : ℕ} (hr : 0 < r)
    (hm : p*p*r ∈ shellIoc N) : (shellTop N / r).sqrt = p := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hm
  change p*p*r ≤ shellTop N at hi
  have hpr : p ≤ p*r := Nat.le_mul_of_pos_right p hr
  have hmin : N < p*r := by
    by_contra! hn
    have hcomp := (Nat.mul_le_mul_right (p*r) hpr).trans (Nat.mul_le_mul hn hn)
    nlinarith
  have exits : shellTop N < (p+1)^2*r := by rw [top_eq]; nlinarith
  have lb : p ≤ (shellTop N / r).sqrt := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hr).mpr hi)
  have ub : (shellTop N / r).sqrt < p+1 := Nat.sqrt_lt'.mpr ((Nat.div_lt_iff_lt_mul hr).mpr exits)
  linarith

/-- At each eligible small source the two predictions come from the upper endpoint. -/
theorem repeated_subset_predictions (N : ℕ) (hN : 4 ≤ N) :
    repeatedNoncubeSurvivors N N.sqrt ⊆
      (smallSources N).image (repeatedPrediction N) ∪ (smallSources N).image (singletonPrediction N) := by
  intro m hm
  obtain ⟨p, r, pp, rp, pz, rz, _, eq⟩ := two_source_factorization hm
  have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
  change m ∈ shellIoc N at hmem
  rw [eq] at hmem
  have hi : p*p*r ≤ shellTop N := (Finset.mem_Ioc.mp hmem).2
  have z2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr hN
  rcases le_total p r with h | h
  · have pn := (triprime_all_factors_le_N pz (le_refl p) h hi).1
    have small : p ∈ smallSources N := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨pz, pn⟩, pp, le_trans (Nat.mul_le_mul_left (p*p) h) hi⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, small,
      (eq.trans (repeated_forecast pz (rp.odd_of_ne_two (by linarith)) hmem)).symm⟩)
  · have hi' : r*p*p ≤ shellTop N := by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hi
    have rn := (triprime_all_factors_le_N rz h (le_refl p) hi').1
    have small : r ∈ smallSources N := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨rz, rn⟩, rp, le_trans (Nat.mul_le_mul_right r (Nat.mul_le_mul h h)) hi⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, small, by
      simpa only [singletonPrediction, square_base_at_upper_quotient rp.pos hmem] using eq.symm⟩)

theorem repeated_card_le_twice_source_count (N : ℕ) (hN : 4 ≤ N) :
    (repeatedNoncubeSurvivors N N.sqrt).card ≤ 2 * (smallSources N).card := by
  have h := Finset.card_le_card (repeated_subset_predictions N hN)
  exact h.trans ((Finset.card_union_le _ _).trans (by
    have h₁ := Finset.card_image_le (s := smallSources N) (f := repeatedPrediction N)
    have h₂ := Finset.card_image_le (s := smallSources N) (f := singletonPrediction N)
    linarith))

/-- Any upper endpoint cutoff with this cubic inequality suffices for the integer budget. -/
theorem repeated_card_le_twice_cut {N b : ℕ} (hN : 4 ≤ N) (hcut : shellTop N < (b+1)^3) :
    (repeatedNoncubeSurvivors N N.sqrt).card ≤ 2*b := by
  have hsub : smallSources N ⊆ Finset.Ioc 0 b := by
    intro s hs
    obtain ⟨_, hp, hcube⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_Ioc.mpr ⟨hp.pos, ?_⟩
    by_contra! h
    have h₁ := Nat.succ_le_of_lt h
    have h₂ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₁) h₁
    simp only [pow_succ, pow_zero, Nat.one_mul] at hcut
    linarith
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Ioc, Nat.sub_zero] at hcard
  exact (repeated_card_le_twice_source_count N hN).trans (Nat.mul_le_mul_left 2 hcard)

/-- Signed factorial valuation at a quotient address. -/
def crest30 (j : ℕ) : ℤ :=
  (j : ℤ) - (j / 2 : ℕ) - (j / 3 : ℕ) - (j / 5 : ℕ) + (j / 30 : ℕ)

theorem crest_period (j : ℕ) : crest30 (j+30) = crest30 j := by
  have h (d k : ℕ) (hd : 0 < d) (hk : k*d = 30) : (j+30)/d = j/d+k := by
    rw [← hk, Nat.add_mul_div_right _ _ hd]
  simp only [crest30, h 2 15 (by norm_num) (by norm_num), h 3 10 (by norm_num) (by norm_num),
    h 5 6 (by norm_num) (by norm_num), h 30 1 (by norm_num) (by norm_num), Nat.cast_add]
  push_cast
  ring

theorem crest_values (j : ℕ) : crest30 j = 0 ∨ crest30 j = 1 := by
  have per (r k : ℕ) : crest30 (r + 30*k) = crest30 r := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, crest_period, ih]
  have mod_eq := per (j % 30) (j / 30)
  rw [Nat.mod_add_div] at mod_eq
  rw [mod_eq]
  have hlt := Nat.mod_lt j (by norm_num : 0 < 30)
  generalize j % 30 = r at *
  interval_cases r <;> norm_num [crest30]

/-- Every prime power between the earlier cutoff and the shell has zero signed weight. -/
theorem crest_middle_vanishes {L U v : ℕ} (hv : 0 < v) (hLU : L ≤ U)
    (hearly : U/6 < v) (hl : v ≤ L) : crest30 (U/v) = crest30 (L/v) := by
  have small (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 5) : crest30 a = 1 := by
    interval_cases a <;> norm_num [crest30]
  have h₁ : 1 ≤ L/v := (Nat.le_div_iff_mul_le hv).mpr (by simpa using hl)
  have h₂ : U/v < 6 := (Nat.div_lt_iff_lt_mul hv).mpr (by
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 6)).mp hearly)
  have hab : L/v ≤ U/v := Nat.div_le_div_right hLU
  rw [small (U/v) (by linarith) (by linarith), small (L/v) h₁ (by linarith)]

def largeSquareSources (N b : ℕ) : Finset ℕ :=
  (Finset.Ioc b N).filter (fun p => p.Prime ∧
    crest30 (shellTop N / (p*p)) ≠ crest30 ((N*N) / (p*p)))

/-- All large-base powered terms are squares. A changed phase then uses one unique earlier quotient. -/
theorem large_square_phase_count {N b : ℕ} (hcut : shellTop N < (b+1)^3) :
    (largeSquareSources N b).card ≤ b := by
  let j (p : ℕ) := shellTop N / (p*p)
  have row {p : ℕ} (hp : p ∈ largeSquareSources N b) :
      j p ∈ Finset.Ioc 0 b ∧ p*p*j p ∈ shellIoc N := by
    obtain ⟨hi, prim, diff⟩ := Finset.mem_filter.mp hp
    have bigger := (Finset.mem_Ioc.mp hi).1
    have ppos := Nat.mul_pos prim.pos prim.pos
    have ltu : N*N/(p*p) < j p := lt_of_le_of_ne
      (Nat.div_le_div_right (show N*N ≤ shellTop N by rw [top_eq]; linarith))
      (fun eq => diff (congrArg crest30 eq.symm))
    have hu := Nat.mul_le_mul_left (b+1) (Nat.mul_le_mul (Nat.succ_le_of_lt bigger) (Nat.succ_le_of_lt bigger))
    have jlt : j p < b+1 := (Nat.div_lt_iff_lt_mul ppos).mpr (lt_of_lt_of_le hcut (by
      simpa [pow_succ, Nat.mul_assoc] using hu))
    have bot := (Nat.div_lt_iff_lt_mul ppos).mp ltu
    have top : p*p*j p ≤ shellTop N := by simpa only [j, Nat.mul_comm] using Nat.div_mul_le_self (shellTop N) (p*p)
    exact ⟨Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt ltu, Nat.le_of_lt_succ jlt⟩,
      Finset.mem_Ioc.mpr ⟨by simpa [Nat.mul_comm] using bot, top⟩⟩
  have cnt := Finset.card_le_card_of_injOn (s := largeSquareSources N b) (t := Finset.Ioc 0 b) j
    (fun p hp => (row hp).1) (fun p hp q hq heq => by
      have ep := square_base_at_upper_quotient (Finset.mem_Ioc.mp (row hp).1).1 (row hp).2
      have eq := square_base_at_upper_quotient (Finset.mem_Ioc.mp (row hq).1).1 (row hq).2
      rw [← heq] at eq
      exact ep.symm.trans eq)
  simpa only [Nat.card_Ioc, Nat.sub_zero] using cnt

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
