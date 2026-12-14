module

public import Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import FlickerWaveform.PrimeFlicker_Definitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge

open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred shellIoc shellPrimes)
open LegendreShellMarginAndCrest30Bridge (shellTop)
open LegendreShadowStepAndVariationalCofactorBridge (shell_odd_cofactor_unique)
open LegendreDoubleLargeCofactorAndFirstStrikeBridge
  (common_cutoff_residual_allK threeFactorBand threeFactorBand_exact
   cofactor_first_strike_iff first_owner_incomplete_triple_iff)
open FlickerWaveform.PrimeFlicker_Definitions (wavesetDepthPulse wavesetDepthPulse_eq_dvd_indicator)
open FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge
  (mkTDMBurauWaveShearWitness)
open Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega smallOmega eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff primeDivisorSupport)
open LimitsAndBounds.GPFownershipRules
  (bigOmega_prime_eq_one bigOmega_eq_one_imp_prime bigOmega_two_factor_unique)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor

@[expose] public section

/-!
# `26-M3a` — Legendre Phase-Two Species, Quarter-Turn Rotor & Unitary Moment Bridge
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5`), directly promoted from
`research/LegendreLMT/PhaseTwoSpecies.lean`:
1. Cutoff removal first-owner law (`cutoff_removal_first_owner`), cube-horizon quarter-turn rotor
   (`cube_horizon_rotor`), midpoint straddling (`shell_pair_straddles_midpoint`), two-axis floor
   remainder (`scaled_clip_remainder`), and MUR Cardano pair section (`mur_cardano_pair_section`);
2. FTDM square-onset cofactor readout (`properStrikeCofactor`, `proper_strike_cofactor_spec`,
   `proper_strike_cofactor_exists_iff`), first-owner root-remainder Flicker pulse
   (`first_owner_root_remainder_pulse`), and odd-pair terminal cofactor uniqueness
   (`odd_pair_clip_unique`);
3. Constructive cube-horizon exact semiprime debit (`straddlingSemiprimePred`,
   `cube_horizon_exact_debit`), fourth-root head support bounds (`shell_head_support_bounds`),
   triprime unitary moment (`triprimeUnitaryMoment`, `triprime_unitary_moment_eq`,
   `shell_triprime_unitary_moment`), and late-cofactor prime-or-unit law
   (`shell_late_cofactor_prime_or_unit`).
-/

/-- The unique first source lost when the head cutoff is raised. -/
theorem cutoff_removal_first_owner {x a b : ℕ} (hx : 2 ≤ x) :
    headClearPred a x ∧ ¬ headClearPred b x ↔ a < x.minFac ∧ x.minFac ≤ b := by
  have prime := Nat.minFac_prime (show x ≠ 1 by linarith)
  have dvd := Nat.minFac_dvd x
  have first (p : ℕ) (hp : p.Prime) (hd : p ∣ x) : x.minFac ≤ p :=
    Nat.minFac_le_of_dvd hp.two_le hd
  constructor
  · rintro ⟨clear, lose⟩
    unfold headClearPred at lose
    push Not at lose
    obtain ⟨p, hp, bound, hd⟩ := lose
    exact ⟨lt_of_not_ge (fun h => clear _ prime h dvd), (first p hp hd).trans bound⟩
  · rintro ⟨above, below⟩
    exact ⟨fun p pp pl pd => (not_le_of_gt above) ((first p pp pd).trans pl),
      fun clear => clear _ prime below dvd⟩

private theorem bigOmega_pos_of_two_le {x : ℕ} (hx : 2 ≤ x) : 1 ≤ bigOmega x := by
  have x1 : 1 ≤ x := le_trans (by norm_num) hx
  have pr := Nat.minFac_prime (show x ≠ 1 by linarith)
  have pd := Nat.minFac_dvd x
  have member := (mem_primeDivisorSupport_iff x1).mpr ⟨pr, pd⟩
  have depth : 1 ≤ eDepthExec x x.minFac := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact (eDepthExec_spec x1 pr.two_le).2 (by simpa only [zero, zero_add, pow_one] using pd)
  exact depth.trans (Finset.single_le_sum (fun q _ => Nat.zero_le (eDepthExec x q)) member)

/-- An aligned cube horizon leaves exactly the two Native Quarter-Turn Rotor phases. -/
theorem cube_horizon_rotor {x U z : ℕ} (hx : 2 ≤ x) (hu : x ≤ U)
    (clear : headClearPred z x) (cut : U < (z + 1) ^ 3) :
    (x.Prime ∧ omegaQuarterPhaseOf (bigOmega5UP x) = .turnOnePosImag) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ x = p * q ∧
      omegaQuarterPhaseOf (bigOmega5UP x) = .turnTwoNegReal) := by
  have x1 : 1 ≤ x := le_trans (by norm_num) hx
  have upper := (common_cutoff_residual_allK x1 hu (Nat.one_mul x) clear cut).1
  by_cases prime : x.Prime
  · left
    refine ⟨prime, ?_⟩
    rw [bigOmega5UP, bigOmega_prime_eq_one prime]
    rfl
  · have one : bigOmega x ≠ 1 := fun e => prime (bigOmega_eq_one_imp_prime hx e)
    have two : bigOmega x = 2 := le_antisymm (Nat.le_of_lt_succ upper)
      (Nat.succ_le_of_lt (lt_of_le_of_ne (bigOmega_pos_of_two_le hx) one.symm))
    obtain ⟨p, q, pp, qp, pq, xEq⟩ := (bigOmega_two_factor_unique hx).mp two
    refine Or.inr ⟨p, q, pp, qp, lt_of_not_ge (fun h => clear p pp h (xEq.symm ▸ dvd_mul_right p q)),
      pq, xEq, ?_⟩
    rw [bigOmega5UP, two]
    rfl

/-- Any ordered factor product inside `shellIoc N` straddles the midpoint `N`. -/
theorem shell_pair_straddles_midpoint {N p q : ℕ} (ordered : p ≤ q)
    (row : p * q ∈ shellIoc N) : p ≤ N ∧ N < q := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp row
  refine ⟨?_, ?_⟩
  · by_contra! late
    have h := Nat.mul_le_mul (Nat.succ_le_of_lt late) (Nat.succ_le_of_lt (lt_of_lt_of_le late ordered))
    exact (not_le_of_gt (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N)) Nat.one_pos))
      (h.trans hi)
  · exact lt_of_not_ge fun b => not_lt_of_ge (Nat.mul_le_mul (ordered.trans b) b) lo

/-- The signed two-axis floor difference keeps the actual two endpoint remainders. -/
theorem scaled_clip_remainder (L U d : ℕ) :
    (d : ℤ) * ((U / d : ℕ) - (L / d : ℕ) : ℤ) - ((U : ℤ) - L) = (L % d : ℕ) - (U % d : ℕ) := by
  have high : (d : ℤ) * (U / d : ℕ) + (U % d : ℕ) = U := by
    exact_mod_cast Nat.div_add_mod U d
  have low : (d : ℤ) * (L / d : ℕ) + (L % d : ℕ) = L := by
    exact_mod_cast Nat.div_add_mod L d
  linear_combination high - low

/-- A prime-pair MUR rectangle gives the same physical address as the cubic band. -/
theorem mur_cardano_pair_section (p M r : ℤ) :
    threeFactorBand p (M - r - p) (M + r - p) = p * (M * M - r * r) := by
  rw [threeFactorBand_exact]
  ring

/-- Return the FTDM quotient only when the given source fires at its proper square onset. -/
def properStrikeCofactor (A : ℕ) (hA : 1 ≤ A) (p : ℕ) (hp : p.Prime) (t r : ℕ) : Option ℕ :=
  let c := A * t + r
  if p * p ≤ c ∧ wavesetDepthPulse A p 1 t r = 1 then
    some (mkTDMBurauWaveShearWitness A hA p hp.pos c).u_cof
  else none

/-- Exact characterization of when `properStrikeCofactor` emits `some q`. -/
theorem proper_strike_cofactor_spec {A p t r q : ℕ} (hA : 1 ≤ A) (hp : p.Prime) :
    properStrikeCofactor A hA p hp t r = some q ↔ p ≤ q ∧ A * t + r = p * q := by
  unfold properStrikeCofactor
  rw [wavesetDepthPulse_eq_dvd_indicator hp.pos, pow_one]
  let c := A * t + r
  change (if p * p ≤ c ∧ (if p ∣ c then (1 : ℤ) else 0) = 1 then some (c / p) else none) =
    some q ↔ p ≤ q ∧ c = p * q
  have eq : ((if p ∣ c then (1 : ℤ) else 0) = 1) ↔ p ∣ c := by
    by_cases hit : p ∣ c <;> simp [hit]
  simp only [eq]
  by_cases hit : p * p ≤ c ∧ p ∣ c
  · rw [ite_eq_left hit, Option.some.injEq]
    have recon := Nat.mul_div_cancel' hit.2
    constructor
    · rintro rfl
      exact ⟨Nat.le_div_iff_mul_le hp.pos |>.mpr hit.1, recon.symm⟩
    · rintro ⟨_, fact⟩
      exact Nat.eq_of_mul_eq_mul_left hp.pos (recon.trans fact)
  · rw [ite_eq_right hit]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨pq, fact⟩
      exact False.elim (hit ⟨fact ▸ Nat.mul_le_mul_left p pq, fact.symm ▸ dvd_mul_right p q⟩)

/-- Existence of a proper square-onset FTDM cofactor strike characterizes compositeness. -/
theorem proper_strike_cofactor_exists_iff {A t r : ℕ} (hA : 1 ≤ A) (hc : 2 ≤ A * t + r) :
    (∃ (p : ℕ) (hp : p.Prime) (q : ℕ), properStrikeCofactor A hA p hp t r = some q) ↔
    ¬ (A * t + r).Prime := by
  rw [← cofactor_first_strike_iff hc]
  constructor
  · rintro ⟨p, hp, q, read⟩
    obtain ⟨pq, eq⟩ := (proper_strike_cofactor_spec hA hp).mp read
    have bound : p * p ≤ A * t + r := eq ▸ Nat.mul_le_mul_left p pq
    exact ⟨p, hp, Nat.le_sqrt.mpr (by simpa only [pow_two] using bound),
      eq.symm ▸ dvd_mul_right p q⟩
  · rintro ⟨p, hp, root, dvd⟩
    have sq : p * p ≤ A * t + r := by simpa only [pow_two] using Nat.le_sqrt.mp root
    exact ⟨p, hp, (A * t + r) / p, (proper_strike_cofactor_spec hA hp).mpr
      ⟨Nat.le_div_iff_mul_le hp.pos |>.mpr sq, (Nat.mul_div_cancel' dvd).symm⟩⟩

/-- On the peeled cofactor, a proper Flicker strike and a positive root remainder
    select exactly the distinct second and third prime factors. -/
theorem first_owner_root_remainder_pulse {N p A t r : ℕ} (hp : p.Prime)
    (above : N.sqrt < p) (row : p * (A * t + r) ∈ shellIoc N)
    (clear : headClearPred p (A * t + r)) (hc : 2 ≤ A * t + r) :
    let c := A * t + r
    ((∃ a : ℕ, a.Prime ∧ p < a ∧ a ≤ c.sqrt ∧ wavesetDepthPulse A a 1 t r = 1) ∧
      c.sqrt * c.sqrt < c) ↔
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p < a ∧ a < b ∧ c = a * b := by
  intro c
  rw [← first_owner_incomplete_triple_iff hp above row clear hc]
  constructor
  · rintro ⟨⟨a, pa, _, root, hit⟩, gap⟩
    have dvd : a ∣ c := by
      rw [wavesetDepthPulse_eq_dvd_indicator pa.pos, pow_one] at hit
      by_contra hd
      simp [c, hd] at hit
    exact ⟨⟨a, pa, root, dvd⟩, gap⟩
  · rintro ⟨⟨a, pa, root, dvd⟩, gap⟩
    have ap : p < a := lt_of_not_ge (fun h => clear a pa h dvd)
    refine ⟨⟨a, pa, ap, root, ?_⟩, gap⟩
    rw [wavesetDepthPulse_eq_dvd_indicator pa.pos, pow_one]
    simp [dvd]

/-- The first two factors above the head have at most one odd terminal cofactor. -/
theorem odd_pair_clip_unique {N p s a b : ℕ} (hp : N.sqrt < p) (hs : N.sqrt < s)
    (ha : p * s * a ∈ shellIoc N) (hb : p * s * b ∈ shellIoc N)
    (oddA : Odd a) (oddB : Odd b) : a = b :=
  shell_odd_cofactor_unique ((Nat.lt_succ_sqrt N).trans_le
    (Nat.mul_le_mul (Nat.succ_le_of_lt hp) (Nat.succ_le_of_lt hs))) oddA oddB ha hb

/-- Semiprime straddling `N` with smaller prime factor strictly above `z`. -/
def straddlingSemiprimePred (N z x : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ N ∧ N < q ∧ x = p * q

/-- Constructive bounded-search decidability of `straddlingSemiprimePred`. -/
instance decStraddlingSemiprimePred (N z x : ℕ) : Decidable (straddlingSemiprimePred N z x) :=
  decidable_of_iff
    (∃ p ∈ Finset.Ioc z N, ∃ q ∈ Finset.Ioc N x, p.Prime ∧ q.Prime ∧ x = p * q)
    (by
      constructor
      · rintro ⟨p, hp, q, hq, pp, qp, eq⟩
        exact ⟨p, q, pp, qp, (Finset.mem_Ioc.mp hp).1, (Finset.mem_Ioc.mp hp).2,
          (Finset.mem_Ioc.mp hq).1, eq⟩
      · rintro ⟨p, q, pp, qp, zp, pN, Nq, eq⟩
        exact ⟨p, Finset.mem_Ioc.mpr ⟨zp, pN⟩, q,
          Finset.mem_Ioc.mpr ⟨Nq, eq ▸ Nat.le_mul_of_pos_left q pp.pos⟩, pp, qp, eq⟩)

/-- With the true cube cutoff the entire surviving composite debit is one
    semiprime row per address. This returns the full clipped semiprime range. -/
theorem cube_horizon_exact_debit {N z : ℕ} (hN : 1 ≤ N) (hz : z ≤ N)
    (cut : shellTop N < (z + 1) ^ 3) :
    let carrier := (shellIoc N).filter (headClearPred z)
    let debit := (shellIoc N).filter (straddlingSemiprimePred N z)
    carrier.card = (shellPrimes N).card + debit.card := by
  intro carrier debit
  have lo {x : ℕ} (hx : x ∈ shellIoc N) : N < x := by
    have above := (Finset.mem_Ioc.mp hx).1
    exact (by nlinarith : N ≤ N * N).trans_lt above
  have aboveTwo {x : ℕ} (hx : x ∈ shellIoc N) : 2 ≤ x := by
    linarith [lo hx]
  have primeEq : carrier.filter Nat.Prime = shellPrimes N := by
    ext x
    simp only [carrier, shellPrimes, Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨inShell, _, prime⟩
      exact ⟨inShell, prime⟩
    · rintro ⟨inShell, prime⟩
      refine ⟨inShell, fun p pp bound dvd => ?_, prime⟩
      have eq := (Nat.prime_dvd_prime_iff_eq pp prime).mp dvd
      exact (not_le_of_gt (lo inShell)) (eq ▸ bound.trans hz)
  have debitEq : carrier.filter (fun x => ¬x.Prime) = debit := by
    ext x
    simp only [carrier, debit, straddlingSemiprimePred, Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨inShell, clear, composite⟩
      rcases cube_horizon_rotor (aboveTwo inShell) (Finset.mem_Ioc.mp inShell).2 clear cut
        with ⟨prime, _⟩ | ⟨p, q, pp, qp, pz, pq, prodEq, _⟩
      · exact False.elim (composite prime)
      · have ⟨low, high⟩ := shell_pair_straddles_midpoint pq (prodEq ▸ inShell)
        exact ⟨inShell, p, q, pp, qp, pz, low, high, prodEq⟩
    · rintro ⟨inShell, p, q, pp, qp, pz, low, high, prodEq⟩
      refine ⟨inShell, fun a ap az dvd => ?_, fun prime => ?_⟩
      · rw [prodEq] at dvd
        exact (ap.dvd_mul.mp dvd).elim
          (fun d => (not_le_of_gt pz) (((Nat.prime_dvd_prime_iff_eq ap pp).mp d) ▸ az))
          (fun d => (not_le_of_gt (pz.trans (low.trans_lt high)))
            (((Nat.prime_dvd_prime_iff_eq ap qp).mp d) ▸ az))
      · have pd : p ∣ x := prodEq.symm ▸ dvd_mul_right p q
        have pEq := (Nat.prime_dvd_prime_iff_eq pp prime).mp pd
        exact (not_le_of_gt (lo inShell)) (pEq ▸ low)
  rw [← primeEq, ← debitEq, Finset.card_filter_add_card_filter_not]

/-- With the fourth-root head, the distinct support and the multiplicity are both capped. -/
theorem shell_head_support_bounds {N x : ℕ} (hN : 1 ≤ N)
    (row : x ∈ shellIoc N) (clear : headClearPred N.sqrt x) :
    1 ≤ omega5UP x ∧ omega5UP x ≤ bigOmega5UP x ∧ bigOmega5UP x ≤ 3 := by
  obtain ⟨low, high⟩ := Finset.mem_Ioc.mp row
  have x2 : 2 ≤ x := by nlinarith
  have x1 : 1 ≤ x := by linarith
  have cut : shellTop N < (N.sqrt + 1) ^ 4 := by
    have h := Nat.succ_le_of_lt (Nat.lt_succ_sqrt N)
    calc
      shellTop N < (N + 1) * (N + 1) :=
        Nat.sub_lt (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N)) Nat.one_pos
      _ ≤ (N.sqrt + 1) ^ 4 := by
        rw [show (N.sqrt + 1) ^ 4 = ((N.sqrt + 1) * (N.sqrt + 1)) * ((N.sqrt + 1) * (N.sqrt + 1)) by ring]
        exact Nat.mul_le_mul h h
  have hi := (common_cutoff_residual_allK x1 high (Nat.one_mul x) clear cut).1
  change 1 ≤ (primeDivisorSupport x).card ∧
    (primeDivisorSupport x).card ≤ bigOmega x ∧ bigOmega x ≤ 3
  have member : x.minFac ∈ primeDivisorSupport x := (mem_primeDivisorSupport_iff x1).mpr
    ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd x⟩
  refine ⟨Finset.card_pos.mpr ⟨x.minFac, member⟩, ?_, Nat.le_of_lt_succ hi⟩
  calc
    (primeDivisorSupport x).card = ∑ _ ∈ primeDivisorSupport x, (1 : ℕ) := by simp
    _ ≤ bigOmega x := by
      unfold bigOmega
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨pr, dvd⟩ := (mem_primeDivisorSupport_iff x1).mp hp
      have nonzero : eDepthExec x p ≠ 0 := by
        intro h
        exact (eDepthExec_spec x1 pr.two_le).2 (by simpa only [h, zero_add, pow_one] using dvd)
      exact Nat.pos_of_ne_zero nonzero

/-- The two moment factors use the cardinality of the distinct prime-source subsets. -/
def triprimeUnitaryMoment (x : ℕ) : ℤ :=
  let a := (2 : ℤ) ^ omega5UP x
  (a - 2) * (a - 4)

/-- Pointwise evaluation of `triprimeUnitaryMoment` on `1 ≤ ω(x) ≤ 3`. -/
theorem triprime_unitary_moment_eq {x : ℕ} (lo : 1 ≤ omega5UP x) (hi : omega5UP x ≤ 3) :
    triprimeUnitaryMoment x = if omega5UP x = 3 then 24 else 0 := by
  have h : omega5UP x = 1 ∨ omega5UP x = 2 ∨ omega5UP x = 3 := by
    by_cases h1 : omega5UP x = 1
    · exact Or.inl h1
    · by_cases h2 : omega5UP x = 2
      · exact Or.inr (Or.inl h2)
      · have lo' := lt_of_le_of_ne lo (fun eq => h1 eq.symm)
        have lo'' := lt_of_le_of_ne (Nat.succ_le_of_lt lo') (fun eq => h2 eq.symm)
        exact Or.inr (Or.inr (le_antisymm hi (Nat.succ_le_of_lt lo'')))
  rcases h with h | h | h <;> norm_num [triprimeUnitaryMoment, h]

/-- Summed over fourth-root head-clear shell rows, `triprimeUnitaryMoment` counts `ω = 3` rows by `24`. -/
theorem shell_triprime_unitary_moment {N : ℕ} (hN : 1 ≤ N) (T : Finset ℕ)
    (rows : ∀ x ∈ T, x ∈ shellIoc N ∧ headClearPred N.sqrt x) :
    ∑ x ∈ T, triprimeUnitaryMoment x =
      (24 : ℤ) * ((T.filter (fun x => omega5UP x = 3)).card : ℤ) := by
  calc
    _ = ∑ x ∈ T, (if omega5UP x = 3 then (24 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨lo, mid, hi⟩ := shell_head_support_bounds hN (rows x hx).1 (rows x hx).2
      exact triprime_unitary_moment_eq lo (mid.trans hi)
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

/-- After the head clear, a late outer source can leave only the unit or one prime. -/
theorem shell_late_cofactor_prime_or_unit {N q j : ℕ} (large : N < q)
    (row : q * j ∈ shellIoc N) (clear : headClearPred N.sqrt (q * j)) :
    j = 1 ∨ j.Prime := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp row
  have jn : j ≤ N := by
    by_contra! above
    have cap := Nat.mul_le_mul (Nat.succ_le_of_lt large) (Nat.succ_le_of_lt above)
    exact (not_le_of_gt (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N)) Nat.one_pos))
      (cap.trans hi)
  have clearJ : headClearPred N.sqrt j :=
    fun p pr ps dvd => clear p pr ps (dvd_mul_of_dvd_right dvd q)
  by_cases unit : j = 1
  · exact Or.inl unit
  · have jp : 0 < j := Nat.pos_of_ne_zero (fun z => by rw [z, mul_zero] at lo; exact (Nat.not_lt_zero _) lo)
    have j2 : 2 ≤ j := lt_of_le_of_ne jp (fun eq => unit eq.symm)
    have cut : j < (N.sqrt + 1) ^ 2 := jn.trans_lt (by simpa only [pow_two] using Nat.lt_succ_sqrt N)
    have upper := (common_cutoff_residual_allK jp le_rfl (Nat.one_mul j) clearJ cut).1
    exact Or.inr (bigOmega_eq_one_imp_prime j2 (le_antisymm (Nat.le_of_lt_succ upper) (bigOmega_pos_of_two_le j2)))

/-- Combined Phase-Two Species, Quarter-Turn Rotor, Cube-Horizon Debit & Unitary Moment bundle. -/
theorem legendre_phase_two_species_unitary_moment_bundle {N z : ℕ} (hN : 1 ≤ N) (hz : z ≤ N)
    (cut : shellTop N < (z + 1) ^ 3) (T : Finset ℕ)
    (rows : ∀ x ∈ T, x ∈ shellIoc N ∧ headClearPred N.sqrt x) :
    ((shellIoc N).filter (headClearPred z)).card =
      (shellPrimes N).card + ((shellIoc N).filter (straddlingSemiprimePred N z)).card ∧
    (∀ x ∈ shellIoc N, headClearPred z x →
      (x.Prime ∧ omegaQuarterPhaseOf (bigOmega5UP x) = .turnOnePosImag) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ x = p * q ∧
        omegaQuarterPhaseOf (bigOmega5UP x) = .turnTwoNegReal)) ∧
    ∑ x ∈ T, triprimeUnitaryMoment x =
      (24 : ℤ) * ((T.filter (fun x => omega5UP x = 3)).card : ℤ) ∧
    (∀ x ∈ T, 1 ≤ omega5UP x ∧ omega5UP x ≤ bigOmega5UP x ∧ bigOmega5UP x ≤ 3) ∧
    (∀ q j : ℕ, N < q → q * j ∈ shellIoc N → headClearPred N.sqrt (q * j) →
      j = 1 ∨ j.Prime) := by
  refine ⟨cube_horizon_exact_debit hN hz cut, ?_, shell_triprime_unitary_moment hN T rows, ?_, ?_⟩
  · intro x hx clear
    have hlo : N * N < x := (Finset.mem_Ioc.mp hx).1
    have hx2 : 2 ≤ x := by nlinarith
    exact cube_horizon_rotor hx2 (Finset.mem_Ioc.mp hx).2 clear cut
  · intro x hx
    exact shell_head_support_bounds hN (rows x hx).1 (rows x hx).2
  · intro q j hq hrow hclr
    exact shell_late_cofactor_prime_or_unit hq hrow hclr

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
