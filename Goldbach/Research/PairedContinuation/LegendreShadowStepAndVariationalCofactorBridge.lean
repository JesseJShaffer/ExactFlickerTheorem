module

public import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import ExactSpecies.RSC_canonicalDefinitions
public import ExactSpecies.PrimeEX.DehydratingPrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge

open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.RSC_canonicalDefinitions
open ExactSpecies.PrimeEX
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open LegendreShellMarginAndCrest30Bridge
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroOracleShadowWeaveAndKorialCalculusBridge

@[expose] public section

/-!
# `25-M3b` — Legendre Shadow Step & Variational Cofactor Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`):
1. Incremental source-row shadow stepping (`markedSources`, `profileAt`, `register_step`, `complete_registers`),
   inverse-flicker projection (`inverseAt`, `inverse_projection`, `inverse_stable`), and shell prefix
   characterization (`previous_prefix_on_shell`, `previous_prefix_card`);
2. Crest-30 pulse jump decomposition (`crest_jump_eq_pulses`, `clear_row_cofactor_jump`), bounded
   clipped-jump telescoping (`clippedJumps`, `bounded_crest_clip`, `abs_clippedJumps_le_one`,
   `weighted_tail_bound`), residual partition, stationary variation, and singleton cover triple.
-/

/-- Source identities in the physical RSC row through the inclusive cutoff. -/
def markedSources (k x : ℕ) : Finset ℕ := (primeDivisorSupport x).filter (· ≤ k)

theorem source_step {k x : ℕ} (hx : 1 ≤ x) :
    markedSources (k+1) x =
      if (k+1).Prime ∧ k+1 ∣ x then insert (k+1) (markedSources k x) else markedSources k x := by
  ext p
  by_cases h : (k+1).Prime ∧ k+1 ∣ x
  · simp only [markedSources, ite_eq_left h, Finset.mem_insert, Finset.mem_filter, mem_primeDivisorSupport_iff hx]
    constructor
    · rintro ⟨hr, hle⟩
      by_cases eq : p = k+1
      · exact Or.inl eq
      · exact Or.inr ⟨hr, Nat.le_of_lt_succ (lt_of_le_of_ne hle eq)⟩
    · rintro (rfl | ⟨hr, hle⟩)
      · exact ⟨h, le_refl _⟩
      · exact ⟨hr, by linarith⟩
  · simp only [markedSources, ite_eq_right h, Finset.mem_filter, mem_primeDivisorSupport_iff hx]
    constructor
    · rintro ⟨hr, hle⟩
      have hne : p ≠ k+1 := fun e => h (e ▸ hr)
      exact ⟨hr, Nat.le_of_lt_succ (lt_of_le_of_ne hle hne)⟩
    · rintro ⟨hr, hle⟩
      exact ⟨hr, by linarith⟩

def sourceRow (x p : ℕ) : DehydratingPrimeEx.CanonicalSourceRow :=
  let e := eDepthExec x p
  ⟨p, e, PrimeExDefinitions.classifyLocalExponent e, PrimeExDefinitions.linExp e,
    PrimeExDefinitions.sqExp e, PrimeExDefinitions.cbExp e⟩

def profileAt (k x : ℕ) : Finset DehydratingPrimeEx.CanonicalSourceRow :=
  (markedSources k x).image (sourceRow x)

/-- Filtering at the cutoff preserves each row of the kernel's ordered LPF signature. -/
theorem mem_profileAt_iff {k x : ℕ} {r : DehydratingPrimeEx.CanonicalSourceRow} :
    r ∈ profileAt k x ↔ r ∈ DehydratingPrimeEx.lpfExactSignature x ∧ r.prime ≤ k := by
  constructor
  · intro h
    obtain ⟨p, hm, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hm
    refine ⟨List.mem_map.mpr ⟨p, ?_, rfl⟩, hk⟩
    simpa [DehydratingPrimeEx.primeSupportFinset] using hs
  · rintro ⟨hm, hk⟩
    obtain ⟨p, hs, he⟩ := List.mem_map.mp hm
    change sourceRow x p = r at he
    subst r
    apply Finset.mem_image.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨?_, hk⟩, rfl⟩
    simpa [DehydratingPrimeEx.primeSupportFinset] using hs

theorem profile_step {k x : ℕ} (hx : 1 ≤ x) :
    profileAt (k+1) x = if (k+1).Prime ∧ k+1 ∣ x
      then insert (sourceRow x (k+1)) (profileAt k x) else profileAt k x := by
  rw [profileAt, source_step hx]
  split
  · simp only [Finset.image_insert, profileAt]
  · rfl

/-- Any additive register, including the unit register and the native exact exponent. -/
theorem register_step (w : ℕ → ℕ) {k x : ℕ} (hx : 1 ≤ x) :
    (∑ p ∈ markedSources (k+1) x, w p) = (∑ p ∈ markedSources k x, w p) +
      if (k+1).Prime ∧ k+1 ∣ x then w (k+1) else 0 := by
  rw [source_step hx]
  split
  · have fresh : k+1 ∉ markedSources k x := fun h => (by
      have := (Finset.mem_filter.mp h).2
      linarith)
    rw [Finset.sum_insert fresh, Nat.add_comm]
  · simp

theorem complete_registers {k x : ℕ} (hx : 1 ≤ x) (hk : x ≤ k) :
    (markedSources k x).card = smallOmega x ∧
      (∑ p ∈ markedSources k x, eDepthExec x p) = bigOmega x ∧
      (indexedRSC5Of x).k + 2 * (indexedRSC5Of x).B + 3 * (indexedRSC5Of x).ell = bigOmega x := by
  have full : markedSources k x = primeDivisorSupport x := by
    apply Finset.filter_true_of_mem
    intro p hp
    exact (Nat.le_of_dvd hx ((mem_primeDivisorSupport_iff hx).mp hp).2).trans hk
  rw [full]
  exact ⟨rfl, rfl, (indexedRSC5_omega_and_bigOmega_conservation hx).2.2.2.2.2.2⟩

/-- The discrete product is definitionally the 16-M3 product with W = k+1. -/
def inverseAt (k x : ℕ) : ℤ :=
  ∏ d ∈ (Finset.Ico 2 (k+1)).filter (· < x), invFlickerZ x d

theorem inverse_projection {k x : ℕ} (hx : 1 ≤ x) :
    inverseAt k x = if ((markedSources k x).erase x) = ∅ then 1 else 0 := by
  split
  next empty =>
    apply Finset.prod_eq_one
    intro d hd
    obtain ⟨hdI, hdx⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd2, hdk⟩ := Finset.mem_Ico.mp hdI
    have hdnd : ¬ d ∣ x := by
      intro hdvd
      have hp := Nat.minFac_prime (show d ≠ 1 by linarith)
      have hpd := Nat.minFac_le (show 0 < d by linarith)
      have mem : d.minFac ∈ (markedSources k x).erase x := Finset.mem_erase.mpr
        ⟨by linarith, Finset.mem_filter.mpr ⟨(mem_primeDivisorSupport_iff hx).mpr
          ⟨hp, dvd_trans (Nat.minFac_dvd d) hdvd⟩, by linarith⟩⟩
      simp only [empty, Finset.notMem_empty] at mem
    simp only [invFlickerZ, (b_pulse_z_eq_zero_iff_not_dvd hx (by linarith)).mpr hdnd, sub_zero]
  next nonempty =>
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
    obtain ⟨hne, hmark⟩ := Finset.mem_erase.mp hp
    obtain ⟨hs, hpk⟩ := Finset.mem_filter.mp hmark
    obtain ⟨pp, pd⟩ := (mem_primeDivisorSupport_iff hx).mp hs
    have le := Nat.le_of_dvd hx pd
    apply Finset.prod_eq_zero (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨pp.two_le, Nat.lt_succ_of_le hpk⟩, lt_of_le_of_ne le hne⟩ :
      p ∈ (Finset.Ico 2 (k+1)).filter (· < x))
    simp only [invFlickerZ, (b_pulse_z_eq_one_iff_dvd hx pp.pos).mpr pd, sub_self]

theorem inverse_stable {k x : ℕ} (hx : 1 ≤ x) (quiet : ¬ ((k+1).Prime ∧ k+1 ∣ x)) :
    inverseAt (k+1) x = inverseAt k x := by
  rw [inverse_projection hx, inverse_projection hx, source_step hx, ite_eq_right quiet]

/-- On the next physical shell the previous prefix leaves at most the specified twin endpoint in excess. -/
theorem previous_prefix_on_shell {M x : ℕ} (hm : 3 ≤ M) (hmem : x ∈ shellIoc M) :
    headClearPred (M-1) x ↔ x.Prime ∨ (M.Prime ∧ (M+2).Prime ∧ x = M*(M+2)) := by
  obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hmem
  have upper : x < (M+1)*(M+1) :=
    lt_of_le_of_lt hi (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos M)) Nat.one_pos)
  have x2 : 2 ≤ x := by nlinarith
  constructor
  · intro clear
    by_cases pr : x.Prime
    · exact Or.inl pr
    right
    have lp := Nat.minFac_prime (show x ≠ 1 by linarith)
    have ds := Nat.minFac_dvd x
    have sm := Nat.minFac_sq_le_self (by linarith : 0 < x) pr
    have below : x.minFac ≤ M := by
      by_contra! gt
      have := Nat.mul_le_mul (Nat.succ_le_of_lt gt) (Nat.succ_le_of_lt gt)
      nlinarith
    have same : x.minFac = M := by
      by_contra ne
      exact clear _ lp (Nat.le_sub_of_add_le (Nat.succ_le_of_lt (lt_of_le_of_ne below ne))) ds
    rw [same] at lp ds
    obtain ⟨u, hu⟩ := ds
    have um : M < u := by
      by_contra! le
      have := Nat.mul_le_mul_left M le
      linarith
    have ub : u ≤ M+2 := by
      by_contra! gt
      have := Nat.mul_le_mul_left M (Nat.succ_le_of_lt gt)
      nlinarith
    have up : u.Prime := by
      by_contra hcomp
      have usp := Nat.minFac_prime (show u ≠ 1 by linarith)
      have usd : u.minFac ∣ x := dvd_trans (Nat.minFac_dvd u) ⟨M, by simpa [Nat.mul_comm] using hu⟩
      have lb : M ≤ u.minFac := by
        by_contra! lesser
        exact clear _ usp (Nat.le_sub_of_add_le (Nat.succ_le_of_lt lesser)) usd
      have us := Nat.minFac_sq_le_self (by linarith : 0 < u) hcomp
      have := Nat.mul_le_mul lb lb
      nlinarith
    obtain ⟨j, hj⟩ := lp.odd_of_ne_two (by linarith)
    obtain ⟨k, hk⟩ := up.odd_of_ne_two (by linarith)
    have jk : j < k := by linarith
    have e : u = M+2 := by linarith [Nat.succ_le_of_lt jk]
    exact ⟨lp, e ▸ up, e ▸ hu⟩
  · rintro (pr | ⟨pp, qp, eq⟩) p hp hpk pd
    · have := (pr.eq_one_or_self_of_dvd p pd).resolve_left hp.ne_one
      have large : M ≤ M*M := Nat.le_mul_of_pos_right M (by linarith)
      have smaller : M-1 ≤ M := Nat.sub_le _ _
      linarith
    · rw [eq] at pd
      have sub : M-1+1 = M := Nat.sub_add_cancel (by linarith)
      rcases hp.dvd_mul.mp pd with d | d
      · have := (Nat.prime_dvd_prime_iff_eq hp pp).mp d
        linarith
      · have := (Nat.prime_dvd_prime_iff_eq hp qp).mp d
        linarith

theorem previous_prefix_card (M : ℕ) (hm : 3 ≤ M) :
    (headSurvivors M (M-1)).card = (shellPrimes M).card +
      if M.Prime ∧ (M+2).Prime then 1 else 0 := by
  classical
  have bound : M*(M+2) ∈ shellIoc M := by
    apply Finset.mem_Ioc.mpr
    constructor
    · nlinarith
    · change M*(M+2) ≤ shellTop M
      unfold shellTop
      have e : (M+1)*(M+1) = M*(M+2)+1 := by ring
      rw [e, Nat.add_sub_cancel]
  have nc : M*(M+2) ∉ shellPrimes M :=
    fun h => (Nat.not_prime_mul (by linarith) (by linarith)) (Finset.mem_filter.mp h).2
  by_cases twins : M.Prime ∧ (M+2).Prime
  · have seteq : headSurvivors M (M-1) = insert (M*(M+2)) (shellPrimes M) := by
      ext x
      simp only [headSurvivors, shellPrimes, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hc⟩
        rcases (previous_prefix_on_shell hm hx).mp hc with pr | h
        · exact Or.inr ⟨hx, pr⟩
        · exact Or.inl h.2.2
      · rintro (rfl | ⟨hx, pr⟩)
        · exact ⟨bound, (previous_prefix_on_shell hm bound).mpr (Or.inr ⟨twins.1, twins.2, rfl⟩)⟩
        · exact ⟨hx, (previous_prefix_on_shell hm hx).mpr (Or.inl pr)⟩
    rw [seteq, Finset.card_insert_of_notMem nc, ite_eq_left twins]
  · have seteq : headSurvivors M (M-1) = shellPrimes M := by
      ext x
      simp only [headSurvivors, shellPrimes, Finset.mem_filter]
      refine and_congr_right fun hx => ?_
      rw [previous_prefix_on_shell hm hx]
      tauto
    rw [seteq, ite_eq_right twins, Nat.add_zero]

/-- The signed cofactor weight is an explicit combination of native divisor pulses. -/
theorem crest_jump_eq_pulses {j : ℕ} (hj : 1 ≤ j) :
    crest30 j - crest30 (j-1) =
      1 - b_pulse_z j 2 - b_pulse_z j 3 - b_pulse_z j 5 + b_pulse_z j 30 := by
  have cast : ((j-1 : ℕ) : ℤ) = (j : ℤ)-1 := by
    simpa only [Nat.cast_one] using Int.ofNat_sub hj
  simp only [crest30, b_pulse_z, Int.natCast_ediv, cast]
  push_cast
  ring

/-- On a physical row clearing 2, 3 and 5, every positive quotient fires a +1 jump. -/
theorem clear_row_cofactor_jump {x p : ℕ} (hx : 1 ≤ x) (hp : 0 < p) (hd : p ∣ x)
    (hc : headClearPred 5 x) : crest30 (x/p) - crest30 (x/p-1) = 1 := by
  have pos : 1 ≤ x/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using Nat.le_of_dvd hx hd)
  have dc : x/p ∣ x := ⟨p, (Nat.div_mul_cancel hd).symm⟩
  have miss (q : ℕ) (hq : q.Prime) (hq5 : q ≤ 5) : ¬ q ∣ x/p :=
    fun e => hc q hq hq5 (dvd_trans e dc)
  have a := miss 2 (by norm_num) (by norm_num)
  have b := miss 3 (by norm_num) (by norm_num)
  have c := miss 5 (by norm_num) (by norm_num)
  have d : ¬ 30 ∣ x/p := fun e => a (dvd_trans (by norm_num : 2 ∣ 30) e)
  rw [crest_jump_eq_pulses pos, (b_pulse_z_eq_zero_iff_not_dvd pos (by norm_num)).mpr a,
    (b_pulse_z_eq_zero_iff_not_dvd pos (by norm_num)).mpr b,
    (b_pulse_z_eq_zero_iff_not_dvd pos (by norm_num)).mpr c,
    (b_pulse_z_eq_zero_iff_not_dvd pos (by norm_num)).mpr d]
  norm_num

/-- At one physical source p, sum only cofactor addresses j>J with L<jp≤U. -/
def clippedJumps (L U J p : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ico (max J (L/p)) (U/p), (crest30 (k+1) - crest30 k)

/-- Every bounded integer factorial crest controls every clipped signed source by its range. -/
theorem bounded_crest_clip (f : ℕ → ℤ) {low high : ℤ} (hf : ∀ j, low ≤ f j ∧ f j ≤ high)
    (a b : ℕ) : |∑ k ∈ Finset.Ico a b, (f (k+1)-f k)| ≤ high-low := by
  by_cases hab : a ≤ b
  · rw [Finset.sum_Ico_sub _ hab, abs_le]
    constructor <;> linarith [(hf a).1, (hf a).2, (hf b).1, (hf b).2]
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hab), Finset.sum_empty, abs_zero]
    linarith [(hf a).1, (hf a).2]

theorem clippedJumps_telescope (L U J p : ℕ) :
    clippedJumps L U J p =
      crest30 (U/p) - crest30 (min (U/p) (max J (L/p))) := by
  by_cases h : max J (L/p) ≤ U/p
  · rw [clippedJumps, Finset.sum_Ico_sub _ h, min_eq_right h]
  · have le : U/p ≤ max J (L/p) := by linarith
    simp only [clippedJumps, Finset.Ico_eq_empty_of_le le, Finset.sum_empty, min_eq_left le,
      sub_self]

theorem abs_clippedJumps_le_one (L U J p : ℕ) : |clippedJumps L U J p| ≤ 1 := by
  rw [clippedJumps_telescope]
  rcases crest_values (U/p) with a | a <;>
    rcases crest_values (min (U/p) (max J (L/p))) with b | b <;> rw [a, b] <;> norm_num

/-- Every source has at most one excess positive strike on any physical cofactor clip. -/
theorem positive_strikes_le_negative_succ (L U J p : ℕ) :
    let C := Finset.Ico (max J (L/p)) (U/p)
    let jump := fun k => crest30 (k+1) - crest30 k
    (C.filter (fun k => jump k = 1)).card ≤ (C.filter (fun k => jump k = -1)).card + 1 := by
  intro C jump
  have signed (k : ℕ) : jump k =
      (if jump k = 1 then (1 : ℤ) else 0) - (if jump k = -1 then 1 else 0) := by
    dsimp only [jump]
    rcases crest_values (k+1) with a | a <;>
      rcases crest_values k with b | b <;> norm_num [a, b]
  have count : clippedJumps L U J p =
      ((C.filter (fun k => jump k = 1)).card : ℤ) - (C.filter (fun k => jump k = -1)).card := by
    change (∑ k ∈ C, jump k) = _
    calc
      _ = ∑ k ∈ C, ((if jump k = 1 then (1 : ℤ) else 0) - (if jump k = -1 then 1 else 0)) :=
        Finset.sum_congr rfl (fun k _ => signed k)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have bound := (abs_le.mp (abs_clippedJumps_le_one L U J p)).2
  rw [count] at bound
  linarith

/-- A fixed pair product above N supports at most one odd remaining factor in the shell. -/
theorem shell_odd_cofactor_unique {N d r s : ℕ} (hd : N < d) (hr : Odd r) (hs : Odd s)
    (ha : d*r ∈ shellIoc N) (hb : d*s ∈ shellIoc N) : r = s := by
  obtain ⟨lr, ur⟩ := Finset.mem_Ioc.mp ha
  obtain ⟨ls, us⟩ := Finset.mem_Ioc.mp hb
  have top : (N+1)*(N+1)-1 = N*N+2*N := by
    have e : (N+1)*(N+1) = N*N+2*N+1 := by ring
    rw [e, Nat.add_sub_cancel]
  rw [top] at ur us
  obtain ⟨a, ea⟩ := hr
  obtain ⟨b, eb⟩ := hs
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have ab : a < b := by linarith
    have mul := Nat.mul_le_mul_left d (show r+2 ≤ s by linarith [Nat.succ_le_of_lt ab])
    nlinarith
  · have ba : b < a := by linarith
    have mul := Nat.mul_le_mul_left d (show s+2 ≤ r by linarith [Nat.succ_le_of_lt ba])
    nlinarith

theorem clippedJumps_vanish {L U J p : ℕ} (hp : U/(J+1) < p) : clippedJumps L U J p = 0 := by
  have pos : 0 < p := (Nat.zero_le _).trans_lt hp
  have lt : U/p < J+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (Nat.succ_pos J)).mp hp)
  rw [clippedJumps_telescope, min_eq_left (le_trans (by linarith : U/p ≤ J) (le_max_left _ _)),
    sub_self]

/-- Uniform signed tail bound for any finite source set and nonnegative integral weights. -/
theorem weighted_tail_bound (L U J : ℕ) (S : Finset ℕ) (w : ℕ → ℤ)
    (hw : ∀ p ∈ S, 0 ≤ w p) :
    |∑ p ∈ S, w p * clippedJumps L U J p| ≤ ∑ p ∈ S.filter (· ≤ U/(J+1)), w p := by
  classical
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ p ∈ S, |w p * clippedJumps L U J p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases included : p ≤ U/(J+1)
      · rw [ite_eq_left included, abs_mul, abs_of_nonneg (hw p hp)]
        simpa using mul_le_mul_of_nonneg_left (abs_clippedJumps_le_one L U J p) (hw p hp)
      · rw [ite_eq_right included, clippedJumps_vanish (lt_of_not_ge included), mul_zero, abs_zero]

/-- The retained physical labels split according to multiplicity, including repeated prime factors. -/
theorem signed_residual_partition {ι : Type*} (S : Finset ι) (multiplicity : ι → ℕ)
    (weight : ι → ℤ) (h : ∀ i ∈ S, multiplicity i = 1 ∨ multiplicity i = 2) :
    ∑ i ∈ S, weight i =
      ∑ i ∈ S.filter (fun i => multiplicity i = 1), weight i +
      ∑ i ∈ S.filter (fun i => multiplicity i = 2), weight i := by
  have hf : S.filter (fun i => ¬ multiplicity i = 1) =
      S.filter (fun i => multiplicity i = 2) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨mem, notOne⟩
      exact ⟨mem, (h i mem).resolve_left notOne⟩
    · rintro ⟨mem, two⟩
      exact ⟨mem, by simp [two]⟩
  rw [← hf, Finset.sum_filter_add_sum_filter_not]

/-- The rational normal equations give a global energy certificate on a finite crest. -/
theorem crest_stationary_variation {ι : Type*} (S : Finset ι) (height variation : ι → ℚ)
    (orthogonal : ∑ i ∈ S, height i * variation i = 0) :
    ∑ i ∈ S, (height i + variation i)^2 =
      ∑ i ∈ S, (height i)^2 + ∑ i ∈ S, (variation i)^2 := by
  calc
    _ = ∑ i ∈ S, (height i)^2 +
        2 * (∑ i ∈ S, height i * variation i) + ∑ i ∈ S, (variation i)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [orthogonal, mul_zero, add_zero]

/-- A positive singleton cover pays at least one unit on each ordered triple. -/
theorem singleton_cover_triple {t a b c : ℚ} (ht : 2 < 3*t) (budget : a+b+c ≤ 2) :
    1 ≤ (max 0 (t-a) + max 0 (t-b) + max 0 (t-c))/(3*t-2) := by
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  linarith [le_max_right (0 : ℚ) (t-a), le_max_right (0 : ℚ) (t-b), le_max_right (0 : ℚ) (t-c)]

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
