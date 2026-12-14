module

public import ShellMargin
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import ExactSpecies.RSC_canonicalDefinitions
public import ExactSpecies.PrimeEX.DehydratingPrimeEx

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.RSC_canonicalDefinitions
open ExactSpecies.PrimeEX
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroOracleShadowWeaveAndKorialCalculusBridge

set_option autoImplicit false
@[expose] public section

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
  · rintro ⟨hm,hk⟩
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
          ⟨hp,dvd_trans (Nat.minFac_dvd d) hdvd⟩, by linarith⟩⟩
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
    exact ⟨lp,e ▸ up,e ▸ hu⟩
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
      · rintro ⟨hx,hc⟩
        rcases (previous_prefix_on_shell hm hx).mp hc with pr | h
        · exact Or.inr ⟨hx, pr⟩
        · exact Or.inl h.2.2
      · rintro (rfl | ⟨hx,pr⟩)
        · exact ⟨bound,(previous_prefix_on_shell hm bound).mpr (Or.inr ⟨twins.1, twins.2, rfl⟩)⟩
        · exact ⟨hx,(previous_prefix_on_shell hm hx).mpr (Or.inl pr)⟩
    rw [seteq, Finset.card_insert_of_notMem nc, ite_eq_left twins]
  · have seteq : headSurvivors M (M-1) = shellPrimes M := by
      ext x
      simp only [headSurvivors, shellPrimes, Finset.mem_filter]
      refine and_congr_right fun hx => ?_
      rw [previous_prefix_on_shell hm hx]
      tauto
    rw [seteq, ite_eq_right twins, Nat.add_zero]

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
