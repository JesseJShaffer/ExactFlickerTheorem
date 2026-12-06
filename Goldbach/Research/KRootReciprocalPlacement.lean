module

public import Goldbach.Research.FlickerFTDMTransmission
public import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.KRootReciprocalPlacement

@[expose] public section

open FlickerFTDMTransmission
open FTDM_Orthogonal_WaveModulator
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.PrimeEX.DehydratingPrimeEx
open ExactSpecies.PrimeEX.RehydratingPrimeEx

/-- Each prime in the reconstructed product is at least its least owner, at every depth. -/
private theorem owner_pow_order_le {n : ℕ} (hn : 1 ≤ n) : n.minFac ^ bigOmega n ≤ n := by
  let D := dehydrateNat n
  calc
    n.minFac ^ bigOmega n = ∏ p ∈ D.support, n.minFac ^ eDepthExec n p := by
      change n.minFac ^ (∑ p ∈ D.support, eDepthExec n p) = _
      rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ D.support, p ^ eDepthExec n p := by
      apply Finset.prod_le_prod
      intro p hp
      obtain ⟨hpr, hd⟩ := (mem_primeDivisorSupport_iff hn).mp hp
      exact Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hpr.two_le hd) _
    _ = rehydrateValue D := by
      unfold rehydrateValue rehydrateR rehydrateS rehydrateC
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ =>
        (ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers.local_factors_prod_eq_pow p _).symm
    _ = n := rehydrateValue_dehydrateNat_eq hn

private theorem decoded_root (A n : ℕ) (hn : 2 ≤ n) :
    (decodeFTDMSample A n).lpfDivisor ^ (decodeFTDMSample A n).bigOmega ≤ n := by
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hn
  let I := ExactRSCBridge.bandDecodedIndexedRSC5 n
  change Topologies.Domains.PvenDomains.unitYV4 n ^ (I.k + 2 * I.B + 3 * I.ell) ≤ n
  dsimp only [I]
  rw [(Topologies.Domains.PvenDomains.c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn).1,
    (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn1).1,
    (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.2.2]
  exact owner_pow_order_le hn1

/-- The native receiver bounds both owners at their own decoded multiplicities. -/
theorem received_pair_roots {A E a : ℕ} (hA : 0 < A) (ha : 2 ≤ a) (hb : a + 2 ≤ E) :
    let w := pairedRead A E (readTDMBurauState A a)
    w.1.lpfDivisor ^ w.1.bigOmega ≤ a ∧ w.2.lpfDivisor ^ w.2.bigOmega ≤ E-a := by
  dsimp only
  rw [pairedRead_at hA (Nat.le_trans (Nat.le_add_right a 2) hb)]
  exact ⟨decoded_root A a ha, decoded_root A (E-a) (Nat.le_sub_of_add_le (by linarith))⟩

/-- Peeling any active prime lowers the order by exactly one, including a repeated source. -/
theorem reciprocal_order {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n) :
    bigOmega n = bigOmega (n/p) + 1 := by
  have hprod := Nat.mul_div_cancel' hd
  have hpos : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (by linarith) hd) hp.pos
  simpa only [hprod] using LimitsAndBounds.GPFownershipRules.bigOmega_mul_prime_gpf hp hpos

/-- The full list of reciprocals of the prime pulses conserves the product, with
one occurrence per factor even when the same prime fires at several depths. -/
theorem pulse_reciprocal_product (A n : ℕ) (hn : 2 ≤ n) :
    let ps := PairedFTDMWave.pulseFactors A n
    (ps.map (fun p => n/p)).prod = n^(ps.length-1) := by
  rw [PairedFTDMWave.pulseFactors_eq]
  dsimp only
  have hn0 : 0 < n := by linarith
  have hprod := Nat.prod_primeFactorsList (Nat.ne_of_gt hn0)
  have identity (xs : List ℕ) (hdiv : ∀ p ∈ xs, p ∣ n) :
      (xs.map (fun p => n/p)).prod * xs.prod = n^xs.length := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      have hd := hdiv p (by simp)
      have ht := ih (fun q hq => hdiv q (List.mem_cons_of_mem p hq))
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      calc
        (n/p * _) * (p * xs.prod) = ((xs.map (fun q => n/q)).prod * xs.prod) * (n/p*p) := by ring
        _ = _ := by rw [ht, Nat.div_mul_cancel hd]
  have h := identity n.primeFactorsList (fun _ hp => Nat.dvd_of_mem_primeFactorsList hp)
  have hlen : 1 ≤ n.primeFactorsList.length := by
    cases hps : n.primeFactorsList with
    | nil => simp [hps] at hprod; exfalso; linarith
    | cons => simp
  rw [hprod, ← Nat.sub_add_cancel hlen, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right hn0 h

/-- The prefix product times the smallest allowed next factor exceeds the shell root. -/
theorem prefix_mul_next_sq_gt {p d m k B : ℕ} (hk : 3 ≤ k) (hp : 1 ≤ p)
    (hd : p^(k-2) ≤ d) (hm : p ≤ m) (hb : B < p^(k+1)) :
    B < (d*m)^2 := by
  have hk2 : k - 2 + 2 = k := Nat.sub_add_cancel (Nat.le_of_succ_le hk)
  have h₁ : p^(k+1) ≤ p^((k-2+1)*2) :=
    Nat.pow_le_pow_right hp (by linarith)
  have h₂ : p^(k-2+1) ≤ d*m := by
    rw [pow_succ]
    exact Nat.mul_le_mul hd hm
  exact hb.trans_le <| h₁.trans (by simpa only [pow_mul] using Nat.pow_le_pow_left h₂ 2)

private theorem odd_add_two_le {x y : ℕ} (hx : Odd x) (hy : Odd y) (h : x < y) : x + 2 ≤ y := by
  rcases hx with ⟨i, rfl⟩
  rcases hy with ⟨j, rfl⟩
  have hij : i + 1 ≤ j := Nat.succ_le_of_lt (by linarith)
  linarith

/-- With a fixed prefix, the penultimate odd factor identifies the final factor.
Increasing the penultimate factor forces the final one down by at least two. -/
theorem terminal_factors_antitone {S A B d m q r u v : ℕ}
    (hlo : S^2 < A) (hhi : B < (S+1)^2) (hcut : B < (d*m)^2)
    (hxA : A ≤ d*(q*r)) (hxB : d*(q*r) ≤ B)
    (hyA : A ≤ d*(u*v)) (hyB : d*(u*v) ≤ B)
    (hmq : m ≤ q) (hqr : q ≤ r)
    (hq : Odd q) (hr : Odd r) (hu : Odd u) (hv : Odd v) :
    (q = u → r = v) ∧ (q < u → v+2 ≤ r) := by
  have hS : S < d*m := by
    by_contra! h
    have h₂ := Nat.pow_le_pow_left h 2
    linarith only [hlo, hxA, hxB, hcut, h₂]
  have hw : B < A + 2*(d*m) := by nlinarith [hS]
  have hgap : ∀ x y : ℕ, A ≤ d*x → d*y ≤ B → x+2*m ≤ y → False := by
    intro x y hl hh hs
    have ht := Nat.mul_le_mul_left d hs
    nlinarith only [ht,hl,hh,hw]
  constructor
  · rintro rfl
    rcases lt_trichotomy r v with h|h|h
    · have h₂ : r+2 ≤ v := odd_add_two_le hr hv h
      have h₃ := Nat.mul_le_mul_left q h₂
      exact False.elim (hgap _ _ hxA hyB (by nlinarith))
    · exact h
    · have h₂ : v+2 ≤ r := odd_add_two_le hv hr h
      have h₃ := Nat.mul_le_mul_left q h₂
      exact False.elim (hgap _ _ hyA hxB (by nlinarith))
  · intro h
    by_contra! hvr
    have h₂ : q+2 ≤ u := odd_add_two_le hq hu h
    have h₃ : r ≤ v := Nat.le_of_not_lt fun hlt => Nat.not_le_of_gt hvr (odd_add_two_le hv hr hlt)
    have h₄ := Nat.mul_le_mul h₂ h₃
    exact hgap _ _ hxA hyB (by nlinarith)

private theorem prefix_above_square {p d k B : ℕ} (hk : 5 ≤ k) (hp : 1 ≤ p)
    (hd : p^(k-2) ≤ d) (hb : B < p^(k+1)) : B < d^2 := by
  have hk2 : k - 2 + 2 = k := Nat.sub_add_cancel (by linarith)
  have h : p^(k+1) ≤ p^((k-2)*2) := Nat.pow_le_pow_right hp (by linarith)
  exact hb.trans_le <| h.trans (by simpa only [pow_mul] using Nat.pow_le_pow_left hd 2)

/-- A prefix above the shell root occurs at most once with an odd quotient. -/
theorem one_odd_quotient {S A B d x y : ℕ} (hlo : S^2 < A) (hhi : B < (S+1)^2)
    (hd : B < d^2) (hx : Odd x) (hy : Odd y)
    (hxA : A ≤ d*x) (hxB : d*x ≤ B) (hyA : A ≤ d*y) (hyB : d*y ≤ B) : x=y := by
  have hS : S < d := by
    by_contra! h
    have h₂ := Nat.pow_le_pow_left h 2
    linarith only [hlo, hxA, hxB, hd, h₂]
  have hw : B < A + 2*d := by nlinarith
  rcases lt_trichotomy x y with h|h|h
  · have hh : x+2 ≤ y := odd_add_two_le hx hy h
    have := Nat.mul_le_mul_left d hh
    nlinarith
  · exact h
  · have hh : y+2 ≤ x := odd_add_two_le hy hx h
    have := Nat.mul_le_mul_left d hh
    nlinarith

/-- In the top allowed multiplicity layer of an odd square-shell clip, an ordered
prime prefix of length k-2 for k ≥ 5 admits at most one physical mirror.
Only the lower bound on each prefix factor is needed. -/
theorem reflected_prefix_unique {k p E A B S a b x y : ℕ} (factors : List ℕ)
    (hk : 5 ≤ k) (hp : 1 ≤ p) (hsize : factors.length = k-2)
    (hmin : ∀ q ∈ factors, p ≤ q) (hband : B < p^(k+1))
    (hlo : S^2 < A) (hhi : B < (S+1)^2)
    (hx : Odd x) (hy : Odd y) (ha : a + factors.prod*x = E) (hb : b + factors.prod*y = E)
    (hax : A ≤ factors.prod*x) (hbx : factors.prod*x ≤ B)
    (hay : A ≤ factors.prod*y) (hby : factors.prod*y ≤ B) : a = b := by
  have hd := List.pow_length_le_prod factors p hmin
  rw [hsize] at hd
  have hxy := one_odd_quotient hlo hhi (prefix_above_square hk hp hd hband) hx hy hax hbx hay hby
  rw [hxy] at ha
  exact Nat.add_right_cancel (ha.trans hb.symm)

end

end ExactFlickerTheorem.Goldbach.Research.KRootReciprocalPlacement
