import Goldbach.Research.PairedContinuation.HistoricalPlacementWeights

/-! Product onsets restrict the unpaid short coordinates of B116 before the
terminal endpoint read. The worked example uses the same odd physical clip
as the general theorem and retains a placement for every surviving species. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights

private theorem split_composite {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    n.minFac.Prime ∧ 1 < n/n.minFac ∧ n.minFac*(n/n.minFac) = n := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hprod := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  refine ⟨hp, ?_, hprod⟩
  by_contra! h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with he | he
  · rw [he, Nat.mul_zero] at hprod
    omega
  · rw [he, Nat.mul_one] at hprod
    exact hc (hprod ▸ hp)

/-- If the first two eligible prime sizes are rho and at least eta, a
three-or-more-factor coordinate below both product onsets can only be rho³.
The bound works with any certified gap in the prime divisors of q. -/
theorem higher_forced_cube {q H ρ η : ℕ} (hq : 1 < q) (hH : q ≤ H) (hle : ρ ≤ η)
    (gap : ∀ p : ℕ, p.Prime → p ∣ q → p = ρ ∨ η ≤ p)
    (hfour : H < ρ^4) (hmixed : H < ρ*ρ*η)
    (hc : ¬q.Prime) (hco : ¬(q/q.minFac).Prime) : q = ρ^3 := by
  let p := q.minFac
  let n := q/p
  let t := n.minFac
  let k := n/t
  obtain ⟨hp,hn,hpn⟩ := split_composite hq hc
  obtain ⟨ht,hk,htk⟩ := split_composite hn hco
  change p.Prime at hp
  change t.Prime at ht
  change 1 < k at hk
  change p*n = q at hpn
  change t*k = n at htk
  have eqn : p*t*k = q := by rw [Nat.mul_assoc, htk,hpn]
  have dp : p ∣ q := ⟨n,hpn.symm⟩
  have dn : n ∣ q := hpn ▸ dvd_mul_left n p
  have dt : t ∣ q := (show t ∣ n from ⟨k,htk.symm⟩).trans dn
  have dk : k ∣ q := (htk ▸ dvd_mul_left k t).trans dn
  have floor (d : ℕ) (hpr : d.Prime) (hd : d ∣ q) : ρ ≤ d := by
    rcases gap d hpr hd with he | hh
    · omega
    · exact hle.trans hh
  have lp := floor p hp dp
  have lt' := floor t ht dt
  have lk₀ := floor k.minFac (Nat.minFac_prime (by omega : k ≠ 1)) ((Nat.minFac_dvd k).trans dk)
  have lk := lk₀.trans (Nat.minFac_le (by omega : 0 < k))
  have pk : k.Prime := by
    by_contra hcomp
    have hsquare := Nat.minFac_sq_le_self (by omega : 0 < k) hcomp
    have hk₂ : ρ*ρ ≤ k := (Nat.mul_le_mul lk₀ lk₀).trans (by simpa only [sq] using hsquare)
    have hbig := Nat.mul_le_mul (Nat.mul_le_mul lp lt') hk₂
    rw [eqn] at hbig
    nlinarith only [hfour,hH,hbig]
  have smallest (a b d : ℕ) (ha : ρ ≤ a) (hb : ρ ≤ b) (hd : d.Prime) (hdq : d ∣ q)
      (hprod : a*b*d = q) : d = ρ := by
    rcases gap d hd hdq with he | hh
    · exact he
    · have hbig := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hh
      omega
  have ep := smallest t k p lt' lk hp dp (by simpa only [mul_comm,mul_left_comm,mul_assoc] using eqn)
  have et := smallest p k t lp lk ht dt (by simpa only [mul_comm,mul_left_comm,mul_assoc] using eqn)
  have ek := smallest p t k lp lt' pk dk eqn
  rw [ep,et,ek] at eqn
  nlinarith only [eqn]

private theorem residual_shape {b q : ℕ} (h :
    shortSpecies b q = .mixedTail ∨ shortSpecies b q = .higher) :
    ¬q.Prime ∧ q ≠ q.minFac*q.minFac ∧
      ((q/q.minFac).Prime ∧ b < q.minFac ∨ ¬(q/q.minFac).Prime) := by
  by_cases hp : q.Prime
  · simp [shortSpecies,hp] at h
  by_cases hs : q = q.minFac*q.minFac
  · unfold shortSpecies at h
    simp only [ite_eq_right hp, ite_eq_left hs] at h
    cases h <;> contradiction
  refine ⟨hp,hs,?_⟩
  by_cases ht : (q/q.minFac).Prime
  · by_cases hb : q.minFac ≤ b
    · simp [shortSpecies,hp,hs,ht,hb] at h
    · exact Or.inl ⟨ht,by omega⟩
  · exact Or.inr ht

private theorem prime_18_to_22 {p : ℕ} (hp : p.Prime) (hl : 17 < p) :
    p = 19 ∨ 23 ≤ p := by
  by_contra! hn
  obtain ⟨_,hu⟩ := hn
  interval_cases p <;> norm_num at *

private theorem prime_74_to_85 {p : ℕ} (hp : p.Prime) (hl : 73 < p) (hu : p ≤ 85) :
    p = 79 ∨ p = 83 := by
  interval_cases p <;> norm_num at *

private theorem prime_80_to_92 {p : ℕ} (hp : p.Prime) (hl : 79 < p) (hu : p ≤ 92) :
    p = 83 ∨ p = 89 := by
  interval_cases p <;> norm_num at *

private theorem support_at_fixture {q r s : ℕ}
    (h : (r,s) ∈ placements 56000002 383 7483 q) (hrough : 17 < q.minFac)
    (hunpaid : shortSpecies 73 q = .mixedTail ∨ shortSpecies 73 q = .higher) :
    q = 6557 ∨ q = 6859 ∨ q = 7031 := by
  obtain ⟨⟨hr,hrH⟩,⟨hs,_⟩,hq,_,_,_,_,_⟩ := mem_placements.mp h
  obtain ⟨hc,hsq,hkind⟩ := residual_shape hunpaid
  have gap (p : ℕ) (hp : p.Prime) (hd : p ∣ q) := prime_18_to_22 hp
    (hrough.trans_le (Nat.minFac_le_of_dvd hp.two_le hd))
  rcases hkind with ⟨ht,hb⟩ | hco
  · have hodd : q%2 = 1 := by
      by_contra! he
      have hd := Nat.dvd_of_mod_eq_zero (by omega : q%2 = 0)
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hd
      omega
    have lim := odd_placement_clip (s₀ := 384) (by decide) hodd hs h
    have hcap : q ≤ 7300 := by
      by_contra! hbig
      have hm := Nat.mul_le_mul (by omega : 7301 ≤ q) (by omega : 7303 ≤ q+2)
      omega
    let p := q.minFac
    let t := q/p
    change t.Prime at ht
    change 73 < p at hb
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hprod : p*t=q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hdt : t ∣ q := hprod ▸ dvd_mul_left t p
    have hpt : p ≤ t := Nat.minFac_le_of_dvd ht.two_le hdt
    have hstrict : p < t := lt_of_le_of_ne hpt (by
      intro he
      rw [← he] at hprod
      exact hsq hprod.symm)
    have hsmall : p ≤ 85 := by
      by_contra! hbig
      have := Nat.mul_le_mul (by omega : 86 ≤ p) (by omega : 86 ≤ t)
      omega
    rcases prime_74_to_85 hp hb hsmall with ep | ep
    · rw [ep] at hprod hstrict
      rcases prime_80_to_92 ht hstrict (by omega) with et | et
      · left; omega
      · right; right; omega
    · rw [ep] at hprod hstrict
      rcases prime_80_to_92 ht (by omega) (by omega) with et | et <;> omega
  · have cube := higher_forced_cube (H := 7483) (by omega) (by omega) (by decide : 19 ≤ 23)
        gap (by decide) (by decide) hc hco
    right; left; exact cube

set_option maxRecDepth 24000 in
/-- Exact support of the unpaid weight at the historical E10 fixture.
The reverse implication gives three explicit nonempty FTDM fibers. -/
theorem unpaid_support_56000002 (q : ℕ) :
    (17 < q.minFac ∧ (shortSpecies 73 q = .mixedTail ∨ shortSpecies 73 q = .higher) ∧
      ∃ r s : ℕ, (r,s) ∈ placements 56000002 383 7483 q) ↔
      q = 6557 ∨ q = 6859 ∨ q = 7031 := by
  constructor
  · rintro ⟨hrough,hkind,r,s,h⟩
    exact support_at_fixture h hrough hkind
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide +kernel, by decide +kernel, 6563,1663, mem_placements.mpr ?_⟩
      decide +kernel
    · refine ⟨by decide +kernel, by decide +kernel, 6877,1163, mem_placements.mpr ?_⟩
      decide +kernel
    · refine ⟨by decide +kernel, by decide +kernel, 7049,491, mem_placements.mpr ?_⟩
      decide +kernel

open FTDM_Orthogonal_WaveModulator
open FTDMPulseLocalSet (decodeFTDMSample)
open ExactSpecies.ExactSpecies_canonicalDefinitions (classify5Tuple)
open ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 24000 in
/-- The native FTDM classifies the three unpaid short coordinates on every grid. -/
theorem unpaid_short_species_56000002 (A : ℕ) :
    (decodeFTDMSample A 6557).species14 = .P_B ∧
    (decodeFTDMSample A 6859).species14 = .C_A ∧
    (decodeFTDMSample A 7031).species14 = .P_B := by
  have support (n : ℕ) (hn : 1 ≤ n) : primeSupportFinset n = n.primeFactors := by
    ext p
    exact (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).trans
      (Nat.mem_primeFactors_of_ne_zero (by omega)).symm
  have species (n : ℕ) (h : 1 ≤ n) : (decodeFTDMSample A n).species14 = classify5Tuple (indexedRSC5Of n) := by
    change classify5Tuple (ExactRSCBridge.bandDecodedIndexedRSC5 n) = _
    rw [(ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical h).1]
  rw [species 6557 (by decide),species 6859 (by decide),species 7031 (by decide)]
  simp only [indexedRSC5Of, support 6557 (by decide), support 6859 (by decide), support 7031 (by decide)]
  decide +kernel

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights
