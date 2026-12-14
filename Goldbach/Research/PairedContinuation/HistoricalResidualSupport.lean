import Goldbach.Research.PairedContinuation.HistoricalPlacementWeights

/-! Product onsets restrict the unpaid short coordinates of B116 before the
terminal endpoint read. The worked example uses the same odd physical clip
as the general theorem and retains a placement for every surviving species. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights

private theorem split_composite {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    n.minFac.Prime ∧ 1 < n/n.minFac ∧ n.minFac*(n/n.minFac) = n := by
  have hp := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hprod := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  refine ⟨hp, ?_, hprod⟩
  by_contra! h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with he | he
  · rw [he, Nat.mul_zero] at hprod
    linarith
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
    · exact le_of_eq he.symm
    · exact hle.trans hh
  have lp := floor p hp dp
  have lt' := floor t ht dt
  have lk₀ := floor k.minFac (Nat.minFac_prime (Nat.ne_of_gt hk)) ((Nat.minFac_dvd k).trans dk)
  have lk := lk₀.trans (Nat.minFac_le (Nat.zero_lt_of_lt hk))
  have pk : k.Prime := by
    by_contra hcomp
    have hsquare := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hk) hcomp
    have hk₂ : ρ*ρ ≤ k := (Nat.mul_le_mul lk₀ lk₀).trans (by simpa only [sq] using hsquare)
    have hbig := Nat.mul_le_mul (Nat.mul_le_mul lp lt') hk₂
    rw [eqn] at hbig
    nlinarith only [hfour,hH,hbig]
  have smallest (a b d : ℕ) (ha : ρ ≤ a) (hb : ρ ≤ b) (hd : d.Prime) (hdq : d ∣ q)
      (hprod : a*b*d = q) : d = ρ := by
    rcases gap d hd hdq with he | hh
    · exact he
    · have hbig := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hh
      nlinarith only [hmixed, hH, hprod, hbig]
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
    · exact Or.inl ⟨ht,lt_of_not_ge hb⟩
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
      have hmod0 : q % 2 = 0 := by
        have hlt := Nat.mod_lt q Nat.zero_lt_two
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with h0 | h1
        · exact h0
        · exact absurd h1 he
      have hd := Nat.dvd_of_mod_eq_zero hmod0
      have hmin := Nat.minFac_le_of_dvd (le_refl 2) hd
      linarith
    have lim := odd_placement_clip (s₀ := 384) (by norm_num) hodd hs h
    have hcap : q ≤ 7300 := by
      by_contra! hbig
      have hm := Nat.mul_le_mul (show 7301 ≤ q from hbig) (show 7303 ≤ q + 2 by linarith)
      linarith
    let p := q.minFac
    let t := q/p
    change t.Prime at ht
    change 73 < p at hb
    have hp : p.Prime := Nat.minFac_prime (by linarith)
    have hprod : p*t=q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hdt : t ∣ q := hprod ▸ dvd_mul_left t p
    have hpt : p ≤ t := Nat.minFac_le_of_dvd ht.two_le hdt
    have hstrict : p < t := lt_of_le_of_ne hpt (by
      intro he
      rw [← he] at hprod
      exact hsq hprod.symm)
    have hsmall : p ≤ 85 := by
      by_contra! hbig
      have hm := Nat.mul_le_mul (show 86 ≤ p from hbig) (show 86 ≤ t by linarith)
      rw [hprod] at hm
      linarith
    rcases prime_74_to_85 hp hb hsmall with ep | ep
    · rw [ep] at hprod hstrict
      have htu : t ≤ 92 := by nlinarith
      rcases prime_80_to_92 ht hstrict htu with et | et
      · left; linarith
      · right; right; linarith
    · rw [ep] at hprod hstrict
      have htu : t ≤ 92 := by nlinarith
      rcases prime_80_to_92 ht (by linarith) htu with et | et <;> linarith
  · have cube := higher_forced_cube (H := 7483) (by linarith) (by linarith) (by norm_num : 19 ≤ 23)
        gap (by norm_num) (by norm_num) hc hco
    right; left; exact cube

private theorem minFac_79_83 : (6557 : ℕ).minFac = 79 := by
  have hp : (6557 : ℕ).minFac.Prime := Nat.minFac_prime (by norm_num)
  have hd : (6557 : ℕ).minFac ∣ 79 * 83 := by
    rw [show 79 * 83 = 6557 by norm_num]
    exact Nat.minFac_dvd 6557
  have hle : (6557 : ℕ).minFac ≤ 79 := Nat.minFac_le_of_dvd (by norm_num) ⟨83, by norm_num⟩
  rcases hp.dvd_mul.mp hd with h1 | h2
  · exact ((Nat.dvd_prime (by norm_num)).mp h1).resolve_left hp.ne_one
  · have h83 := ((Nat.dvd_prime (by norm_num)).mp h2).resolve_left hp.ne_one
    linarith

private theorem minFac_19_cube : (6859 : ℕ).minFac = 19 := by
  have hp : (6859 : ℕ).minFac.Prime := Nat.minFac_prime (by norm_num)
  have hd : (6859 : ℕ).minFac ∣ 19 ^ 3 := by
    rw [show (19 : ℕ) ^ 3 = 6859 by norm_num]
    exact Nat.minFac_dvd 6859
  exact ((Nat.dvd_prime (by norm_num)).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one

private theorem minFac_79_89 : (7031 : ℕ).minFac = 79 := by
  have hp : (7031 : ℕ).minFac.Prime := Nat.minFac_prime (by norm_num)
  have hd : (7031 : ℕ).minFac ∣ 79 * 89 := by
    rw [show 79 * 89 = 7031 by norm_num]
    exact Nat.minFac_dvd 7031
  have hle : (7031 : ℕ).minFac ≤ 79 := Nat.minFac_le_of_dvd (by norm_num) ⟨89, by norm_num⟩
  rcases hp.dvd_mul.mp hd with h1 | h2
  · exact ((Nat.dvd_prime (by norm_num)).mp h1).resolve_left hp.ne_one
  · have h89 := ((Nat.dvd_prime (by norm_num)).mp h2).resolve_left hp.ne_one
    linarith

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
    · have h1663 : Nat.Prime 1663 :=
        (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 1663).mp rfl
      have hsp1 : shortSpecies 73 6557 = .mixedTail := by
        have hnp : ¬Nat.Prime 6557 := by
          rw [show (6557 : ℕ) = 79 * 83 by norm_num]
          exact Nat.not_prime_mul (by norm_num) (by norm_num)
        have hp83 : Nat.Prime (6557 / 79) := by norm_num
        simp only [shortSpecies, minFac_79_83, ite_eq_right hnp, hp83, ↓reduceIte]
        norm_num
      refine ⟨by rw [minFac_79_83]; norm_num, Or.inl hsp1, 6563, 1663, ?_⟩
      rw [mem_placements]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
        h1663, ?_, ⟨7797, by norm_num⟩, by norm_num⟩
      intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      norm_num at hm
    · have h1163 : Nat.Prime 1163 :=
        (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 1163).mp rfl
      have hsp2 : shortSpecies 73 6859 = .higher := by
        have hnp : ¬Nat.Prime 6859 := by
          rw [show (6859 : ℕ) = 19 * 361 by norm_num]
          exact Nat.not_prime_mul (by norm_num) (by norm_num)
        have hns : (6859 : ℕ) ≠ 19 * 19 := by norm_num
        have hnc : ¬Nat.Prime (6859 / 19) := by
          rw [show (6859 : ℕ) / 19 = 19 * 19 by norm_num]
          exact Nat.not_prime_mul (by norm_num) (by norm_num)
        simp only [shortSpecies, minFac_19_cube, ite_eq_right hnp]
        rw [ite_eq_right hns, ite_eq_right hnc]
      refine ⟨by rw [minFac_19_cube]; norm_num, Or.inr hsp2, 6877, 1163, ?_⟩
      rw [mem_placements]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
        h1163, ?_, ⟨7593, by norm_num⟩, by norm_num⟩
      intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      norm_num at hm
    · have h491 : Nat.Prime 491 :=
        (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 491).mp rfl
      have hsp3 : shortSpecies 73 7031 = .mixedTail := by
        have hnp : ¬Nat.Prime 7031 := by
          rw [show (7031 : ℕ) = 79 * 89 by norm_num]
          exact Nat.not_prime_mul (by norm_num) (by norm_num)
        have hp89 : Nat.Prime (7031 / 79) := by norm_num
        simp only [shortSpecies, minFac_79_89, ite_eq_right hnp, hp89, ↓reduceIte]
        norm_num
      refine ⟨by rw [minFac_79_89]; norm_num, Or.inl hsp3, 7049, 491, ?_⟩
      rw [mem_placements]
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
        h491, ?_, ⟨13113, by norm_num⟩, by norm_num⟩
      intro hd
      have hm := Nat.mod_eq_zero_of_dvd hd
      norm_num at hm

open FTDM_Orthogonal_WaveModulator
open FTDMPulseLocalSet (decodeFTDMSample)
open ExactSpecies.ExactSpecies_canonicalDefinitions (classify5Tuple)
open ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)

/-- The native FTDM classifies the three unpaid short coordinates on every grid. -/
theorem unpaid_short_species_56000002 (A : ℕ) :
    (decodeFTDMSample A 6557).species14 = .P_B ∧
    (decodeFTDMSample A 6859).species14 = .C_A ∧
    (decodeFTDMSample A 7031).species14 = .P_B := by
  have support (n : ℕ) (hn : 1 ≤ n) : primeSupportFinset n = n.primeFactors := by
    ext p
    exact (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).trans
      (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))).symm
  have species (n : ℕ) (h : 1 ≤ n) : (decodeFTDMSample A n).species14 = classify5Tuple (indexedRSC5Of n) := by
    change classify5Tuple (ExactRSCBridge.bandDecodedIndexedRSC5 n) = _
    rw [(ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical h).1]
  have pf1 : (6557 : ℕ).primeFactors = {79, 83} := by
    rw [show (6557 : ℕ) = 79 * 83 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by norm_num : Nat.Prime 79).primeFactors, (by norm_num : Nat.Prime 83).primeFactors]
    rfl
  have pf2 : (6859 : ℕ).primeFactors = {19} := by
    rw [show (6859 : ℕ) = 19 ^ 3 by norm_num, Nat.primeFactors_pow 19 (by norm_num),
      (by norm_num : Nat.Prime 19).primeFactors]
  have pf3 : (7031 : ℕ).primeFactors = {79, 89} := by
    rw [show (7031 : ℕ) = 79 * 89 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by norm_num : Nat.Prime 79).primeFactors, (by norm_num : Nat.Prime 89).primeFactors]
    rfl
  rw [species 6557 (by norm_num), species 6859 (by norm_num), species 7031 (by norm_num)]
  simp only [indexedRSC5Of, support 6557 (by norm_num), support 6859 (by norm_num),
    support 7031 (by norm_num), pf1, pf2, pf3]
  exact ⟨rfl, rfl, rfl⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HistoricalPlacementWeights
