module

public import Goldbach.ExactFlickerGeneralizedGoldbachBinary
public import Goldbach.Research.LocalPrimeGap
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.GuardedShield

@[expose] public section

open Topologies.Domains.NaturalNumbers (natMax)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence
  (IsFirstNonDivisorPrime InGuardedUpperShieldZone guarded_upper_shield_prime_yields_goldbach_pair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

/-- If the shield cutoff lies inside a certified consecutive-prime gap, the right
    endpoint of the gap is the first possible prime in the protected zone. -/
theorem guardedUpperShield_contains_prime_iff_next_prime_le
    {M q_E p g : ℕ} (hnext : IsNextPrimeAboveCutoff p g)
    (hp : p ≤ natMax M (2 * M - q_E ^ 2))
    (hg : natMax M (2 * M - q_E ^ 2) < g) :
    (∃ x : ℕ, InGuardedUpperShieldZone M q_E x ∧ Nat.Prime x) ↔ g ≤ 2 * M - 3 := by
  constructor
  · rintro ⟨x, ⟨hxlo, hxhi⟩, hxpr⟩
    have hgle : g ≤ x := le_of_not_gt fun hxg => hnext.2.2 x (hp.trans_lt hxlo) hxg hxpr
    exact hgle.trans hxhi
  · intro hhi
    exact ⟨g, ⟨hg, hhi⟩, hnext.1⟩

/-- An upper prime in the protected zone supplies an ordered binary Goldbach pair. -/
theorem goldbachPrimePair_of_prime_in_guardedUpperShield
    {M q_E g : ℕ} (hq_E : IsFirstNonDivisorPrime M q_E)
    (hzone : InGuardedUpperShieldZone M q_E g) (hg : Nat.Prime g) :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M), G.p₂ = g := by
  obtain ⟨hprime, hsum⟩ := guarded_upper_shield_prime_yields_goldbach_pair hq_E hzone hg
  have hMg := (le_max_left M (2 * M - q_E ^ 2)).trans_lt
    (LimitsAndBounds.GPFownershipRules.natMax_eq_max _ _ ▸ hzone.1)
  exact ⟨⟨2 * M - g, g, hprime, hg, by linarith, hsum⟩, rfl⟩

/-- A positive sub-cubic species surplus in a window contained in the protected
    zone certifies a Goldbach pair for its target. -/
theorem goldbachPrimePair_of_species_surplus_in_guardedUpperShield
    {A q_next M q_E p H : ℕ}
    (hq_E : IsFirstNonDivisorPrime M q_E)
    (S : FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet.ScopedFTDMCarrier A)
    (hlo : natMax M (2 * M - q_E ^ 2) ≤ p) (hhi : p + 2 * H ≤ 2 * M - 3)
    (hwindow : ∀ n ∈ S.carrier, p < n ∧ n ≤ p + 2 * H)
    (hq : 2 ≤ q_next)
    (hsub : ∀ n ∈ S.carrier, q_next ≤ LimitsAndBounds.LPFownershipRules.lpfOf n ∧ n < q_next ^ 3)
    (hsurplus : (S.speciesFiber .SQ_A).card + (S.speciesFiber .P_B).card < S.carrier.card) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  obtain ⟨g, hnext, hbound⟩ :=
    LocalPrimeGap.nextPrime_le_two_mul_of_subCubic_species_surplus
      S hwindow hq hsub hsurplus
  obtain ⟨G, _⟩ := goldbachPrimePair_of_prime_in_guardedUpperShield
    hq_E ⟨hlo.trans_lt hnext.2.1, hbound.trans hhi⟩ hnext.1
  exact ⟨G⟩

/-- This unbounded squarelike `E ≡ 4 (mod 12)` family has no prime in the
    zone protected by its first missing odd prime, even though `5² ∣ E`. -/
theorem squarelike_E4_family_empty_guardedUpperShield (k : ℕ) :
    let M := 30050 + 2850 * k
    (2 * M) % 12 = 4 ∧ 5 ^ 2 ∣ 2 * M ∧ ResidualMidpoint M ∧
      IsFirstNonDivisorPrime M 3 ∧
      ¬ ∃ g : ℕ, InGuardedUpperShieldZone M 3 g ∧ Nat.Prime g := by
  dsimp only
  generalize hM : 30050 + 2850 * k = M
  have hE : 2 * M = 60100 + 5700 * k := by rw [← hM]; ring
  have hMlarge : 30050 ≤ M := by rw [← hM]; exact Nat.le_add_right _ _
  have hMcomp : ¬ Nat.Prime M := by
    intro hprime
    have hdiv : 5 ∣ M := ⟨6010 + 570 * k, by rw [← hM]; ring⟩
    rcases hprime.eq_one_or_self_of_dvd 5 hdiv with h1 | hself <;> linarith
  have h3not : ¬ 3 ∣ M := by
    intro hdiv
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    rw [← hM, show 2850 * k = 3 * (950 * k) by ring, Nat.add_mul_mod_self_left] at hmod
    norm_num at hmod
  have hmod12 : (2 * M) % 12 = 4 := by
    rw [hE, show 5700 * k = 12 * (475 * k) by ring, Nat.add_mul_mod_self_left]
  have hsq : 5 ^ 2 ∣ 2 * M := ⟨2404 + 228 * k, by rw [hE]; ring⟩
  have hblocked :
      ∀ g : ℕ, g + 3 ≤ 2 * M → 2 * M < g + 9 → ¬ Nat.Prime g := by
    intro g hlo hhi hg_pr
    have hsum : (2 * M - g) + g = 2 * M := Nat.sub_add_cancel (by linarith)
    have hg_large : 19 < g := by linarith
    have obstruction (d p a b : ℕ) (hd : 2 * M - g = d) (hp : 2 ≤ p) (hp19 : p ≤ 19)
        (hconst : d + p * a = 60100) (hstep : p * b = 5700) : False := by
      have hshift : p * (a + b * k) = p * a + 5700 * k := by
        rw [Nat.mul_add, ← Nat.mul_assoc, hstep]
      have hp_dvd : p ∣ g := ⟨a + b * k, by linarith⟩
      rcases hg_pr.eq_one_or_self_of_dvd p hp_dvd with heq | heq <;> linarith
    have hdlo : 3 ≤ 2 * M - g := by linarith
    have hdhi : 2 * M - g < 9 := by linarith
    interval_cases (2 * M - g)
    · exact obstruction 3 19 3163 300 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 4 2 30048 2850 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 5 5 12019 1140 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 6 2 30047 2850 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 7 3 20031 1900 rfl (by norm_num) (by norm_num) rfl rfl
    · exact obstruction 8 2 30046 2850 rfl (by norm_num) (by norm_num) rfl rfl
  have hE3 : (2 * M - 3) + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
  have hres : ResidualMidpoint M :=
    ⟨by linarith, hMcomp, hblocked (2 * M - 3) (by linarith) (by linarith)⟩
  refine ⟨hmod12, hsq, hres, ⟨Nat.prime_three, le_rfl, h3not, ?_⟩, ?_⟩
  · intro ℓ _ hlo hhi
    exact False.elim (hhi.not_ge hlo)
  · rintro ⟨g, ⟨hglo, hghi⟩, hg_pr⟩
    have hlow := (le_max_right M (2 * M - 3 ^ 2)).trans_lt
      (LimitsAndBounds.GPFownershipRules.natMax_eq_max _ _ ▸ hglo)
    have hE9 : (2 * M - 9) + 9 = 2 * M := Nat.sub_add_cancel (by linarith)
    norm_num at hlow
    exact hblocked g (by linarith) (by linarith) hg_pr

private theorem not_prime_of_proper_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n)
    (hdvd : n % d = 0) : ¬ Nat.Prime n := by
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd) with h1 | hself
  · linarith
  · linarith

private def checkOddDivs : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: ds =>
      Nat.blt 1 d && Nat.blt d n && (n % d == 0) && checkOddDivs (n + 2) ds

private theorem checkOddDivs_sound :
    ∀ (n : ℕ) (ds : List ℕ), checkOddDivs n ds = true →
      ∀ k : ℕ, k < ds.length → ¬ Nat.Prime (n + 2 * k)
  | _, [], _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | n, d :: ds, h, 0, _ => by
      simp only [checkOddDivs, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
      simpa using not_prime_of_proper_dvd h.1.1.1 h.1.1.2 h.1.2
  | n, _ :: ds, h, k + 1, hk => by
      simp only [checkOddDivs, Bool.and_eq_true] at h
      have hsub := checkOddDivs_sound (n + 2) ds h.2 k (Nat.lt_of_succ_lt_succ hk)
      simpa only [show n + 2 + 2 * k = n + 2 * (k + 1) by ring] using hsub

private def gap282Divs0 : List ℕ :=
  [3, 11, 5, 3, 7, 5903, 3, 5, 2089, 3, 37, 7, 3, 61, 23, 3, 149, 5,
   3, 16231, 53, 3, 5, 11, 3, 7, 2251, 3, 127, 1747, 3, 199, 5, 3, 11]

private def gap282Divs1 : List ℕ :=
  [59, 3, 5, 41, 3, 17, 4507, 3, 13, 131, 3, 7, 5, 3, 373, 4789, 3, 5,
   7, 3, 571, 11, 3, 2671, 29, 3, 107, 5, 3, 2207, 43, 3, 5, 1123, 3]

private def gap282Divs2 : List ℕ :=
  [9283, 9257, 3, 53, 7, 3, 401, 5, 3, 41, 1567, 3, 5, 23, 3, 1607, 2447, 3,
   7, 11, 3, 17, 5, 3, 31, 7, 3, 5, 6367, 3, 11, 971, 3, 1583, 193]

private def gap282Divs3 : List ℕ :=
  [3, 23, 5, 3, 7, 19, 3, 5, 101, 3, 13411, 7, 3, 67, 163, 3, 13, 5,
   3, 17467, 17, 3, 5, 2953, 3, 7, 6691, 3, 11, 13, 3, 89, 5, 3, 103]

private theorem gap282_c0 : checkOddDivs 436273011 gap282Divs0 = true := rfl
private theorem gap282_c1 : checkOddDivs 436273081 gap282Divs1 = true := rfl
private theorem gap282_c2 : checkOddDivs 436273151 gap282Divs2 = true := rfl
private theorem gap282_c3 : checkOddDivs 436273221 gap282Divs3 = true := rfl

private theorem gap282_interior_not_prime {m : ℕ} (hlo : 436273009 < m) (hhi : m < 436273291) :
    ¬ Nat.Prime m := by
  by_cases heven : m % 2 = 0
  · exact not_prime_of_proper_dvd (by norm_num) (by linarith) heven
  · have hmod : m % 2 = 1 := by
      have hlt : m % 2 < 2 := Nat.mod_lt m (by norm_num)
      interval_cases hr : m % 2
      · exact False.elim (heven rfl)
      · rfl
    have hge : 436273011 ≤ m := by
      have h1 : 436273010 ≤ m := Nat.succ_le_of_lt hlo
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · norm_num at hmod
      · exact Nat.succ_le_of_lt hgt
    have hdiff_even : (m - 436273011) % 2 = 0 := by
      have hsum : 436273011 + (m - 436273011) = m := Nat.add_sub_of_le hge
      have hmod2 := congrArg (· % 2) hsum
      rw [Nat.add_mod, hmod] at hmod2
      have hlt : (m - 436273011) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases hr : (m - 436273011) % 2
      · rfl
      · norm_num at hmod2
    set j := (m - 436273011) / 2
    have hm_eq : m = 436273011 + 2 * j := by
      have hdiv : 2 * j + (m - 436273011) % 2 = m - 436273011 := Nat.div_add_mod _ 2
      rw [hdiff_even, Nat.add_zero] at hdiv
      have hsum := Nat.add_sub_of_le hge
      linarith
    have hj_lt : j < 140 := by linarith
    rcases lt_or_ge j 35 with h0 | h0
    · simpa only [← hm_eq] using checkOddDivs_sound _ _ gap282_c0 j h0
    · rcases lt_or_ge j 70 with h1 | h1
      · have hsub := checkOddDivs_sound _ _ gap282_c1 (j - 35) (by
          change j - 35 < 35; exact Nat.sub_lt_left_of_lt_add h0 h1)
        have heq : 436273081 + 2 * (j - 35) = m := by
          have := Nat.sub_add_cancel h0; linarith
        rwa [heq] at hsub
      · rcases lt_or_ge j 105 with h2 | h2
        · have hsub := checkOddDivs_sound _ _ gap282_c2 (j - 70) (by
            change j - 70 < 35; exact Nat.sub_lt_left_of_lt_add h1 h2)
          have heq : 436273151 + 2 * (j - 70) = m := by
            have := Nat.sub_add_cancel h1; linarith
          rwa [heq] at hsub
        · have hsub := checkOddDivs_sound _ _ gap282_c3 (j - 105) (by
            change j - 105 < 35; exact Nat.sub_lt_left_of_lt_add h2 hj_lt)
          have heq : 436273221 + 2 * (j - 105) = m := by
            have := Nat.sub_add_cancel h2; linarith
          rwa [heq] at hsub

private def powMod4 (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else ((powMod4 b (e / 4) m fuel ^ 4) % m * (b ^ (e % 4) % m)) % m

private theorem powMod4_eq :
    ∀ fuel b e m : ℕ, e < 4 ^ fuel → powMod4 b e m fuel = (b ^ e) % m
  | 0, b, e, m, hlt => by
      have h0 : e = 0 := Nat.lt_one_iff.mp hlt
      subst h0
      simp [powMod4]
  | fuel + 1, b, e, m, hlt => by
      unfold powMod4
      by_cases h0 : e = 0
      · subst h0; simp
      · have hne : (e == 0) = false := beq_false_of_ne h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hq_lt : e / 4 < 4 ^ fuel := by
          rw [pow_succ'] at hlt
          exact Nat.div_lt_of_lt_mul hlt
        rw [powMod4_eq fuel b (e / 4) m hq_lt]
        rw [← Nat.pow_mod, ← pow_mul, mul_comm (e / 4) 4, ← Nat.mul_mod, ← pow_add,
          Nat.div_add_mod]

private theorem prime_of_lucas {p a : ℕ} (hp1 : 1 < p) (hp_lt : p - 1 < 4 ^ 15)
    (hpow : powMod4 a (p - 1) p 15 = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → powMod4 a ((p - 1) / q) p 15 ≠ 1) : p.Prime := by
  have hcast : ∀ e < 4 ^ 15, ((a : ZMod p) ^ e = 1 ↔ powMod4 a e p 15 = 1) := by
    intro e he
    rw [powMod4_eq 15 a e p he]
    have : NeZero p := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hp1)⟩
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hp1]
  refine lucas_primality p (a : ZMod p) ((hcast (p - 1) hp_lt).mpr hpow) ?_
  intro q hq hq_dvd
  exact mt (hcast _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp_lt)).mp (hd q hq hq_dvd)

private theorem prime_454451 : Nat.Prime 454451 := by
  refine prime_of_lucas (a := 2) (by norm_num) (by norm_num) rfl ?_
  intro q hq hdiv
  have hfac : q ∣ 2 * 5 ^ 2 * 61 * 149 := hdiv
  have h61 : Nat.Prime 61 := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 61).mp rfl
  have h149 : Nat.Prime 149 := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 149).mp rfl
  have h5 : Nat.Prime 5 := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 5).mp rfl
  rcases hq.dvd_mul.mp hfac with h1 | h149d
  · rcases hq.dvd_mul.mp h1 with h2 | h61d
    · rcases hq.dvd_mul.mp h2 with h2d | h5d
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d
        intro hc; cases hc
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h5).mp (hq.dvd_of_dvd_pow h5d)
        intro hc; cases hc
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h61).mp h61d
      intro hc; cases hc
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h149).mp h149d
    intro hc; cases hc

private theorem prime_9089021 : Nat.Prime 9089021 := by
  refine prime_of_lucas (a := 2) (by norm_num) (by norm_num) rfl ?_
  intro q hq hdiv
  have hfac : q ∣ 2 ^ 2 * 5 * 454451 := hdiv
  have h5 : Nat.Prime 5 := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 5).mp rfl
  rcases hq.dvd_mul.mp hfac with h1 | hbig
  · rcases hq.dvd_mul.mp h1 with h2d | h5d
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2d)
      intro hc; cases hc
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h5).mp h5d
      intro hc; cases hc
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_454451).mp hbig
    intro hc; cases hc

private theorem prime_436273009 : Nat.Prime 436273009 := by
  refine prime_of_lucas (a := 11) (by norm_num) (by norm_num) rfl ?_
  intro q hq hdiv
  have hfac : q ∣ 2 ^ 4 * 3 * 9089021 := hdiv
  rcases hq.dvd_mul.mp hfac with h1 | hbig
  · rcases hq.dvd_mul.mp h1 with h2d | h3d
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2d)
      intro hc; cases hc
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3d
      intro hc; cases hc
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_9089021).mp hbig
    intro hc; cases hc

private theorem prime_436273291 : Nat.Prime 436273291 := by
  refine prime_of_lucas (a := 2) (by norm_num) (by norm_num) rfl ?_
  intro q hq hdiv
  have hfac : q ∣ 2 * 3 ^ 4 * 5 * 37 * 14557 := hdiv
  have h5 : Nat.Prime 5 := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 5).mp rfl
  have h37 : Nat.Prime 37 := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 37).mp rfl
  have h14557 : Nat.Prime 14557 :=
    (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime 14557).mp rfl
  rcases hq.dvd_mul.mp hfac with h1 | hbig
  · rcases hq.dvd_mul.mp h1 with h2 | h37d
    · rcases hq.dvd_mul.mp h2 with h3 | h5d
      · rcases hq.dvd_mul.mp h3 with h2d | h3d
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d
          intro hc; cases hc
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3d)
          intro hc; cases hc
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h5).mp h5d
        intro hc; cases hc
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h37).mp h37d
      intro hc; cases hc
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq h14557).mp hbig
    intro hc; cases hc

/-- The local forward horizon at 436273009 is exactly 141 odd slots. -/
theorem consecutive_primes_at_436273009 :
    Nat.Prime 436273009 ∧ IsNextPrimeAboveCutoff 436273009 436273291 ∧
      436273291 - 436273009 = 282 := by
  refine ⟨prime_436273009, ⟨prime_436273291, by norm_num, ?_⟩, rfl⟩
  intro m hlo hhi hprime
  exact gap282_interior_not_prime hlo hhi hprime

/-- The certified consecutive-prime step lands inside the protected tail for this target. -/
theorem guarded_pair_at_436273320 :
    ResidualMidpoint 218136660 ∧ IsFirstNonDivisorPrime 218136660 11 ∧
      ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 436273320,
        G.p₁ = 29 ∧ G.p₂ = 436273291 := by
  have hmissing : IsFirstNonDivisorPrime 218136660 11 := by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    intro ℓ hp hlo hhi
    interval_cases ℓ <;> norm_num at *
  have hnext := consecutive_primes_at_436273009.2.1
  have hMq : natMax 218136660 (2 * 218136660 - 11 ^ 2) < 436273291 := by
    norm_num [natMax]
  have hhi : 436273291 ≤ 2 * 218136660 - 3 := by norm_num
  obtain ⟨G, hG⟩ := goldbachPrimePair_of_prime_in_guardedUpperShield
    hmissing ⟨hMq, hhi⟩ hnext.1
  refine ⟨⟨by norm_num, ?_, ?_⟩, hmissing, G, by linarith [G.h_sum], hG⟩
  · exact not_prime_of_proper_dvd (d := 2) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_proper_dvd (d := 3) (by norm_num) (by norm_num) rfl

end
end ExactFlickerTheorem.Goldbach.Research.GuardedShield
