import Goldbach.Research.MirroredMUR.SpatialVoidMargin

/-! The cofactor at a prospective Stage 11 product has its own square-root
horizon. A simultaneous strike by two late primes exposes a smaller factor. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone

theorem reciprocal_sqrt_le_head {B z q : ℕ} (cube : B < (z+1)^3) (late : z < q) :
    (B/q).sqrt ≤ z := by
  by_contra! above
  have bound := Nat.mul_le_mul (Nat.le_sqrt.mp above) (Nat.succ_le_of_lt late)
  have contradiction : (z+1)^3 ≤ B := by
    calc
      (z+1)^3 = ((z+1)*(z+1))*(z+1) := by ring
      _ ≤ B/q*q := bound
      _ ≤ B := Nat.div_mul_le_self B q
  exact (not_le_of_gt cube) contradiction

/-- The incoming candidate already fixes the FTDM product and quotient.
Use the smaller square root of the owner's quotient interval to determine
whether its physical address clears the complete shell head. -/
theorem cofactor_head_iff_reciprocal_clear {ws z S A B q w r : ℕ} {D : Finset ℕ}
    (cube : B < (z+1)^3) (source : q ∈ bp2Primes z S)
    (headFits : ∀ p, p.Prime → p ∣ ws → p ≤ z)
    (slot : r ∈ clippedCofactors D w S A B q) :
    q*r ∈ bp1RoughSurvivors ws z A B ↔
      ∀ p, p.Prime → p ≤ (B/q).sqrt → ¬p ∣ r := by
  classical
  obtain ⟨band, primeQ⟩ := Finset.mem_filter.mp source
  obtain ⟨late, atMost⟩ := Finset.mem_Ioc.mp band
  obtain ⟨interval, lo, hi, _, _⟩ := Finset.mem_filter.mp slot
  obtain ⟨above, top⟩ := Finset.mem_Icc.mp interval
  constructor
  · intro live p prime small divides
    exact (Finset.mem_filter.mp live).2.2.2 p prime
      (small.trans (reciprocal_sqrt_le_head cube late)) (dvd_mul_of_dvd_right divides q)
  · intro clear
    have two : 2 ≤ r := by linarith [primeQ.two_le]
    have primeR := gate1_inactive_above_sqrt two top fun p hp hle _ => clear p hp hle
    have free (p : ℕ) (prime : p.Prime) (small : p ≤ z) : ¬p ∣ q*r := by
      intro hit
      rcases prime.dvd_mul.mp hit with h | h
      · have := (Nat.prime_dvd_prime_iff_eq prime primeQ).mp h
        linarith
      · have := (Nat.prime_dvd_prime_iff_eq prime primeR).mp h
        linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lo, hi⟩, ?_, ?_, free⟩
    · exact primeQ.two_le.trans (Nat.le_mul_of_pos_right q (by linarith))
    · exact Nat.coprime_of_dvd (fun p prime hit divides =>
        free p prime (headFits p prime divides) hit)

/-- If the cofactor wheel covers all primes below ell, a false charge must
obey q * ell² ≤ B. Owners above this product threshold have no false charges
on a donor bank intersected with the complete rough head. -/
theorem shadow_forces_missing_square {ws z S A B q w r ell : ℕ} {D : Finset ℕ}
    (cube : B < (z+1)^3) (source : q ∈ bp2Primes z S)
    (headFits : ∀ p, p.Prime → p ∣ ws → p ≤ z)
    (prefixWheel : ∀ p, p.Prime → p < ell → p ∣ w)
    (slot : r ∈ clippedCofactors D w S A B q)
    (shadow : q*r ∉ bp1RoughSurvivors ws z A B) :
    ∃ p, p.Prime ∧ p ∣ r ∧ ¬p ∣ w ∧ ell ≤ p ∧ p ≤ (B/q).sqrt ∧ q*ell^2 ≤ B := by
  have missing := mt (cofactor_head_iff_reciprocal_clear cube source headFits slot).mpr shadow
  push Not at missing
  obtain ⟨p, prime, small, hit⟩ := missing
  have cop := (Finset.mem_filter.mp slot).2.2.2.2
  have absent : ¬p ∣ w := fun hw =>
    prime.ne_one (Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd hit hw))
  have floor : ell ≤ p := le_of_not_gt (fun below => absent (prefixWheel p prime below))
  refine ⟨p, prime, hit, absent, floor, small, ?_⟩
  calc
    q*ell^2 ≤ q*(p*p) := Nat.mul_le_mul_left q (by simpa only [sq] using Nat.mul_le_mul floor floor)
    _ ≤ q*(B/q) := Nat.mul_le_mul_left q (Nat.le_sqrt.mp small)
    _ ≤ B := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self B q

/-- Even off the rough bank, at most two different active sources can
divide one physical number. A third would pass the cube ceiling. -/
theorem physical_late_source_cap {z S B n : ℕ} (pos : 0 < n) (top : n ≤ B)
    (cube : B < (z+1)^3) :
    ((bp2Primes z S).filter (· ∣ n)).card ≤ 2 := by
  by_contra! more
  obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ := Finset.two_lt_card.mp more
  have facts (a : ℕ) (ha : a ∈ (bp2Primes z S).filter (· ∣ n)) :
      z+1 ≤ a ∧ a.Prime ∧ a ∣ n := by
    obtain ⟨source, hit⟩ := Finset.mem_filter.mp ha
    obtain ⟨band, prime⟩ := Finset.mem_filter.mp source
    exact ⟨(Finset.mem_Ioc.mp band).1, prime, hit⟩
  obtain ⟨fp, pp, dp⟩ := facts p hp
  obtain ⟨fq, qp, dq⟩ := facts q hq
  obtain ⟨fr, rp, dr⟩ := facts r hr
  have dpq := ((Nat.coprime_primes pp qp).mpr pq).mul_dvd_of_dvd_of_dvd dp dq
  have cop := ((Nat.coprime_primes pp rp).mpr pr).mul_left ((Nat.coprime_primes qp rp).mpr qr)
  have prod := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd dpq dr)
  have lower := Nat.mul_le_mul (Nat.mul_le_mul fp fq) fr
  rw [show (z+1)^3 = (z+1)*(z+1)*(z+1) by ring] at cube
  linarith

/-- A two-source hit in the open shell has a third, earlier multiplier in
[2,z]. Its quotient and physical location are the same on both owner rows. -/
theorem double_late_divisor_has_head_multiplier {z S B n p q : ℕ}
    (above : S^2 < n) (top : n ≤ B) (cube : B < (z+1)^3)
    (first : p ∈ bp2Primes z S) (second : q ∈ bp2Primes z S) (distinct : p ≠ q)
    (hitP : p ∣ n) (hitQ : q ∣ n) :
    ∃ m, n = p*q*m ∧ 2 ≤ m ∧ m ≤ z := by
  obtain ⟨bandP, primeP⟩ := Finset.mem_filter.mp first
  obtain ⟨bandQ, primeQ⟩ := Finset.mem_filter.mp second
  obtain ⟨lateP, highP⟩ := Finset.mem_Ioc.mp bandP
  obtain ⟨lateQ, highQ⟩ := Finset.mem_Ioc.mp bandQ
  obtain ⟨m, eq⟩ := ((Nat.coprime_primes primeP primeQ).mpr distinct).mul_dvd_of_dvd_of_dvd hitP hitQ
  refine ⟨m, eq, ?_, ?_⟩
  · by_contra! small
    have bound := Nat.mul_le_mul_left (p*q) (show m ≤ 1 from Nat.lt_succ_iff.mp small)
    have cap := Nat.mul_le_mul highP highQ
    rw [sq] at above
    simp only [mul_one] at bound
    linarith
  · by_contra! big
    have bound := Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt lateP) (Nat.succ_le_of_lt lateQ))
      (Nat.succ_le_of_lt big)
    exact (not_le_of_gt cube) (calc
      (z+1)^3 = (z+1)*(z+1)*(z+1) := by ring
      _ ≤ p*q*m := bound
      _ ≤ B := eq ▸ top)

/-- A half-wave of the 2·3 primorial has one reduced address. Both BP1
survivors and wheel-admitted late products lie on that address. The positive
part of this cell's margin is therefore exact at every legal owner stage. -/
theorem primorial_half_wave_exact {ws z S A B k : ℕ} {T D : Finset ℕ}
    (wheel : ℕ → ℕ) (shell : SingleSquareShell S A B) (cube : B < (z+1)^3) (head : 3 ≤ z)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (clip : T ⊆ D) (frame : ∀ n ∈ D, n/3 = k)
    (fits : ∀ q ∈ bp2Primes z S, cofactorWheelFits (wheel q) S B q)
    (resolved : Finset ℕ) (done : resolved ⊆ bp2Primes z S)
    (six : ∀ q ∈ bp2Primes z S \ resolved, 6 ∣ wheel q) :
    max 0 (cellVoidMargin T D (bp2Primes z S) resolved wheel S A B) =
      ((primesOnSubset T).card : ℤ) := by
  classical
  have balance := shadow_debits_recover_prime_count wheel shell cube rough clip fits resolved done
  rcases T.eq_empty_or_nonempty with empty | ⟨n, hn⟩
  · subst T
    simp only [primesOnSubset, Finset.filter_empty, Finset.card_empty, Nat.cast_zero] at balance ⊢
    have hnonneg : (0 : ℤ) ≤ ((∑ q ∈ bp2Primes z S \ resolved,
        (clippedCofactors (D \ ∅) (wheel q) S A B q).card : ℕ) : ℤ) := Nat.cast_nonneg _
    exact max_eq_left (by linarith)
  · have free := (Finset.mem_filter.mp (rough hn)).2.2.2
    have n2 := free 2 Nat.prime_two (by linarith)
    have n3 := free 3 Nat.prime_three head
    have nf := frame n (clip hn)
    have noShadow (q : ℕ) (pending : q ∈ bp2Primes z S \ resolved) :
        (clippedCofactors (D \ T) (wheel q) S A B q).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r slot
      obtain ⟨_, _, _, outside, cop⟩ := Finset.mem_filter.mp slot
      obtain ⟨member, excluded⟩ := Finset.mem_sdiff.mp outside
      obtain ⟨band, primeQ⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp pending).1
      have late := (Finset.mem_Ioc.mp band).1
      have avoid (p : ℕ) (pp : p.Prime) (small : p ≤ 3) (factor : p ∣ 6) : ¬p ∣ q*r := by
        intro divides
        rcases pp.dvd_mul.mp divides with dq | dr
        · have same := (Nat.prime_dvd_prime_iff_eq pp primeQ).mp dq
          linarith
        · have hw := factor.trans (six q pending)
          exact pp.ne_one (Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd dr hw))
      have a2 := avoid 2 Nat.prime_two (by norm_num) (by norm_num)
      have a3 := avoid 3 Nat.prime_three le_rfl (by norm_num)
      have sameFrame := frame (q*r) member
      have hdiv_n := Nat.div_add_mod n 3
      have hdiv_qr := Nat.div_add_mod (q*r) 3
      have hn_m3 : n % 3 ≠ 0 := fun h => n3 (Nat.dvd_of_mod_eq_zero h)
      have hqr_m3 : (q*r) % 3 ≠ 0 := fun h => a3 (Nat.dvd_of_mod_eq_zero h)
      have hn_m2 : n % 2 = 1 :=
        (Nat.mod_two_eq_zero_or_one n).resolve_left (fun h => n2 (Nat.dvd_of_mod_eq_zero h))
      have hqr_m2 : (q*r) % 2 = 1 :=
        (Nat.mod_two_eq_zero_or_one (q*r)).resolve_left (fun h => a2 (Nat.dvd_of_mod_eq_zero h))
      have hpar_eq : (n % 3) % 2 = ((q * r) % 3) % 2 := by
        have h1 : (3 * k + n % 3) % 2 = 1 := by rwa [← nf, hdiv_n]
        have h2 : (3 * k + (q * r) % 3) % 2 = 1 := by rwa [← sameFrame, hdiv_qr]
        have hlt1 := Nat.mod_lt (3 * k) Nat.zero_lt_two
        have hlt2 := Nat.mod_lt n (by norm_num : 0 < 3)
        have hlt3 := Nat.mod_lt (q * r) (by norm_num : 0 < 3)
        rw [Nat.add_mod] at h1 h2
        generalize ha : (3 * k) % 2 = a at hlt1 h1 h2
        generalize hb : n % 3 = b at hlt2 hn_m3 h1
        generalize hc : (q * r) % 3 = c at hlt3 hqr_m3 h2
        interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all
      have hm3_eq : n % 3 = (q * r) % 3 := by
        have hlt1 := Nat.mod_lt n (by norm_num : 0 < 3)
        have hlt2 := Nat.mod_lt (q * r) (by norm_num : 0 < 3)
        generalize hb : n % 3 = b at hlt1 hn_m3 hpar_eq
        generalize hc : (q * r) % 3 = c at hlt2 hqr_m3 hpar_eq
        interval_cases b <;> interval_cases c <;> simp_all
      have same : q*r = n := by rw [← hdiv_qr, ← hdiv_n, sameFrame, nf, hm3_eq]
      exact excluded (same ▸ hn)
    rw [Finset.sum_eq_zero noShadow, Nat.cast_zero, add_zero] at balance
    rw [balance, max_eq_right (by positivity)]

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
