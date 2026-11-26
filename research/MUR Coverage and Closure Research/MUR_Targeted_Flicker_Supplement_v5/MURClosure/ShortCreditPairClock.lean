import MURClosure.ShortWindowCredit

/-!
# Exact physical pair clocks for short-window credit

Two raw reflected-credit rows share the collision mask but retain both
proper square onsets. Their physical intersection is one residue window
at a small least-common period. Its quotient/remainder count keeps the
original lower cofactor and the full clipped tail.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

/-- The common physical clip keeps both reflected-source square bounds. -/
def shortCreditPairClipLength (E L U p ell t : ℕ) : ℕ :=
  min (U / p) (min ((E - ell * ell) / p) ((E - t * t) / p)) + 1 -
    lowerCofactor L p

/-- One raw collision/source pattern with the second reflected phase added. -/
def shortCreditPairPattern (E p ell t : ℕ) : Finset ℕ :=
  jointResiduePattern (Nat.lcm 12 ell) (shortCreditRawPattern E p ell) t
    {properCreditPhase E p t}

/-- An inactive square onset contributes no raw physical addresses. -/
theorem shortCreditRaw_eq_empty_of_inactive (E L U p ell : ℕ)
    (hinactive : E < ell * ell) :
    shortCreditRaw E L U p ell = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  have hsquare := (Finset.mem_filter.mp hk).2.1
  exact (not_le_of_gt hinactive) (hsquare.trans (Nat.sub_le E (p * k)))

/-- The outer source cannot also strike the reflected endpoint at a
nonresonant target. The proper square bound rules out truncated reflection. -/
theorem shortCreditRaw_self_eq_empty_of_nonresonant (E L U p : ℕ)
    (hp : 0 < p) (hres : ¬ p ∣ E) :
    shortCreditRaw E L U p p = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro k hk
  obtain ⟨_, hsquare, hdiv⟩ := Finset.mem_filter.mp hk
  have hpos : 0 < E - p * k := (Nat.mul_pos hp hp).trans_le hsquare
  have hpkE : p * k ≤ E := (Nat.sub_pos_iff_lt.mp hpos).le
  have hsum := Nat.sub_add_cancel hpkE
  have hdivprod : p ∣ p * k := dvd_mul_right p k
  exact hres (hsum ▸ dvd_add hdiv hdivprod)

/-- Intersecting the two inclusive clips is exactly the smaller truncated
length because their physical starting address is the same. -/
theorem shortCreditPairClipLength_eq_min (E L U p ell t : ℕ) :
    shortCreditPairClipLength E L U p ell t =
      min (properCreditClipLength E L U p ell) (properCreditClipLength E L U p t) := by
  unfold shortCreditPairClipLength properCreditClipLength
  rcases le_total ((E - ell * ell) / p) ((E - t * t) / p) with h | h
  · rw [min_eq_left h]
    exact (min_eq_left (Nat.sub_le_sub_right
      (Nat.add_le_add_right (min_le_min_left (U / p) h) 1) _)).symm
  · rw [min_eq_right h]
    exact (min_eq_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (min_le_min_left (U / p) h) 1) _)).symm

/-- In source order t ≤ ell, ell's square supplies the entire joint clip. -/
theorem shortCreditPairClipLength_of_le (E L U p ell t : ℕ) (htell : t ≤ ell) :
    shortCreditPairClipLength E L U p ell t = properCreditClipLength E L U p ell := by
  have hsq : t * t ≤ ell * ell := Nat.mul_le_mul htell htell
  have hquot : (E - ell * ell) / p ≤ (E - t * t) / p :=
    Nat.div_le_div_right (Nat.sub_le_sub_left hsq E)
  simp only [shortCreditPairClipLength, properCreditClipLength, min_eq_left hquot]

/-- For distinct reflected primes at least five, the small joint period
is exactly the product used by the three-congruence clock. -/
theorem shortCreditPairPeriod_eq_mul {ell t : ℕ}
    (hell : ell.Prime) (ht : t.Prime) (hell5 : 5 ≤ ell) (ht5 : 5 ≤ t)
    (hne : ell ≠ t) :
    Nat.lcm (Nat.lcm 12 ell) t = 12 * ell * t := by
  have hcop12 (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) : q.Coprime 12 := by
    have hq6 := prime_owner_coprime_six hq hq5
    have hq2 : q.Coprime 2 :=
      Nat.coprime_of_lt_prime (by norm_num) (by linarith) hq
    simpa using hq2.mul_right hq6
  have hellt : ell.Coprime t := hell.coprime_iff_not_dvd.mpr
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hell ht).mp hd))
  rw [(hcop12 ell hell hell5).symm.lcm_eq_mul,
    ((hcop12 t ht ht5).symm.mul_left hellt).lcm_eq_mul]

private theorem mem_raw_phase_pattern (E p ell k : ℕ) (hell : 0 < ell) :
    k % Nat.lcm 12 ell ∈ shortCreditRawPattern E p ell ↔
      k % 12 ∈ cofactorCollisionResidues E p ∧ k % ell = properCreditPhase E p ell := by
  simp only [shortCreditRawPattern, jointResiduePattern, Finset.mem_filter,
    Finset.mem_range, Nat.mod_lt k (Nat.lcm_pos (by norm_num : 0 < (12 : ℕ)) hell), true_and,
    Nat.mod_mod_of_dvd k (Nat.dvd_lcm_left 12 ell),
    Nat.mod_mod_of_dvd k (Nat.dvd_lcm_right 12 ell), Finset.mem_singleton]

private theorem mem_pair_phase_pattern (E p ell t k : ℕ)
    (hell : 0 < ell) (ht : 0 < t) :
    k % Nat.lcm (Nat.lcm 12 ell) t ∈ shortCreditPairPattern E p ell t ↔
      (k % 12 ∈ cofactorCollisionResidues E p ∧ k % ell = properCreditPhase E p ell) ∧
        k % t = properCreditPhase E p t := by
  simp only [shortCreditPairPattern, jointResiduePattern, Finset.mem_filter,
    Finset.mem_range,
    Nat.mod_lt k (Nat.lcm_pos (Nat.lcm_pos (by norm_num : 0 < (12 : ℕ)) hell) ht),
    true_and, Nat.mod_mod_of_dvd k (Nat.dvd_lcm_left (Nat.lcm 12 ell) t),
    Nat.mod_mod_of_dvd k (Nat.dvd_lcm_right (Nat.lcm 12 ell) t), Finset.mem_singleton,
    mem_raw_phase_pattern E p ell k hell]

/-- The physical raw-pair intersection is one exact small-period window.
The two reflected sources may coincide; only their distinction from the
outer prime is needed for their phases. Both square onsets remain explicit. -/
theorem shortCreditRaw_pair_eq_residueWindow (E L U : ℕ) {p ell t : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (ht : t.Prime)
    (hpell : p ≠ ell) (hpt : p ≠ t)
    (hellactive : ell * ell ≤ E) (htactive : t * t ≤ E) :
    shortCreditRaw E L U p ell ∩ shortCreditRaw E L U p t =
      residueWindow (Nat.lcm (Nat.lcm 12 ell) t) (shortCreditPairPattern E p ell t)
        (lowerCofactor L p) (shortCreditPairClipLength E L U p ell t) := by
  rw [shortCreditRaw_eq_residueWindow E L U hp hell hpell hellactive,
    shortCreditRaw_eq_residueWindow E L U hp ht hpt htactive,
    shortCreditPairClipLength_eq_min]
  ext k
  simp only [Finset.mem_inter, mem_residueWindow, mem_raw_phase_pattern E p ell k hell.pos,
    mem_raw_phase_pattern E p t k ht.pos, mem_pair_phase_pattern E p ell t k hell.pos ht.pos]
  rcases le_total (properCreditClipLength E L U p ell)
      (properCreditClipLength E L U p t) with h | h
  · rw [min_eq_left h]
    constructor
    · tauto
    · rintro ⟨hlo, hhi, ⟨hmask, hellphase⟩, htphase⟩
      exact ⟨⟨hlo, hhi, hmask, hellphase⟩,
        hlo, hhi.trans_le (Nat.add_le_add_left h _), hmask, htphase⟩
  · rw [min_eq_right h]
    constructor
    · tauto
    · rintro ⟨hlo, hhi, ⟨hmask, hellphase⟩, htphase⟩
      exact ⟨⟨hlo, hhi.trans_le (Nat.add_le_add_left h _), hmask, hellphase⟩,
        hlo, hhi, hmask, htphase⟩

/-- The pair-overlap count is exact, including the original-phase remainder
when the physical interval is shorter than one joint period. -/
theorem shortCreditRaw_pair_card_exact_periods (E L U : ℕ) {p ell t : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (ht : t.Prime)
    (hpell : p ≠ ell) (hpt : p ≠ t)
    (hellactive : ell * ell ≤ E) (htactive : t * t ≤ E) :
    let D := Nat.lcm (Nat.lcm 12 ell) t
    let R := shortCreditPairPattern E p ell t
    let n := shortCreditPairClipLength E L U p ell t
    (shortCreditRaw E L U p ell ∩ shortCreditRaw E L U p t).card =
      (n / D) * R.card + (residueWindow D R (lowerCofactor L p) (n % D)).card := by
  dsimp only
  rw [shortCreditRaw_pair_eq_residueWindow E L U hp hell ht hpell hpt hellactive htactive]
  exact card_residueWindow_quotient_remainder _ _ (Finset.filter_subset _ _) _ _

/-- Ordered source pairs need only the larger source's proper square clip. -/
theorem shortCreditRaw_pair_eq_residueWindow_of_le (E L U : ℕ) {p ell t : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (ht : t.Prime)
    (hpell : p ≠ ell) (hpt : p ≠ t) (htell : t ≤ ell) (hactive : ell * ell ≤ E) :
    shortCreditRaw E L U p ell ∩ shortCreditRaw E L U p t =
      residueWindow (Nat.lcm (Nat.lcm 12 ell) t) (shortCreditPairPattern E p ell t)
        (lowerCofactor L p) (properCreditClipLength E L U p ell) := by
  rw [shortCreditRaw_pair_eq_residueWindow E L U hp hell ht hpell hpt hactive
    ((Nat.mul_le_mul htell htell).trans hactive), shortCreditPairClipLength_of_le E L U p ell t htell]

/-- The ordered-pair diagnostic's exact period and tail, without replacing
the clipped window by a full-period density. -/
theorem shortCreditRaw_pair_card_exact_periods_of_le (E L U : ℕ) {p ell t : ℕ}
    (hp : p.Prime) (hell : ell.Prime) (ht : t.Prime)
    (hpell : p ≠ ell) (hpt : p ≠ t) (htell : t ≤ ell) (hactive : ell * ell ≤ E) :
    let D := Nat.lcm (Nat.lcm 12 ell) t
    let R := shortCreditPairPattern E p ell t
    let n := properCreditClipLength E L U p ell
    (shortCreditRaw E L U p ell ∩ shortCreditRaw E L U p t).card =
      (n / D) * R.card + (residueWindow D R (lowerCofactor L p) (n % D)).card := by
  dsimp only
  rw [shortCreditRaw_pair_eq_residueWindow_of_le E L U hp hell ht hpell hpt htell hactive]
  exact card_residueWindow_quotient_remainder _ _ (Finset.filter_subset _ _) _ _

end FiveUP.MUR.ReciprocalCofactor
