module

public import ReciprocalDepthBalance

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
  (korialPrimeProdNat korialPrimeProdNat_le_prod_primes)

/-- The two short quotients are retained at the same square-shell address. -/
theorem least_pair_clip {N q r d e : ℕ} (hqr : q ≤ r)
    (hlo : N * N < (q * d) * (r * e)) (hhi : (q * d) * (r * e) < (N + 1) * (N + 1))
    (hqd : N < q * d) :
    r * e ≤ N ∧ e < d ∧ q * e ≤ N ∧ N < r * d := by
  have hre := (square_shell_cofactor_gate hlo hhi).mpr hqd
  have he : e < d := lt_of_not_ge fun h =>
    (not_le_of_gt hqd) ((Nat.mul_le_mul hqr h).trans hre)
  exact ⟨hre, he, (Nat.mul_le_mul_right e hqr).trans hre,
    hqd.trans_le (Nat.mul_le_mul_right d hqr)⟩

private theorem least_pair_complement_sum (T : Finset ℕ) (f : Finset ℕ → ℚ) :
    (∑ s ∈ T.powerset, f (T \ s)) = ∑ s ∈ T.powerset, f s := by
  refine Finset.sum_bij (fun s _ => T \ s) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro s hs u hu h
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hu)] using
        congrArg (fun v => T \ v) h
  · intro s hs
    exact ⟨T \ s, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)⟩

/-- Combine both orientations of each balanced face. The second anchor
source stays on the smaller side and the two signs remain on the same row. -/
theorem least_pair_shadow_fold {S : Finset ℕ} {N q r : ℕ} (hq : q ∈ S) (hq1 : 1 ≤ q)
    (hr : r ∈ S.erase q)
    (hlo : N * N < ∏ p ∈ S, p) (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    let T := (S.erase q).erase r
    fullShadowLow S N = ∑ t ∈ T.powerset,
      (((-1 : ℚ) ^ t.card - (-1 : ℚ) ^ (T \ t).card) *
        (if (∏ p ∈ t, p) ≤ N ∧ N < q * (∏ p ∈ t, p) then 1 else 0)) := by
  let A := S.erase q
  let T := A.erase r
  have hrT : r ∉ T := Finset.notMem_erase r A
  have hA : insert r T = A := Finset.insert_erase hr
  let f (t : Finset ℕ) : ℚ := (-1 : ℚ) ^ t.card *
    (if (∏ p ∈ t, p) ≤ N ∧ (∏ p ∈ A \ t, p) ≤ N then 1 else 0)
  have hsum : pairedFrontierRead A N =
      (∑ t ∈ T.powerset, f t) + ∑ t ∈ T.powerset, f (insert r (T \ t)) := by
    change (∑ t ∈ A.powerset, f t) = _
    conv_lhs => rw [← hA, Finset.sum_powerset_insert hrT]
    rw [least_pair_complement_sum T (fun t => f (insert r t))]
  change fullShadowLow S N = _
  rw [← paired_frontier_eq_full_shadow hq hq1 ⟨r, hr⟩ hlo hhi, hsum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hs := Finset.mem_powerset.mp ht
  have hrt : r ∉ t := fun hp => hrT (hs hp)
  have hre : r ∉ T \ t := fun hp => hrT (Finset.mem_sdiff.mp hp).1
  have hleft : A \ t = insert r (T \ t) := by
    rw [← hA]
    ext p
    by_cases hp : p = r
    · subst p
      simp [hrt]
    · simp [hp]
  have hright : A \ insert r (T \ t) = t := by
    rw [← hleft, Finset.sdiff_sdiff_eq_self (hs.trans (Finset.erase_subset r A))]
  have hprod : (q * (∏ p ∈ t, p)) * (r * (∏ p ∈ T \ t, p)) = ∏ p ∈ S, p := by
    calc
      _ = q * (r * ((∏ p ∈ T \ t, p) * (∏ p ∈ t, p))) := by ring
      _ = ∏ p ∈ S, p := by
        rw [Finset.prod_sdiff hs]
        change q * (r * ∏ p ∈ T, p) = _
        rw [← Finset.prod_insert (f := fun p : ℕ => p) hrT, hA]
        change q * (∏ p ∈ S.erase q, p) = _
        rw [← Finset.prod_insert (f := fun p : ℕ => p) (Finset.notMem_erase q S),
          Finset.insert_erase hq]
  have hgate := square_shell_cofactor_gate (hprod ▸ hlo) (hprod ▸ hhi)
  simp only [f, hleft, hright, Finset.prod_insert hre, Finset.card_insert_of_notMem hre,
    pow_succ, hgate, and_comm]
  ring

/-- An arbitrary additive source marking keeps the joint score on the
same pair of physical arms. The marking can be zero outside a pivot band. -/
theorem weighted_least_pair_shadow_fold {S : Finset ℕ} {N q r : ℕ}
    (hq : q ∈ S) (hr : r ∈ S.erase q) (hpos : ∀ p ∈ S, 1 ≤ p)
    (hlo : N * N < ∏ p ∈ S, p) (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) (w : ℕ → ℚ) :
    let T := (S.erase q).erase r
    (∑ p ∈ S, w p * pairedFrontierRead (S.erase p) N) = (∑ p ∈ S, w p) *
      ∑ t ∈ T.powerset, (((-1 : ℚ) ^ t.card - (-1 : ℚ) ^ (T \ t).card) *
        (if (∏ p ∈ t, p) ≤ N ∧ N < q * (∏ p ∈ t, p) then 1 else 0)) := by
  dsimp only
  rw [← least_pair_shadow_fold hq (hpos q hq) hr hlo hhi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : (S.erase p).Nonempty := by
    by_cases eq : q = p
    · exact ⟨r, eq ▸ hr⟩
    · exact ⟨q, Finset.mem_erase.mpr ⟨eq, hq⟩⟩
  rw [paired_frontier_eq_full_shadow hp (hpos p hp) hne hlo hhi]

/-- Both marks have the exact lifted quotient and zero remainder at the
common factorial-ruler slot. -/
theorem least_pair_placed_reads {W t s N x q r d e : ℕ}
    (hw : x = W * t + s) (hx : x = (q * d) * (r * e))
    (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1)) (hqd : N < q * d) :
    bPulse (q * d) (W * t) s = 1 ∧ x / (q * d) = r * e ∧ x % (q * d) = 0 ∧
    bPulse (r * e) (W * t) s = 1 ∧ x / (r * e) = q * d ∧ x % (r * e) = 0 := by
  have hx0 : 0 < x := (Nat.zero_le _).trans_lt hlo
  obtain ⟨ha, hu, hr, _⟩ := reciprocal_crossing_flicker hw hx hx0 hqd hhi
  have hre : 0 < r * e := Nat.pos_of_mul_pos_left (hx ▸ hx0)
  have hb := (bPulse_eq_one_iff_dvd hre (hw ▸ hx0)).mpr
    (hw ▸ hx ▸ dvd_mul_left (r * e) (q * d))
  exact ⟨ha, hu, hr, hb, by rw [hx, mul_comm, Nat.mul_div_cancel_left _ hre],
    Nat.mod_eq_zero_of_dvd (hx ▸ dvd_mul_left (r * e) (q * d))⟩

private theorem least_pair_depth_ceiling {N q r k : ℕ} {D E : Finset ℕ}
    (hq : q ≤ N) (hr : 1 ≤ r) (hwall : N < r ^ (k + 1))
    (hd : (∏ p ∈ D, p) ≤ N) (hqd : N < q * (∏ p ∈ D, p))
    (he : r * (∏ p ∈ E, p) ≤ N) (hheadD : ∀ p ∈ D, r ≤ p)
    (hheadE : ∀ p ∈ E, r ≤ p) :
    0 < D.card ∧ D.card ≤ k ∧ E.card < k := by
  have hDp : r ^ D.card ≤ ∏ p ∈ D, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hheadD
  have hEp : r ^ (E.card + 1) ≤ r * ∏ p ∈ E, p := by
    rw [pow_succ, mul_comm]
    apply Nat.mul_le_mul_left
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hheadE
  refine ⟨?_, Nat.le_of_lt_succ (lt_of_not_ge fun h =>
    not_le_of_gt hwall (((Nat.pow_le_pow_right hr h).trans hDp).trans hd)),
    lt_of_not_ge fun h =>
      not_le_of_gt hwall (((Nat.pow_le_pow_right hr (Nat.succ_le_succ h)).trans hEp).trans he)⟩
  · apply Finset.card_pos.mpr
    by_contra! empty
    simp [empty, not_lt_of_ge hq] at hqd

/-- Above the fourth-power birth wall the only positive shadow sign is
the pair with two late sources opposite one late source. -/
theorem least_pair_quintet_debit {N q r : ℕ} {D E : Finset ℕ}
    (hq : q ≤ N) (hr : 1 ≤ r) (hwall : N < r ^ 4)
    (hd : (∏ p ∈ D, p) ≤ N) (hqd : N < q * (∏ p ∈ D, p))
    (he : r * (∏ p ∈ E, p) ≤ N) (hheadD : ∀ p ∈ D, r ≤ p)
    (hheadE : ∀ p ∈ E, r ≤ p)
    (hsign : (0 : ℚ) < (-1 : ℚ) ^ D.card - (-1 : ℚ) ^ E.card) :
    D.card = 2 ∧ E.card = 1 := by
  obtain ⟨hDpos, hDsmall, hEsmall⟩ :=
    least_pair_depth_ceiling (k := 3) hq hr hwall hd hqd he hheadD hheadE
  interval_cases D.card <;> interval_cases E.card <;> norm_num at hsign
  exact ⟨rfl, rfl⟩

/-- Above the cubic wall, the negative and positive signs select
different total ranks on the same clipped two-arm carrier. -/
theorem least_pair_signs_past_cube {N q r : ℕ} {D E : Finset ℕ}
    (hq : q ≤ N) (hr : 1 ≤ r) (hwall : N < r ^ 3)
    (hd : (∏ p ∈ D, p) ≤ N) (hqd : N < q * (∏ p ∈ D, p))
    (he : r * (∏ p ∈ E, p) ≤ N) (hheadD : ∀ p ∈ D, r ≤ p)
    (hheadE : ∀ p ∈ E, r ≤ p) :
    let z := (-1 : ℚ) ^ D.card - (-1 : ℚ) ^ E.card
    (z < 0 → D.card = 1 ∧ E.card = 0) ∧ (0 < z → D.card = 2 ∧ E.card = 1) := by
  obtain ⟨hDpos, hDsmall, hEsmall⟩ :=
    least_pair_depth_ceiling (k := 2) hq hr hwall hd hqd he hheadD hheadE
  dsimp only
  interval_cases D.card <;> interval_cases E.card <;> norm_num

/-- Below the four-prime birth at the second source, a clipped
fourth-wall row has no positive shadow packet. -/
theorem least_pair_nonpos_before_korial_birth {N U m q r : ℕ} {D E : Finset ℕ}
    (hq : q ≤ N) (hr : 1 ≤ r) (hwall : N < r ^ 4)
    (hd : (∏ p ∈ D, p) ≤ N) (hqd : N < q * (∏ p ∈ D, p))
    (he : r * (∏ p ∈ E, p) ≤ N) (hheadD : ∀ p ∈ D, r ≤ p)
    (hheadE : ∀ p ∈ E, r ≤ p)
    (hdisj : Disjoint D E) (hrDE : r ∉ D ∪ E)
    (hbank : ∀ p ∈ insert r (D ∪ E), p.Prime ∧ nativePrimeAt m ≤ p)
    (hx : q * (r * ((∏ p ∈ D, p) * (∏ p ∈ E, p))) ≤ U)
    (hbirth : U < q * korialPrimeProdNat m 4) :
    (-1 : ℚ) ^ D.card - (-1 : ℚ) ^ E.card ≤ 0 := by
  by_contra! hsign
  obtain ⟨hD, hE⟩ := least_pair_quintet_debit hq hr hwall hd hqd he hheadD hheadE hsign
  have hc : (insert r (D ∪ E)).card = 4 := by
    rw [Finset.card_insert_of_notMem hrDE, Finset.card_union_of_disjoint hdisj, hD, hE]
  have hbound := korialPrimeProdNat_le_prod_primes m 4 _ hbank hc
  rw [Finset.prod_insert hrDE, Finset.prod_union hdisj] at hbound
  exact (not_le_of_gt hbirth) ((Nat.mul_le_mul_left q hbound).trans hx)

/-- At most three distinct two-source faces can contribute a positive
shadow packet on a quintet, with two orientations on each face. -/
theorem least_pair_quintet_shadow_cap {S : Finset ℕ} {N q r : ℕ}
    (hq : q ∈ S) (hq1 : 1 ≤ q) (hqN : q ≤ N) (hr : r ∈ S.erase q)
    (hcard : S.card = 5) (hlo : N * N < ∏ p ∈ S, p)
    (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    fullShadowLow S N ≤ 6 := by
  let T := (S.erase q).erase r
  have hT : T.card = 3 := by
    rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hq, hcard]
  rw [least_pair_shadow_fold hq hq1 hr hlo hhi]
  calc
    _ ≤ ∑ t ∈ T.powerset, (if t.card = 2 then (2 : ℚ) else 0) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hsub := Finset.mem_powerset.mp ht
      have hle := (Finset.card_le_card hsub).trans_eq hT
      have hcomp : (T \ t).card = 3 - t.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hT]
      rw [hcomp]
      by_cases hcut : (∏ p ∈ t, p) ≤ N ∧ N < q * (∏ p ∈ t, p)
      · have hn : t.card ≠ 0 := by
          intro hz
          have he := Finset.card_eq_zero.mp hz
          have hh := hcut.2
          simp [he, not_lt_of_ge hqN] at hh
        interval_cases t.card <;> norm_num [hcut] at hn <;> norm_num [hcut]
      · simp only [hcut, ite_false, mul_zero]
        split <;> norm_num
    _ = 6 := by
      rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.sum_const,
        nsmul_eq_mul, Finset.card_powersetCard, hT, show Nat.choose 3 2 = 3 from rfl]
      norm_num

/-- A late source beyond the least-pivot cutoff can occur in only the
larger short arm. That arm then carries exactly this one source. -/
theorem least_pair_large_source_singleton {N q r p : ℕ} {D E : Finset ℕ}
    (hqr : q ≤ r) (hp : p ∈ D ∪ E) (hpbig : N < q * p)
    (hd : (∏ z ∈ D, z) ≤ N) (he : r * (∏ z ∈ E, z) ≤ N)
    (hheadD : ∀ z ∈ D, r ≤ z) (hheadE : ∀ z ∈ E, 1 ≤ z) (hq1 : 1 ≤ q) :
    D = {p} := by
  have hpD : p ∈ D := by
    rcases Finset.mem_union.mp hp with h | h
    · exact h
    · have hpE : p ≤ ∏ z ∈ E, z := by
        simpa using Finset.prod_le_prod_of_subset_of_one_le
          (f := fun z : ℕ => z) (Finset.singleton_subset_iff.mpr h) fun z hz _ => hheadE z hz
      exact False.elim ((not_le_of_gt hpbig) ((Nat.mul_le_mul hqr hpE).trans he))
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hpD)
  intro z hz
  apply Finset.mem_singleton.mpr
  by_contra ne
  have hpz : p * z ≤ ∏ u ∈ D, u := by
    simpa only [Finset.prod_pair (f := fun z : ℕ => z) (Ne.symm ne)] using
      Finset.prod_le_prod_of_subset_of_one_le (f := fun z : ℕ => z)
      (Finset.insert_subset hpD (Finset.singleton_subset_iff.mpr hz))
      (fun u hu _ => hq1.trans (hqr.trans (hheadD u hu)))
  have hqz : q * p ≤ p * z := by
    rw [mul_comm q p]
    exact Nat.mul_le_mul_left p (hqr.trans (hheadD z hz))
  exact (not_le_of_gt hpbig) (hqz.trans (hpz.trans hd))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
