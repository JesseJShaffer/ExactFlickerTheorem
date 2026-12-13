module

public import LongFutureQuotient
public import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (gpfOf gpfCofactor gpfOf_prime_and_dvd mem_primeSupport_le_gpfOf mem_primeSupportFinset_iff)

@[expose] public section

/-- For u beyond the midpoint the open square shell has room for
at most one prime on the other axis. Includes the possible label 2. -/
theorem gpf_shell_separation {N u a b : ℕ} (hn : 4 ≤ N) (hu : N < u)
    (ha : a.Prime) (hb : b.Prime) (hab : a < b)
    (hl : N*N < u*a) (hh : u*b ≤ N*N+2*N) : False := by
  have hgap : u*a+2*N < u*b := by
    by_cases h : a = 2
    · subst a
      have hnu : 2*N < u := by nlinarith
      nlinarith [Nat.mul_le_mul_left u (show 3 ≤ b from hab)]
    obtain ⟨i,hi⟩ := ha.odd_of_ne_two h
    obtain ⟨j,hj⟩ := hb.odd_of_ne_two (ne_of_gt (ha.two_le.trans_lt hab))
    have hdiff : a+2 ≤ b := by
      have hlt : i < j := by linarith
      linarith
    nlinarith [Nat.mul_le_mul_left u hdiff]
  linarith

private theorem prime_cap {u p : ℕ} (hu : 1 ≤ u) (hp : p.Prime) (hd : p ∣ u) :
    p ≤ gpfOf u :=
  mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff hu).mpr ⟨hp,hd⟩)

/-- The terminal label is maximal exactly on a support decided by u alone. -/
theorem gpf_shell_owner {N u b : ℕ} (hn : 4 ≤ N) (hu : 2 ≤ u)
    (hb : b.Prime) (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N) :
    u*gpfOf u ≤ N*N+2*N ↔ gpfOf u ≤ b := by
  obtain ⟨hg,hgu,_⟩ := gpfOf_prime_and_dvd hu
  have hu0 : 0 < u := by linarith
  constructor
  · intro h
    by_contra! hlt
    have hnu : N < u := by
      by_contra! he
      exact hl.not_ge (Nat.mul_le_mul he ((hlt.le.trans (Nat.le_of_dvd hu0 hgu)).trans he))
    exact gpf_shell_separation hn hnu hb hg hlt hl h
  · exact fun h => (Nat.mul_le_mul_left u h).trans hh

theorem gpf_terminal_iff {N u b : ℕ} (hn : 4 ≤ N) (hu : 2 ≤ u)
    (hb : b.Prime) (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N) :
    u*gpfOf u ≤ N*N+2*N ↔ b = gpfOf (u*b) := by
  rw [gpf_shell_owner hn hu hb hl hh]
  have hu1 : 1 ≤ u := by linarith
  have hx : 2 ≤ u*b := by nlinarith [hb.two_le]
  constructor
  · intro h
    refine le_antisymm (prime_cap (by linarith) hb (dvd_mul_left b u)) ?_
    obtain ⟨hp,hd,_⟩ := gpfOf_prime_and_dvd hx
    rcases hp.dvd_mul.mp hd with d|d
    · exact (prime_cap hu1 hp d).trans h
    · exact Nat.le_of_dvd hb.pos d
  · intro h
    obtain ⟨hp,hd,_⟩ := gpfOf_prime_and_dvd hu
    exact (prime_cap (by linarith : 1 ≤ u*b) hp (hd.trans (dvd_mul_right u b))).trans_eq h.symm

/-- A repeated terminal is detected by the upper boundary strip on u. -/
theorem gpf_shell_diagonal {N u b : ℕ} (hn : 4 ≤ N) (hu : 2 ≤ u)
    (hb : b.Prime) (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N) (hg : gpfOf u ≤ b) :
    N*N < u*gpfOf u ↔ b ∣ u := by
  obtain ⟨hp,hd,_⟩ := gpfOf_prime_and_dvd hu
  constructor
  · intro h
    rcases hg.eq_or_lt with he|he
    · rwa [← he]
    have hnu : N < u := by
      by_contra! he'
      exact h.not_ge (Nat.mul_le_mul he' ((Nat.le_of_dvd (by linarith) hd).trans he'))
    exact (gpf_shell_separation hn hnu hp hb he h hh).elim
  · intro h
    exact hl.trans_le (Nat.mul_le_mul_left u (prime_cap (by linarith) hb h))

theorem gpf_attached_min {u b : ℕ} (hu : 2 ≤ u) (hb : b.Prime) (hg : gpfOf u ≤ b) :
    (u*b).minFac = u.minFac := by
  have hx : u*b ≠ 1 := by nlinarith [hb.two_le]
  have hp := Nat.minFac_prime hx
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith : u ≠ 1)).two_le
      ((Nat.minFac_dvd u).trans (dvd_mul_right u b))
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (u*b)) with d|d
  · exact Nat.minFac_le_of_dvd hp.two_le d
  · exact ((Nat.minFac_le_of_dvd (gpfOf_prime_and_dvd hu).1.two_le
      (gpfOf_prime_and_dvd hu).2.1).trans hg).trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hb).mp d).symm)

/-- T restricted to the cofactor. It still contains the terminal
when the largest prime is repeated and lies in the future bank. -/
def gpfFuture (N z u : ℕ) : Finset ℕ :=
  (u.primeFactors.filter fun a => a ≤ N).filter fun a => z+1 ≤ a

def gpfFace (N : ℕ) (T : Finset ℕ) : ℤ :=
  if shortQuintetPairs T N = ∅ then 1-(T.card : ℤ) else 0

def gpfMediumPrice (N y z x : ℕ) : ℤ :=
  if y < x.minFac ∧ x.minFac ≤ z then gpfFace N (placedFuture N (z+1) x) else 0

def gpfColumn (N y z u : ℕ) : ℤ :=
  if 2 ≤ u ∧ y < u.minFac ∧ u.minFac ≤ z ∧ u*gpfOf u ≤ N*N+2*N then
    let F := gpfFuture N z u
    if u ≤ N ∨ N*N < u*z ∨ N*N < u*gpfOf u then gpfFace N F
    else if shortQuintetPairs F N = ∅ ∧ (∀ a ∈ F, u/a ≤ N) then -(F.card : ℤ) else 0
  else 0

private theorem faces_empty_of_long {N : ℕ} {T : Finset ℕ}
    (h : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → N < a*b) :
    shortQuintetPairs T N = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hle⟩ := Finset.mem_filter.mp ht
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
  exact (h a (hsub (by simp)) b (hsub (by simp)) hab).not_ge (by simpa [hab] using hle)

private theorem cross_pair_test {N u a b : ℕ} (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N)
    (ha : a ∣ u) : N < a*b ↔ u/a ≤ N := by
  have hprod : (a*b)*(u/a) = u*b := by
    rw [mul_right_comm, Nat.mul_div_cancel' ha]
  constructor
  · intro h
    by_contra! h'
    have hbad := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h')
    rw [hprod] at hbad
    nlinarith
  · intro h
    by_contra! h'
    exact hl.not_ge (hprod ▸ Nat.mul_le_mul h' h : u*b ≤ N*N)

theorem gpf_new_label_test {N u z b : ℕ} (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N)
    (hb : b ∉ gpfFuture N z u) :
    shortQuintetPairs (insert b (gpfFuture N z u)) N = ∅ ↔
      shortQuintetPairs (gpfFuture N z u) N = ∅ ∧ ∀ a ∈ gpfFuture N z u, u/a ≤ N := by
  have ck (a : ℕ) (ha : a ∈ gpfFuture N z u) : N < a*b ↔ u/a ≤ N :=
    cross_pair_test hl hh (Nat.mem_primeFactors.mp
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2.1
  constructor
  · intro h
    refine ⟨faces_empty_of_long (fun a ha c hc hac =>
      no_short_product h (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hc) hac),?_⟩
    intro a ha
    apply (ck a ha).mp
    exact no_short_product h (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _)
      (fun he => hb (he ▸ ha))
  · rintro ⟨h,hdiv⟩
    apply faces_empty_of_long
    intro a ha c hc hac
    rcases Finset.mem_insert.mp ha with rfl|ha1 <;> rcases Finset.mem_insert.mp hc with rfl|hc1
    · exact (hac rfl).elim
    · rw [mul_comm]; exact (ck c hc1).mpr (hdiv c hc1)
    · exact (ck a ha1).mpr (hdiv a ha1)
    · exact no_short_product h ha1 hc1 hac

private theorem gpf_filter {N z u b : ℕ} (hu : 2 ≤ u) (hb : b.Prime)
    (hl : N*N < u*b) :
    placedFuture N (z+1) (u*b) =
      if b ≤ N ∧ z < b then insert b (gpfFuture N z u) else gpfFuture N z u := by
  rw [placedFuture,futureLabels,sharpFrontierSources,
    ← full_fold_proper_support (Nat.zero_lt_of_lt hl) hl.le,
    Nat.primeFactors_mul (by linarith : u ≠ 0) hb.ne_zero,hb.primeFactors]
  ext a
  simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_singleton,gpfFuture]
  split
  · rename_i h
    simp only [Finset.mem_insert,Finset.mem_filter]
    by_cases he : a = b
    · simp [he,h.1,Nat.succ_le_of_lt h.2]
    · simp [he]
  · rename_i h
    simp only [Finset.mem_filter]
    by_cases he : a = b
    · subst a
      simp only [Nat.succ_le_iff]
      tauto
    · simp [he]

theorem gpf_terminal_class {N z u b : ℕ} (hz : 2*z ≤ N)
    (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N) :
    b ≤ N ∧ z < b ↔ N < u ∧ u*z ≤ N*N := by
  constructor
  · rintro ⟨hb,hz'⟩
    constructor
    · by_contra! h
      exact hl.not_ge (Nat.mul_le_mul h hb)
    · by_contra! h
      have hnu : 2*N < u := by
        by_contra! hu
        exact h.not_ge (calc
          u*z ≤ (2*N)*z := Nat.mul_le_mul_right z hu
          _ = N*(2*z) := by ring
          _ ≤ N*N := Nat.mul_le_mul_left N hz)
      nlinarith [Nat.mul_le_mul_left u (Nat.succ_le_of_lt hz')]
  · rintro ⟨hu,h⟩
    constructor
    · by_contra! hb
      nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt hu) (Nat.succ_le_of_lt hb)]
    · by_contra! hb
      exact hl.not_ge ((Nat.mul_le_mul_left u hb).trans h)

/-- The physical signed price at the largest prime of a composite.
The column is frozen before the prime, tile and clip are selected. -/
theorem gpf_price_transfer {N y z u b : ℕ} (hn : 4 ≤ N) (hz : 2*z ≤ N)
    (hu : 2 ≤ u) (hb : b.Prime) (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N)
    (hg : gpfOf u ≤ b) :
    gpfColumn N y z u = gpfMediumPrice N y z (u*b) := by
  have ho := (gpf_shell_owner hn hu hb hl hh).mpr hg
  unfold gpfColumn gpfMediumPrice
  rw [gpf_attached_min hu hb hg]
  by_cases hm : y < u.minFac ∧ u.minFac ≤ z
  · rw [ite_eq_left ⟨hu,hm.1,hm.2,ho⟩,ite_eq_left hm,gpf_filter hu hb hl]
    dsimp only
    by_cases ht : b ≤ N ∧ z < b
    · rw [ite_eq_left ht]
      obtain ⟨hnu,huz⟩ := (gpf_terminal_class hz hl hh).mp ht
      have hmem : b ∈ gpfFuture N z u ↔ N*N < u*gpfOf u := by
        rw [gpf_shell_diagonal hn hu hb hl hh hg]
        simp [gpfFuture,ht.1,ht.2,hb,Nat.mem_primeFactors_of_ne_zero
          (by linarith : u ≠ 0)]
      by_cases htie : N*N < u*gpfOf u
      · rw [ite_eq_left (Or.inr (Or.inr htie)),Finset.insert_eq_of_mem (hmem.mpr htie)]
      · have hnmem := mt hmem.mp htie
        rw [ite_eq_right (show ¬ (u ≤ N ∨ N*N < u*z ∨ N*N < u*gpfOf u) by
          exact not_or.mpr ⟨hnu.not_ge,not_or.mpr ⟨huz.not_gt,htie⟩⟩)]
        simp only [gpfFace,gpf_new_label_test hl hh hnmem,Finset.card_insert_of_notMem hnmem]
        split <;> simp
    · rw [ite_eq_right ht]
      have h' := mt (gpf_terminal_class hz hl hh).mpr ht
      have hcase : u ≤ N ∨ N*N < u*z ∨ N*N < u*gpfOf u := by
        by_cases h : u ≤ N
        · exact .inl h
        · exact .inr (.inl (lt_of_not_ge fun e => h' ⟨lt_of_not_ge h,e⟩))
      rw [ite_eq_left hcase]
  · rw [ite_eq_right (fun h => hm ⟨h.2.1,h.2.2.1⟩),ite_eq_right hm]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
