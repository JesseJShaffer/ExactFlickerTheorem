module

public import SignedHeadStep

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
  (primeFactorsList_length_le_of_lt_pow)

@[expose] public section

abbrev placedFuture (N q x : ℕ) := futureLabels q (sharpFrontierSources N x)

private theorem future_pos {N x : ℕ} (q : ℕ) (hl : N*N < x) :
    0 < futurePart q x := by
  have hx := Nat.zero_lt_of_lt hl
  exact Nat.pos_of_mul_pos_left (show 0 < headPart q x * futurePart q x by
    rw [head_future_product q hx]; exact hx)

private theorem placed_iff {N q x a : ℕ} (hl : N*N < x) :
    a ∈ placedFuture N q x ↔ (a.Prime ∧ a ∣ futurePart q x) ∧ a ≤ N := by
  rw [placedFuture,future_part_marks q hl,Finset.mem_filter,
    Nat.mem_primeFactors_of_ne_zero (future_pos q hl).ne']

/-- Exact positive classes on the remaining signed carrier. -/
theorem placed_future_empty_iff {N q x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    placedFuture N q x = ∅ ↔ futurePart q x = 1 ∨
      (futurePart q x).Prime ∧ N < futurePart q x := by
  let v := futurePart q x
  have hv : 0 < v := future_pos q hl
  constructor
  · intro he
    by_cases h : v = 1
    · exact .inl h
    have hall (a : ℕ) (ha : a.Prime) (hd : a ∣ v) : N < a := by
      by_contra! hn
      have hmem := (placed_iff (q := q) hl).mpr ⟨⟨ha,hd⟩,hn⟩
      simp [he] at hmem
    let p := v.minFac
    have hp : p.Prime := Nat.minFac_prime h
    obtain ⟨d,hd⟩ := Nat.minFac_dvd v
    have hnp := hall p hp (Nat.minFac_dvd v)
    have h1 : d = 1 := by
      by_contra hne
      have hd0 : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ hv : 0 < v.minFac*d)
      have hnd := (hall d.minFac (Nat.minFac_prime hne)
        ((Nat.minFac_dvd d).trans ⟨p,hd.trans (mul_comm _ _)⟩)).trans_le
          (Nat.le_of_dvd hd0 (Nat.minFac_dvd d))
      have hvx : v ∣ x := ⟨headPart q x,(head_future_product q (Nat.zero_lt_of_lt hl)).symm.trans
        (mul_comm _ _)⟩
      exact hu.not_ge (((Nat.mul_le_mul hnp hnd).trans_eq hd.symm).trans
        (Nat.le_of_dvd (Nat.zero_lt_of_lt hl) hvx))
    have hpv : p = v := by simpa only [h1,mul_one,p] using hd.symm
    exact .inr (show v.Prime ∧ N < v from hpv ▸ (show p.Prime ∧ N < p from ⟨hp,hnp⟩))
  · intro he
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨⟨ha',hd⟩,hn⟩ := (placed_iff hl).mp ha
    rcases he with h|h
    · rw [h] at hd
      exact ha'.ne_one (Nat.eq_one_of_dvd_one hd)
    · exact (hn.trans_lt h.2).ne ((Nat.prime_dvd_prime_iff_eq ha' h.1).mp hd)

theorem no_short_product {N a b : ℕ} {T : Finset ℕ} (he : shortQuintetPairs T N = ∅)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) : N < a*b := by
  by_contra! h
  have hmem : ({a,b} : Finset ℕ) ∈ shortQuintetPairs T N := by
    rw [shortQuintetPairs,Finset.mem_filter,Finset.mem_powersetCard]
    exact ⟨⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb),
      by simp [hab]⟩,by simpa [hab] using h⟩
  simp [he] at hmem

/-- A long pair leaves a cofactor of size at most N. Unless the
whole future product is the pair, w*q is at most N as well. -/
theorem long_future_pair {N q x a b : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (he : shortQuintetPairs (placedFuture N q x) N = ∅)
    (ha : a ∈ placedFuture N q x) (hb : b ∈ placedFuture N q x) (hab : a ≠ b) :
    N < a*b ∧ headPart q x ≤ N ∧
    (futurePart q x = a*b ∨ headPart q x*q ≤ N) := by
  let v := futurePart q x
  let w := headPart q x
  have hx := Nat.zero_lt_of_lt hl
  have hv : 0 < v := future_pos q hl
  have hprod : w*v=x := head_future_product q hx
  have hn := no_short_product he ha hb hab
  obtain ⟨⟨pa,da⟩,_⟩ := (placed_iff hl).mp ha
  obtain ⟨⟨pb,db⟩,_⟩ := (placed_iff hl).mp hb
  obtain ⟨d,hd⟩ := da
  obtain ⟨t,ht⟩ := (pb.dvd_mul.mp (hd ▸ db : b ∣ a*d)).resolve_left
    (fun h => hab ((Nat.prime_dvd_prime_iff_eq pb pa).mp h).symm)
  have hv' : v=a*b*t := by rw [show v=a*d from hd,ht,mul_assoc]
  have ht0 : 0 < t := Nat.pos_of_mul_pos_left (hv' ▸ hv : 0 < a*b*t)
  have hxt : x=a*b*(w*t) := by rw [← hprod,hv']; ring
  have hsmall : w*t ≤ N := le_of_not_gt fun h => hu.not_ge
    ((Nat.mul_le_mul hn h).trans_eq hxt.symm)
  refine ⟨hn,(Nat.le_mul_of_pos_right w ht0).trans hsmall,?_⟩
  by_cases ho : t = 1
  · exact .inl (by simpa [ho,v] using hv')
  have hmin : t.minFac ∈ v.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hv.ne').mpr ⟨Nat.minFac_prime ho,
      (Nat.minFac_dvd t).trans ⟨a*b,hv'.trans (mul_comm _ _)⟩⟩
  have hqt := ((future_part_support hx).mp hmin).2.2.trans (Nat.le_of_dvd ht0 (Nat.minFac_dvd t))
  exact .inr ((Nat.mul_le_mul_left w hqt).trans hsmall)

/-- The shorter bank side now stops at N/q, without a cube cutoff. -/
theorem short_owner_depth {N q x y k : ℕ} (hl : N*N < x) (hy : y ≤ N)
    (hc : ∀ a ∈ sharpFrontierSources N x, y < a)
    (hroom : N < (y+1)^(k+1)*q) (hw : headPart q x*q ≤ N) :
    (headPart q x).primeFactorsList.length ≤ k := by
  have hx := Nat.zero_lt_of_lt hl
  have h0 : 0 < headPart q x :=
    Nat.pos_of_mul_pos_right (show 0 < headPart q x * futurePart q x by
      rw [head_future_product q hx]; exact hx)
  have hlow : ∀ a : ℕ, a.Prime → a ∣ headPart q x → y+1 ≤ a := by
    intro a ha hd
    rcases le_or_gt a N with hn|hn
    · apply hc a
      rw [sharpFrontierSources,← full_fold_proper_support hx hl.le]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨ha,hd.trans ⟨futurePart q x,(head_future_product q hx).symm⟩,hx.ne'⟩,hn⟩
    · exact hy.trans_lt hn
  exact primeFactorsList_length_le_of_lt_pow h0 hlow
    (lt_of_not_ge fun h => hroom.not_ge ((Nat.mul_le_mul_right q h).trans hw))

/-- A third label on the no-short-pair set saturates the
entire future factorization, including its exponent depths. -/
theorem long_future_three {N q x a b c : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (he : shortQuintetPairs (placedFuture N q x) N = ∅)
    (ha : a ∈ placedFuture N q x) (hb : b ∈ placedFuture N q x)
    (hc : c ∈ placedFuture N q x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    futurePart q x = a*b*c ∧ placedFuture N q x = {a,b,c} ∧
    headPart q x*headPart q x ≤ N ∧ headPart q x*q ≤ N := by
  let v := futurePart q x
  let w := headPart q x
  let T := placedFuture N q x
  have hv : 0 < v := future_pos q hl
  have hx : 0 < x := Nat.zero_lt_of_lt hl
  have hprod : w*v=x := head_future_product q hx
  have hsub : ({a,b,c} : Finset ℕ) ⊆ T :=
    Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  have hTV : T ⊆ v.primeFactors := by
    unfold T placedFuture
    rw [future_part_marks q hl]
    exact Finset.filter_subset _ _
  have hdiv : a*b*c ∣ v := by
    have h := (Finset.prod_dvd_prod_of_subset _ _ id (hsub.trans hTV)).trans
      (Nat.prod_primeFactors_dvd v)
    simpa [hab,hac,hbc,mul_assoc] using h
  obtain ⟨d,hd⟩ := hdiv
  have hab' := no_short_product he ha hb hab
  have hac' := no_short_product he ha hc hac
  have hbc' := no_short_product he hb hc hbc
  have small (i j : ℕ) (hn : N < i) (h : x=i*(w*(j*d))) : w*(j*d) ≤ N :=
    le_of_not_gt fun hg => hu.not_ge ((Nat.mul_le_mul hn hg).trans_eq h.symm)
  have hsc := small (a*b) c hab' (by rw [← hprod,hd]; ring)
  have hsb := small (a*c) b hac' (by rw [← hprod,hd]; ring)
  have hw : 0 < w := Nat.pos_of_mul_pos_right (hprod.symm ▸ hx : 0 < w*v)
  have hb0 := (Nat.prime_of_mem_primeFactors (hTV hb)).pos
  have h0 : d = 1 := by
    by_contra hd1
    have hd0 : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ hv : 0 < a*b*c*d)
    have hdt : d.minFac ∈ T := by
      apply (placed_iff hl).mpr
      refine ⟨⟨Nat.minFac_prime hd1,(Nat.minFac_dvd d).trans ⟨a*b*c,
        hd.trans (mul_comm _ _)⟩⟩,?_⟩
      exact (Nat.le_of_dvd hd0 (Nat.minFac_dvd d)).trans
        ((Nat.le_mul_of_pos_left _ hb0).trans ((Nat.le_mul_of_pos_left _ hw).trans hsb))
    have same (i : ℕ) (hi : i ∈ T) (hsi : w*(i*d) ≤ N) : i = d.minFac := by
      by_contra hne
      exact (no_short_product he hi hdt hne).not_ge ((Nat.mul_le_mul_left _
        (Nat.le_of_dvd hd0 (Nat.minFac_dvd d))).trans ((Nat.le_mul_of_pos_left _ hw).trans hsi))
    exact hbc ((same b hb hsb).trans (same c hc hsc).symm)
  subst d
  rw [mul_one] at hd hsc hsb
  have ht : T = {a,b,c} := by
    refine Finset.Subset.antisymm ?_ hsub
    intro t ht
    have htp := Nat.prime_of_mem_primeFactors (hTV ht)
    have htd : t ∣ v := Nat.dvd_of_mem_primeFactors (hTV ht)
    rw [hd,htp.dvd_mul,htp.dvd_mul] at htd
    rcases htd with (hta|htb)|htc
    · simp [(Nat.prime_dvd_prime_iff_eq htp (Nat.prime_of_mem_primeFactors (hTV ha))).mp hta]
    · simp [(Nat.prime_dvd_prime_iff_eq htp (Nat.prime_of_mem_primeFactors (hTV hb))).mp htb]
    · simp [(Nat.prime_dvd_prime_iff_eq htp (Nat.prime_of_mem_primeFactors (hTV hc))).mp htc]
  have hs : w*w ≤ N := by
    by_contra! h
    apply (Nat.mul_lt_mul_of_lt_of_lt hu hu).not_ge
    calc
      (N+1)*(N+1)*((N+1)*(N+1)) ≤ w*w*(a*b)*((a*c)*(b*c)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h hab') (Nat.mul_le_mul hac' hbc')
      _ = x*x := by rw [← hprod,hd]; ring
  exact ⟨hd,ht,hs,(Nat.mul_le_mul_left w (Finset.mem_filter.mp hb).2).trans hsb⟩

theorem no_pair_rank_three {N q x : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (he : shortQuintetPairs (placedFuture N q x) N = ∅) :
    (placedFuture N q x).card ≤ 3 := by
  by_contra! h
  obtain ⟨t,ht,hr⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (placedFuture N q x).card from h.le)
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hr
  have hh := long_future_three hl hu he (ht (show a ∈ ({a,b,c} : Finset ℕ) by simp))
    (ht (show b ∈ ({a,b,c} : Finset ℕ) by simp))
    (ht (show c ∈ ({a,b,c} : Finset ℕ) by simp)) hab hac hbc
  exact h.ne (hh.2.1.symm ▸ (show (3:ℕ) = ({a,b,c} : Finset ℕ).card by simp [hab,hac,hbc]))

/-- On the long side the only negative term is a single unit
for two distinct proper primes. This uses no third-power gate. -/
theorem long_credit_exact {N q x : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (he : shortQuintetPairs (placedFuture N q x) N = ∅)
    (hw : N < headPart q x*q) (ht : 2 ≤ (placedFuture N q x).card) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧
      placedFuture N q x = {a,b} ∧ futurePart q x = a*b ∧ N < a*b := by
  obtain ⟨s,hs,h2⟩ := Finset.exists_subset_card_eq ht
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h2
  have ha := hs (show a ∈ ({a,b} : Finset ℕ) by simp)
  have hb := hs (show b ∈ ({a,b} : Finset ℕ) by simp)
  have hh := long_future_pair hl hu he ha hb hab
  have hp := hh.2.2.resolve_right hw.not_ge
  have pa := ((placed_iff hl).mp ha).1.1
  have pb := ((placed_iff hl).mp hb).1.1
  refine ⟨a,b,pa,pb,hab,Finset.Subset.antisymm ?_ hs,hp,hh.1⟩
  intro i hi
  obtain ⟨⟨pi,di⟩,_⟩ := (placed_iff hl).mp hi
  rw [hp,pi.dvd_mul,Nat.prime_dvd_prime_iff_eq pi pa,Nat.prime_dvd_prime_iff_eq pi pb] at di
  simpa using di

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
