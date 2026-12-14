module

public import InteriorLongIntersection
public import NearestSquareWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Adjacent ranks use the same even short-subset price. -/
def evenFee (J h : ℕ) : ℚ :=
  if J < h ∧ Even h then ((h:ℚ)-2)/(h-1) else 0

def pooledFee (N J : ℕ) (S : Finset ℕ) : ℚ :=
  ∑ h ∈ Finset.range (S.card+1), evenFee J h * shortLayer N h S

def earlyCorrection (N J x : ℕ) (S : Finset ℕ) : ℚ :=
  if S.Nonempty ∧ ((∏ p ∈ S, p) ≠ x ∨ S.card < 2*J)
  then fullShadowLow S N else 0

theorem pooled_fee_nonneg (N : ℕ) {J : ℕ} (S : Finset ℕ) (hj : 3 ≤ J) (h : ℕ) :
    0 ≤ evenFee J h * shortLayer N h S := by
  refine mul_nonneg ?_ (Nat.cast_nonneg _)
  unfold evenFee
  split
  next ha =>
    have hh : (4:ℚ) ≤ h := by exact_mod_cast (show 4 ≤ h by linarith [ha.1])
    exact div_nonneg (by linarith) (by linarith)
  next => exact le_rfl

theorem pooled_odd_bound {N J : ℕ} {S : Finset ℕ}
    (hj : 3 ≤ J) (hJ : Odd J) (hs : Odd S.card) (hr : 2*J ≤ S.card)
    (hp : ∀ p ∈ S, 0 < p) (hl : N*N < ∏ p ∈ S, p)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    fullShadowLow S N ≤ pooledFee N J S := by
  obtain ⟨j,hc⟩ := hs
  have hj' : J ≤ j := by linarith
  obtain ⟨h,he,hlow,hhi,hc'⟩ :
      ∃ h, Even h ∧ J < h ∧ h ≤ S.card ∧ (S.card+1 = 2*h ∨ S.card = 2*h+1) := by
    rcases Nat.even_or_odd j with hjj|hjj
    · have hne : J ≠ j := fun hh => (Nat.not_odd_iff_even.mpr hjj) (hh ▸ hJ)
      exact ⟨j,hjj,lt_of_le_of_ne hj' hne,by linarith,Or.inr hc⟩
    · obtain ⟨l,hl'⟩ := hjj
      exact ⟨j+1,⟨l+1,by linarith⟩,by linarith,by linarith,Or.inl (by linarith)⟩
  have hh : 4 ≤ h := by linarith
  have hb := shared_even_strike he hh hc' hp hl hu
  have hr' : (4:ℚ) ≤ h := by exact_mod_cast hh
  have ht : fullShadowLow S N ≤ evenFee J h * shortLayer N h S := by
    rw [evenFee,ite_eq_left (And.intro hlow he),div_mul_eq_mul_div]
    exact (le_div_iff₀' (by linarith : (0:ℚ) < h-1)).mpr hb
  exact ht.trans (Finset.single_le_sum (f := fun i => evenFee J i * shortLayer N i S)
    (fun i _ => pooled_fee_nonneg N S hj i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hhi)))

theorem pooled_physical_floor {N x J : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hj : 3 ≤ J) (hJ : Odd J) :
    let S := sharpFrontierSources N x
    fullShadowLow S N - pooledFee N J S - earlyCorrection N J x S ≤
      if x.Prime then (1:ℚ) else 0 := by
  intro S
  have hfee : 0 ≤ pooledFee N J S :=
    Finset.sum_nonneg fun i _ => pooled_fee_nonneg N S hj i
  rcases S.eq_empty_or_nonempty with h | h
  · have hprime : x.Prime := by
      by_contra hx
      have h1 : 1 < x := by nlinarith
      have hm := Nat.minFac_prime h1.ne'
      have hs := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt h1) hx
      rw [sq] at hs
      have htop : x.minFac ≤ N := by
        by_contra! hg
        exact hu.not_ge ((Nat.mul_le_mul hg hg).trans hs)
      have he : x.minFac ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm.two_le,htop⟩,hm,Nat.minFac_dvd _,hs⟩
      exact Finset.notMem_empty _ (h ▸ he)
    have hval : fullShadowLow S N = 1 := sharp_frontier_prime_score hprime hn (by nlinarith)
    have hzero : earlyCorrection N J x S = 0 := by simp [earlyCorrection,h]
    rw [hval,hzero,ite_eq_left hprime]
    linarith only [hfee]
  · have hbase : (0:ℚ) ≤ if x.Prime then 1 else 0 := by split <;> norm_num
    apply le_trans _ hbase
    unfold earlyCorrection
    split
    next => linarith only [hfee]
    next hg =>
      have he : (∏ p ∈ S, p) = x := by
        by_contra hne
        exact hg ⟨h,Or.inl hne⟩
      have hr : 2*J ≤ S.card := Nat.le_of_not_gt fun hlt => hg ⟨h,Or.inr hlt⟩
      have hp : ∀ p ∈ S, 0 < p := fun _ hm => (Finset.mem_filter.mp hm).2.1.pos
      have ha : N*N < ∏ p ∈ S, p := he.symm ▸ hl
      have hb : (∏ p ∈ S, p) < (N+1)*(N+1) := he.symm ▸ hu
      rcases Nat.even_or_odd S.card with hsec | hsec
      · rw [even_full_shadow_square_midpoint h hsec ha hb]
        linarith only [hfee]
      · linarith only [pooled_odd_bound hj hJ hsec hr hp ha hb]

/-- The price before the correction uses only the subset modulus and rank. -/
def pooledCoefficient (N J : ℕ) (t : Finset ℕ) : ℚ :=
  if (∏ p ∈ t, p) ≤ N then (-1:ℚ)^t.card - evenFee J t.card else 0

theorem pooled_subset_price (N J : ℕ) (S : Finset ℕ) :
    (∑ t ∈ S.powerset, pooledCoefficient N J t) =
      fullShadowLow S N - pooledFee N J S := by
  rw [Finset.sum_powerset,short_layer_signs,pooledFee,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← sub_mul,short_layer_total,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [pooledCoefficient,(Finset.mem_powersetCard.mp ht).2]
  split <;> simp

def pooledBank (N : ℕ) := (Finset.Icc 2 N).filter Nat.Prime

def pooledHits (X : Finset ℕ) (t : Finset ℕ) : Finset ℕ :=
  X.filter fun x => (∏ p ∈ t, p) ∣ x

theorem pooled_grid_price {N x : ℕ} (J : ℕ) (hl : N*N < x) :
    (∑ t ∈ (pooledBank N).powerset,
      if (∏ p ∈ t, p) ∣ x then pooledCoefficient N J t else 0) =
    fullShadowLow (sharpFrontierSources N x) N - pooledFee N J (sharpFrontierSources N x) := by
  rw [← Finset.sum_filter,← pooled_subset_price]
  suffices he : ((pooledBank N).powerset.filter fun t => (∏ p ∈ t, p) ∣ x) =
      (sharpFrontierSources N x).powerset by rw [he]
  ext t
  rw [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powerset]
  constructor
  · rintro ⟨ht,hd⟩ p hp
    obtain ⟨hb,hp'⟩ := Finset.mem_filter.mp (ht hp)
    have hn := (Finset.mem_Icc.mp hb).2
    exact Finset.mem_filter.mpr ⟨hb,hp',(Finset.dvd_prod_of_mem id hp).trans hd,
      (Nat.mul_le_mul hn hn).trans hl.le⟩
  · intro ht
    have h1 : t ⊆ pooledBank N := by
      intro p hp
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp (ht hp)
      exact Finset.mem_filter.mpr ⟨ha,hb.1⟩
    have h2 : t ⊆ x.primeFactors := by
      intro p hp
      have ha := (Finset.mem_filter.mp (ht hp)).2
      exact (Nat.mem_primeFactors_of_ne_zero (Nat.zero_lt_of_lt hl).ne').mpr ⟨ha.1,ha.2.1⟩
    exact ⟨h1,(Finset.prod_dvd_prod_of_subset t x.primeFactors id h2).trans
      (Nat.prod_primeFactors_dvd x)⟩

/-- On every clipped carrier the two ranks share a single bank sum.
The correction reads only physically struck addresses. -/
theorem pooled_frame_floor {N J : ℕ} (X : Finset ℕ)
    (hn : 1 ≤ N) (hj : 3 ≤ J) (hJ : Odd J)
    (hx : ∀ x ∈ X, N*N < x ∧ x < (N+1)*(N+1)) :
    (∑ t ∈ (pooledBank N).powerset, pooledCoefficient N J t *
        ((pooledHits X t).card:ℚ)) -
      (∑ x ∈ X, earlyCorrection N J x (sharpFrontierSources N x)) ≤
    ((X.filter Nat.Prime).card:ℚ) := by
  have hcnt (t : Finset ℕ) :
      pooledCoefficient N J t * ((pooledHits X t).card:ℚ) =
      ∑ x ∈ X, if (∏ p ∈ t, p) ∣ x then pooledCoefficient N J t else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,pooledHits]
  have hpr : ((X.filter Nat.Prime).card:ℚ) =
      ∑ x ∈ X, if x.Prime then (1:ℚ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hcnt]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib,hpr]
  refine Finset.sum_le_sum fun x h => ?_
  rw [pooled_grid_price J (hx x h).1]
  exact pooled_physical_floor hn (hx x h).1 (hx x h).2 hj hJ

/-- If d clears the head, the entire factor ray is read on its quotient.
This includes equality at the upper endpoint. -/
theorem pooled_head_endpoints (A B d : ℕ) (P : Finset ℕ)
    (hd : 0 < d) (hp : ∀ p ∈ P, p.Prime) (hclear : ∀ p ∈ P, ¬p ∣ d) :
    (((Finset.Ioc A B).filter fun x => (∀ p ∈ P, ¬p ∣ x) ∧ d ∣ x)).card =
      (((Finset.Ioc (A/d) (B/d)).filter fun u => ∀ p ∈ P, ¬p ∣ u)).card := by
  symm
  refine Finset.card_bij (fun u _ => d*u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hu
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,?_,dvd_mul_right d u⟩
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp ha
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hb
    · exact fun p hm h => ((hp p hm).dvd_mul.mp h).elim (hclear p hm) (hv p hm)
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  · intro x hx
    obtain ⟨hx,hc,u,rfl⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hx
    refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm])
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
    · exact fun p h he => hc p h (dvd_mul_of_dvd_right he d)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
