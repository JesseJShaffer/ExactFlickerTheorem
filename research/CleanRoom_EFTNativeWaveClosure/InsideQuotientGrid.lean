module

public import InsideFreeTerminal

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

def markedModulus (a c : Finset ℕ) := (∏ p ∈ a, p) * (∏ p ∈ c, p)

def markedFee (N J : ℕ) (a c : Finset ℕ) : ℚ :=
  if (∏ p ∈ a, p) ≤ N ∧ (∏ p ∈ c, p) ≤ N ∧ N < markedModulus a c
  then insideMask J a.card c.card else 0

private theorem marked_grid_support {a c : Finset ℕ} {x N : ℕ}
    (ha : a ∈ (pooledBank N).powerset) (hc : c ∈ (pooledBank N \ a).powerset)
    (hl : N*N < x) :
    markedModulus a c ∣ x ↔
      a ∈ (sharpFrontierSources N x).powerset ∧
      c ∈ (sharpFrontierSources N x \ a).powerset := by
  have ha' := Finset.mem_powerset.mp ha
  obtain ⟨hc',hd⟩ := Finset.subset_sdiff.mp (Finset.mem_powerset.mp hc)
  rw [Finset.mem_powerset,Finset.mem_powerset,Finset.subset_sdiff,and_iff_left hd,
    ← Finset.union_subset_iff,markedModulus,← Finset.prod_union hd.symm]
  constructor
  · intro he p hp
    obtain ⟨hm,hpr⟩ := Finset.mem_filter.mp ((Finset.union_subset ha' hc') hp)
    have hn := (Finset.mem_Icc.mp hm).2
    exact Finset.mem_filter.mpr ⟨hm,hpr,(Finset.dvd_prod_of_mem id hp).trans he,
      (Nat.mul_le_mul hn hn).trans hl.le⟩
  · intro he
    have hs : a ∪ c ⊆ x.primeFactors := by
      intro p hp
      have hm := (Finset.mem_filter.mp (he hp)).2
      exact (Nat.mem_primeFactors_of_ne_zero (Nat.zero_lt_of_lt hl).ne').mpr ⟨hm.1,hm.2.1⟩
    exact (Finset.prod_dvd_prod_of_subset (a ∪ c) x.primeFactors id hs).trans
      (Nat.prod_primeFactors_dvd x)

theorem free_grid_price (J : ℕ) {N x : ℕ} (hl : N*N < x) :
    (∑ a ∈ (pooledBank N).powerset, ∑ c ∈ (pooledBank N \ a).powerset,
      if markedModulus a c ∣ x then markedFee N J a c else 0) =
        freeRead N J (sharpFrontierSources N x) := by
  let S := sharpFrontierSources N x
  have hs : S ⊆ pooledBank N := by
    intro p hp
    obtain ⟨h,m⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h,m.1⟩
  have he (a : Finset ℕ) (ha : a ∈ (pooledBank N).powerset) :
      (∑ c ∈ (pooledBank N \ a).powerset,
        if markedModulus a c ∣ x then markedFee N J a c else 0) =
      if a ∈ S.powerset then ∑ c ∈ (S \ a).powerset, markedFee N J a c else 0 := by
    by_cases hm : a ∈ S.powerset
    · rw [ite_eq_left hm,← Finset.sum_filter]
      have hh : ((pooledBank N \ a).powerset.filter (fun c => markedModulus a c ∣ x)) =
          (S \ a).powerset := by
        ext c
        rw [Finset.mem_filter]
        constructor
        · exact fun h => ((marked_grid_support ha h.1 hl).mp h.2).2
        · intro hc
          have ht : c ∈ (pooledBank N \ a).powerset := by
            apply Finset.mem_powerset.mpr
            obtain ⟨h1,h2⟩ := Finset.subset_sdiff.mp (Finset.mem_powerset.mp hc)
            exact Finset.subset_sdiff.mpr ⟨h1.trans hs,h2⟩
          exact ⟨ht,(marked_grid_support ha ht hl).mpr ⟨hm,hc⟩⟩
      rw [hh]
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun c hc => ite_eq_right fun h =>
        hm ((marked_grid_support ha hc hl).mp h).1
  have ht : ((pooledBank N).powerset.filter (fun a => a ∈ S.powerset)) = S.powerset := by
    ext a
    rw [Finset.mem_filter,and_iff_right_of_imp]
    exact fun h => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp h).trans hs)
  rw [Finset.sum_congr rfl he,← Finset.sum_filter,ht]
  rfl

def markedHits (X : Finset ℕ) (a c : Finset ℕ) : Finset ℕ :=
  X.filter fun x => markedModulus a c ∣ x

theorem marked_third_interval {N : ℕ} {a c : Finset ℕ} (A B : ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hl : N < markedModulus a c)
    (hu : B < (N+1)*(N+1)) (hc : ∀ p ∈ P, ¬ p ∣ markedModulus a c) :
    let m := markedModulus a c
    (markedHits ((Finset.Ioc A B).filter fun x => ∀ p ∈ P, ¬ p ∣ x) a c).card =
      (((Finset.Ioc (A/m) (B/m)).filter fun b => ∀ p ∈ P, ¬ p ∣ b)).card ∧
      B/m ≤ N := by
  intro m
  have hm : 0 < m := Nat.zero_lt_of_lt hl
  constructor
  · rw [markedHits, Finset.filter_filter]
    exact pooled_head_endpoints A B m P hm hp hc
  · by_contra! he
    exact hu.not_ge ((Nat.mul_le_mul hl he).trans (Nat.mul_div_le B m))

/-- Prime floor with the entire marked contribution evaluated as
unrestricted cofactor intervals. Both price tables depend on the bank. -/
theorem free_grid_floor {N J : ℕ} (X : Finset ℕ)
    (hn : 1 ≤ N) (hj : 3 ≤ J) (hJ : Odd J)
    (hx : ∀ x ∈ X, N*N < x ∧ x < (N+1)*(N+1)) :
    (∑ t ∈ (pooledBank N).powerset, pooledCoefficient N J t *
        ((pooledHits X t).card:ℚ)) +
      (∑ a ∈ (pooledBank N).powerset, ∑ c ∈ (pooledBank N \ a).powerset,
        markedFee N J a c * ((markedHits X a c).card:ℚ)) -
      (∑ x ∈ X, freeRepeat N J x (sharpFrontierSources N x)) ≤
    ((X.filter Nat.Prime).card:ℚ) := by
  have ht := pooled_frame_floor X hn hj hJ hx
  have hm := Finset.sum_congr (s₁ := X) rfl
    (fun x h => free_early_exact J hn (hx x h).1 (hx x h).2)
  rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib] at hm
  have hv (a c : Finset ℕ) :
      markedFee N J a c * ((markedHits X a c).card:ℚ) =
      ∑ x ∈ X, if markedModulus a c ∣ x then markedFee N J a c else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,markedHits]
  have hg := Finset.sum_congr (s₁ := X) rfl (fun x h => free_grid_price J (hx x h).1)
  have hi (a : Finset ℕ) :
      (∑ c ∈ (pooledBank N \ a).powerset, markedFee N J a c * ((markedHits X a c).card:ℚ)) =
      ∑ x ∈ X, ∑ c ∈ (pooledBank N \ a).powerset,
        if markedModulus a c ∣ x then markedFee N J a c else 0 := by
    simp_rw [hv]
    rw [Finset.sum_comm]
  simp_rw [hi]
  rw [Finset.sum_comm (s := (pooledBank N).powerset) (t := X),hg]
  linarith only [ht,hm]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
