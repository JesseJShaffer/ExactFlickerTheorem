module

public import InsideRankProjection
public import ExactSpecies.PrimeEX.PrimeExDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions
  (linExp sqExp cbExp local_primeEx_reconstruct_and_exclusivity)

theorem inside_shadow_zero {S : Finset ℕ} {N : ℕ} (hs : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p) (hd : (∏ p ∈ S, p) ≤ N) :
    fullShadowLow S N = 0 := by
  refine Eq.trans ?_ (shadow_constant_zero hs 1)
  unfold fullShadowLow shadowDivisorWeight
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht := (Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powerset.mp ha)
    (f := fun p => p) (fun p h _ => hp p h)).trans hd
  simp only [ite_eq_left ht]

theorem inside_radical_zero {N x : ℕ} (hs : (sharpFrontierSources N x).Nonempty)
    (hd : (∏ p ∈ x.primeFactors, p) ≤ N) (hx : 0 < x) :
    fullShadowLow (sharpFrontierSources N x) N = 0 := by
  have sub : sharpFrontierSources N x ⊆ x.primeFactors := by
    intro p h
    have hp := (Finset.mem_filter.mp h).2
    exact (Nat.mem_primeFactors_of_ne_zero hx.ne').mpr ⟨hp.1,hp.2.1⟩
  exact inside_shadow_zero hs (fun p h => (Finset.mem_filter.mp h).2.1.pos)
    ((Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p h _ => (Nat.mem_primeFactors.mp h).1.pos)).trans hd)

theorem inside_excess_zero {N x : ℕ} (hs : (sharpFrontierSources N x).Nonempty)
    (hx : 0 < x) (hu : x < (N+1)*(N+1))
    (he : N < x / (∏ p ∈ x.primeFactors, p)) :
    fullShadowLow (sharpFrontierSources N x) N = 0 := by
  apply inside_radical_zero hs _ hx
  by_contra! ht
  exact hu.not_ge ((Nat.mul_le_mul ht he).trans (Nat.mul_div_le _ _))

/-- The cube register of a single large source suffices, even if the
other exponents and the multiplicity at this source are unknown. -/
theorem inside_cube_zero {N x p e : ℕ} (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hp : p.Prime) (hd : p^e ∣ x) (hc : cbExp e = 1) (hs : N < p*p) :
    fullShadowLow (sharpFrontierSources N x) N = 0 := by
  have hm := (local_primeEx_reconstruct_and_exclusivity e).1
  have hd3 : p*p*p ∣ x := by
    rw [← sq, ← pow_succ]
    exact (pow_dvd_pow p (show 3 ≤ e by linarith)).trans hd
  obtain ⟨a,ha⟩ := hd3
  have he : x = p*p*(p*a) := by rw [ha,mul_assoc (p*p)]
  have hx : 0 < x := Nat.zero_lt_of_lt hl
  have hz : p*a ≠ 0 := fun h => hx.ne' (by rw [he,h,mul_zero])
  have hb : p*a ≤ N := le_of_not_gt fun h =>
    hu.not_ge ((Nat.mul_le_mul hs h).trans_eq he.symm)
  have ha' : 0 < a := Nat.pos_of_ne_zero fun h => hz (by rw [h,mul_zero])
  have hpn := (Nat.le_mul_of_pos_right p ha').trans hb
  have hr : x.primeFactors ⊆ (p*a).primeFactors := by
    intro q h
    obtain ⟨hq,hqx,_⟩ := Nat.mem_primeFactors.mp h
    refine (Nat.mem_primeFactors_of_ne_zero hz).mpr ⟨hq,?_⟩
    rw [he] at hqx
    rcases hq.dvd_mul.mp hqx with h2|h2
    · exact dvd_mul_of_dvd_left ((hq.dvd_mul.mp h2).elim id id) a
    · exact h2
  have hm' : p ∈ sharpFrontierSources N x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hpn⟩,hp,?_,
      (Nat.mul_le_mul hpn hpn).trans hl.le⟩
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_right p p) _
  refine inside_radical_zero ⟨p,hm'⟩ ?_ hx
  exact (Finset.prod_le_prod_of_subset_of_one_le hr
    (fun q h _ => (Nat.mem_primeFactors.mp h).1.pos)).trans
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.prod_primeFactors_dvd _)).trans hb)

def placedInsideRead (N J x : ℕ) (S : Finset ℕ) : ℚ :=
  if (∏ p ∈ S, p) = x then insideRead N J S else 0

def repeatSkin (N x : ℕ) (S : Finset ℕ) : ℚ :=
  if (∏ p ∈ S, p) ≠ x ∧ N < ∏ p ∈ S, p then fullShadowLow S N else 0

theorem inside_early_exact (J : ℕ) {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    let S := sharpFrontierSources N x;
    -earlyCorrection N J x S = placedInsideRead N J x S - repeatSkin N x S := by
  intro S
  have hp : ∀ p ∈ S, 0 < p := fun _ h => (Finset.mem_filter.mp h).2.1.pos
  have hm : ∀ p ∈ S, p ≤ N := fun _ h => (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  unfold earlyCorrection placedInsideRead repeatSkin
  rcases S.eq_empty_or_nonempty with ht|ht
  · have hx : x ≠ 1 := by nlinarith
    simp [ht,Ne.symm hx, Nat.not_lt.mpr hn]
  by_cases he : (∏ p ∈ S, p) = x
  · have hb : 1 < S.card := by
      by_contra! ha
      have hz : S.card = 1 := le_antisymm ha (Finset.card_pos.mpr ht)
      obtain ⟨p,hp'⟩ := Finset.card_eq_one.mp hz
      have hh := hm p (hp'.symm ▸ Finset.mem_singleton_self p)
      rw [hp',Finset.prod_singleton] at he
      nlinarith
    rw [ite_eq_left he,inside_rank_projection J ht (hl.trans_eq he.symm) (he.trans_lt hu)]
    simp [he,ht,insideTarget,hb]
    split <;> simp
  · by_cases hle : (∏ p ∈ S, p) ≤ N
    · simp [he,ht,inside_shadow_zero ht hp hle]
    · simp [he,ht,lt_of_not_ge hle]

/-- Exact factor form of the pooled prime floor for any finite clip. -/
theorem inside_frame_floor {N J : ℕ} (X : Finset ℕ)
    (hn : 1 ≤ N) (hj : 3 ≤ J) (hJ : Odd J)
    (hx : ∀ x ∈ X, N*N < x ∧ x < (N+1)*(N+1)) :
    (∑ t ∈ (pooledBank N).powerset, pooledCoefficient N J t *
        ((pooledHits X t).card:ℚ)) +
      (∑ x ∈ X, placedInsideRead N J x (sharpFrontierSources N x)) -
      (∑ x ∈ X, repeatSkin N x (sharpFrontierSources N x)) ≤
    ((X.filter Nat.Prime).card:ℚ) := by
  have ht := pooled_frame_floor X hn hj hJ hx
  have hm := Finset.sum_congr (s₁ := X) rfl
    (fun x h => inside_early_exact J hn (hx x h).1 (hx x h).2)
  rw [Finset.sum_neg_distrib,Finset.sum_sub_distrib] at hm
  linarith only [ht,hm]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
