module

public import FifthFrontierWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion

@[expose] public section

/-- The second test depends only on the shell and the two source labels. -/
def upperPartnerSources (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun a => ∃ b ∈ S, a < b ∧ N*N < a*b*b)

def pairedFrontierScore (N z x : ℕ) : ℚ :=
  let S := sharpFrontierSources N x
  fifthFrontierScore N z x +
    if ∀ p ∈ S, z < p then ((upperPartnerSources N S).card : ℚ) else 0

private theorem sharp_label {N x p : ℕ} (h : p ∈ sharpFrontierSources N x) :
    p.Prime ∧ p ∣ x ∧ p ≤ N :=
  ⟨(Finset.mem_filter.mp h).2.1,(Finset.mem_filter.mp h).2.2.1,
    (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2⟩

private theorem head_excludes {N z x p : ℕ} (hL : N*N < x)
    (hz : z ≤ N) (hclear : ∀ a ∈ sharpFrontierSources N x, z < a)
    (hp : p.Prime) (hd : p ∣ x) : z < p := by
  by_contra! h
  have hle := h.trans hz
  exact h.not_gt (hclear p (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hle⟩,hp,hd,(Nat.mul_le_mul hle hle).trans hL.le⟩))

/-- The exact quadratic threshold puts the residual on or below the
larger prime. The excluded adjacent cofactor would force a factor two. -/
theorem upper_pair_square_cut {N x a b v : ℕ} (he : ¬ 2 ∣ x)
    (hx : x=a*b*v) (hb : b ≤ N) (hu : x < (N+1)*(N+1))
    (hh : N*N < a*b*b) : N < a*b ∧ v ≤ b := by
  have hlong : N < a*b := lt_of_not_ge fun h => hh.not_ge (Nat.mul_le_mul h hb)
  refine ⟨hlong,?_⟩
  by_contra! hv
  have hn : v ≠ b+1 := by
    rintro rfl
    apply he
    rcases Nat.even_or_odd b with h|h
    · exact (even_iff_two_dvd.mp h).trans (hx ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · obtain ⟨c,hc⟩ := h
      rw [hx]
      exact dvd_mul_of_dvd_right (show 2 ∣ b+1 from ⟨c+1,by linarith⟩) _
  have hw : b+2 ≤ v := by
    rcases (Nat.succ_le_of_lt hv).eq_or_lt with h|h
    · exact (hn h.symm).elim
    · exact h
  have hg := Nat.mul_le_mul_left (a*b) hw
  nlinarith

/-- An upper pair at the fifth cutoff exposes a third prime, with
multiplicity allowed. The larger source is forced to be the greatest. -/
theorem upper_pair_prime_quotient {N x z a b : ℕ}
    (hL : N*N < x) (hU : x < (N+1)*(N+1))
    (h2 : 2 ≤ z) (hz : z ≤ N) (h5 : x < (z+1)^5)
    (hclear : ∀ p ∈ sharpFrontierSources N x, z < p)
    (ha : a ∈ sharpFrontierSources N x) (hb : b ∈ sharpFrontierSources N x)
    (hab : a < b) (hh : N*N < a*b*b) :
    ∃ v : ℕ, v.Prime ∧ x = a*b*v ∧ v ≤ b ∧ v < (z+1)^2 := by
  obtain ⟨ha',had,haN⟩ := sharp_label ha
  obtain ⟨hb',hbd,hbN⟩ := sharp_label hb
  have hcop := (Nat.coprime_primes ha' hb').mpr hab.ne
  obtain ⟨v,hv⟩ := hcop.mul_dvd_of_dvd_of_dvd had hbd
  have hodd : ¬ 2 ∣ x := fun h =>
    h2.not_gt (head_excludes hL hz hclear Nat.prime_two h)
  have hle := (upper_pair_square_cut hodd hv hbN hU hh).2
  have h1 : 1 < v := by
    by_contra! h
    have hj := Nat.mul_le_mul (Nat.mul_le_mul haN hbN) h
    rw [mul_one,← hv] at hj
    exact hL.not_ge hj
  have hsmall : v < (z+1)^2 := by
    by_contra! h
    have hw := Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt (hclear a ha))
      (h.trans hle)) h
    rw [← hv,Nat.succ_eq_add_one] at hw
    exact h5.not_ge (by convert hw using 1; ring)
  refine ⟨v,?_,hv,hle,hsmall⟩
  by_contra hn
  have hdiv : v ∣ x := hv.symm ▸ dvd_mul_left _ _
  have hmin := head_excludes hL hz hclear (Nat.minFac_prime h1.ne')
    ((Nat.minFac_dvd _).trans hdiv)
  exact hsmall.not_ge ((Nat.pow_le_pow_left hmin 2).trans
    (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt h1) hn))

private theorem upper_triplet_data {N x a b v : ℕ}
    (hL : N*N < x) (ha : a ∈ sharpFrontierSources N x)
    (hb : b ∈ sharpFrontierSources N x) (hab : a < b)
    (hp : v.Prime) (hx : x = a*b*v) (hv : v ≤ b) :
    (∀ s ∈ sharpFrontierSources N x, s ≤ b) ∧
    shortQuintetPairs (sharpFrontierSources N x) N = ∅ ∧
    upperPartnerSources N (sharpFrontierSources N x) = (sharpFrontierSources N x).erase b := by
  have hlo := hL.trans_eq hx
  have hbn := (sharp_label hb).2.2
  have hclass : ∀ s ∈ sharpFrontierSources N x, s = a ∨ s = b ∨ s = v := by
    intro s hs
    obtain ⟨hs',hd,_⟩ := sharp_label hs
    rw [hx] at hd
    rcases hs'.dvd_mul.mp hd with h|h
    · rcases hs'.dvd_mul.mp h with h'|h'
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs' (sharp_label ha).1).mp h')
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hs' (sharp_label hb).1).mp h'))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hs' hp).mp h))
  have hmax : ∀ s ∈ sharpFrontierSources N x, s ≤ b := by
    intro s hs
    rcases hclass s hs with h|h|h <;> rw [h]
    exact hab.le
    exact hv
  have h1 : N < a*v := by
    by_contra! h
    exact hlo.not_ge (by rw [mul_right_comm]; exact Nat.mul_le_mul h hbn)
  have h2 : N < a*b := h1.trans_le (Nat.mul_le_mul_left a hv)
  have h3 : N < b*v := h1.trans_le (Nat.mul_le_mul_right v hab.le)
  refine ⟨hmax,Finset.eq_empty_of_forall_notMem ?_,?_⟩
  · intro t ht
    obtain ⟨ht',hle⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht'
    obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.prod_pair hne] at hle
    have hi := hclass i (hs (by simp))
    have hj := hclass j (hs (by simp))
    rcases hi with h|h|h <;> rcases hj with k|k|k <;> rw [h,k] at hle hne
    all_goals first | exact hne rfl | exact h1.not_ge hle | exact h2.not_ge hle |
      exact h3.not_ge hle | (rw [mul_comm] at hle; first | exact h1.not_ge hle | exact h2.not_ge hle | exact h3.not_ge hle)
  · ext s
    rw [upperPartnerSources,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hs,j,hj,hlt,_⟩
      exact ⟨(hlt.trans_le (hmax j hj)).ne,hs⟩
    · rintro ⟨hne,hs⟩
      refine ⟨hs,b,hb,lt_of_le_of_ne (hmax s hs) hne,?_⟩
      rcases hclass s hs with h|h|h
      · rw [h]; exact hlo.trans_le (Nat.mul_le_mul_left _ hv)
      · exact (hne h).elim
      · rw [h]
        apply hlo.trans_le
        rw [show a*b*v=v*b*a by ring]
        exact Nat.mul_le_mul_left _ hab.le

theorem upper_pair_unique_greatest {N x z a b : ℕ}
    (hL : N*N < x) (hU : x < (N+1)*(N+1))
    (h2 : 2 ≤ z) (hz : z ≤ N) (h5 : x < (z+1)^5)
    (hclear : ∀ p ∈ sharpFrontierSources N x, z < p)
    (ha : a ∈ sharpFrontierSources N x) (hb : b ∈ sharpFrontierSources N x)
    (hab : a < b) (hh : N*N < a*b*b) :
    (∀ p ∈ sharpFrontierSources N x, p ≤ b) ∧
    shortQuintetPairs (sharpFrontierSources N x) N = ∅ ∧
    upperPartnerSources N (sharpFrontierSources N x) = (sharpFrontierSources N x).erase b := by
  obtain ⟨v,hv,hx,hle,_⟩ := upper_pair_prime_quotient hL hU h2 hz h5 hclear ha hb hab hh
  exact upper_triplet_data hL ha hb hab hv hx hle

/-- The entire upper pair contribution is safe. This includes the case
where the large prime or the small prime has multiplicity two. -/
theorem paired_frontier_lower {N z x : ℕ} (hL : N*N < x) (hU : x < (N+1)*(N+1))
    (h2 : 2 ≤ z) (hz : z ≤ N) (h5 : x < (z+1)^5) :
    pairedFrontierScore N z x ≤ if x.Prime then 1 else 0 := by
  have hbase := fifth_frontier_prime_lower (by linarith : 1 ≤ N) hL hU hz h5
  unfold pairedFrontierScore
  dsimp only
  split
  next hc =>
    rcases (upperPartnerSources N (sharpFrontierSources N x)).eq_empty_or_nonempty with h|h
    · simpa [h] using hbase
    obtain ⟨a,ha⟩ := h
    obtain ⟨ha',b,hb,hab,hh⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,hs,he⟩ := upper_pair_unique_greatest hL hU h2 hz h5 hc ha' hb hab hh
    unfold fifthFrontierScore
    dsimp only
    rw [ite_eq_left hc,hs,he,Finset.card_empty,Finset.card_erase_of_mem hb,
      Nat.cast_sub (Finset.card_pos.mpr ⟨b,hb⟩)]
    split <;> push_cast <;> linarith
  next => simpa using hbase

theorem paired_frontier_clip {N z : ℕ} (h2 : 2 ≤ z) (hz : z ≤ N)
    (h5 : N*(N+2) < (z+1)^5) (I : Finset ℕ)
    (hi : ∀ x ∈ I, N*N < x ∧ x < (N+1)*(N+1)) :
    ∑ x ∈ I, pairedFrontierScore N z x ≤ ((I.filter Nat.Prime).card : ℚ) := by
  calc
    _ ≤ ∑ x ∈ I, if x.Prime then (1 : ℚ) else 0 := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hl,hu⟩ := hi x hx
      exact paired_frontier_lower hl hu h2 hz ((show x ≤ N*(N+2) by nlinarith).trans_lt h5)
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Prices use the actual generated ruler and full-address Flicker. -/
theorem paired_frontier_native_wave {N z n t : ℕ} (h2 : 2 ≤ z) (hz : z ≤ N)
    (h5 : N*(N+2) < (z+1)^5) (ht : 1 ≤ t)
    (hi : ∀ r ∈ (generatedStage n).rawUnitCoset,
      N*N < (generatedStage n).primorial*t+r ∧
      (generatedStage n).primorial*t+r < (N+1)*(N+1)) :
    ∑ r ∈ (generatedStage n).rawUnitCoset,
      pairedFrontierScore N z (nativeFullFlickerRead n t r).physical ≤
      ((nativePAWaveLanes n t).card : ℚ) := by
  rw [native_pa_lanes_eq_prime_filter n t ht]
  calc
    _ ≤ ∑ r ∈ (generatedStage n).rawUnitCoset, if Nat.Prime
        ((generatedStage n).primorial*t+r) then (1 : ℚ) else 0 := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hl,hu⟩ := hi r hr
      exact paired_frontier_lower hl hu h2 hz
        ((show (generatedStage n).primorial*t+r ≤ N*(N+2) by nlinarith).trans_lt h5)
    _ = _ := by rw [← Finset.sum_filter]; simp

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
