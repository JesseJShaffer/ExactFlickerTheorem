module

public import QuintetEdgeLoss

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The three least labels set a strict modulus limit, even at a shell
endpoint. The extra read of a fourth label has a different size. -/
theorem triple_source_frontier {a b c N : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : a*b*c*((c+1)*(c+1)) < (N+1)*(N+1)) :
    (a*b*c)^5 < N^6 := by
  let D := a*b*c
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd : 0 < D := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hd' : D < c^3 := by
    rw [pow_succ,sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt (hab.trans hbc) hbc) hc
  have hdc : D*(c*c) < N*N := by
    change D*((c+1)*(c+1)) < (N+1)*(N+1) at h
    by_contra! hge
    have hk : N ≤ D*c := by
      have ht : D ≤ D*D := Nat.le_mul_of_pos_right D hd
      by_contra! hn
      have bad := Nat.mul_lt_mul_of_lt_of_lt hn hn
      nlinarith only [Nat.mul_le_mul_right (c*c) ht,bad,hge]
    nlinarith only [h,hge,hk,hd]
  calc
    D^5 = D^3*(D*D) := by ring
    _ < D^3*(c^3*c^3) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_lt_of_lt hd' hd') (pow_pos hd _)
    _ = (D*(c*c))^3 := by ring
    _ ≤ (N*N)^3 := Nat.pow_le_pow_left hdc.le _
    _ = N^6 := by ring

/-- A single integer divisor inside the short cofactor forces both
remaining labels prime. Neither label needs a primality input. -/
theorem cubic_head_forces_two_primes {N z c d e : ℕ}
    (hz : N < (z+1)^3) (hzc : z < c) (hcd : c < d) (hde : d < e)
    (hN : d*e ≤ N) (hc : ∀ p : ℕ, p.Prime → p ∣ d*e → z < p) :
    d.Prime ∧ e.Prime := by
  have cut {j k : ℕ} (hj : c < j) (hk : c < k) (hx : j*k = d*e) : j.Prime := by
    have hj1 : 1 < j := lt_of_le_of_lt (Nat.zero_lt_of_lt hzc) hj
    by_contra h
    have hp := Nat.minFac_prime hj1.ne'
    have hm := hc _ hp ((Nat.minFac_dvd _).trans (hx ▸ dvd_mul_right _ _))
    have hs := (Nat.pow_le_pow_left (Nat.succ_le_of_lt hm) 2).trans
      (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hj1) h)
    apply hz.not_ge
    rw [pow_succ]
    exact (Nat.mul_le_mul hs (Nat.succ_le_of_lt (hzc.trans hk))).trans (hx.trans_le hN)
  exact ⟨cut hcd (hcd.trans hde) rfl,cut (hcd.trans hde) hcd (mul_comm _ _)⟩

private theorem ordered_support {N x a b c d e : ℕ}
    (hl : N*N < x) (h : x = a*b*c*(d*e))
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) (pe : e.Prime)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (he : e ≤ N) :
    sharpFrontierSources N x = {a,b,c,d,e} := by
  have he' : sharpFrontierSources N x = x.primeFactors.filter (fun p => p ≤ N) :=
    (full_fold_proper_support (Nat.zero_lt_of_lt hl) hl.le).symm
  rw [he']
  ext p
  simp only [Finset.mem_filter,Nat.mem_primeFactors,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hp,hd,_⟩,_⟩
    rw [h] at hd
    simp only [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp pa,Nat.prime_dvd_prime_iff_eq hp pb,
      Nat.prime_dvd_prime_iff_eq hp pc,Nat.prime_dvd_prime_iff_eq hp pd,
      Nat.prime_dvd_prime_iff_eq hp pe,or_assoc] at hd
    exact hd
  · intro hm
    have hn := (Nat.zero_lt_of_lt hl).ne'
    rw [h] at hn ⊢
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · exact ⟨⟨pa,by simp [pa.dvd_mul],hn⟩,by linarith⟩
    · exact ⟨⟨pb,by simp [pb.dvd_mul],hn⟩,by linarith⟩
    · exact ⟨⟨pc,by simp [pc.dvd_mul],hn⟩,by linarith⟩
    · exact ⟨⟨pd,by simp [pd.dvd_mul],hn⟩,by linarith⟩
    · exact ⟨⟨pe,by simp [pe.dvd_mul],hn⟩,he⟩


/-- The last source necessarily takes the lifted modulus past the
three-source frontier. A short first modulus does not price this read. -/
theorem fourth_source_past_frontier {N z a b c d : ℕ}
    (hz : N < (z+1)^3) (ha : z < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    N^6 < (a*b*c*d)^5 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt ha)
    (Nat.succ_le_of_lt hb)) (Nat.succ_le_of_lt hc)) (Nat.succ_le_of_lt (hc.trans hcd))
  calc
    N^6 < ((z+1)^3)^6 := Nat.pow_lt_pow_left hz (by norm_num)
    _ = (z+1)^18 := by ring
    _ ≤ (z+1)^20 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
    _ = ((z+1)*(z+1)*(z+1)*(z+1))^5 := by ring
    _ ≤ (a*b*c*d)^5 := Nat.pow_le_pow_left hh _

/-- The producer receives only three ordered source primes, an inverse
head test on the quotient, and a physical integer-divisor pulse.
It recovers a unit in the joint lower price. -/
theorem ordered_quotient_recovery {N z x a b c d u : ℕ}
    (hN : 1 ≤ N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hz : N < (z+1)^3) (ha : z < a)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (hab : a < b) (hbc : b < c)
    (hx : x = a*b*c*u) (hc : ∀ p : ℕ, p.Prime → p ∣ u → z < p)
    (hd : d ∣ u) (hcd : c < d) (hs : d*d < u) (hcut : a*u < c*d*d) :
    N < a*b*c ∧ u ≤ N ∧ (a*b*c)^5 < N^6 ∧ N^6 < (a*b*c*d)^5 ∧
    d.Prime ∧ (u/d).Prime ∧ sharpFrontierSources N x = {a,b,c,d,u/d} ∧
    fullShadowLow (sharpFrontierSources N x) N = 6 ∧
    jointPairPrice N z x (sharpFrontierSources N x) + 1 = 0 := by
  have hK : N < a*b*c := by
    apply hz.trans_le
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul ha (ha.trans hab)) (ha.trans (hab.trans hbc))
  have hnu : u ≤ N := by
    by_contra! h
    exact hu.not_ge ((Nat.mul_le_mul hK h).trans_eq hx.symm)
  let e := u/d
  have hdeq : u = d*e := (Nat.mul_div_cancel' hd).symm
  have he : d < e := lt_of_mul_lt_mul_left (hs.trans_eq hdeq) (Nat.zero_le _)
  have hsmall : a*e < c*d := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
    rw [show a*e*d = a*(d*e) by ring,← hdeq]
    exact hcut
  have hsize : d*e ≤ N := hdeq.symm.trans_le hnu
  have hclear : ∀ p : ℕ, p.Prime → p ∣ d*e → z < p :=
    fun p hp hm => hc p hp (hdeq ▸ hm)
  obtain ⟨pd,pe⟩ := cubic_head_forces_two_primes hz (ha.trans (hab.trans hbc))
    hcd he hsize hclear
  have hsup := ordered_support hl (hx.trans (congrArg (fun v => a*b*c*v) hdeq))
    pa pb pc pd pe hab hbc hcd he ((Nat.le_mul_of_pos_left _ pd.pos).trans hsize)
  have hfront := triple_source_frontier pa.pos hab hbc
    ((Nat.mul_le_mul_left (a*b*c) (Nat.mul_le_mul hcd (hcd.trans he))).trans_lt
      (hdeq.symm ▸ hx.symm.trans_lt hu))
  obtain ⟨hf,hg,_⟩ := quintet_edge_loss hN hl hu hz ha hab hbc hcd he hsup
  refine ⟨hK,hnu,hfront,fourth_source_past_frontier hz ha hab hbc hcd,pd,pe,hsup,hf,?_⟩
  rw [hg,ite_eq_left hsmall]
  norm_num


/-- Construct the mask from the three generating primes and a clipped
integer quotient. The test is Boolean at the physical address. -/
def quotientRecoveryHit (N z x : ℕ) : Prop :=
  ∃ a ∈ Finset.Icc (z+1) N, ∃ b ∈ Finset.Icc (a+1) N, ∃ c ∈ Finset.Icc (b+1) N,
    a.Prime ∧ b.Prime ∧ c.Prime ∧
    ∃ u ∈ Finset.Icc 1 N, x = a*b*c*u ∧
      (∀ p ∈ Finset.Icc 2 z, p.Prime → ¬ p ∣ u) ∧
      ∃ d ∈ Finset.Icc (c+1) u, d ∣ u ∧ d*d < u ∧ a*u < c*d*d

abbrev quotientRecoveryDecidable (N z x : ℕ) : Decidable (quotientRecoveryHit N z x) := by
  unfold quotientRecoveryHit
  infer_instance

attribute [local instance] quotientRecoveryDecidable

def recoveredPairPrice (N z x : ℕ) (S : Finset ℕ) : ℤ :=
  jointPairPrice N z x S + if quotientRecoveryHit N z x then 1 else 0

theorem recovery_hit_balance {N z x : ℕ} (hN : 1 ≤ N) (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (hz : N < (z+1)^3) (h : quotientRecoveryHit N z x) :
    fullShadowLow (sharpFrontierSources N x) N = 6 ∧
    jointPairPrice N z x (sharpFrontierSources N x) + 1 = 0 := by
  obtain ⟨a,ha,b,hb,c,hc,pa,pb,pc,u,_,hx,hclear,d,hd,hv,hs,hcut⟩ := h
  have hhead : ∀ p : ℕ, p.Prime → p ∣ u → z < p := by
    intro p hp hm
    by_contra! hle
    exact hclear p (Finset.mem_Icc.mpr ⟨hp.two_le,hle⟩) hp hm
  obtain ⟨_,_,_,_,_,_,_,hf,hg⟩ := ordered_quotient_recovery hN hl hu hz
    (Finset.mem_Icc.mp ha).1 pa pb pc (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hc).1
    hx hhead hv (Finset.mem_Icc.mp hd).1 hs hcut
  exact ⟨hf,hg⟩

theorem recovered_quintet_zero {N z x a b c d e : ℕ}
    (hn : 2 ≤ N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hz : N < (z+1)^3) (ha : z < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e)
    (hs : sharpFrontierSources N x = {a,b,c,d,e}) :
    recoveredPairPrice N z x (sharpFrontierSources N x) = 0 := by
  have hN : 1 ≤ N := by linarith
  obtain ⟨_,hg,hx⟩ := quintet_edge_loss hN hl hu hz ha hab hbc hcd hde hs
  unfold recoveredPairPrice
  split
  next h => exact (recovery_hit_balance hN hl hu hz h).2
  next h =>
    rw [hg,add_zero]
    apply ite_eq_right
    intro hlt
    apply h
    have hp : ∀ p ∈ ({a,b,c,d,e} : Finset ℕ), p.Prime ∧ p ≤ N := by
      intro p hm
      rw [← hs] at hm
      exact ⟨(Finset.mem_filter.mp hm).2.1,(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩
    obtain ⟨pa,han⟩ := hp a (by simp)
    obtain ⟨pb,hbn⟩ := hp b (by simp)
    obtain ⟨pc,hcn⟩ := hp c (by simp)
    have pd := (hp d (by simp)).1
    have pe := (hp e (by simp)).1
    have hK : N < a*b*c := by
      apply hz.trans_le
      rw [pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ha (ha.trans hab)) (ha.trans (hab.trans hbc))
    have hax : x = a*b*c*(d*e) := by rw [hx]; ac_rfl
    have hnu : d*e ≤ N := by
      by_contra! he
      exact hu.not_ge ((Nat.mul_le_mul hK he).trans_eq hax.symm)
    have hsd : z < d := ((ha.trans hab).trans hbc).trans hcd
    refine ⟨a,Finset.mem_Icc.mpr ⟨ha,han⟩,b,Finset.mem_Icc.mpr ⟨hab,hbn⟩,
      c,Finset.mem_Icc.mpr ⟨hbc,hcn⟩,pa,pb,pc,d*e,
      Finset.mem_Icc.mpr ⟨Nat.mul_pos pd.pos pe.pos,hnu⟩,hax,?_,
      d,Finset.mem_Icc.mpr ⟨hcd,Nat.le_mul_of_pos_right d pe.pos⟩,
      dvd_mul_right _ _,Nat.mul_lt_mul_of_pos_left hde pd.pos,?_⟩
    · intro p hmem prime hdiv
      have hm := (Finset.mem_Icc.mp hmem).2
      rcases prime.dvd_mul.mp hdiv with hd|he
      · exact hsd.not_ge (((Nat.prime_dvd_prime_iff_eq prime pd).mp hd).symm.trans_le hm)
      · exact (hsd.trans hde).not_ge
          (((Nat.prime_dvd_prime_iff_eq prime pe).mp he).symm.trans_le hm)
    · rw [show a*(d*e)=a*e*d by ring]
      exact Nat.mul_lt_mul_of_pos_right hlt pd.pos

theorem recovered_pair_prime_floor {N z x : ℕ} (hn : 2 ≤ N) (h2 : 2 ≤ z)
    (hz : N < (z+1)^3) (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    recoveredPairPrice N z x (sharpFrontierSources N x) ≤ if x.Prime then 1 else 0 := by
  unfold recoveredPairPrice
  split
  next h =>
    rw [(recovery_hit_balance (by linarith : 1 ≤ N) hl hu hz h).2]
    split <;> norm_num
  next => simpa only [add_zero] using joint_pair_prime_floor hn h2 hl hu

open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

def recoveredWaveScore (N z n t : ℕ) : ℤ :=
  ∑ r ∈ (generatedStage n).rawUnitCoset, recoveredPairPrice N z
    (nativeFullFlickerRead n t r).physical (cubicWaveMarks n t r)

theorem recovered_native_wave {N n t z : ℕ}
    (hn : 2 ≤ N) (h2 : 2 ≤ z) (hz : N < (z+1)^3) (ht : 1 ≤ t)
    (hL : N*N < t*(generatedStage n).primorial)
    (hU : (t+1)*(generatedStage n).primorial ≤ (N+1)*(N+1)) :
    recoveredWaveScore N z n t ≤ ((nativePAWaveLanes n t).card : ℤ) := by
  rw [recoveredWaveScore,native_pa_lanes_eq_prime_filter n t ht]
  calc
    _ ≤ ∑ r ∈ (generatedStage n).rawUnitCoset,
        if Nat.Prime ((generatedStage n).primorial*t+r) then (1:ℤ) else 0 := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hraw := (generatedStage_invariant n).2.2.2.1
      have hW := (generatedStage_invariant n).2.2.1
      have hr' : r < (generatedStage n).primorial := by
        rw [hraw] at hr
        rw [hW]
        exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hl : N*N < (nativeFullFlickerRead n t r).physical := by
        simp only [nativeFullFlickerRead,mul_comm _ t]
        exact hL.trans_le (Nat.le_add_right _ _)
      have hu : (nativeFullFlickerRead n t r).physical < (N+1)*(N+1) := by
        simp only [nativeFullFlickerRead,mul_comm _ t]
        rw [add_mul,one_mul] at hU
        exact (Nat.add_lt_add_left hr' _).trans_le hU
      rw [cubic_wave_marks_eq hl hu]
      exact recovered_pair_prime_floor hn h2 hz hl hu
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]



/-- For the current width, the first aligned start strictly following
the square fits a run with total width W times the quotient N/W. -/
theorem contained_primorial_run {N W t : ℕ} (hw : 1 ≤ W) (hn : W ≤ N)
    (ht : t ∈ Finset.Ico (N*N/W+1) (N*N/W+1+N/W)) :
    1 ≤ t ∧ N*N < t*W ∧ (t+1)*W ≤ (N+1)*(N+1) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp ht
  have hstart : N*N < (N*N/W+1)*W := by
    rw [← Nat.div_lt_iff_lt_mul hw]
    exact Nat.lt_succ_self _
  refine ⟨(Nat.succ_pos _).trans_le hl,hstart.trans_le (Nat.mul_le_mul_right _ hl),?_⟩
  apply (Nat.mul_le_mul_right W (Nat.succ_le_of_lt hu)).trans
  rw [add_mul,add_mul,one_mul]
  nlinarith only [Nat.div_mul_le_self (N*N) W,Nat.div_mul_le_self N W,hn]

/-- A sum of integer prices over a contained run suffices. Each
candidate location includes a full generated wave, with phase zero. -/
theorem recovered_run_handoff {N z n : ℕ} (hn : 2 ≤ N) (h2 : 2 ≤ z)
    (hz : N < (z+1)^3) (hW : (generatedStage n).primorial ≤ N)
    (hpos : let W := (generatedStage n).primorial
            0 < ∑ t ∈ Finset.Ico (N*N/W+1) (N*N/W+1+N/W), recoveredWaveScore N z n t) :
    let W := (generatedStage n).primorial
    ∃ t ∈ Finset.Ico (N*N/W+1) (N*N/W+1+N/W),
      N*N < t*W ∧ (t+1)*W ≤ (N+1)*(N+1) ∧ (¬ waveIsDead W 0 t) ∧
      ∃ p : ℕ, Nat.Prime p ∧ N*N < p ∧ p < (N+1)*(N+1) := by
  let W := (generatedStage n).primorial
  let T := Finset.Ico (N*N/W+1) (N*N/W+1+N/W)
  have hwp : 2 ≤ W := by
    dsimp [W]
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  have hsome : ∃ t ∈ T, 0 < recoveredWaveScore N z n t := by
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos h)
  obtain ⟨t,ht,hh⟩ := hsome
  obtain ⟨htp,hL,hU⟩ := contained_primorial_run (by linarith : 1 ≤ W) hW ht
  have hp := hh.trans_le (recovered_native_wave hn h2 hz htp hL hU)
  have hne : (nativePAWaveLanes n t).Nonempty := Finset.card_pos.mp (by exact_mod_cast hp)
  have hw := native_pa_quota_makes_wave_live n t htp hne
  exact ⟨t,ht,hL,hU,hw,live_frame_to_legendre (by simpa using hL) (by simpa using hU) hw⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
