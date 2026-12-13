module

public import FoldedPortHorizon

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

/-- A single power comparison bounds both prefix endpoints, even with
multiplicities. In particular j = 4 leaves room for only pairs on a loss. -/
theorem folded_complement_rank {j A x q m : ℕ}
    (ha : x^(j+1) ≤ A^(2*j+1)) (hl : A < q*m) (hh : A*m < x) :
    m < q^j := by
  by_contra! hg
  have h1 := Nat.pow_le_pow_left hl.le j
  rw [mul_pow] at h1
  have h2 : A^j ≤ m^(j+1) := by
    rw [pow_succ']
    exact h1.trans (Nat.mul_le_mul_right _ hg)
  have h3 := Nat.pow_lt_pow_left hh (Nat.succ_ne_zero j)
  rw [mul_pow] at h3
  have h4 := (Nat.mul_le_mul_left (A^(j+1)) h2).trans_lt h3
  rw [← pow_add,show j+1+j = 2*j+1 by ring] at h4
  exact ha.not_gt h4

theorem folded_both_endpoints {j A x q m b : ℕ}
    (ha : x^(j+1) ≤ A^(2*j+1)) (he : q*m*b = x)
    (hm : A < q*m) (hb : A < q*b) :
    m < q^j ∧ b < q^j := by
  have hm' := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hm)
  have hb' := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hb)
  exact ⟨folded_complement_rank ha hm ((Nat.mul_lt_mul_of_pos_right hb hm').trans_eq
    ((mul_right_comm q b m).trans he)),
    folded_complement_rank ha hb ((Nat.mul_lt_mul_of_pos_right hm hb').trans_eq he)⟩

/-- Test the earliest possible owner of the cofactor by inverse pulses alone. -/
def collarClear (A m u : ℕ) : Prop :=
  ∀ p ∈ pooledBank (A/m), bPulse p u 0 ≠ 1

instance collarClearTest (A m u : ℕ) : Decidable (collarClear A m u) := by
  unfold collarClear
  infer_instance

def pairCollar (A x : ℕ) (t : Finset ℕ) : Prop :=
  let m := ∏ p ∈ t,p
  t.card = 2 ∧ A < m*m.minFac ∧ A*m < x ∧ collarClear A m (x/m)

instance pairCollarTest (A x : ℕ) (t : Finset ℕ) : Decidable (pairCollar A x t) := by
  unfold pairCollar
  infer_instance

/-- Divisors used by the inverse pulse row stay inside the shortened stride. -/
theorem collar_prime_stride {A m p : ℕ} (h : p ∈ pooledBank (A/m)) :
    p*m ≤ A :=
  (Nat.mul_le_mul_right m (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2).trans
    (Nat.div_mul_le_self _ _)

theorem folded_short_support {N x A : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (ha : x^5 ≤ A^9) {t : Finset ℕ}
    (ht : t ∈ (sharpFrontierSources N x).powerset)
    (hs : A < foldedStride x t) (h : 0 < portPrice N x t) :
    pairCollar A x t ∧ portPrice N x t = 1 := by
  let m := ∏ p ∈ t,p
  have hcap := port_cap_dominates N x 3 t
  obtain ⟨hd,hnd,hm,hq,hbig,hcost⟩ := port_debit_shape hn hl hu ht (h.trans_le hcap)
  have he : Even t.card := by
    rcases Nat.even_or_odd t.card with he|ho
    · exact he
    simp only [portPrice,ho.neg_one_pow] at h
    split at h <;> norm_num at h
  have hpm : 0 < m := Nat.zero_lt_of_lt hbig
  have hq0 := (Nat.minFac_prime (show x ≠ 1 by nlinarith)).pos
  have hgt : A < x.minFac*m := lt_of_lt_of_le hs (min_le_left _ _)
  have hhi : A*m < x :=
    (Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hs (min_le_right _ _)) hpm).trans_le
      (Nat.div_mul_le_self x m)
  have h4 : m < x.minFac ^ 4 := folded_complement_rank (j := 4) ha hgt hhi
  have hle : x.minFac ^ t.card ≤ m := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp =>
      let hsrc := (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
      Nat.minFac_le_of_dvd hsrc.1.two_le hsrc.2.1
  have hlt : t.card < 4 := by
    exact lt_of_not_ge fun h' => h4.not_ge ((Nat.pow_le_pow_right hq0 h').trans hle)
  have hn0 : t.card ≠ 0 := by
    intro h0
    have hy : m = 1 := by simp [m,Finset.card_eq_zero.mp h0]
    exact hbig.not_ge ((hy.le).trans (one_le_pow₀ hq0))
  have h2 : t.card = 2 := by
    obtain ⟨j,hj⟩ := he
    have hj0 : 1 ≤ j := Nat.pos_of_ne_zero (by intro hz; exact hn0 (by rw [hj,hz]))
    have hj1 : j ≤ 1 := le_of_not_gt fun h' => hlt.not_ge (hj.symm ▸ Nat.add_le_add h' h')
    rw [hj,Nat.le_antisymm hj1 hj0]
  have hmf : 1 < m := lt_of_le_of_lt (one_le_pow₀ hq0) hbig
  have huf : 1 < x/m := hn.trans_lt (lt_of_not_ge fun hh => hl.not_ge
    ((Nat.mul_div_cancel' hd).ge.trans (Nat.mul_le_mul hm hh)))
  have hlo : x.minFac ≤ m.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hmf.ne').two_le
    ((Nat.minFac_dvd m).trans hd)
  have huq : x.minFac ≤ (x/m).minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime huf.ne').two_le
      ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hd))
  have hclear : collarClear A m (x/m) := (port_pulse_first _ huf).mp
    (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hpm).mpr hgt) huq)
  refine ⟨⟨h2,?_,hhi,hclear⟩,?_⟩
  · change A < m*m.minFac
    rw [mul_comm]
    exact hgt.trans_le (Nat.mul_le_mul_right m hlo)
  · simpa [portCap,h2] using hcost



theorem collar_iff_stride {N x A : ℕ} (hn : 1 ≤ N) (hl : N*N < x) (hA : N ≤ A)
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset) :
    pairCollar A x t ↔ t.card = 2 ∧ A < foldedStride x t := by
  let m := ∏ p ∈ t,p
  let u := x/m
  have he : m ∣ x := by
    refine (port_short_label hl (Finset.mem_powerset.mpr ?_)).mpr ht
    intro p h
    have hh := Finset.mem_filter.mp (Finset.mem_powerset.mp ht h)
    exact Finset.mem_filter.mpr ⟨hh.1,hh.2.1⟩
  have h0 := Nat.zero_lt_of_lt hl
  have hm := Nat.pos_of_dvd_of_pos he h0
  have hx : m*u = x := Nat.mul_div_cancel' he
  have hx' : u*m = x := (mul_comm _ _).trans hx
  have hh : A*m < x ↔ A < u :=
    (show A*m < x ↔ A*m < u*m by rw [hx']).trans (Nat.mul_lt_mul_right hm)
  have h1 : 1 ≤ A := hn.trans hA
  have hp := Nat.minFac_prime (show x ≠ 1 by nlinarith)
  have aux (hc : t.card = 2) (hu : A < u) : A < x.minFac*m ↔ A < m*m.minFac ∧ collarClear A m u := by
    have hu' := h1.trans_lt hu
    have hlm : 1 < m := by
      have hne : t.Nonempty := by
        exact Finset.card_pos.mp (by rw [hc]; norm_num)
      obtain ⟨p,h⟩ := hne
      have hp' := (Finset.mem_filter.mp (Finset.mem_powerset.mp ht h)).2.1
      exact hp'.two_le.trans (Nat.le_of_dvd hm (Finset.dvd_prod_of_mem id h))
    rw [mul_comm m m.minFac]
    unfold collarClear
    rw [← port_pulse_first _ hu',Nat.div_lt_iff_lt_mul hm]
    constructor
    · intro h
      have hm' := Nat.minFac_le_of_dvd (Nat.minFac_prime hlm.ne').two_le
        ((Nat.minFac_dvd _).trans he)
      have hu'' := Nat.minFac_le_of_dvd (Nat.minFac_prime hu'.ne').two_le
        ((Nat.minFac_dvd _).trans (show u ∣ x from ⟨m,hx'.symm⟩))
      exact ⟨h.trans_le (Nat.mul_le_mul_right m hm'),h.trans_le (Nat.mul_le_mul_right m hu'')⟩
    · rintro ⟨h,h'⟩
      rcases hp.dvd_or_dvd (show x.minFac ∣ m*u from by rw [hx]; exact Nat.minFac_dvd x) with hd|hd
      · exact h.trans_le (Nat.mul_le_mul_right m (Nat.minFac_le_of_dvd hp.two_le hd))
      · exact h'.trans_le (Nat.mul_le_mul_right m (Nat.minFac_le_of_dvd hp.two_le hd))
  change (t.card = 2 ∧ A < m*m.minFac ∧ A*m < x ∧ collarClear A m u) ↔
    t.card = 2 ∧ A < min (x.minFac*m) u
  rw [hh,lt_min_iff]
  constructor
  · rintro ⟨hc,hc',hu,hf⟩
    exact ⟨hc,(aux hc hu).mpr ⟨hc',hf⟩,hu⟩
  · rintro ⟨hc,hc',hu⟩
    exact ⟨hc,((aux hc hu).mp hc').1,hu,((aux hc hu).mp hc').2⟩


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
