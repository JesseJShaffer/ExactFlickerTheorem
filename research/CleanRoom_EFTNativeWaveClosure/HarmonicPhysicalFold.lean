module

public import HarmonicMaskAverage

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse)

/-- Include the high quotient prime in the symmetry, although its own pulse
cannot strike a positive conductor below the horizon. -/
theorem slot_full_physical {N x : ℕ} (hn : 0 < N) (hx : 0 < x) :
    taperedShadow N N.factorial x =
      (↑N.factorial:ℚ)*N * shadowDivisorWeight x.primeFactors (slotG N) := by
  have hswap (r : ℕ) (hr : r ∈ Finset.Icc 1 N) :
      placedRay r x = shadowDivisorWeight x.primeFactors
        (fun d => (d:ℚ)*↑(bPulse d r 0)) := by
    have hr' : 0 < r := (Finset.mem_Icc.mp hr).1
    rw [placedRay,tapered_ray_on_inter r.primeFactors x.primeFactors x hx
      (fun _ h => Nat.prime_of_mem_primeFactors h) (fun p h => by
        rw [Nat.mem_primeFactors_of_ne_zero hx.ne',
          and_iff_right (Nat.prime_of_mem_primeFactors h)]),Finset.inter_comm]
    symm
    exact tapered_ray_on_inter _ _ r hr' (fun _ h => Nat.prime_of_mem_primeFactors h)
      (fun p h => by rw [Nat.mem_primeFactors_of_ne_zero hr'.ne',
        and_iff_right (Nat.prime_of_mem_primeFactors h)])
  have ht : taperedShadow N N.factorial x =
      shadowDivisorWeight x.primeFactors (taperedLabel N N.factorial) := by
    unfold taperedShadow
    rw [Finset.sum_congr rfl fun r h => congrArg (fun u => taperedWeight N N.factorial r * u)
      (hswap r h)]
    unfold shadowDivisorWeight taperedLabel
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [ht,shadowDivisorWeight,shadowDivisorWeight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hd : 0 < ∏ p ∈ t,p := Finset.prod_pos fun _ h =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht h)).pos
  rw [slotG_calibrated hn hd]
  ring

private theorem slot_peel {S : Finset ℕ} {k : ℕ} (hk : S.card = k+1) :
    ∃ q T, S = insert q T ∧ T.card = k ∧ ∀ r ∈ T,q < r := by
  have h : S.Nonempty := Finset.card_pos.mp (by rw [hk]; positivity)
  let q := S.min' h
  have hq : q ∈ S := Finset.min'_mem S h
  refine ⟨q,S.erase q,(Finset.insert_erase hq).symm,?_,?_⟩
  · rw [Finset.card_erase_of_mem hq,hk,Nat.add_sub_cancel]
  · intro p hp
    exact lt_of_le_of_ne (Finset.min'_le S p (Finset.mem_of_mem_erase hp))
      (Finset.mem_erase.mp hp).1.symm

theorem slot_four_sorted {S : Finset ℕ} (hs : S.card = 4) :
    ∃ q r s t, S = {q,r,s,t} ∧ q < r ∧ r < s ∧ s < t := by
  obtain ⟨q,A,rfl,ha,hq⟩ := slot_peel (k:=3) hs
  obtain ⟨r,B,rfl,hb,hr⟩ := slot_peel (k:=2) ha
  obtain ⟨s,C,rfl,hc,hs'⟩ := slot_peel (k:=1) hb
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp hc
  exact ⟨q,r,s,t,rfl,hq r (by simp),hr s (by simp),hs' t (by simp)⟩

def slotLow (J x : ℕ) : Prop :=
  Squarefree x ∧ 3 ≤ x.primeFactors.card ∧ x.primeFactors.card ≤ J ∧
    (Odd x.primeFactors.card ∨ x.primeFactors.card = 4)

instance slotLowTest (J x : ℕ) : Decidable (slotLow J x) := by
  unfold slotLow
  infer_instance

theorem slot_low_debit {N J x : ℕ} (hn : 0 < N) (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hh : slotLow J x) :
    taperedDebit N N.factorial x ≤ (↑N.factorial:ℚ)*N * (2:ℚ)^(J-3) := by
  obtain ⟨hfree,hlo,hhi,hr⟩ := hh
  have hnp : ¬ x.Prime := by
    intro hp
    rw [hp.primeFactors,Finset.card_singleton] at hlo
    linarith
  have hg := tapered_shadow_split hn hl hu N.factorial
  rw [ite_eq_right hnp,mul_zero,add_zero,slot_full_physical hn (Nat.zero_lt_of_lt hl)] at hg
  rw [← hg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hprod := Nat.prod_primeFactors_of_squarefree hfree
  rcases hr with hodd|hfour
  · have hm := Finset.mem_filter.mp (port_composite_source hn hl hu hnp)
    have hq := Nat.mem_primeFactors.mpr ⟨hm.2.1,hm.2.2.1,(Nat.zero_lt_of_lt hl).ne'⟩
    have he := harmonic_odd_read hq (Finset.mem_Icc.mp hm.1).2
      (fun _ h => (Nat.prime_of_mem_primeFactors h).pos) hlo hodd
      (hl.trans_eq hprod.symm) (hprod.trans_lt hu)
    exact (le_abs_self _).trans (he.trans (pow_le_pow_right₀
      (by norm_num) (Nat.sub_le_sub_right hhi 3)))
  · obtain ⟨q,r,s,t,hS,hqr,hrs,hst⟩ := slot_four_sorted hfour
    have hq : 0 < q := (Nat.prime_of_mem_primeFactors
      (show q ∈ x.primeFactors by rw [hS]; simp)).pos
    rw [hS] at hprod ⊢
    simp [Finset.prod_insert,hqr.ne,hrs.ne,hst.ne,(hqr.trans hrs).ne,
      (hrs.trans hst).ne,((hqr.trans hrs).trans hst).ne] at hprod
    rw [← mul_assoc q r] at hprod
    exact (harmonic_quartet_read hn hq hqr hrs hst (hl.trans_eq hprod.symm)
      (hprod.trans_lt hu)).trans ((min_le_left _ _).trans
        ((by norm_num : (1:ℚ)/2 ≤ 1).trans (one_le_pow₀ (by norm_num))))


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
