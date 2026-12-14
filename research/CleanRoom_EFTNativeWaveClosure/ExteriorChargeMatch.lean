module

public import ExteriorBalancedMass

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- On a composite address the charge gap counts precisely the
unpeeled powers from the physical proper source bank. -/
theorem proper_charge_split {v b N : ℕ} (k : ℕ) (hv : 1 ≤ v) (hn : v ≤ N)
    (hl : N*N < v*b) :
    exteriorProperCharge N k (v*b) = exteriorFullCharge k v +
      ∑ p ∈ (v*b).primeFactors.filter (fun p => p ≤ N), b.factorization p * exteriorTick k p := by
  have hb := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hl)
  have hs : v.primeFactors ⊆ (v*b).primeFactors.filter (fun p => p ≤ N) := by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp',hd.trans (dvd_mul_right _ _),(Nat.zero_lt_of_lt hl).ne'⟩,
      (Nat.le_of_dvd hv hd).trans hn⟩
  rw [exterior_proper_support hl,exteriorFullCharge]
  simp only [Nat.factorization_mul (Nat.ne_of_gt hv) hb.ne',Finsupp.add_apply,
    add_mul,Finset.sum_add_distrib]
  congr 1
  symm
  apply Finset.sum_subset hs
  intro p hp h
  have hd : ¬ p ∣ v := fun hx => h (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,hx,Nat.ne_of_gt hv⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd,zero_mul]

/-- The equality tests one terminal using its physical product and the
known cofactor. Precision zero already reads the complete multiplicity. -/
theorem proper_charge_terminal_iff {v b N : ℕ} (k : ℕ) (hv : 2 ≤ v) (hn : v ≤ N)
    (hl : N*N < v*b) (hu : v*b ≤ N*N+2*N) :
    exteriorProperCharge N k (v*b) = exteriorFullCharge k v ↔ b.Prime := by
  refine ⟨fun h => ?_,fun hp => exterior_transfer_charge hl hv hn hp⟩
  have hb := (exterior_product_switch hl hu).mp hn
  by_contra hc
  have hp : b.minFac.Prime := Nat.minFac_prime (by linarith)
  have hsq := Nat.minFac_sq_le_self (by linarith : 0 < b) hc
  have hpn : b.minFac ≤ N := by
    have he : b ≤ v*b := Nat.le_mul_of_pos_left _ (by linarith)
    nlinarith
  have hm : b.minFac ∈ (v*b).primeFactors.filter (fun p => p ≤ N) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,b.minFac_dvd.trans (dvd_mul_left _ _),(Nat.zero_lt_of_lt hl).ne'⟩,hpn⟩
  have ht : 0 < ∑ p ∈ (v*b).primeFactors.filter (fun p => p ≤ N),
      b.factorization p * exteriorTick k p :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,hm,Nat.mul_pos
      (hp.factorization_pos_of_dvd (by linarith) b.minFac_dvd) (Nat.succ_pos _)⟩
  rw [proper_charge_split k (by linarith) hn hl] at h
  exact (Nat.ne_of_gt ht) (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm))

def flickerTerminalRead (N A B R k : ℕ) (a : ℕ → ℤ) (v : ℕ) : ℚ :=
  ((∑ b ∈ (Finset.Ioc (max R (A/v)) (B/v)).filter
    (fun b => exteriorProperCharge N k (v*b) = exteriorFullCharge k v), a b : ℤ) : ℚ)

theorem flicker_terminal_read {N A B v : ℕ} (R k : ℕ) (a : ℕ → ℤ) (hv : 2 ≤ v)
    (hn : v ≤ N) (hl : N*N ≤ A) (hu : B ≤ N*N+2*N) :
    rayTerminal N A B (terminalBeyond R a) v = flickerTerminalRead N A B R k a v := by
  have hv0 : 0 < v := by linarith
  have he : ((gpfTerminals N v (Finset.Ioc A B)).filter (fun b => R < b)) =
      (Finset.Ioc (max R (A/v)) (B/v)).filter
        (fun b => exteriorProperCharge N k (v*b) = exteriorFullCharge k v) := by
    ext b
    simp only [gpfTerminals,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc,max_lt_iff,
      Nat.div_lt_iff_lt_mul hv0,Nat.le_div_iff_mul_le hv0,mul_comm b v]
    constructor
    · rintro ⟨⟨_,hp,h1,h2⟩,hr⟩
      exact ⟨⟨⟨hr,h1⟩,h2⟩,(proper_charge_terminal_iff k hv hn
        (hl.trans_lt h1) (h2.trans hu)).mpr hp⟩
    · rintro ⟨⟨⟨hr,h1⟩,h2⟩,hc⟩
      have hp := (proper_charge_terminal_iff k hv hn (hl.trans_lt h1) (h2.trans hu)).mp hc
      exact ⟨⟨⟨hp.two_le,(Nat.le_mul_of_pos_left b hv0).trans (h2.trans hu)⟩,hp,h1,h2⟩,hr⟩
  simp only [rayTerminal,terminalBeyond,← Finset.sum_filter,he,flickerTerminalRead]

/-- Both the coarse calibration and the long cofactor interval now have
a source-side implementation on the generated square frontier. -/
theorem dyadic_flicker_recovery {N A B R Z : ℕ} (k : ℕ) (a : ℕ → ℤ)
    (hn : 1 ≤ N) (hz : 1 ≤ Z) (ha : R ≤ A) (hl : N*N ≤ A) (hu : B ≤ N*N+2*N) :
    ((∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, a p : ℤ) : ℚ) =
      (∑ v ∈ Finset.Ioc Z (dyadicWindowEnd N B R), dyadicWeight Z 1 v *
        flickerTerminalRead N A B R k a v) +
      ∑ d ∈ Finset.Icc 1 Z, (ArithmeticFunction.moebius : ArithmeticFunction ℚ) d *
        dyadicShift Z d (fun m => (exteriorRay N A B m (terminalBeyond R a) : ℚ)) := by
  refine (dyadic_terminal_window Z hn ha hu a).trans (congrArg (· + _) ?_)
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hzv,hvn⟩ := Finset.mem_Ioc.mp hv
  rw [flicker_terminal_read R k a (hz.trans_lt hzv) (hvn.trans (min_le_left _ _)) hl hu]


end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

