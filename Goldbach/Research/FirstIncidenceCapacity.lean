module

public import Goldbach.Research.CofactorScreenMargin
public import FlickerWaveform.Evolution.LucasLimiters

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.FirstIncidenceCapacity

@[expose] public section

open FlickerWaveform.Evolution.FibonacciGearTransitions (fibExec fibExec_coprime_succ)
open FlickerWaveform.Evolution.LucasLimiters (lucasExec lucasExec_eq_fib_add)

private theorem lucas_coprime_succ (n : ℕ) : (lucasExec n).Coprime (lucasExec (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (lucasExec (n+1)).Coprime (lucasExec n + lucasExec (n+1))
    simpa only [Nat.coprime_add_self_right] using ih.symm

/-- The two consecutive Fibonacci–Lucas products have no common prime source. -/
theorem gear_product_coprime (n : ℕ) :
    (fibExec (n+1) * lucasExec (n+1)).Coprime (fibExec (n+2) * lucasExec (n+2)) := by
  apply Nat.Coprime.mul_left <;> apply Nat.Coprime.mul_right
  · exact fibExec_coprime_succ (n+1)
  · rw [lucasExec_eq_fib_add (n+1)]
    change (fibExec (n+1)).Coprime (fibExec (n+1) + (fibExec (n+1) + fibExec (n+2)))
    simpa only [Nat.coprime_self_add_right] using fibExec_coprime_succ (n+1)
  · rw [lucasExec_eq_fib_add n, Nat.coprime_add_self_left]
    change (fibExec n).Coprime (fibExec n + fibExec (n+1))
    simpa only [Nat.coprime_self_add_right] using fibExec_coprime_succ n
  · exact lucas_coprime_succ (n+1)

/-- A square-gear tooth on a translated coset with physical step d. -/
def tooth (a d n : ℕ) : ℕ := a + d * fibExec n ^ 2

/-- Exact common-divisor test on three alternate teeth. The modulus may be composite. -/
theorem three_tooth_common_divisor (a d n q : ℕ) :
    (q ∣ tooth a d n ∧ q ∣ tooth a d (n+2) ∧ q ∣ tooth a d (n+4)) ↔
      q ∣ tooth a d n ∧ q ∣ d * (fibExec (n+1) * lucasExec (n+1)).gcd 3 := by
  let A := fibExec (n+1) * lucasExec (n+1)
  let B := fibExec (n+2) * lucasExec (n+2)
  have hab : A.Coprime B := gear_product_coprime n
  have two : fibExec (n+2)^2 = fibExec n^2 + A := by
    dsimp [A]
    rw [lucasExec_eq_fib_add n]
    change (fibExec n + fibExec (n+1))^2 = fibExec n^2 +
      fibExec (n+1) * (fibExec n + (fibExec n + fibExec (n+1)))
    ring
  have four : fibExec (n+4)^2 = fibExec n^2 + 3*B := by
    dsimp [B]
    rw [lucasExec_eq_fib_add (n+1)]
    change ((fibExec n + fibExec (n+1)) + (fibExec (n+1) + (fibExec n + fibExec (n+1))))^2 =
      fibExec n^2 + 3 * ((fibExec n + fibExec (n+1)) *
        (fibExec (n+1) + (fibExec (n+1) + (fibExec n + fibExec (n+1)))))
    ring
  have h₂ : tooth a d (n+2) = tooth a d n + d*A := by simp only [tooth, two]; ring
  have h₄ : tooth a d (n+4) = tooth a d n + d*(3*B) := by simp only [tooth, four]; ring
  rw [h₂,h₄]
  apply and_congr_right
  intro h
  rw [Nat.dvd_add_right h,Nat.dvd_add_right h,← Nat.dvd_gcd_iff,Nat.gcd_mul_left,
    Nat.Coprime.gcd_mul_right_cancel_right 3 hab.symm]

/-- Every common divisor of the three teeth divides three times the step. -/
theorem gear_escape {a d n q : ℕ} (hq : ¬ q ∣ 3*d)
    (h₀ : q ∣ tooth a d n) (h₂ : q ∣ tooth a d (n+2)) : ¬ q ∣ tooth a d (n+4) := by
  intro h₄
  have h := ((three_tooth_common_divisor a d n q).mp ⟨h₀,h₂,h₄⟩).2
  exact hq (h.trans (by simpa only [Nat.mul_comm 3 d] using
    (Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right (fibExec (n+1) * lucasExec (n+1)) 3))))

/-- The coset-clean escape in the specification includes every composite modulus
coprime to the step and to six. -/
theorem gear_escape_on_clean_coset {a d n q : ℕ} (hq : 2 ≤ q)
    (h₆ : q.Coprime 6) (hd : d.Coprime q)
    (h₀ : q ∣ tooth a d n) (h₂ : q ∣ tooth a d (n+2)) : ¬ q ∣ tooth a d (n+4) := by
  apply gear_escape _ h₀ h₂
  intro h
  have h₃ := h₆.coprime_dvd_right (show 3 ∣ 6 by norm_num)
  have hc := (h₃.mul_right hd.symm).gcd_eq_one
  have h1 := Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd (dvd_refl q) h)
  linarith

/-- Between consecutive squares, a composite surviving the initial owner screen has
one prime owner below the shell boundary and one prime cofactor strictly above it. -/
theorem square_shell_composite {n S z : ℕ} (h₂ : 2 ≤ n) (hlo : S^2 < n)
    (hhi : n < (S+1)^2) (hcube : n < (z+1)^3)
    (hs : CofactorScreenMargin.passesOwnerScreen z n) (hn : ¬ Nat.Prime n) :
    ∃ p t, Nat.Prime p ∧ Nat.Prime t ∧ z < p ∧ p ≤ S ∧ S < t ∧ n = p*t ∧
      n.minFac = p ∧ n/p = t ∧ ∀ q, Nat.Prime q → q ≤ S → q ∣ n → q = p := by
  have hr : z < n.minFac := hs.resolve_left (fun h => hn h.2)
  obtain ⟨p,t,hp,ht,hz,hpt,he,hm⟩ :=
    OffsetTimingReciprocalWave.subcubic_semiprime_factorization h₂ hr le_rfl hcube hn
  have hpS : p ≤ S := by
    by_contra! h
    have hsquare := Nat.mul_le_mul (Nat.succ_le_of_lt h) ((Nat.succ_le_of_lt h).trans hpt)
    nlinarith
  have hSt : S < t := by
    by_contra! h
    have hsquare := Nat.mul_le_mul (hpt.trans h) h
    nlinarith
  refine ⟨p,t,hp,ht,hz,hpS,hSt,he,hm,by rw [he, Nat.mul_div_cancel_left _ hp.pos], ?_⟩
  intro q hq hqS hdiv
  rw [he, hq.dvd_mul] at hdiv
  rcases hdiv with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp h
  · exact False.elim (hSt.not_ge (((Nat.prime_dvd_prime_iff_eq hq ht).mp h) ▸ hqS))

/-- A proper square-timed strike at either endpoint of a slot for the fixed target.
A prime firing its own channel has q squared greater than that endpoint. -/
def pairedStrikes (E : ℕ) (R : Finset ℕ) (q : ℕ) : Finset ℕ :=
  R.filter (fun a => (q^2 ≤ a ∧ q ∣ a) ∨ (q^2 ≤ E-a ∧ q ∣ E-a))

/-- At an exact wheel multiple, opening both ends removes the unit anchor once. -/
theorem open_wheel_periods (W x k : ℕ) (hW : 0 < W) (hk : 0 < k) :
    ((Finset.Ioo x (x+k*W)).filter (fun a => W.Coprime a)).card +
      (if W.Coprime x then 1 else 0) = k*W.totient := by
  have full (j : ℕ) : ((Finset.Ico x (x+j*W)).filter (fun a => W.Coprime a)).card =
      j*W.totient := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc,
        ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right x (j*W)) (Nat.le_add_right _ W),
        Finset.filter_union, Finset.card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient]
      apply Finset.disjoint_filter_filter
      exact Finset.disjoint_left.mpr (fun _ ha hb => (Finset.mem_Ico.mp ha).2.not_ge (Finset.mem_Ico.mp hb).1)
  have hx : x < x+k*W := Nat.lt_add_of_pos_right (Nat.mul_pos hk hW)
  have hins : insert x (Finset.Ioo x (x+k*W)) = Finset.Ico x (x+k*W) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_Ico]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hx⟩
      · exact ⟨le_of_lt h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
  have hh := full k
  rw [← hins] at hh
  rw [Finset.filter_insert] at hh
  split at hh
  · rename_i hc
    rw [ite_eq_left hc]
    rw [Finset.card_insert_of_notMem (by simp)] at hh
    exact hh
  · rename_i hc
    simpa only [ite_eq_right hc, Nat.add_zero] using hh

/-- Below q² a positive wheel unit divisible by the next prime q must be its seed. -/
theorem wheel_multiple_below_square {W q r : ℕ}
    (hW : ∀ p, p.Prime → p < q → p ∣ W) (hr : 0 < r) (hs : r < q^2)
    (hc : r.Coprime W) (hd : q ∣ r) : r = q := by
  obtain ⟨t,rfl⟩ := hd
  have ht : t < q := by
    by_contra! h
    exact hs.not_ge (by simpa only [sq] using Nat.mul_le_mul_left q h)
  by_cases h : t = 1
  · simp [h]
  · have hp := Nat.minFac_prime h
    have htp : t.minFac ∣ q*t := (Nat.minFac_dvd t).trans (dvd_mul_left t q)
    have htw := hW t.minFac hp ((Nat.minFac_le (by aesop : 0 < t)).trans_lt ht)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt htp htw hc).elim

/-- At a midpoint divisible by q, the same positive radius accounts for a q-strike on
either endpoint. Coprimality at the radius can be read from the upper endpoint
when the midpoint lies on the wheel. -/
theorem centered_midpoint_saddle {W q M r : ℕ}
    (hW : ∀ p, p.Prime → p < q → p ∣ W) (hWM : W ∣ M) (hqM : q ∣ M)
    (hr : 0 < r) (hrM : r ≤ M) (hs : r < q^2) (hc : (M+r).Coprime W) :
    (q ∣ M-r ∨ q ∣ M+r) ↔ r = q := by
  have hcop : r.Coprime W := by
    obtain ⟨k,hk⟩ := hWM
    simpa [hk, Nat.mul_comm W k, Nat.add_comm (k*W) r, Nat.coprime_add_mul_left_left] using hc
  constructor
  · intro h
    apply wheel_multiple_below_square hW hr hs hcop
    rcases h with h | h
    · have hh := Nat.dvd_sub hqM h
      rwa [Nat.sub_sub_self hrM] at hh
    · exact (Nat.dvd_add_right hqM).mp h
  · rintro rfl
    exact Or.inr (dvd_add hqM (dvd_refl _))

/-- The products removed in the reverse order of the two prime screens, including squares. -/
def largeSemiprime (z x : ℕ) : Prop :=
  ∃ p t : ℕ, Nat.Prime p ∧ Nat.Prime t ∧ z < p ∧ p ≤ t ∧ x = p*t

/-- Remove the large prime products on both sides first. After any fixed small
prefix, a sum of capacity bounds for the remaining proper strikes bounds all failed pairs. -/
theorem paired_floor_after_large_products {E H z : ℕ} (R Q : Finset ℕ) (cap : ℕ → ℕ)
    (hR : ∀ a ∈ R, 2 ≤ a ∧ a ≤ E-a ∧ E-a ≤ H)
    (hcube : H < (z+1)^3)
    (hclean : ∀ a ∈ R, ¬ largeSemiprime z a ∧ ¬ largeSemiprime z (E-a))
    (hprefix : ∀ q, Nat.Prime q → q ≤ z → q ∉ Q → pairedStrikes E R q = ∅)
    (hcap : ∀ q ∈ Q, (pairedStrikes E R q).card ≤ cap q) :
    R.card ≤ (R.filter (fun a => Nat.Prime a ∧ Nat.Prime (E-a))).card + ∑ q ∈ Q, cap q := by
  have owner {x : ℕ} (hx : 2 ≤ x) (hxH : x ≤ H) (hc : ¬ largeSemiprime z x)
      (hn : ¬ Nat.Prime x) : x.minFac ≤ z ∧ x.minFac.Prime ∧ x.minFac^2 ≤ x ∧ x.minFac ∣ x := by
    refine ⟨?_, Nat.minFac_prime (by linarith), Nat.minFac_sq_le_self (by linarith) hn, Nat.minFac_dvd x⟩
    by_contra! h
    obtain ⟨p,t,hp,ht,hz,hpt,he,_⟩ :=
      OffsetTimingReciprocalWave.subcubic_semiprime_factorization hx h hxH hcube hn
    exact hc ⟨p,t,hp,ht,hz,hpt,he⟩
  have hsub : R.filter (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (E-a))) ⊆ Q.biUnion (pairedStrikes E R) := by
    intro a ha
    obtain ⟨ha,hfail⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₂,hle,huH⟩ := hR a ha
    have mem_cover {q : ℕ} (hz : q ≤ z) (hp : q.Prime) (hh : a ∈ pairedStrikes E R q) :
        a ∈ Q.biUnion (pairedStrikes E R) := by
      by_cases hq : q ∈ Q
      · exact Finset.mem_biUnion.mpr ⟨q,hq,hh⟩
      · simp [hprefix q hp hz hq] at hh
    by_cases hp : Nat.Prime a
    · obtain ⟨hz,hq,hs,hd⟩ := owner (h₂.trans hle) huH (hclean a ha).2 (fun hu => hfail ⟨hp,hu⟩)
      exact mem_cover hz hq (Finset.mem_filter.mpr ⟨ha,Or.inr ⟨hs,hd⟩⟩)
    · obtain ⟨hz,hq,hs,hd⟩ := owner h₂ (hle.trans huH) (hclean a ha).1 hp
      exact mem_cover hz hq (Finset.mem_filter.mpr ⟨ha,Or.inl ⟨hs,hd⟩⟩)
  have hbound := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcap))
  have hadd := Finset.card_filter_add_card_filter_not (s := R) (fun a => Nat.Prime a ∧ Nat.Prime (E-a))
  linarith

/-- After the initial owner screen, every failed prime pair has an actual strike
in the remaining square-root alphabet. The carrier may include small prime seeds. -/
theorem paired_square_root_cover {E H z : ℕ} (R : Finset ℕ)
    (hR : ∀ a ∈ R, 2 ≤ a ∧ a ≤ E-a ∧ E-a ≤ H ∧
      CofactorScreenMargin.passesOwnerScreen z a ∧ CofactorScreenMargin.passesOwnerScreen z (E-a)) :
    (R.filter (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (E-a)))).card ≤
      ∑ q ∈ OffsetTimingReciprocalWave.hardMiddlePrimes H z, (pairedStrikes E R q).card := by
  let Q := OffsetTimingReciprocalWave.hardMiddlePrimes H z
  have owner {x : ℕ} (hx : 2 ≤ x) (hxH : x ≤ H) (hs : CofactorScreenMargin.passesOwnerScreen z x)
      (hn : ¬ Nat.Prime x) : x.minFac ∈ Q ∧ x.minFac^2 ≤ x ∧ x.minFac ∣ x := by
    have hsq := Nat.minFac_sq_le_self (by linarith : 0 < x) hn
    have hrough : z < x.minFac := hs.resolve_left (fun h => hn h.2)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrough, Nat.le_sqrt.mpr
      (by simpa only [sq] using hsq.trans hxH)⟩, Nat.minFac_prime (by linarith)⟩, hsq, Nat.minFac_dvd x⟩
  have hsub : R.filter (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (E-a))) ⊆ Q.biUnion (pairedStrikes E R) := by
    intro a ha
    obtain ⟨ha,hfail⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₂,hle,huH,hs,ht⟩ := hR a ha
    by_cases hp : Nat.Prime a
    · obtain ⟨hq,hsq,hd⟩ := owner (h₂.trans hle) huH ht (fun hu => hfail ⟨hp,hu⟩)
      exact Finset.mem_biUnion.mpr ⟨_,hq,Finset.mem_filter.mpr ⟨ha,Or.inr ⟨hsq,hd⟩⟩⟩
    · obtain ⟨hq,hsq,hd⟩ := owner h₂ (hle.trans huH) hs hp
      exact Finset.mem_biUnion.mpr ⟨_,hq,Finset.mem_filter.mpr ⟨ha,Or.inl ⟨hsq,hd⟩⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Integer hit counts give a sharper energy bound than minimization over real counts.
Here k is any nearest nonnegative integer to mean + slope/2. -/
theorem integer_energy_support (h k : ℕ) (mean slope : ℚ)
    (hlo : 2*(k:ℚ)-1 ≤ 2*mean+slope) (hhi : 2*mean+slope ≤ 2*(k:ℚ)+1) :
    ((k:ℚ)-mean)^2 + slope*((h:ℚ)-k) ≤ ((h:ℚ)-mean)^2 := by
  rcases lt_trichotomy h k with hlt | rfl | hgt
  · have hgap : (h:ℚ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    nlinarith [mul_nonneg (show (0:ℚ) ≤ k-h by linarith)
      (show (0:ℚ) ≤ 2*mean+slope-k-h by linarith)]
  · simp
  · have hgap : (k:ℚ)+1 ≤ h := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    nlinarith [mul_nonneg (show (0:ℚ) ≤ h-k by linarith)
      (show (0:ℚ) ≤ (h:ℚ)+k-(2*mean+slope) by linarith)]

/-- A strict energy upper bound below the support line for total hit count N
rules out a full cover, even if a slot can be struck by more than one channel. -/
theorem hits_lt_of_energy_lt {N : ℕ} (Q : Finset ℕ) (hits k : ℕ → ℕ)
    (mean : ℕ → ℚ) {slope : ℚ} (hpos : 0 ≤ slope)
    (hk : ∀ q ∈ Q, 2*(k q:ℚ)-1 ≤ 2*mean q+slope ∧ 2*mean q+slope ≤ 2*(k q:ℚ)+1)
    (henergy : ∑ q ∈ Q, ((hits q:ℚ)-mean q)^2 <
      slope*N + ∑ q ∈ Q, (((k q:ℚ)-mean q)^2 - slope*k q)) : ∑ q ∈ Q, hits q < N := by
  by_contra! hfull
  have hsum := Finset.sum_le_sum (s := Q) (fun q hq =>
    integer_energy_support (hits q) (k q) (mean q) slope (hk q hq).1 (hk q hq).2)
  have hlinear : slope*(N:ℚ) ≤ slope*(∑ q ∈ Q, (hits q:ℚ)) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hfull) hpos
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum henergy
  linarith

/-- Apply the integer energy bound to the joint square-root strikes on a prescribed target. -/
theorem paired_prime_of_energy_lt {E H z : ℕ} (R : Finset ℕ) (k : ℕ → ℕ) {slope : ℚ}
    (hR : ∀ a ∈ R, 2 ≤ a ∧ a ≤ E-a ∧ E-a ≤ H ∧
      CofactorScreenMargin.passesOwnerScreen z a ∧ CofactorScreenMargin.passesOwnerScreen z (E-a))
    (hpos : 0 ≤ slope) :
    let Q := OffsetTimingReciprocalWave.hardMiddlePrimes H z
    let mean := fun q : ℕ => (R.card:ℚ)/q
    (∀ q ∈ Q, 2*(k q:ℚ)-1 ≤ 2*mean q+slope ∧ 2*mean q+slope ≤ 2*(k q:ℚ)+1) →
    (∑ q ∈ Q, (((pairedStrikes E R q).card:ℚ)-mean q)^2 <
      slope*R.card + ∑ q ∈ Q, (((k q:ℚ)-mean q)^2 - slope*k q)) →
    ∃ a ∈ R, Nat.Prime a ∧ Nat.Prime (E-a) := by
  intro Q mean hk henergy
  have hlt := hits_lt_of_energy_lt Q (fun q => (pairedStrikes E R q).card) k mean hpos hk henergy
  have hfail := (paired_square_root_cover R hR).trans_lt hlt
  by_contra! h
  have heq : R.filter (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (E-a))) = R :=
    Finset.filter_true_of_mem (fun a ha hp => h a ha hp.1 hp.2)
  rw [heq] at hfail
  exact hfail.false

end
end ExactFlickerTheorem.Goldbach.Research.FirstIncidenceCapacity
