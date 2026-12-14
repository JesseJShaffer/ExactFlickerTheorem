module

public import CoupledTerminalGeode
public import QuarticReciprocalPivot
public import QuintetPhysicalDebit
public import StaticPowerWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_mul)
open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)

@[expose] public section

/-- A late label forces the full complementary product into the short window. -/
theorem terminal_short_shadow {u R Y : ℕ} (hr : R < u) (hy : Y ≤ R)
    (hv : u/(R+1) ≤ Y) (hY : 1 ≤ Y) (w : ℕ → ℚ) :
    fullShadowLow (shortTerminalHead u R) Y * terminalTailWeight u R w =
      if u.Prime then w u else 0 := by
  by_cases h : u.Prime
  · have he : shortTerminalHead u R = ∅ := by
      simp [shortTerminalHead,h.primeFactors,hr]
    simp [he,fullShadowLow,shadowDivisorWeight,hY,terminalTailWeight,
      Finset.sum_filter,hr,h]
  rw [ite_eq_right h]
  by_cases he : (u.primeFactors.filter fun c => R < c) = ∅
  · simp [terminalTailWeight,he]
  obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨hf,hc'⟩ := Finset.mem_filter.mp hc
  obtain ⟨hz,hs,_,_⟩ := terminal_complement hy hv hf hc'
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hf
  have hne' : u/c ≠ 1 := by
    intro hu
    have h1 := Nat.mul_div_cancel' hd
    rw [hu,mul_one] at h1
    exact h (h1 ▸ hp)
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd) hp.pos
  have hm : (u/c).minFac ∈ shortTerminalHead u Y := by
    rw [hs]
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne',Nat.minFac_dvd _,hpos.ne'⟩
  have hn : (shortTerminalHead u R).Nonempty :=
    ⟨_,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2.trans hy⟩⟩
  have heq : u ≤ Y*c := (Nat.div_mul_cancel hd).symm.le.trans (Nat.mul_le_mul_right c hz)
  rw [full_shadow_low_neg_high hn Y,shortTerminalHead,
    full_shadow_high_zero_of_large_prime (Nat.zero_lt_of_lt hr) hp hd hc' heq,neg_zero,zero_mul]

/-- Every Newtonian subtraction has its own signed short divisor boundary.
The prefix and every boundary use the very same physical terminal. -/
theorem terminal_strike_boundary {u R Y : ℕ} (hr : R < u) (hy : Y ≤ R)
    (hv : u/(R+1) ≤ Y) (hY : 1 ≤ Y) (w : ℕ → ℚ) :
    fullShadowLow (shortTerminalHead u R) Y *
      (∑ p ∈ u.primeFactors, (eDepthExec u p : ℚ)*w p) -
    (∑ p ∈ shortTerminalHead u R,
      shadowDivisorWeight ((shortTerminalHead u R).erase p)
        (fun b => if b ≤ Y ∧ Y < p*b then 1 else 0) * ((eDepthExec u p : ℚ)*w p)) =
    if u.Prime then w u else 0 := by
  rw [← terminal_short_shadow hr hy hv hY w,
    terminal_tail_flicker (Nat.zero_lt_of_lt hr) hy hv,mul_sub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [reciprocal_short_collar hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos]

/-- Each retained label b crosses Y on insertion of p. Read its lifted
pulse at K*p*b and preserve every remaining depth in the quotient v. -/
theorem terminal_boundary_grid {W t r K u p b v R Y : ℕ} (hK : 1 ≤ K)
    (hx : W*t+r = K*u) (hp : p.Prime) (hb : 1 ≤ b) (hn : ¬ p ∣ b)
    (hv : 1 ≤ v) (hu : u=p*b*v) (hcut : u/(R+1) ≤ Y) (hc : Y < p*b) :
    bPulse (K*(p*b)) (W*t) r = 1 ∧ (W*t+r)/(K*(p*b)) = v ∧
    (W*t+r)%(K*(p*b)) = 0 ∧ v ≤ R ∧ eDepthExec u p = 1+eDepthExec v p := by
  have hmul : W*t+r = K*(p*b)*v := by rw [hx,hu,← Nat.mul_assoc]
  have hm := Nat.mul_pos hK (Nat.mul_pos hp.pos hb)
  have h0 : 1 ≤ W*t+r := hmul.symm ▸ Nat.mul_pos hm hv
  rw [bPulse_eq_one_iff_dvd hm h0,hmul]
  refine ⟨dvd_mul_right _ _,Nat.mul_div_cancel_left _ hm,Nat.mul_mod_right _ _,?_,?_⟩
  · by_contra! ha
    have hl : p*b ≤ u/(R+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos R)).mpr
      ((Nat.mul_le_mul_left (p*b) ha).trans_eq hu.symm)
    exact hc.not_ge (hl.trans hcut)
  · have hpb : eDepthExec b p = 0 := Nat.eq_zero_of_not_pos (by
      intro he
      exact hn (by simpa using (wave_depth_iff hb hp.two_le 1).mp he))
    have hpp : eDepthExec p p = 1 := by
      refine le_antisymm (Nat.le_of_not_gt fun he => ?_)
        ((wave_depth_iff hp.pos hp.two_le 1).mpr (by simp))
      have hsq : p < p^2 := by
        simpa using (Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by norm_num))
      exact hsq.not_ge (Nat.le_of_dvd hp.pos ((wave_depth_iff hp.pos hp.two_le 2).mp he))
    rw [hu,eDepthExec_mul (Nat.mul_pos hp.pos hb) hv hp,eDepthExec_mul hp.pos hb hp,
      hpp,hpb,add_zero]

/-- Even squarefree terminals have zero main term and zero total
boundary, including terminals with one prime beyond the square cut. -/
theorem terminal_balanced_even {u B : ℕ} (hl : B*B < u) (hu : u < (B+1)*(B+1))
    (hs : Squarefree u) (he : Even u.primeFactors.card) (hn : ¬ u.Prime) :
    fullShadowLow (shortTerminalHead u B) B = 0 := by
  rw [shortTerminalHead,full_fold_proper_support (Nat.zero_lt_of_lt hl) hl.le]
  exact sharp_frontier_even_squarefree_zero hl hu hs he hn

/-- A balanced three-prime terminal has signed coefficient minus two. -/
theorem terminal_balanced_three {u B a b c : ℕ} (hl : B*B < u) (hu : u < (B+1)*(B+1))
    (hs : Squarefree u) (hf : u.primeFactors = {a,b,c})
    (hab : a < b) (hbc : b < c) (hc : c ≤ B) :
    fullShadowLow (shortTerminalHead u B) B = -2 := by
  have ht : ∀ p ∈ u.primeFactors, p ≤ B := by
    rw [hf]
    simp [hc,hbc.le.trans hc,hab.le.trans (hbc.le.trans hc)]
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have habc : a*b*c = u := by
    rw [hf] at hprod
    simpa [hab.ne,hbc.ne,(hab.trans hbc).ne,mul_assoc] using hprod
  have hk : B < a*b := by
    by_contra! h
    exact hl.not_ge (habc.symm.le.trans (Nat.mul_le_mul h hc))
  rw [shortTerminalHead,Finset.filter_eq_self.mpr ht,triangle_wave_shadow hab hbc hk hf.symm.subset
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos) (hprod.trans_lt hu),ite_eq_left hf.symm]

private theorem pairs_with_last {T : Finset ℕ} {N r : ℕ} (hr : r ∉ T)
    (ht : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a*b ≤ N) :
    (shortQuintetPairs (insert r T) N).card =
      (T.filter (fun p => r*p ≤ N)).card + T.card.choose 2 := by
  let S := shortQuintetPairs (insert r T) N
  have h0 : S.filter (fun t => r ∉ t) = T.powersetCard 2 := by
    ext t
    simp only [S,shortQuintetPairs,Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hs,hc⟩,_⟩,hn⟩
      exact ⟨fun a h => (Finset.mem_insert.mp (hs h)).resolve_left
        (fun he => hn (he ▸ h)),hc⟩
    · rintro ⟨hs,hc⟩
      refine ⟨⟨⟨hs.trans (Finset.subset_insert _ _),hc⟩,?_⟩,fun h => hr (hs h)⟩
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
      simpa [hab] using ht a (hs (by simp)) b (hs (by simp)) hab
  have h1 : (T.filter (fun p => r*p ≤ N)).card = (S.filter (fun t => r ∈ t)).card := by
    refine Finset.card_bij (fun p _ => {r,p}) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
      have hne : r ≠ p := fun he => hr (he.symm ▸ hm)
      simp [S,shortQuintetPairs,Finset.mem_powersetCard,hne,hm,hl]
    · intro p hp b hb he
      have hpr : p ≠ r := fun h => hr (h ▸ (Finset.mem_filter.mp hp).1)
      have hmem : p ∈ ({r,b} : Finset ℕ) := by rw [← he]; simp
      simpa [hpr] using hmem
    · intro t ht'
      obtain ⟨ht'',hrt⟩ := Finset.mem_filter.mp ht'
      obtain ⟨ht0,hle⟩ := Finset.mem_filter.mp ht''
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht0
      obtain ⟨p,hp⟩ := Finset.card_eq_one.mp
        (show (t.erase r).card = 1 by rw [Finset.card_erase_of_mem hrt,hc])
      have he : ({r,p} : Finset ℕ) = t := by rw [← hp,Finset.insert_erase hrt]
      have hn : r ≠ p := by
        intro h
        rw [← he,h] at hc
        simp at hc
      rw [← he] at hle hs
      exact ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp (hs (by simp : p ∈ ({r,p} : Finset ℕ)))).resolve_left
        hn.symm,by simpa [hn] using hle⟩,he⟩
  change S.card = _
  rw [h1,← Finset.card_powersetCard,← h0,Finset.card_filter_add_card_filter_not]

/-- The three short labels of a balanced K3 terminal already give six
short pairs with the attached q. Only the three r-pairs vary. -/
theorem terminal_quintet_score {N B u q r : ℕ} {A : Finset ℕ}
    (hN : 1 ≤ N) (hqr : q < r) (hk : N < q*r) (hs : q*r*r ≤ N*N)
    (hl : N*N < q*r*u) (hu : q*r*u < (N+1)*(N+1))
    (hA : A.card = 3) (hprod : (∏ p ∈ A, p) = u)
    (hb : B*B ≤ u) (hc : ∀ p ∈ A, p ≤ B) (hq : q ∉ A) (hr : r ∉ A) :
    fullShadowLow (insert r (insert q A)) N =
      2 * (((A.filter (fun p => r*p ≤ N)).card : ℚ) - 1) := by
  obtain ⟨_,hru,hun,_⟩ := triprime_band_order hqr hk hs hl hu
  have hr' : r ∉ insert q A := by simp [hqr.ne',hr]
  have hbN : B*B ≤ N := hb.trans hun
  have hqB : q*B ≤ N := by
    by_contra! h
    have hw : (q*B)*(q*B) ≤ q*r*u := by
      rw [show q*B*(q*B)=q*q*(B*B) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hqr.le) hb
    exact hu.not_ge ((Nat.mul_le_mul h h).trans hw)
  have hBN : B ≤ N := by nlinarith
  have ht : ∀ a ∈ insert q A, ∀ b ∈ insert q A, a ≠ b → a*b ≤ N := by
    intro a ha b hb' hn
    rcases Finset.mem_insert.mp ha with ea|ha' <;>
      rcases Finset.mem_insert.mp hb' with eb|hb''
    · exact (hn (ea.trans eb.symm)).elim
    · rw [ea]; exact (Nat.mul_le_mul_left _ (hc _ hb'')).trans hqB
    · rw [eb,mul_comm]; exact (Nat.mul_le_mul_left _ (hc _ ha')).trans hqB
    · exact (Nat.mul_le_mul (hc _ ha') (hc _ hb'')).trans hbN
  have he : (∏ p ∈ insert r (insert q A), p) = q*r*u := by
    rw [Finset.prod_insert hr',Finset.prod_insert hq,hprod]; ring
  have hpr : ∀ p ∈ insert r (insert q A), p ≤ N := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact hru.le.trans hun
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact hqr.le.trans (hru.le.trans hun)
    exact (hc p hp).trans hBN
  have hct : (insert r (insert q A)).card = 5 := by
    rw [Finset.card_insert_of_notMem hr',Finset.card_insert_of_notMem hq,hA]
  have hlong : ¬ r*q ≤ N := by rwa [mul_comm,not_le]
  rw [quintet_short_pair_score hN hct hpr (hl.trans_eq he.symm) (he.trans_lt hu),
    pairs_with_last hr' ht,Finset.card_insert_of_notMem hq,hA,Finset.filter_insert,ite_eq_right hlong]
  norm_num [Nat.choose]
  ring

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
