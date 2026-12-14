module

public import JointTerminalProjection
public import TriprimeWavePayment
public import NewtonFactorialShell
public import Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
  (bonfPoly bonfPoly_zero_right bonfPoly_eq_signed_choose_pred)
open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)
open Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec)
open Goldbach.Research.PairedContinuation.PhaseSixUniversalOmegaIndexAndWallisLiftBridge
  (phaseSix_eDepthExec_eq_factorization)

@[expose] public section

def shortTerminalHead (u Y : ℕ) := u.primeFactors.filter fun p => p ≤ Y

def terminalTailWeight (u R : ℕ) (w : ℕ → ℚ) : ℚ :=
  ∑ c ∈ u.primeFactors.filter (fun c => R < c), w c

/-- Every short mark is a lifted physical strike on K*u. -/
theorem placed_terminal_head {K u W t r : ℕ} (hK : 1 ≤ K) (hu : 1 ≤ u)
    (hx : W*t+r = K*u) (Y : ℕ) :
    shortTerminalHead u Y = (Finset.Icc 1 Y).filter fun p =>
      p.Prime ∧ bPulse (K*p) (W*t) r = 1 := by
  ext p
  simp only [shortTerminalHead,Finset.mem_filter,Nat.mem_primeFactors,Finset.mem_Icc]
  have hpos : 1 ≤ W*t+r := hx.symm ▸ Nat.mul_le_mul hK hu
  constructor
  · rintro ⟨⟨hp,hd,_⟩,hy⟩
    exact ⟨⟨hp.pos,hy⟩,hp,(bPulse_eq_one_iff_dvd (Nat.mul_pos hK hp.pos) hpos).mpr
      (hx.symm ▸ Nat.mul_dvd_mul_left K hd)⟩
  · rintro ⟨⟨_,hy⟩,hp,hit⟩
    rw [bPulse_eq_one_iff_dvd (Nat.mul_pos hK hp.pos) hpos,hx,Nat.mul_dvd_mul_iff_left hK] at hit
    exact ⟨⟨hp,hit,Nat.ne_of_gt hu⟩,hy⟩

/-- Removing the short powers of u leaves either one large prime or no
large label. In the former case Y covers every label of the complement. -/
theorem terminal_complement {u R Y c : ℕ} (hy : Y ≤ R) (hv : u/(R+1) ≤ Y)
    (hc : c ∈ u.primeFactors) (hr : R < c) :
    u/c ≤ Y ∧ shortTerminalHead u Y = (u/c).primeFactors ∧
      (u.primeFactors.filter fun p => R < p) = {c} ∧ ¬ c*c ∣ u := by
  have hz : u/c ≤ Y := (Nat.div_le_div_left hr (Nat.succ_pos _)).trans hv
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hc
  have hu := Nat.pos_of_ne_zero hne
  have hpos := Nat.div_pos (Nat.le_of_dvd hu hd) hp.pos
  have ht (p : ℕ) (h : p ∈ (u/c).primeFactors) : p ≤ Y :=
    (Nat.le_of_dvd hpos (Nat.mem_primeFactors.mp h).2.1).trans hz
  have he : u.primeFactors = insert c (u/c).primeFactors := by
    calc
      u.primeFactors = (c*(u/c)).primeFactors := congrArg Nat.primeFactors (Nat.mul_div_cancel' hd).symm
      _ = _ := by rw [Nat.primeFactors_mul hp.ne_zero hpos.ne',hp.primeFactors]; simp
  refine ⟨hz,?_,?_,?_⟩
  · ext p
    rw [shortTerminalHead,he,Finset.mem_filter,Finset.mem_insert]
    exact ⟨fun h => h.1.resolve_left (fun h' => hr.not_ge ((h' ▸ h.2 : c ≤ Y).trans hy)),
      fun h => ⟨Or.inr h,ht p h⟩⟩
  · ext p
    rw [he,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun h' => h.2.not_ge ((ht p h').trans hy)),
      fun h => ⟨Or.inl h,h.symm ▸ hr⟩⟩
  · intro h
    have h' : c*c ∣ c*(u/c) := by rwa [Nat.mul_div_cancel' hd]
    exact hr.not_ge ((Nat.le_of_dvd hpos ((Nat.mul_dvd_mul_iff_left hp.pos).mp h')).trans
      (hz.trans hy))

/-- The weight can be computed additively, debiting the depth of every
short label and keeping the full mass of u in one term. -/
theorem terminal_tail_subtract {u R Y : ℕ} (hy : Y ≤ R) (hv : u/(R+1) ≤ Y)
    (w : ℕ → ℚ) :
    terminalTailWeight u R w =
      (∑ p ∈ u.primeFactors, (u.factorization p : ℚ)*w p) -
      ∑ p ∈ shortTerminalHead u R, (u.factorization p : ℚ)*w p := by
  have hf := Finset.sum_filter_add_sum_filter_not u.primeFactors (fun p => p ≤ R)
    (fun p => (u.factorization p : ℚ)*w p)
  simp only [not_le] at hf
  rw [shortTerminalHead,← hf,add_sub_cancel_left]
  refine Finset.sum_congr rfl fun c h => ?_
  obtain ⟨hc,hr⟩ := Finset.mem_filter.mp h
  obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hc
  have hs := (terminal_complement hy hv hc hr).2.2.2
  have h1 : 1 ≤ u.factorization c := (hp.dvd_iff_one_le_factorization hne).mp hd
  have h2 : ¬ 2 ≤ u.factorization c := by
    intro h
    exact hs (pow_two c ▸ (hp.pow_dvd_iff_le_factorization hne).mpr h)
  rw [show u.factorization c = 1 by linarith,Nat.cast_one,one_mul]

/-- The subtraction uses the exact Newtonian pulse depth at the
physical cofactor. A repeated label is removed at every active rung. -/
theorem terminal_tail_flicker {u R Y : ℕ} (hu : 1 ≤ u) (hy : Y ≤ R)
    (hv : u/(R+1) ≤ Y) (w : ℕ → ℚ) :
    terminalTailWeight u R w =
      (∑ p ∈ u.primeFactors, (eDepthExec u p : ℚ)*w p) -
      ∑ p ∈ shortTerminalHead u R, (eDepthExec u p : ℚ)*w p := by
  rw [terminal_tail_subtract hy hv]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [phaseSix_eDepthExec_eq_factorization hu (Nat.prime_of_mem_primeFactors hp)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [phaseSix_eDepthExec_eq_factorization hu
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]

def terminalGeode (u R Y T j : ℕ) (w : ℕ → ℚ) : ℚ :=
  let S := shortTerminalHead u Y
  if ∀ p ∈ S, T < p then
    (bonfPoly (2*j+1) S.card : ℚ) * terminalTailWeight u R w
  else 0

def terminalLoss (u R Y T j : ℕ) (w : ℕ → ℚ) : ℚ :=
  let S := shortTerminalHead u Y
  if ∀ p ∈ S, T < p then
    ((S.card-1).choose (2*j+1) : ℚ) * terminalTailWeight u R w
  else 0

/-- The two marked columns have only one error relative to the signed
odd polynomial. Its coefficient is explicit at every rank. -/
theorem coupled_terminal_geode {u R Y : ℕ} (hr : R < u)
    (hy : Y ≤ R) (hv : u/(R+1) ≤ Y) (T j : ℕ) (w : ℕ → ℚ) :
    terminalGeode u R Y T j w + terminalLoss u R Y T j w =
      if u.Prime then w u else 0 := by
  by_cases h : u.Prime
  · have he : shortTerminalHead u Y = ∅ := by
      simp [shortTerminalHead,h.primeFactors,hy.trans_lt hr]
    have ht : terminalTailWeight u R w = w u := by
      simp [terminalTailWeight,Finset.sum_filter,h.primeFactors,hr]
    simp [terminalGeode,terminalLoss,h,he,ht,bonfPoly_zero_right]
  rw [ite_eq_right h]
  by_cases he : (u.primeFactors.filter fun c => R < c) = ∅
  · simp [terminalGeode,terminalLoss,terminalTailWeight,he]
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
  have hh : 1 ≤ (shortTerminalHead u Y).card := by
    rw [hs]
    exact Finset.card_pos.mpr ⟨(u/c).minFac,Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hne',Nat.minFac_dvd _,hpos.ne'⟩⟩
  have hpw : (-1 : ℤ)^(2*j+1) = -1 := by rw [pow_succ,pow_mul];norm_num
  simp only [terminalGeode,terminalLoss,bonfPoly_eq_signed_choose_pred _ _ hh,hpw,
    Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  split <;> ring

/-- Nonzero loss requires at least d+1 distinct unfrozen primes in z.
The prospective threshold depends only on the reciprocal window. -/
theorem terminal_loss_horizon {u R Y T j : ℕ}
    (hy : Y ≤ R) (hv : u/(R+1) ≤ Y) (hb : Y < (T+1)^(2*j+2)) (w : ℕ → ℚ) :
    terminalLoss u R Y T j w = 0 := by
  simp only [terminalLoss]
  split
  · rename_i hg
    by_cases he : (u.primeFactors.filter fun c => R < c) = ∅
    · simp [terminalTailWeight,he]
    obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨hf,hc'⟩ := Finset.mem_filter.mp hc
    obtain ⟨hz,hs,_,_⟩ := terminal_complement hy hv hf hc'
    obtain ⟨hp,hd,hne⟩ := Nat.mem_primeFactors.mp hf
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd) hp.pos
    have hpow : (T+1)^(shortTerminalHead u Y).card ≤ Y := by
      calc
        _ = ∏ _p ∈ shortTerminalHead u Y, (T+1) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ shortTerminalHead u Y, p := by exact Finset.prod_le_prod (fun p hp => Nat.succ_le_of_lt (hg p hp))
        _ ≤ Y := by rw [hs]; exact (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _)).trans hz
    have hlt : (shortTerminalHead u Y).card < 2*j+2 := by
      by_contra! h
      exact hb.not_ge ((Nat.pow_le_pow_right (Nat.succ_pos _) h).trans hpow)
    have hl : (shortTerminalHead u Y).card - 1 < 2*j+1 :=
      lt_of_le_of_ne (by linarith [Nat.sub_le (shortTerminalHead u Y).card 1])
        (fun he => by
          have hge : 1 ≤ (shortTerminalHead u Y).card := by
            linarith [Nat.sub_le (shortTerminalHead u Y).card 1]
          linarith [Nat.sub_add_cancel hge])
    rw [Nat.choose_eq_zero_of_lt hl,Nat.cast_zero,zero_mul]
  · rfl

/-- One common head suffices for both orders. The short set in each
box only needs a cubic polynomial once the eighth-power cut holds. -/
theorem terminal_cubic_exact {u R V N T : ℕ} (hr : R < u)
    (hv : u ≤ V) (hn : V ≤ N) (hs : V < (R+1)*(R+1))
    (hT : N < (T+1)^8) (w : ℕ → ℚ) :
    terminalGeode u R (V/(R+1)) T 1 w = if u.Prime then w u else 0 := by
  let Y := V/(R+1)
  have hy : Y ≤ R := Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hs)
  have hyy : Y*Y ≤ V :=
    (Nat.mul_le_mul_left Y (hy.trans (Nat.le_succ _))).trans (Nat.div_mul_le_self V (R+1))
  have hb : Y < (T+1)^4 := by
    by_contra! h
    have hx := (Nat.mul_le_mul h h).trans (hyy.trans hn)
    rw [← pow_add] at hx
    exact hT.not_ge hx
  have hcut : u/(R+1) ≤ Y := Nat.div_le_div_right hv
  have he := coupled_terminal_geode hr hy hcut T 1 w
  rw [terminal_loss_horizon hy hcut hb w, add_zero] at he
  exact he

theorem terminal_loss_nonneg (u R Y T j : ℕ) {w : ℕ → ℚ} (hw : ∀ p, 0 ≤ w p) :
    0 ≤ terminalLoss u R Y T j w := by
  have hn : 0 ≤ terminalTailWeight u R w := Finset.sum_nonneg fun p _ => hw p
  simp only [terminalLoss]
  split
  · exact mul_nonneg (Nat.cast_nonneg _) hn
  · exact le_rfl

/-- Price the entire bank on the same finite rows, for arbitrary cuts
of the original low and high columns. No prime outcome is an input. -/
theorem joint_geode_balance (S : Finset (ℕ × ℕ)) (C A R Y : ℕ → ℕ → ℕ)
    (d : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ → ℚ) (T j : ℕ)
    (h : ∀ row ∈ S, 0 < row.1 ∧ C row.1 row.2 < row.2 ∧
      ∀ p ∈ row.1.primeFactors, p < row.2)
    (hc : ∀ a ∈ S, R a.1 a.2 < a.2 ∧ Y a.1 a.2 ≤ R a.1 a.2 ∧
      a.2/(R a.1 a.2+1) ≤ Y a.1 a.2) :
    jointColumn S C A d w markedLow + jointColumn S C A d w markedHigh =
      (∑ a ∈ S, terminalGeode a.2 (R a.1 a.2) (Y a.1 a.2) T j (w a.1 a.2)) +
      ∑ a ∈ S, terminalLoss a.2 (R a.1 a.2) (Y a.1 a.2) T j (w a.1 a.2) := by
  rw [jointColumn,jointColumn,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨hk,hc',hs⟩ := h a ha
  obtain ⟨hr,hy,hv⟩ := hc a ha
  rw [marked_terminal_prime_read hk hc' hs,coupled_terminal_geode hr hy hv]

/-- In the proper triprime bank the largest allowed short label is
strictly below q. The stage depends on the pair and the upper square. -/
theorem triprime_terminal_cut {q r u N : ℕ} (hqr : q < r)
    (hk : N < q*r) (hs : q*r*r ≤ N*N)
    (hl : N*N < q*r*u) (hu : q*r*u < (N+1)*(N+1)) :
    let Y := (N*(N+2)/(q*r))/(r+1)
    r < u ∧ Y < q ∧ Y ≤ r ∧ u/(r+1) ≤ Y := by
  intro Y
  have h := triprime_band_order hqr hk hs hl hu
  have hm : 0 < q*r := (Nat.zero_le N).trans_lt hk
  have h1 : u ≤ N*(N+2)/(q*r) := by
    rw [Nat.le_div_iff_mul_le hm]
    nlinarith
  have hh : Y < q := by
    rw [show Y = N*(N+2)/(q*r)/(r+1) by rfl,
      Nat.div_lt_iff_lt_mul (Nat.succ_pos r),Nat.div_lt_iff_lt_mul hm]
    have hx := Nat.mul_le_mul hk hk
    have hv := Nat.mul_le_mul_right (q*r) (Nat.mul_le_mul_left q (Nat.le_succ r))
    nlinarith
  exact ⟨h.2.1,hh,hh.le.trans hqr.le,Nat.div_le_div_right h1⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
