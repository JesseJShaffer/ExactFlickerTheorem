import Goldbach.Research.MirroredMUR.ShellHeadMatching
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Totient

/-! A uniform estimate on the late shell debits. Every earlier lower factor
lies in one physical interval and clears each previously installed wheel. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.PrimorialTailDensity

open Goldbach.Research
open Goldbach.Research.MirroredMUR
open PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos prime_dvd_primorialUpTo_iff derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)

/-- Earlier factor positions that clear both arms of the installed prefix. -/
def earlierBilateralPrefix (z S : ℕ) : Finset ℕ :=
  let W := primorialUpTo z
  (Finset.Ioc (shellSourceCutoff S) S).filter (fun q => W.Coprime q ∧ W.Coprime (2*(S+1)-q))

/-- The target phase of the earlier pair is preserved on the clipped
factor interval. Both quotient coordinates must clear the same primorial. -/
theorem earlier_tail_bilateral_prefix {z width S : ℕ} (pos : 0 < width)
    (earlier : z ≤ shellSourceCutoff S) :
    earlierTailSources width S ⊆ earlierBilateralPrefix z S := by
  intro q member
  let W := primorialUpTo z
  obtain ⟨win,above,top,_⟩ := Finset.mem_filter.mp member
  obtain ⟨_,prime,partner⟩ := (ForwardBitmapStepping.mem_frameWinners pos).mp win
  have unit {p : ℕ} (pp : p.Prime) (fresh : z < p) : W.Coprime p :=
    Nat.coprime_comm.mpr (pp.coprime_iff_not_dvd.mpr
      (fun hit => (not_le_of_gt fresh) ((prime_dvd_primorialUpTo_iff pp).mp hit)))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨above,top⟩,
    unit prime (lt_of_le_of_lt earlier above),
    unit partner (Nat.lt_sub_iff_add_lt.mpr (by linarith))⟩

/-- One complete wave has phi(W) possible lower factors. The final incomplete
wave costs at most one more full wave at any physical origin. -/
theorem clipped_tail_totient_bound {z width S : ℕ} (pos : 0 < width)
    (earlier : z ≤ shellSourceCutoff S) :
    let W := primorialUpTo z
    let L := S-shellSourceCutoff S
    (earlierTailSources width S).card ≤ W.totient*(L/W+1) := by
  intro W L
  let start := shellSourceCutoff S+1
  have sub : earlierTailSources width S ⊆ (Finset.Ico start (start+L)).filter (W.Coprime ·) := by
    intro q member
    obtain ⟨band,unit,_⟩ := Finset.mem_filter.mp (earlier_tail_bilateral_prefix pos earlier member)
    obtain ⟨above,top⟩ := Finset.mem_Ioc.mp band
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_,unit⟩
    dsimp [start,L]
    exact ⟨Nat.succ_le_of_lt above,
      by linarith [Nat.sub_add_cancel (show shellSourceCutoff S ≤ S by linarith)]⟩
  have Wpos : 0 < W := primorialUpTo_pos z
  exact (Finset.card_le_card sub).trans (Nat.Ico_filter_coprime_le start L Wpos.ne')

/-- Two advance bounds for the exact-target FTDM receiver. The first uses
the physical bilateral phases on both earlier intervals. The second uses
only the two installed wavelengths and the interval lengths. -/
theorem exact_fold_prefix_bounds {E L U width zl zu : ℕ} (pos : 0 < width)
    (low : 4 ≤ L) (high : 4 ≤ U) (left : zl ≤ shellSourceCutoff L) (right : zu ≤ shellSourceCutoff U)
    (C : Finset ℕ) (oriented : ∀ a ∈ C, 2 ≤ a ∧ a ≤ E/2) :
    let head := (pairedShellHead E L U C).card
    let hits := (C ∩ FlickerFTDMTransmission.frameWinners width E).card
    let wl := primorialUpTo zl
    let wu := primorialUpTo zu
    head ≤ hits+(earlierBilateralPrefix zl L).card+(earlierBilateralPrefix zu U).card ∧
      head ≤ hits+wl.totient*((L-shellSourceCutoff L)/wl+1)+wu.totient*((U-shellSourceCutoff U)/wu+1) := by
  intro head hits wl wu
  have budget : head ≤ hits+(earlierTailSources width L).card+(earlierTailSources width U).card :=
    paired_earlier_budget pos low high C oriented
  have phasesL := Finset.card_le_card (earlier_tail_bilateral_prefix pos left)
  have phasesU := Finset.card_le_card (earlier_tail_bilateral_prefix pos right)
  have unitsL := clipped_tail_totient_bound pos left
  have unitsU := clipped_tail_totient_bound pos right
  exact ⟨budget.trans (Nat.add_le_add (Nat.add_le_add_left phasesL hits) phasesU),
    budget.trans (Nat.add_le_add (Nat.add_le_add_left unitsL hits) unitsU)⟩

private theorem product_with_reciprocal_sum (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1-(p:ℝ)⁻¹))*(1+∑ p ∈ P, (p:ℝ)⁻¹) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    have inP : ∀ q ∈ P, q.Prime := fun q hq => primes q (Finset.mem_insert_of_mem hq)
    have product : 0 ≤ ∏ q ∈ P, (1-(q:ℝ)⁻¹) := by
      apply Finset.prod_nonneg
      intro q hq
      have one : (1:ℝ) ≤ q := by exact_mod_cast (inP q hq).one_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ one)
    have sum : 0 ≤ ∑ q ∈ P, (q:ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
    have inv : 0 ≤ (p:ℝ)⁻¹ := by positivity
    rw [Finset.prod_insert fresh, Finset.sum_insert fresh]
    calc
      _ = (∏ q ∈ P, (1-(q:ℝ)⁻¹))*((1-(p:ℝ)⁻¹)*(1+((p:ℝ)⁻¹+∑ q ∈ P, (q:ℝ)⁻¹))) := by ring
      _ ≤ (∏ q ∈ P, (1-(q:ℝ)⁻¹))*(1+∑ q ∈ P, (q:ℝ)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ product
        nlinarith only [mul_nonneg inv sum, sq_nonneg ((p:ℝ)⁻¹)]
      _ ≤ 1 := ih inP

/-- The native primorial wheel supplies arbitrarily small fractions of unit
phases. This only uses divergence of the sum of prime reciprocals. -/
theorem arbitrarily_sparse_primorial (k : ℕ) :
    ∃ z, 2*k*(primorialUpTo z).totient < primorialUpTo z := by
  have mass : ∃ z, (2*k:ℝ) < ∑ p ∈ Nat.primesLE z, (p:ℝ)⁻¹ := by
    by_contra! bounded
    apply not_summable_one_div_on_primes
    apply summable_of_sum_range_le (c := (2*k:ℝ))
    · intro n
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · intro n
      calc
        _ = ∑ p ∈ (Finset.range n).filter Nat.Prime, (p:ℝ)⁻¹ := by
          simp [Finset.sum_filter, Set.indicator_apply, one_div]
        _ ≤ ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨lt,prime⟩ := Finset.mem_filter.mp hp
            exact Nat.mem_primesLE.mpr ⟨(Finset.mem_range.mp lt).le,prime⟩
          · intros; positivity
        _ ≤ _ := bounded n
  obtain ⟨z,large⟩ := mass
  let W := primorialUpTo z
  have pos : 0 < W := primorialUpTo_pos z
  have factors : W.primeFactors = z.primesLE := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun h => ⟨(prime_dvd_primorialUpTo_iff h.1).mp h.2.1,h.1⟩,
      fun h => ⟨h.2,(prime_dvd_primorialUpTo_iff h.2).mpr h.1,pos.ne'⟩⟩
  have formula := Nat.totient_eq_mul_prod_factors W
  rw [factors] at formula
  have realFormula := congrArg (fun v : ℚ => (v:ℝ)) formula
  push_cast at realFormula
  have unitBound := product_with_reciprocal_sum z.primesLE (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  have avail : (W.totient:ℝ)*(1+∑ p ∈ z.primesLE, (p:ℝ)⁻¹) ≤ W := by
    calc
      _ = (W:ℝ)*((∏ p ∈ z.primesLE, (1-(p:ℝ)⁻¹))*(1+∑ p ∈ z.primesLE, (p:ℝ)⁻¹)) := by
        rw [realFormula, mul_assoc]
      _ ≤ (W:ℝ)*1 := mul_le_mul_of_nonneg_left unitBound (by positivity)
      _ = _ := mul_one _
  have positive : (0:ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr pos
  have strict : (2*(k:ℝ))*(W.totient:ℝ) < W := by
    calc
      _ < (1+∑ p ∈ z.primesLE, (p:ℝ)⁻¹)*(W.totient:ℝ) := mul_lt_mul_of_pos_right (by linarith) positive
      _ ≤ _ := by rwa [mul_comm]
  exact ⟨z, by exact_mod_cast strict⟩

/-- Effective at the indicated shell as soon as the chosen stage has the
required unit density. The displayed threshold works at every later shell. -/
theorem earlier_tail_sparse_at_stage {k z S width : ℕ}
    (sparse : 2*k*(primorialUpTo z).totient < primorialUpTo z)
    (large : max 9 (max (2*z) ((primorialUpTo z+1)^2)) ≤ S) (pos : 0 < width) :
    k*(earlierTailSources width S).card < S-shellSourceCutoff S := by
  let W := primorialUpTo z
  have wpos : 0 < W := primorialUpTo_pos z
  change max 9 (max (2*z) ((W+1)^2)) ≤ S at large
  obtain ⟨nine, rest⟩ := max_le_iff.mp large
  obtain ⟨twice, room⟩ := max_le_iff.mp rest
  let t := (2*S+3).sqrt
  have lower : 4 ≤ t := Nat.le_sqrt.mpr (by linarith)
  have square : t*t ≤ 2*S+3 := Nat.sqrt_le _
  have half := Nat.mul_le_mul_right t lower
  have ht : t ≤ S+1 := by linarith
  have hcut : S+1-t+t = S+1 := Nat.sub_add_cancel ht
  have starts : z ≤ shellSourceCutoff S := by change z ≤ S+1-t; linarith
  let L := S-shellSourceCutoff S
  have enough : W ≤ L := by
    have root : W+1 ≤ t := Nat.le_sqrt.mpr (by rw [← sq]; linarith)
    change W ≤ S-(S+1-t)
    have hsub : S-(S+1-t)+(S+1-t) = S := Nat.sub_add_cancel (by linarith)
    linarith
  have count : (earlierTailSources width S).card ≤ W.totient*(L/W+1) := clipped_tail_totient_bound pos starts
  have one : 1 ≤ L/W := (Nat.one_le_div_iff wpos).mpr enough
  change 2*k*W.totient < W at sparse
  calc
    k*(earlierTailSources width S).card ≤ k*(W.totient*(L/W+1)) := Nat.mul_le_mul_left k count
    _ ≤ (2*k*W.totient)*(L/W) := by
      calc
        _ = (k*W.totient)*(L/W+1) := by ring
        _ ≤ (k*W.totient)*(2*(L/W)) := Nat.mul_le_mul_left _ (by linarith)
        _ = _ := by ring
    _ < W*(L/W) := Nat.mul_lt_mul_of_pos_right sparse one
    _ ≤ L := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self L W

/-- Little-o in integer form, uniform in the positive FTDM receiver width. -/
theorem earlier_tail_uniformly_sparse (k : ℕ) :
    ∃ N, ∀ S ≥ N, ∀ width, 0 < width → k*(earlierTailSources width S).card < S-shellSourceCutoff S := by
  obtain ⟨z,sparse⟩ := arbitrarily_sparse_primorial k
  exact ⟨_,fun _ large _ pos => earlier_tail_sparse_at_stage sparse large pos⟩

/-- Positive head mass on the scale of the square-root-wide source band
forces occupation, simultaneously at every sufficiently large such shell. -/
theorem shell_prime_of_head_fraction (k : ℕ) :
    ∃ N, ∀ S ≥ N, S-shellSourceCutoff S ≤ k*(oddShellHead S).card →
      ∃ p, p.Prime ∧ S^2 < p ∧ p < (S+1)^2 := by
  obtain ⟨N,eventual⟩ := earlier_tail_uniformly_sparse k
  refine ⟨max 4 N,?_⟩
  intro S big head
  have large : 4 ≤ S := le_trans (le_max_left 4 N) big
  have small := eventual S (le_trans (le_max_right 4 N) big) 1 Nat.one_pos
  have surplus : (earlierTailSources 1 S).card < (oddShellHead S).card :=
    Nat.lt_of_mul_lt_mul_left (small.trans_le head)
  have balance := shell_head_balance (width := 1) Nat.one_pos large
  obtain ⟨p,member⟩ := Finset.card_pos.mp (show 0 < (shortShellForecast S).card by linarith)
  rw [short_shell_forecast_eq_primes (by linarith)] at member
  obtain ⟨clip,prime⟩ := Finset.mem_filter.mp member
  exact ⟨p,prime,Finset.mem_Ioo.mp clip⟩

/-- At fixed target phase, a matched head of the indicated size beats both
earlier tails uniformly for all sufficiently large source shells. The
companion function can be the exact reflection or a bounded-slack matching. -/
theorem matched_pair_of_head_fraction (k : ℕ) :
    ∃ N, ∀ L ≥ N, ∀ U ≥ N, ∀ (D : Finset ℕ) (f : ℕ → ℕ),
      Set.InjOn f D → D ⊆ oddShellHead L → (∀ a ∈ D, f a ∈ oddShellHead U) →
      (L-shellSourceCutoff L)+(U-shellSourceCutoff U) ≤ k*D.card →
      ∃ a ∈ D, a.Prime ∧ (f a).Prime := by
  obtain ⟨N,eventual⟩ := earlier_tail_uniformly_sparse k
  refine ⟨max 4 N,?_⟩
  intro L hl U hu D f distinct lower upper room
  have a := eventual L (le_trans (le_max_right 4 N) hl) 1 Nat.one_pos
  have b := eventual U (le_trans (le_max_right 4 N) hu) 1 Nat.one_pos
  have bound := (Nat.add_lt_add a b).trans_le room
  rw [← Nat.mul_add] at bound
  have strict := Nat.lt_of_mul_lt_mul_left bound
  have paid := matched_shell_head_budget (width := 1) Nat.one_pos
    (le_trans (le_max_left 4 N) hl) (le_trans (le_max_left 4 N) hu)
    D f distinct lower upper
  obtain ⟨n,hit⟩ := Finset.card_pos.mp (show 0 < (D.filter (fun a => a.Prime ∧ (f a).Prime)).card by linarith)
  exact ⟨n,Finset.mem_filter.mp hit⟩

private theorem seven_wheel_parameters : primorialUpTo 7 = 210 ∧ (210:ℕ).totient = 48 := by
  have generators : derivedGeneratorFinset 7 = {2,3,5,7} := by
    ext p
    rw [mem_derivedGeneratorFinset_iff_prime]
    by_cases small : p ≤ 7
    · interval_cases p <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        exact False.elim (small h.1)
      · rintro (rfl | rfl | rfl | rfl) <;> exact False.elim (small (by norm_num))
  constructor
  · norm_num [primorialUpTo,generators]
  · rw [show 210=30*7 by rfl, Nat.totient_mul (by norm_num : Nat.Coprime 30 7),
      show 30=6*5 by rfl, Nat.totient_mul (by norm_num : Nat.Coprime 6 5),
      show 6=2*3 by rfl, Nat.totient_mul (by norm_num : Nat.Coprime 2 3)]
    norm_num [Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three,
      Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 7)]

/-- Numerical source-stage parameters with an unrestricted shell index. -/
theorem half_band_after_44521 {width S : ℕ} (large : 44521 ≤ S) (pos : 0 < width) :
    2*(earlierTailSources width S).card < S-shellSourceCutoff S := by
  obtain ⟨wave,units⟩ := seven_wheel_parameters
  have threshold : max 9 (max (2*7) ((primorialUpTo 7+1)^2)) = 44521 := by norm_num [wave]
  exact earlier_tail_sparse_at_stage (z := 7) (by rw [wave,units]; norm_num) (by rwa [threshold]) pos

/-- The source-only 210-wave rule tested on the 3.965-billion target band. -/
theorem exact_fold_210_bound {E L U width : ℕ} (pos : 0 < width) (low : 4 ≤ L) (high : 4 ≤ U)
    (left : 7 ≤ shellSourceCutoff L) (right : 7 ≤ shellSourceCutoff U)
    (C : Finset ℕ) (oriented : ∀ a ∈ C, 2 ≤ a ∧ a ≤ E/2) :
    (pairedShellHead E L U C).card ≤ (C ∩ FlickerFTDMTransmission.frameWinners width E).card +
      48*((L-shellSourceCutoff L)/210+1)+48*((U-shellSourceCutoff U)/210+1) := by
  obtain ⟨wave,units⟩ := seven_wheel_parameters
  simpa only [wave,units] using (exact_fold_prefix_bounds pos low high left right C oriented).2

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.PrimorialTailDensity
