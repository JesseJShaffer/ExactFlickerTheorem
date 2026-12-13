module

public import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


/-- Twice the takeover ratio is d. Use d = 2, 3, 4 for the ordinary,
dual-first, and triple-first relays. Only heights that physically fit enter. -/
def StagePass (d n : ℕ) : Prop :=
  ∀ N, d * genPrimorial n ≤ 2*N → 2*N < d * genPrimorial (n+1) →
    markStart (genPrimorial n) N < JhSq (genPrimorial n) (markHeight (genPrimorial n) N)

theorem ruler_step (n : ℕ) :
    genPrimorial (n+1) = genPrimeAt (n+1) * genPrimorial n ∧
    genPrimorial n < genPrimorial (n+1) := by
  refine ⟨genPrimorial_succ n,?_⟩
  rw [genPrimorial_succ]
  exact lt_mul_of_one_lt_left (by linarith [genPrimorial_two_le n]) (genPrimeAt_prime _).one_lt

theorem ruler_unbounded (n : ℕ) : n+2 ≤ genPrimorial n := by
  induction n with
  | zero => exact genPrimorial_two_le 0
  | succ n ih => linarith [(ruler_step n).2]

/-- Select the last generated stage whose lower endpoint has arrived.
The upper endpoint belongs to the promoted stage. -/
theorem ruler_interval {d b N : ℕ} (hd : 2 ≤ d)
    (hn : d * genPrimorial b ≤ 2*N) :
    ∃ n, b ≤ n ∧ d * genPrimorial n ≤ 2*N ∧ 2*N < d * genPrimorial (n+1) := by
  let P := fun i => d * genPrimorial i ≤ 2*N
  have hb : b ≤ N := by nlinarith [ruler_unbounded b]
  let n := Nat.findGreatest P N
  have hl : P n := Nat.findGreatest_spec hb hn
  refine ⟨n,Nat.le_findGreatest hb hn,hl,lt_of_not_ge ?_⟩
  intro he
  have hi : n+1 ≤ N := by nlinarith [ruler_unbounded (n+1)]
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self n) hi he

theorem half_bands_to_stage {d n : ℕ} (hd : 2 ≤ d)
    (hb : ∀ k, d ≤ k → k < d * genPrimeAt (n+1) → HalfBandPass (genPrimorial n) k) :
    StagePass d n := by
  intro N hl hu
  have hw := genPrimorial_two_le n
  have hw' : 0 < genPrimorial n := by linarith
  let k := 2*N / genPrimorial n
  have hk : d ≤ k := (Nat.le_div_iff_mul_le hw').mpr hl
  have hu' : k < d * genPrimeAt (n+1) := by
    rw [(ruler_step n).1,← mul_assoc] at hu
    exact (Nat.div_lt_iff_lt_mul hw').mpr hu
  exact half_band_pass hw (hd.trans hk) (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self k)) (hb k hk hu')

theorem integer_bands_to_stage {d n : ℕ} (hd : 1 ≤ d)
    (hb : ∀ m, d ≤ m → m < d * genPrimeAt (n+1) →
      markStart (genPrimorial n) ((m+1)*genPrimorial n-1) < JhSq (genPrimorial n) (2*m-1)) :
    StagePass (2*d) n := by
  intro N hl hu
  have hw := genPrimorial_two_le n
  have hw' : 0 < genPrimorial n := by linarith
  let m := N / genPrimorial n
  have hm : d ≤ m := (Nat.le_div_iff_mul_le hw').mpr (by linarith)
  have hu' : m < d * genPrimeAt (n+1) := by
    rw [(ruler_step n).1] at hu
    apply (Nat.div_lt_iff_lt_mul hw').mpr
    linarith
  exact integer_band_pass hw (hd.trans hm) (Nat.div_mul_le_self _ _)
    ((Nat.div_lt_iff_lt_mul hw').mp (Nat.lt_succ_self m)) (hb m hm hu')

/-- The geometry and stage selection are unconditional. The hypotheses
separate finite anchors from the infinite family of square-gap inequalities. -/
theorem option_c_relay {d b : ℕ} (hd : 2 ≤ d)
    (base : ∀ N, 1 ≤ N → 2*N < d*genPrimorial b → ShellPrime N)
    (step : ∀ n, b ≤ n → StagePass d n) :
    ∀ N, 1 ≤ N → ShellPrime N := by
  intro N hn
  rcases lt_or_ge (2*N) (d*genPrimorial b) with hu | hl
  · exact base N hn hu
  obtain ⟨n,hb,hlo,hhi⟩ := ruler_interval hd hl
  have hw := genPrimorial_two_le n
  have hfit : d-1 ≤ markHeight (genPrimorial n) N := by
    apply half_width_fit (by linarith)
    rw [Nat.sub_add_cancel (show 1 ≤ d by linarith)]
    exact hlo
  have hh := (Nat.sub_pos_of_lt (show 1 < d from hd)).trans_le hfit
  exact marked_shell_prime hw hh le_rfl (step n hb N hlo hhi)

end

end ExactFlickerTheorem.Research.FirstWave
