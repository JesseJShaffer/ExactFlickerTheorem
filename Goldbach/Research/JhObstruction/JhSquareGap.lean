module

public import Goldbach.Research.JhObstruction.JhPlacement
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


/-- The entire half-open interval lies strictly between consecutive squares.
This predicate still permits nonsquare multiples of prime powers. -/
def SquareGap (W t h : ℕ) : Prop :=
  let n := Nat.sqrt (t * W)
  n * n < t * W ∧ (t + h) * W ≤ (n + 1) * (n + 1)

instance instSquareGap (W t h : ℕ) : Decidable (SquareGap W t h) := by
  unfold SquareGap
  infer_instance

theorem gap_of_shell {W t h n : ℕ} (hl : n * n < t * W)
    (hu : (t + h) * W ≤ (n + 1) * (n + 1)) (hh : 0 < h) (hw : 0 < W) :
    SquareGap W t h := by
  have he : Nat.sqrt (t * W) = n := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr ((Nat.mul_lt_mul_of_pos_right
        (show t < t + h by linarith) hw).trans_le hu))
    · exact Nat.le_sqrt.mpr hl.le
  unfold SquareGap
  rw [he]
  exact ⟨hl,hu⟩

theorem gap_excludes_square {W t h x : ℕ} (hg : SquareGap W t h)
    (hx : x ∈ spanW W t h) (a : ℕ) : a * a ≠ x := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
  intro he
  have ha := hg.1.trans_le hl
  have hb := hu.trans_le hg.2
  rw [← he] at ha hb
  rcases le_or_gt a (Nat.sqrt (t * W)) with he' | he'
  · exact (Nat.not_lt_of_ge (Nat.mul_le_mul he' he')) ha
  · exact (Nat.not_lt_of_ge (Nat.mul_le_mul he' he')) hb

/-- Place the factorial progression strictly above a square of a multiple of W. -/
theorem factorial_gap_obstruction {W h : ℕ} (hw : 2 ≤ W) (hh : 0 < h) :
    ∃ t, 1 ≤ t ∧ Blocked W t h ∧ SquareGap W t h := by
  let a := ((h + 1) * W).factorial
  let b := a * (h + 1)
  let n := b * W
  let t := b * b * W + 1
  have ha : 1 ≤ a := Nat.factorial_pos _
  have hb : h + 1 ≤ b := by unfold b; nlinarith
  have hn : (h + 1) * W ≤ n := Nat.mul_le_mul_right W hb
  have hn' : 0 < n := by nlinarith
  have h1 : t * W = n * n + W := by unfold t n; ring
  have h2 : (t + h) * W = n * n + (h + 1) * W := by rw [add_mul,h1]; ring
  refine ⟨t,Nat.succ_pos _,?_,gap_of_shell (n := n) (by linarith)
    (by nlinarith) hh (by linarith)⟩
  intro x hx hp
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
  have hy : W ≤ x - n*n := Nat.le_sub_of_add_le (by linarith)
  have he := Nat.sub_add_cancel (show n*n ≤ x by linarith)
  have hd : x - n*n ∣ a := Nat.dvd_factorial (by linarith) (by linarith)
  have hn'': x - n*n ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have hx' : x - n*n ∣ x := by
    have hdx := dvd_add (dvd_refl (x - n*n)) (dvd_mul_of_dvd_left hn'' n)
    rwa [he] at hdx
  rcases hp.eq_one_or_self_of_dvd _ hx' with e | e <;> nlinarith

def JhSq (W h : ℕ) : ℕ :=
  if ha : 2 ≤ W ∧ 0 < h then Nat.find (factorial_gap_obstruction ha.1 ha.2) else 0

theorem first_gap_obstruction {W h : ℕ} (hw : 2 ≤ W) (hh : 0 < h) :
    1 ≤ JhSq W h ∧ Blocked W (JhSq W h) h ∧ SquareGap W (JhSq W h) h ∧
    ∀ t, 1 ≤ t → t < JhSq W h → SquareGap W t h → ¬ Blocked W t h := by
  rw [JhSq, dite_eq_left ⟨hw,hh⟩]
  have he := factorial_gap_obstruction hw hh
  exact ⟨(Nat.find_spec he).1,(Nat.find_spec he).2.1,(Nat.find_spec he).2.2,
    fun _ ht hlt hg hd => Nat.find_min he hlt ⟨ht,hd,hg⟩⟩

theorem Jh_le_JhSq {W h : ℕ} (hw : 2 ≤ W) (hh : 0 < h) : Jh W h ≤ JhSq W h := by
  obtain ⟨ht,hb,_⟩ := first_gap_obstruction hw hh
  exact le_of_not_gt fun he => (first_obstruction hw hh).2.2 _ ht he hb

theorem board_odd {W t h x : ℕ} (hw : 2 ∣ W) (hx : x ∈ board W t h) :
    x % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with he | he
  · exact False.elim (outside_prefix (Finset.mem_filter.mp hx).2 Nat.prime_two
      (Nat.dvd_iff_mod_eq_zero.mpr he) hw)
  · exact he

theorem odd_factor_separation {x p : ℕ} (ho : x % 2 = 1) (hd : p ∣ x)
    (hle : p ≤ x / p) (hne : p * p ≠ x) : p + 2 ≤ x / p := by
  have he := Nat.mul_div_cancel' hd
  have hlt : p < x / p := lt_of_le_of_ne hle (fun eq => hne (by rwa [← eq] at he))
  by_contra h
  have he' : x / p = p + 1 := by linarith
  rw [he'] at he
  rw [← he, Nat.mul_mod, Nat.add_mod] at ho
  rcases Nat.mod_two_eq_zero_or_one p with e | e <;> norm_num [e] at ho

theorem gap_screened_pincer {W t h x p U : ℕ} {S : Finset ℕ}
    (hw : 2 ∣ W) (hg : SquareGap W t h) (hs : S ⊆ board W t h)
    (hp : p.Prime) (hx : x ∈ screened S p U) :
    p + 2 ≤ x / p ∧ p * (p + 2) ≤ x ∧
    ((Topologies.Domains.PvenDomains.unitYV4 x = p ∧
      Topologies.GeometricTopologies.squareYV4 x = p) ↔
     ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 x ∨ x / p = p * p) := by
  obtain ⟨ha,hd,hu,_⟩ := Finset.mem_filter.mp hx
  have hc := Finset.mem_filter.mp (hs ha)
  have hsep := odd_factor_separation (board_odd hw (hs ha)) hd hu
    (gap_excludes_square hg hc.1 p)
  have hne : p ≠ 2 := by
    rintro rfl
    exact outside_prefix hc.2 hp hd hw
  exact ⟨hsep,(Nat.mul_le_mul_left p hsep).trans (Nat.mul_div_cancel' hd).le,
    screened_pincer hp (Nat.odd_iff.mp (hp.odd_of_ne_two hne)) hx (by linarith)⟩

end

end ExactFlickerTheorem.Research.FirstWave
