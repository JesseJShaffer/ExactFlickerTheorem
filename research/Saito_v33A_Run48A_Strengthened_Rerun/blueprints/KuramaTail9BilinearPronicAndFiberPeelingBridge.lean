module
public import Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
public import Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTail9BilinearPronicAndFiberPeelingBridge
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge (MacroStripCertificateV2)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge (WaveShearTuple)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (HeadRough)
@[expose] public section

theorem quadratic_strip (b c q u : ℤ) :
    (b*q+c*u)^2 = 4*b*c*(q*u)+(b*q-c*u)^2 := by ring

theorem clipped_strip_iff {b c q u L U : ℤ} (hb : 0 < b) (hc : 0 < c) :
    (L ≤ q*u ∧ q*u ≤ U) ↔
      ((b*q+c*u)^2 - 4*b*c*U ≤ (b*q-c*u)^2 ∧
       (b*q-c*u)^2 ≤ (b*q+c*u)^2 - 4*b*c*L) := by
  have h := quadratic_strip b c q u
  have hpos : 0 < 4*b*c := by positivity
  constructor
  · rintro ⟨hl, hu⟩
    have hl' := mul_le_mul_of_nonneg_left hl hpos.le
    have hu' := mul_le_mul_of_nonneg_left hu hpos.le
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨(mul_le_mul_left hpos).mp (by linarith),
      (mul_le_mul_left hpos).mp (by linarith)⟩

-- Use positive cardinality balance, including parallel physical edges.
theorem fixed_fiber_cycle_rank_floor {e v k R : ℕ}
    (h : e+k = v+R) (hv : v ≤ 50) (hk : 1 ≤ k) : e ≤ 49+R := by
  linarith

theorem leaf_removal_balance {e v k R e' v' : ℕ}
    (h : e+k = v+R) (he : e = e'+1) (hv : v = v'+1) : e'+k = v'+R := by
  linarith

theorem isolated_edge_removal_balance {e v k R e' v' k' : ℕ}
    (h : e+k = v+R) (he : e = e'+1) (hv : v = v'+2) (hk : k = k'+1) :
    e'+k' = v'+R := by linarith

-- Concrete micro strip, charged in candidate visits only, not total work.
def microI : Finset ℕ := {0}
def microPairs (_ : ℕ) : Finset (ℕ × ℕ) := {(5,13),(7,11)}
def microR : Finset ℕ := {65,67,71,73,77}
def microTrace : Finset ℕ := {5,6,7,8}
def microEval (t : ℕ) (tr : Finset ℕ) : Finset (ℕ × ℕ) :=
    (tr.filter (fun q => q ≤ t-q ∧ 65 ≤ q*(t-q) ∧ q*(t-q) ≤ 77 ∧
      q % 2 = 1 ∧ q % 3 ≠ 0 ∧ (t-q) % 2 = 1 ∧ (t-q) % 3 ≠ 0)).image
      (fun q => (q,t-q))
def microWave (p : ℕ × ℕ) : WaveShearTuple :=
    (p.1*p.2/30,p.1*p.2%30,p.1,p.2,0)

theorem micro_eval_exact : microEval 18 microTrace = microPairs 0 := by
  norm_num [microEval, microTrace, microPairs]

private theorem rough5_of_no23 {x : ℕ} (h2 : ¬ 2 ∣ x) (h3 : ¬ 3 ∣ x) :
    HeadRough 5 x := by
  intro p hp hd
  by_contra hn
  have hlo := hp.two_le
  have hhi : p ≤ 4 := by linarith
  interval_cases p <;> norm_num at hp hd h2 h3 ⊢
  all_goals contradiction

private theorem rough5_no23 {x : ℕ} (h : HeadRough 5 x) : ¬ 2 ∣ x ∧ ¬ 3 ∣ x := by
  constructor
  · intro hd; have hh := h 2 (by norm_num) hd; norm_num at hh
  · intro hd; have hh := h 3 (by norm_num) hd; norm_num at hh

theorem micro_pair_cover (q u : ℕ) (hl : 65 ≤ q*u) (hu : q*u ≤ 77)
    (hq : 5 ≤ q) (hqu : q ≤ u) (hrq : HeadRough 5 q) (hru : HeadRough 5 u) :
    (q,u) ∈ microI.biUnion microPairs := by
  have hq2 := Nat.mul_le_mul_left q hqu
  have hq8 : q ≤ 8 := by nlinarith
  have hu5 := le_trans hq hqu
  have h5u := Nat.mul_le_mul_right u hq
  have hu15 : u ≤ 15 := by linarith
  obtain ⟨hq2',hq3⟩ := rough5_no23 hrq
  obtain ⟨hu2',hu3⟩ := rough5_no23 hru
  interval_cases q <;> interval_cases u <;>
    norm_num [microI, microPairs] at hl hu hq2' hq3 hu2' hu3 ⊢

theorem micro_candidate_visit_certificate :
    MacroStripCertificateV2 65 77 5 5 microI microPairs (fun _ => 2) microR
      (fun _ => microTrace) (fun _ q => 5 ≤ q ∧ q ≤ 8) 30 microWave
      (fun _ => 18) (fun _ => microTrace) microEval (fun tr => tr.card) 4 44 := by
  constructor
  · refine ⟨by norm_num, ?_, micro_pair_cover, ?_⟩
    · intro x hx
      simp [microR] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by norm_num, by norm_num, rough5_of_no23 (by norm_num) (by norm_num)⟩
    · intro i hi; norm_num [microPairs]
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi q; constructor
      · intro h; simp [microTrace] at h; rcases h with rfl | rfl | rfl | rfl <;> norm_num
      · intro h; have h1 := h.1; have h2 := h.2; interval_cases q <;> simp [microTrace]
    · intro i hi; norm_num [microTrace]
    · intro i hi p hp; simp [microPairs] at hp
      rcases hp with rfl | rfl <;> simp [microTrace]
  · refine ⟨by norm_num, ?_⟩
    intro i hi p hp; simp [microPairs] at hp
    rcases hp with rfl | rfl <;> norm_num [microWave]
  · refine ⟨?_, ?_, by norm_num⟩
    · intro i hi; simpa [microPairs] using micro_eval_exact
    · norm_num [microI, microTrace]

-- Every true occupied address crosses one of the three cut components.
theorem physical_residue_cut_card_bound (C S L R : Finset ℕ) (p q a b : ℕ)
    (hCS : C ⊆ S) (hL : (C.filter fun x => x % p ∉ L).card ≤ a)
    (hR : (C.filter fun x => x % q ∈ R).card ≤ b) :
    C.card ≤ a + b + (S.filter fun x => x % p ∈ L ∧ x % q ∉ R).card := by
  let X := C.filter fun x => x % p ∉ L
  let Y := C.filter fun x => x % q ∈ R
  let Z := S.filter fun x => x % p ∈ L ∧ x % q ∉ R
  have hcover : C ⊆ (X ∪ Y) ∪ Z := by
    intro x hx
    by_cases hl : x % p ∈ L
    · by_cases hr : x % q ∈ R
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hr⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hCS hx,hl,hr⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hl⟩))))
  exact le_trans (Finset.card_le_card hcover) (le_trans (Finset.card_union_le _ _)
    (le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) Z.card)
      (Nat.add_le_add_right (Nat.add_le_add hL hR) Z.card)))

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTail9BilinearPronicAndFiberPeelingBridge
