module

public import Goldbach.Research.JhObstruction.JhSquareGap
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open Topologies.ModularTopologies FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open LimitsAndBounds.CompositeKnowledgeRules LimitsAndBounds.LPFownershipRules
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.PrimeWavePulseGeneratorSource


open ExactSpecies.RSC_canonicalDefinitions
open Topologies.Domains.PvenDomains Topologies.GeometricTopologies

/-- Removing the square addresses is safe even on a block crossing a square. -/
def nonsquares (S : Finset ℕ) := S.filter (fun x => Nat.sqrt x * Nat.sqrt x ≠ x)

theorem nonsquare_ne {S : Finset ℕ} {x : ℕ} (hx : x ∈ nonsquares S) (a : ℕ) :
    a * a ≠ x := by
  intro he
  have h := (Finset.mem_filter.mp hx).2
  rw [← he,Nat.sqrt_eq] at h
  exact h rfl

theorem gap_board {W t h : ℕ} (hg : SquareGap W t h) :
    nonsquares (board W t h) = board W t h := by
  exact Finset.filter_true_of_mem fun x hx =>
    gap_excludes_square hg (Finset.mem_filter.mp hx).1 _

theorem prime_projection_nonsquares {S : Finset ℕ} (hl : ∀ x ∈ S, 2 ≤ x) :
    primeLanes (nonsquares S) = primeLanes S := by
  ext x
  by_cases hx : x ∈ S
  · rw [prime_lane_mem (hl x hx),prime_lane_mem (hl x hx)]
    refine ⟨fun ha => ⟨(Finset.mem_filter.mp ha.1).1,ha.2⟩,?_⟩
    rintro ⟨ha,hp⟩
    refine ⟨Finset.mem_filter.mpr ⟨ha,?_⟩,hp⟩
    intro he
    have hd : Nat.sqrt x ∣ x := by
      have hm := dvd_mul_right (Nat.sqrt x) (Nat.sqrt x)
      rwa [he] at hm
    have ht := hp.two_le
    rcases hp.eq_one_or_self_of_dvd _ hd with he' | he' <;> nlinarith
  · simp [primeLanes,nonsquares,hx]

/-- The frozen bank is sufficient to generate the entire reciprocal list.
Even p and u above z only need tests through z in this list. -/
theorem reciprocal_prime_bank {U z u : ℕ} (hc : U < (z+1)*(z+1)*(z+1))
    (hl : z < u) (h2 : 2 ≤ u) (hu : u ≤ U / (z+1)) :
    u.Prime ↔ ∀ a ∈ Finset.Icc 2 z, a.Prime → ¬ a ∣ u := by
  constructor
  · intro hp a ha _ hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp ha
    rcases hp.eq_one_or_self_of_dvd a hd with he | he <;> linarith
  · intro ha
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by linarith : 0 < u) hn
    rw [pow_two] at hsq
    have hlt := (Nat.div_lt_iff_lt_mul (Nat.succ_pos z)).mpr hc
    have hm : u.minFac ≤ z := le_of_not_gt fun he =>
      (Nat.not_lt_of_ge (Nat.mul_self_le_mul_self he)) (hsq.trans_lt (hu.trans_lt hlt))
    have hp := Nat.minFac_prime (by linarith : u ≠ 1)
    exact ha _ (Finset.mem_Icc.mpr ⟨hp.two_le,hm⟩) hp (Nat.minFac_dvd u)

/-- A source beyond the cube cutoff leaves no room for a composite cofactor
on a first-owner row. Repeated-factor rows other than squares are early. -/
theorem terminal_prime_cofactor {p z U x : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hc : U < (z+1)*(z+1)*(z+1)) (hz : z < p)
    (hu : x ≤ U) (hx : x ∈ screened S p U) : (x/p).Prime := by
  obtain ⟨_,hd,hpu,hgate⟩ := Finset.mem_filter.mp hx
  have hmul := (Nat.mul_div_cancel' hd).le.trans hu
  have he : x/p ≤ U/(z+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hz).trans hmul
  apply (reciprocal_prime_bank hc (hz.trans_le hpu) (hp.two_le.trans hpu) he).mpr
  intro a ha hpr had
  obtain ⟨h2,hz'⟩ := Finset.mem_Icc.mp ha
  have hlt : a < p := hz'.trans_lt hz
  have hh := Nat.minFac_sq_le_self (n := x/p) (hp.pos.trans_le hpu)
    (fun h => (h.eq_one_or_self_of_dvd a had).elim hpr.ne_one (hlt.trans_le hpu).ne)
  rw [pow_two] at hh
  have hpr' := Nat.minFac_prime (show x/p ≠ 1 from (hp.one_lt.trans_le hpu).ne')
  have hle := Nat.minFac_le_of_dvd h2 had
  exact hgate _ (Finset.mem_Icc.mpr ⟨hpr'.two_le, le_min
    (Nat.le_sub_one_of_lt (hle.trans_lt hlt))
    (Nat.le_sqrt.mpr (hh.trans (Nat.div_le_div_right hu)))⟩) hpr' (Nat.minFac_dvd _)

theorem terminal_pincer {x p U z : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (ho : x % 2 = 1) (hu : x ≤ U) (hc : U < (z+1)*(z+1)*(z+1)) (hz : z < p)
    (hx : x ∈ screened (nonsquares S) p U) :
    p + 2 ≤ x / p ∧ (x/p).Prime ∧ IsPurePk 2 x ∧
    (unitYV4 x = p ∧ squareYV4 x = p) ∧ x / p ≠ p * p := by
  obtain ⟨ha,hd,hle,_⟩ := Finset.mem_filter.mp hx
  have hs := odd_factor_separation ho hd hle (nonsquare_ne ha p)
  have hpr := terminal_prime_cofactor hp hc hz hu hx
  have hl : p < x/p := by linarith
  have hk := (pure_two_cofactor hp hl (Nat.mul_div_cancel' hd).symm).mpr hpr
  have hpo : p ≠ 2 := by
    rintro rfl
    rw [Nat.mod_eq_zero_of_dvd hd] at ho
    contradiction
  refine ⟨hs,hpr,hk,(screened_pincer hp (Nat.odd_iff.mp (hp.odd_of_ne_two hpo))
    hx hl).mpr (Or.inl hk),?_⟩
  intro he
  rw [he] at hpr
  exact (Nat.not_prime_mul hp.ne_one hp.ne_one) hpr

end

end ExactFlickerTheorem.Research.FirstWave
