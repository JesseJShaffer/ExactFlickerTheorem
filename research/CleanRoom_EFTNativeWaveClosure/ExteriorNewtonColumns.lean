module

public import ExteriorNewtonPrice
public import NearestSquareWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open LimitsAndBounds.GPFownershipRules (gpfOf gpfOf_prime_and_dvd)
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

@[expose] public section

/-- Signed read on the square frontier. The whole head mask is applied
before taking the positive part. -/
def exteriorSupply (N y k x : ℕ) : ℤ :=
  if y < x.minFac then (exteriorTick k (N*N) : ℤ) - exteriorProperCharge N k x else 0

/-- Price computed on a cofactor prior to any terminal read. -/
def exteriorColumn (N y k v : ℕ) : ℤ :=
  if 2 ≤ v ∧ v ≤ N ∧ y < v.minFac then
    max 0 ((exteriorTick k (N*N) : ℤ) - exteriorFullCharge k v) else 0

def exteriorDebit (N y k : ℕ) (I : Finset ℕ) : ℤ :=
  ∑ v ∈ Finset.Icc 2 N, ((gpfTerminals N v I).card : ℤ)*exteriorColumn N y k v

theorem exterior_column_transfer {N u b k : ℕ} (y : ℕ)
    (hk : 1 ≤ k) (hn : 4 ≤ N) (hu : 2 ≤ u) (hb : b.Prime)
    (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N) (hg : gpfOf u ≤ b) :
    exteriorColumn N y k u = max 0 (exteriorSupply N y k (u*b)) := by
  by_cases h : u ≤ N
  · simp only [exteriorColumn,exteriorSupply,hu,h,gpf_attached_min hu hb hg,
      exterior_transfer_charge hl hu h hb,true_and]
    split <;> simp
  · have hbn : b ≤ N := le_of_not_gt fun he => h ((exterior_product_switch hl hh).mpr he)
    have hgb := (gpf_terminal_iff hn hu hb hl hh).mp
      ((gpf_shell_owner hn hu hb hl hh).mpr hg)
    have hc := exterior_charge_covers hk (by linarith : 1 ≤ N) hl
    rw [← exterior_saturated_charge hl (hgb.symm.le.trans hbn) (by nlinarith [hb.two_le])] at hc
    have hz : (exteriorTick k (N*N) : ℤ) - exteriorProperCharge N k (u*b) ≤ 0 :=
      sub_nonpos.mpr (Int.ofNat_le.mpr hc)
    simp [exteriorColumn,h,exteriorSupply]
    split <;> simp [hz]

theorem exterior_prime_price {N y k x : ℕ} (hn : 4 ≤ N)
    (hy : y ≤ N) (hl : N*N < x) (hp : x.Prime) :
    exteriorSupply N y k x = exteriorTick k (N*N) := by
  have h : N < x := by nlinarith
  rw [exteriorSupply,exterior_proper_support hl,hp.minFac_eq,ite_eq_left (hy.trans_lt h)]
  simp [Nat.primeFactors,Nat.primeFactorsList_prime hp,Finset.filter_singleton,h.not_ge]

private theorem column_supported {N y k u : ℕ} (h : N*N+2*N < u*gpfOf u) :
    exteriorColumn N y k u = 0 := by
  rw [exteriorColumn,ite_eq_right]
  rintro ⟨ha,hb,_⟩
  have hd := (gpfOf_prime_and_dvd ha).2.1
  have hg := (Nat.le_of_dvd (by linarith : 0 < u) hd).trans hb
  exact (h.not_ge ((Nat.mul_le_mul hb hg).trans (Nat.le_add_right _ _))).elim

/-- The entire exterior debit coincides with the positive supply on
composite addresses, with no square or higher correction. -/
theorem exterior_composite_debit {N k : ℕ} (y : ℕ) (hn : 4 ≤ N) (hk : 1 ≤ k)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    (∑ x ∈ I, if x.Prime then 0 else max 0 (exteriorSupply N y k x)) =
    exteriorDebit N y k I := by
  refine (gpf_weighted_columns (C := exteriorColumn N y k)
    (F := fun x => if x.Prime then 0 else max 0 (exteriorSupply N y k x))
    hn (fun _ h => column_supported h) ?_ I hi (fun _ _ hp => ite_eq_left hp)).trans ?_
  · intro u b hu hb hl hh hg
    have hc : ¬ (u*b).Prime := by
      intro hp
      rcases hp.eq_one_or_self_of_dvd u (dvd_mul_right u b) with he|he
      · linarith
      · nlinarith [Nat.mul_le_mul_left u hb.two_le]
    rw [ite_eq_right hc]
    exact exterior_column_transfer y hk hn hu hb hl hh hg
  · symm
    apply Finset.sum_subset
    · intro v hv
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1,
        (Finset.mem_Icc.mp hv).2.trans (by nlinarith)⟩
    · intro v hv he
      have hvn : ¬ v ≤ N := fun h => he (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hv).1,h⟩)
      simp [exteriorColumn,hvn]

/-- Account for the unit cofactor separately. Arbitrary sets of physical
copies are permitted, including incomplete waves and one-sided clips. -/
theorem exterior_prime_count {N k y : ℕ} (hn : 4 ≤ N) (hy : y ≤ N) (hk : 1 ≤ k)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    (∑ x ∈ I, max 0 (exteriorSupply N y k x)) - exteriorDebit N y k I =
    ((I.filter Nat.Prime).card : ℤ) * exteriorTick k (N*N) := by
  rw [← exterior_composite_debit y hn hk I hi,← Finset.sum_sub_distrib,
    ← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hp : x.Prime
  · simp [hp,exterior_prime_price (k := k) hn hy (hi x hx).1 hp]
  · simp [hp]

theorem exterior_unclipped_lower {N k y : ℕ} (hn : 4 ≤ N) (hy : y ≤ N) (hk : 1 ≤ k)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    (∑ x ∈ I, exteriorSupply N y k x) - exteriorDebit N y k I ≤
    ((I.filter Nat.Prime).card : ℤ) * exteriorTick k (N*N) := by
  rw [← exterior_prime_count hn hy hk I hi]
  exact sub_le_sub (Finset.sum_le_sum fun _ _ => le_max_right _ _) le_rfl

/-- The same physical prime supplies a contained live frame at each
fitting stage of the generated bank. -/
theorem exterior_live_stages {N k y : ℕ} (hn : 4 ≤ N) (hy : y ≤ N) (hk : 1 ≤ k)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N)
    (hpos : exteriorDebit N y k I < ∑ x ∈ I, exteriorSupply N y k x) :
    ∃ x ∈ I, x.Prime ∧ ∀ j : ℕ, (generatedStage j).primorial ≤ 2*N →
      let W := (generatedStage j).primorial
      let s := nearStart N W x
      N*N < s ∧ s+W ≤ (N+1)*(N+1) ∧
      x ∈ waveInterval W (s%W) (s/W) ∧ ¬ waveIsDead W (s%W) (s/W) := by
  have hc := (sub_pos.mpr hpos).trans_le (exterior_unclipped_lower hn hy hk I hi)
  have hnz : (I.filter Nat.Prime).card ≠ 0 := by
    intro hz
    simp [hz] at hc
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl,hu⟩ := hi x hm
  have hu' : x < (N+1)*(N+1) := by nlinarith
  refine ⟨x,hm,hp,fun j hj => ?_⟩
  have hw : 2 ≤ (generatedStage j).primorial := by
    rw [(generatedStage_invariant j).2.2.1]
    exact genPrimorial_two_le _
  obtain ⟨h1,_,_,h2⟩ := near_wave_contains hl hu' (by linarith : 0 < (generatedStage j).primorial) hj
  exact ⟨h1,h2,(near_live_frame hl hu' hw hj hp).2.2.2.2.2⟩

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
