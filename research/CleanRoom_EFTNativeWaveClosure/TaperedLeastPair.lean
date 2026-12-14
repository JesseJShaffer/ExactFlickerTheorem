module

public import TaperedSourceExchange

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd
  bPulse_eq_zero_iff_not_dvd)

def taperHits (N d : ℕ) := (Finset.Icc 1 N).filter (fun r => d ∣ r)

theorem tapered_label_hits (N B : ℕ) {d : ℕ} (hd : 0 < d) :
    taperedLabel N B d = ∑ r ∈ taperHits N d, taperedWeight N B r * d := by
  unfold taperedLabel taperHits
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h : 1 ≤ r+0 := by rw [add_zero]; exact (Finset.mem_Icc.mp hr).1
  by_cases hit : d ∣ r
  · have he := (bPulse_eq_one_iff_dvd hd h).mpr (by simpa using hit)
    simp [he,hit]
  · have he := (bPulse_eq_zero_iff_not_dvd hd h).mpr (by simpa using hit)
    simp [he,hit]

theorem tapered_weight_dilation (B : ℕ) {N q v : ℕ} (hq : 0 < q) (hv : 0 < v) :
    taperedWeight N B (q*v)*q ≤ taperedWeight N B v := by
  have h : B*N/(q*v)*q ≤ B*N/v := by
    rw [Nat.le_div_iff_mul_le hv,mul_assoc]
    exact Nat.div_mul_le_self (B*N) (q*v)
  have h1 : (↑(B*N/(q*v)):ℚ)*q ≤ ↑(B*N/v) := by exact_mod_cast h
  have h2 : (B:ℚ) ≤ (B:ℚ)*q := by
    exact_mod_cast (Nat.le_mul_of_pos_right B hq)
  unfold taperedWeight
  linarith only [h1,h2]

theorem tapered_label_decrease (N B : ℕ) {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    taperedLabel N B (q*d) ≤ taperedLabel N B d := by
  rw [tapered_label_hits N B (Nat.mul_pos hq hd),tapered_label_hits N B hd]
  let f (r : ℕ) := r/q
  let X := taperHits N (q*d)
  have hmul (r : ℕ) (hr : r ∈ X) : q*f r = r :=
    Nat.mul_div_cancel' ((dvd_mul_right q d).trans (Finset.mem_filter.mp hr).2)
  have hsub : X.image f ⊆ taperHits N d := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨he,hdiv⟩ := Finset.mem_filter.mp hr
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp he
    have hg : 0 < q*f r := (hmul _ hr).symm ▸ (show 0 < r from ha)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mul_pos_left hg,(Nat.div_le_self _ _).trans hb⟩,?_⟩
    apply (Nat.mul_dvd_mul_iff_left hq).mp
    rw [hmul _ hr]
    exact hdiv
  have hinj : Set.InjOn f (X:Set ℕ) := by
    intro a ha b hb he
    rw [← hmul a ha,← hmul b hb,he]
  let g (r : ℕ) := taperedWeight N B r * d
  have hsum : (∑ r ∈ X.image f,g r) ≤ ∑ r ∈ taperHits N d,g r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ h _ =>
      mul_nonneg (tapered_weight_bounds B (Finset.mem_filter.mp h).1).1 (Nat.cast_nonneg _))
  apply le_trans _ hsum
  rw [Finset.sum_image hinj]
  refine Finset.sum_le_sum fun r hr => ?_
  have hp := (Finset.mem_Icc.mp (Finset.mem_filter.mp
    (hsub (Finset.mem_image.mpr ⟨r,hr,rfl⟩ : f r ∈ X.image f))).1).1
  have hh := tapered_weight_dilation B (N:=N) hq hp
  rw [hmul r hr] at hh
  rw [Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

/-- The debit is signed on a single address. A first strike is required. -/
def taperedDebit (N B x : ℕ) : ℚ :=
  let S := sharpFrontierSources N x
  if S = ∅ then 0 else
    shadowDivisorWeight (S.erase x.minFac)
      (fun d => taperedLabel N B d - taperedLabel N B (x.minFac*d))

theorem tapered_shadow_split {N x : ℕ} (hn : 1 ≤ N) (hl : N*N < x)
    (hu : x < (N+1)*(N+1)) (B : ℕ) :
    taperedShadow N B x = taperedDebit N B x +
      taperedMass N B * (if x.Prime then 1 else 0) := by
  rw [tapered_shadow_on_sources hl]
  unfold taperedDebit
  by_cases hp : x.Prime
  · have he : sharpFrontierSources N x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      have hr := Finset.mem_filter.mp h
      have hle := (Finset.mem_Icc.mp hr.1).2
      have he := (hp.eq_one_or_self_of_dvd _ hr.2.2.1).resolve_left hr.2.1.ne_one
      nlinarith
    simp [he,hp,shadowDivisorWeight,tapered_unit_label]
  · have hg := port_composite_source hn hl hu hp
    have hne : sharpFrontierSources N x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨_,hg⟩
    simp only [ite_eq_right hp,ite_eq_right hne,mul_zero,add_zero]
    exact shadow_divisor_weight_pivot hg _

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
