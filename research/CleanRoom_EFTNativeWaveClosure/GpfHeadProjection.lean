module

public import GpfPrimeColumns

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (gpfOf mem_primeSupport_le_gpfOf mem_primeSupportFinset_iff)

@[expose] public section

/-- A terminal outside the head leaves every head valuation unchanged. -/
theorem gpf_head_preserved {u b z : ℕ} (hu : 2 ≤ u) (hb : b.Prime) (hz : z < b) :
    headPart (z+1) (u*b) = headPart (z+1) u := by
  have h := Nat.perm_primeFactorsList_mul (by linarith : u ≠ 0) hb.ne_zero
  have h' := (h.filter (fun p => !(Nat.ble (z+1) p))).prod_eq
  rw [List.filter_append,Nat.primeFactorsList_prime hb] at h'
  have he : Nat.ble (z+1) b = true := Nat.ble_eq.mpr hz
  simpa only [headPart, List.filter_cons,he,Bool.not_true, Bool.false_eq_true,ite_false,
    List.filter_nil,List.append_nil] using h'

theorem gpf_head_saturated {x z : ℕ} (hx : 2 ≤ x) (hg : gpfOf x ≤ z) :
    headPart (z+1) x = x ∧ ∀ N, placedFuture N (z+1) x = ∅ := by
  have hle (p : ℕ) (hp : p.Prime) (hd : p ∣ x) : p ≤ z :=
    (mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff
      (by linarith : 1 ≤ x)).mpr ⟨hp,hd⟩)).trans hg
  constructor
  · rw [headPart,List.filter_eq_self.mpr, Nat.prod_primeFactorsList (by linarith : x ≠ 0)]
    intro p hp
    have h := (Nat.mem_primeFactorsList (by linarith : x ≠ 0)).mp hp
    cases he : Nat.ble (z+1) p with
    | false => rfl
    | true => exact ((Nat.lt_succ_of_le (hle p h.1 h.2)).not_ge (Nat.ble_eq.mp he)).elim
  · intro N
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
    have hc := (Finset.mem_filter.mp ha).2
    exact (Nat.lt_succ_of_le (hle p hc.1 hc.2.1)).not_ge hb

def gpfHeadMark (y z : ℕ) (weight : ℕ → ℤ) (x : ℕ) : ℤ :=
  if y < x.minFac ∧ x.minFac ≤ z then weight (headPart (z+1) x) else 0

def gpfProjected (N y z : ℕ) (M : ℤ) (weight : ℕ → ℤ) (u : ℕ) : ℤ :=
  if 2 ≤ u ∧ u*gpfOf u ≤ N*N+2*N ∧ u*z ≤ N*N then
    M*gpfColumn N y z u - gpfHeadMark y z weight u
  else 0

/-- A nonzero projected term requires a terminal strictly past z. -/
theorem gpf_projected_support {N y z u b : ℕ} {M : ℤ} {weight : ℕ → ℤ}
    (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N)
    (h : gpfProjected N y z M weight u ≠ 0) :
    z < b ∧ u ≤ (N*N+2*N)/(z+1) := by
  unfold gpfProjected at h
  split at h
  next ho =>
    have hzb : z < b := by
      by_contra! he
      exact hl.not_ge ((Nat.mul_le_mul_left _ he).trans ho.2.2)
    exact ⟨hzb,(Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      ((Nat.mul_le_mul_left u (Nat.succ_le_of_lt hzb)).trans hh)⟩
  next => exact (h rfl).elim

private theorem projected_terminal {N y z u b : ℕ} {M : ℤ} {weight : ℕ → ℤ}
    (hn : 4 ≤ N) (hz : 2*z ≤ N) (hw : ∀ x, N*N < x → x ≤ N*N+2*N → weight x = M)
    (hu : 2 ≤ u) (hb : b.Prime) (hl : N*N < u*b) (hh : u*b ≤ N*N+2*N) (hg : gpfOf u ≤ b) :
    gpfProjected N y z M weight u =
      M*gpfMediumPrice N y z (u*b) - gpfHeadMark y z weight (u*b) := by
  have ho := (gpf_shell_owner hn hu hb hl hh).mpr hg
  by_cases h : u*z ≤ N*N
  · have hzb : z < b := by
      by_contra! he
      exact hl.not_ge ((Nat.mul_le_mul_left _ he).trans h)
    rw [gpfProjected,ite_eq_left ⟨hu,ho,h⟩,gpf_price_transfer hn hz hu hb hl hh hg,
      gpfHeadMark,gpfHeadMark,gpf_head_preserved hu hb hzb,gpf_attached_min hu hb hg]
  · have hnu : N < u := by
      by_contra! h'
      exact h (Nat.mul_le_mul h' (by linarith))
    have hbn : b ≤ N := by
      by_contra! he
      nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt hnu) (Nat.succ_le_of_lt he)]
    have hbz : b ≤ z := by
      by_contra! he
      exact h ((gpf_terminal_class hz hl hh).mp ⟨hbn,he⟩).2
    have hgb := (gpf_terminal_iff hn hu hb hl hh).mp ho
    obtain ⟨hs,hf⟩ := gpf_head_saturated (by nlinarith : 2 ≤ u*b) (hgb.symm.le.trans hbz)
    simp only [gpfProjected,h,and_false,ite_false,gpfMediumPrice,gpfHeadMark,
      hs,hf N,hw _ hl hh]
    split <;> simp [gpfFace,shortQuintetPairs]

/-- Any mark saturated on the shell removes all smooth terminals.
The two arrays still use a common physical carrier. -/
theorem gpf_projection_identity {N z : ℕ} (y : ℕ) (hn : 4 ≤ N) (hz : 2*z ≤ N)
    {M : ℤ} {weight : ℕ → ℤ} (hw : ∀ x, N*N < x → x ≤ N*N+2*N → weight x = M)
    (I : Finset ℕ) (hi : ∀ x ∈ I, N*N < x ∧ x ≤ N*N+2*N) :
    M*(∑ x ∈ I, gpfMediumPrice N y z x) =
      (∑ x ∈ I, gpfHeadMark y z weight x) +
      ∑ u ∈ Finset.Icc 2 ((N*N+2*N)/(z+1)),
        ((gpfTerminals N u I).card : ℤ)*gpfProjected N y z M weight u := by
  rw [add_comm,← sub_eq_iff_eq_add,Finset.mul_sum,← Finset.sum_sub_distrib]
  have hC (u : ℕ) (h : N*N+2*N < u*gpfOf u) : gpfProjected N y z M weight u = 0 := by
    simp [gpfProjected,h.not_ge]
  have hP (x : ℕ) (hx : x ∈ I) (hp : x.Prime) :
      M*gpfMediumPrice N y z x - gpfHeadMark y z weight x = 0 := by
    have hl : z < x := by nlinarith [(hi x hx).1]
    simp [gpfMediumPrice,gpfHeadMark,hp.minFac_eq,hl.not_ge]
  refine (gpf_weighted_columns (F := fun x => M*gpfMediumPrice N y z x - gpfHeadMark y z weight x)
    hn hC (fun _ _ => projected_terminal hn hz hw) I hi hP).trans ?_
  symm
  apply Finset.sum_subset
  · intro u hu
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp hu
    exact Finset.mem_Icc.mpr ⟨a,b.trans (Nat.div_le_self _ _)⟩
  · intro u hu he
    by_cases h : gpfProjected N y z M weight u = 0
    · rw [h,mul_zero]
    have hm : gpfTerminals N u I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hx := hi _ (Finset.mem_filter.mp hb).2.2
      exact he (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
        (gpf_projected_support hx.1 hx.2 h).2⟩)
    rw [hm,Finset.card_empty,Nat.cast_zero,zero_mul]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
