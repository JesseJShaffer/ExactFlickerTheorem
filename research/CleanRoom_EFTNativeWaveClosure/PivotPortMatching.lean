module

public import PivotCubePartner

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- A pair of opposite charges on the same physical row. -/
def portMatch (N x : ℕ) (t v : Finset ℕ) : Prop :=
  (∏ p ∈ t,p) * (x.minFac * (∏ p ∈ v,p)) = x ∧
  portCap N x 3 t + portCap N x 3 v = 0

instance portMatchDecidable (N x : ℕ) (t v : Finset ℕ) : Decidable (portMatch N x t v) := by
  unfold portMatch
  infer_instance

def portMatchFee (N x : ℕ) (t v : Finset ℕ) : ℚ :=
  if portMatch N x t v then portCap N x 3 t else 0

def portNet (N x : ℕ) (t : Finset ℕ) : ℚ :=
  portCap N x 3 t - ∑ v ∈ (sharpFrontierSources N x).powerset, portMatchFee N x t v

theorem port_match_skew (N x : ℕ) (t v : Finset ℕ) :
    portMatchFee N x t v = -portMatchFee N x v t := by
  have he : portMatch N x v t ↔ portMatch N x t v := by
    unfold portMatch
    rw [show (∏ p ∈ v,p) * (x.minFac * (∏ p ∈ t,p)) =
      (∏ p ∈ t,p) * (x.minFac * (∏ p ∈ v,p)) by ring,add_comm]
  by_cases h : portMatch N x t v
  · rw [portMatchFee,portMatchFee,ite_eq_left h,ite_eq_left (he.mpr h)]
    exact eq_neg_of_add_eq_zero_left h.2
  · simp [portMatchFee,he,h]

theorem port_net_sum (N x : ℕ) :
    let C := (sharpFrontierSources N x).powerset;
    (∑ t ∈ C, portNet N x t) = ∑ t ∈ C, portCap N x 3 t := by
  intro C
  have he : (∑ t ∈ C, ∑ v ∈ C, portMatchFee N x t v) =
      -(∑ t ∈ C, ∑ v ∈ C, portMatchFee N x t v) := by
    conv => lhs; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => port_match_skew N x v t
  have hz : (∑ t ∈ C, ∑ v ∈ C, portMatchFee N x t v) = 0 := by linarith
  simp only [portNet, Finset.sum_sub_distrib]
  exact sub_eq_self.mpr hz

theorem port_match_zero {N x : ℕ} (hx : 0 < x) {t v : Finset ℕ}
    (hv : v ∈ (sharpFrontierSources N x).powerset)
    (hm : portMatch N x t v) : portNet N x t = 0 := by
  have hp (w : Finset ℕ) (hw : w ∈ (sharpFrontierSources N x).powerset) :
      ∀ a ∈ w, a.Prime := fun _ ha => (Finset.mem_filter.mp (Finset.mem_powerset.mp hw ha)).2.1
  rw [portNet, Finset.sum_eq_single v]
  · simp [portMatchFee,hm]
  · intro w hw hne
    have hh : ¬ portMatch N x t w := by
      intro h
      have h0 : 0 < (∏ p ∈ t,p) * x.minFac := by
        by_contra! hz
        have he := hm.1
        rw [← mul_assoc,Nat.eq_zero_of_le_zero hz,zero_mul] at he
        exact hx.ne he
      have hd : (∏ p ∈ w,p) = ∏ p ∈ v,p := by
        apply Nat.eq_of_mul_eq_mul_left h0
        rw [mul_assoc,mul_assoc,h.1,hm.1]
      apply hne
      ext a
      constructor
      · intro ha
        rw [← port_dvd_labels (hp w hw a ha) (hp v hv),← hd]
        exact Finset.dvd_prod_of_mem id ha
      · intro ha
        rw [← port_dvd_labels (hp v hv a ha) (hp w hw),hd]
        exact Finset.dvd_prod_of_mem id ha
    simp [portMatchFee,hh]
  · exact fun h => (h hv).elim

/-- Any debit left after cancelling partners has a large complementary factor.
This holds even if an endpoint has a repeated prime. -/
theorem port_unmatched_cube {N x : ℕ} (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    {t : Finset ℕ} (ht : t ∈ (sharpFrontierSources N x).powerset)
    (h : 0 < portNet N x t) :
    (∏ p ∈ t,p) * x.minFac^3 ≤ x ∧ x.minFac^5 < x := by
  have hx : 1 < x := by nlinarith
  have no (v : Finset ℕ) (hv : v ∈ (sharpFrontierSources N x).powerset) :
      ¬ portMatch N x t v :=
    fun hm => h.ne' (port_match_zero (Nat.zero_lt_of_lt hx) hv hm)
  have he : portNet N x t = portCap N x 3 t := by
    rw [portNet,sub_eq_self]
    exact Finset.sum_eq_zero fun v hv => by simp [portMatchFee,no v hv]
  obtain ⟨hd,hfree,hm,hq,hbig,hcharge⟩ := port_debit_shape hn hl hu ht (h.trans_eq he)
  have hc : (∏ p ∈ t,p) * x.minFac^3 ≤ x := by
    by_contra! hc
    obtain ⟨b,hp,hb,hbN,hN,_,hb'⟩ :=
      port_cube_partner hn hl hu hd hfree hm hq hbig hc
    have hv : ({b} : Finset ℕ) ∈ (sharpFrontierSources N x).powerset :=
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp.two_le,hbN⟩,hp,⟨(∏ p ∈ t,p)*x.minFac,by
          conv => lhs; rw [hb']
          ring⟩,(Nat.mul_le_mul hbN hbN).trans hl.le⟩))
    have hq' : x.minFac ∈ sharpFrontierSources N x :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Nat.minFac_prime hx.ne').two_le,hb.le.trans hbN⟩,
        Nat.minFac_prime hx.ne',Nat.minFac_dvd x,
        (Nat.mul_le_mul (hb.le.trans hbN) (hb.le.trans hbN)).trans hl.le⟩
    have hg : portGate N b (x/b) := by
      have hh := port_gate_on_row hn hl hq' hv
      simpa using hh.mpr (by simp [hb.ne,hbN,hN])
    apply no _ hv
    constructor
    · simpa using hb'.symm
    · simp [hcharge,show portCap N x 3 {b} = -1 by simp [portCap,portPrice,hg]]
  refine ⟨hc,lt_of_lt_of_le ?_ hc⟩
  rw [show (5:ℕ) = 2+3 by norm_num,pow_add]
  exact Nat.mul_lt_mul_of_pos_right hbig (pow_pos (Nat.minFac_prime hx.ne').pos _)

theorem port_net_floor {N : ℕ} (X : Finset ℕ) (hn : 1 ≤ N)
    (hx : ∀ x ∈ X, N*N < x ∧ x < (N+1)*(N+1)) :
    (∑ x ∈ X, (fullShadowLow (sharpFrontierSources N x) N -
      ∑ t ∈ (sharpFrontierSources N x).powerset, portNet N x t)) ≤
    ((X.filter Nat.Prime).card:ℚ) := by
  have hh := port_frame_floor X 3 hn hx
  rw [port_swap N X _ (fun x h => (hx x h).1)] at hh
  simpa only [port_net_sum] using hh


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
