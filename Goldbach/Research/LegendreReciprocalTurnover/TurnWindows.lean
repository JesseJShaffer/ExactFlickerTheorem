import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootOrders
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootOverlap
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar LimitsAndBounds.GPFownershipRules

def windowMarks (N : ℕ) (K : Finset ℕ) (x : ℕ) :=
  K.filter (fun k => x ∈ orderWindow N k)

variable {N x k : ℕ} {K : Finset ℕ}

theorem order_prime (hn : 1 ≤ N) (hk : 1 ≤ k)
    (hx : x ∈ shellSet N) (hp : x.Prime) : x ∈ orderWindow N k :=
  prime_in_window hx hp (order_bounds hn hk).2.2.1 _

theorem window_clock (hn : 1 ≤ N) (hk : ∀ i ∈ K, 1 ≤ i)
    (hx : x ∈ shellSet N) :
    (x.Prime → windowMarks N K x = K) ∧
    (¬ x.Prime → (windowMarks N K x).card ≤ 1) := by
  constructor
  · intro hp
    exact filter_true_of_mem fun i hi => order_prime hn (hk i hi) hx hp
  intro hc
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨ai,bi⟩ := mem_filter.mp hi
  obtain ⟨aj,bj⟩ := mem_filter.mp hj
  exact composite_one_order hn hc (hk i ai) (hk j aj) bi bj

theorem window_repeat_read (hn : 1 ≤ N) (hk : ∀ i ∈ K, 1 ≤ i)
    (hx : x ∈ shellSet N) :
    (windowMarks N K x).card - 1 =
      if x.Prime then K.card - 1 else 0 := by
  obtain ⟨ha,hb⟩ := window_clock hn hk hx
  by_cases hp : x.Prime
  · rw [ha hp,ite_eq_left hp]
  rw [ite_eq_right hp,Nat.sub_eq_zero_of_le (hb hp)]

/-- The union counts addresses once. All repeated readings are prime
    readings, even when the family contains two identical rounded cuts. -/
theorem window_total (hn : 1 ≤ N) (hk : ∀ i ∈ K, 1 ≤ i) (hne : K.Nonempty) :
    (∑ i ∈ K, (orderWindow N i).card) =
      (K.biUnion (orderWindow N)).card +
      (K.card-1) * ((shellSet N).filter Nat.Prime).card := by
  induction K using Finset.induction_on with
  | empty => exact (not_nonempty_empty hne).elim
  | @insert i S hi ih =>
    have h1 := hk i (mem_insert_self ..)
    have hs (j : ℕ) (hj : j ∈ S) := hk j (mem_insert_of_mem hj)
    rw [sum_insert hi,biUnion_insert,card_insert_of_notMem hi]
    rcases eq_empty_or_nonempty S with h|h
    · simp [h]
    have he : orderWindow N i ∩ S.biUnion (orderWindow N) =
        (shellSet N).filter Nat.Prime := by
      ext a
      rw [mem_inter,mem_biUnion,mem_filter]
      constructor
      · rintro ⟨hu,j,hj,hv⟩
        have hx := (mem_filter.mp hu).1
        exact ⟨hx,by
          by_contra hc
          exact hi ((composite_one_order hn hc h1 (hs j hj) hu hv).symm ▸ hj)⟩
      rintro ⟨hx,hp⟩
      obtain ⟨j,hj⟩ := h
      exact ⟨order_prime hn h1 hx hp,j,hj,order_prime hn (hs j hj) hx hp⟩
    have hu := card_union_add_card_inter (orderWindow N i) (S.biUnion (orderWindow N))
    rw [he] at hu
    rw [ih hs h,Nat.add_sub_cancel]
    have hc := congrArg (· * ((shellSet N).filter Nat.Prime).card)
      (Nat.sub_add_cancel (show 1 ≤ S.card from card_pos.mpr h))
    rw [add_mul,one_mul] at hc
    linarith

theorem external_bank_short (hx : x ∈ shellSet N)
    (he : ∃ a : ℕ, a.Prime ∧ N < a ∧ a ∣ x) :
    bankPart N.sqrt x ≤ N := by
  obtain ⟨a,hp,hl,hd⟩ := he
  have h1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have ha : ¬ a ∣ bankPart N.sqrt x := fun h =>
    hl.not_ge (((bank_support h1 hp).mp h).2.trans (Nat.sqrt_le_self N))
  let v := x / bankPart N.sqrt x
  have hu : bankPart N.sqrt x*v = x := Nat.mul_div_cancel' (bank_dvd _ h1)
  have hv : a ∣ v := (hp.dvd_mul.mp (hu.symm ▸ hd)).resolve_left ha
  have hv1 := Nat.pos_of_mul_pos_left (hu.symm ▸ h1 : 0 < bankPart N.sqrt x*v)
  exact (reciprocal_shell_cut (show bankPart N.sqrt x*v ∈ shellSet N by rwa [hu])).mpr
    (hl.trans_le (Nat.le_of_dvd hv1 hv))

/-- From order three onward, even the singly surviving composites have
    signed weight exactly one on the short-product projection. -/
theorem high_window_value (hn : 1 ≤ N) (hk : 3 ≤ k) (hx : x ∈ orderWindow N k) :
    tileValue N x = 1 := by
  obtain ⟨ha,hb,_,hc,hd⟩ := order_bounds hn (show 1 ≤ k by linarith)
  have hm1 := Nat.sub_add_cancel (show 1 ≤ k by linarith)
  have hm2 := Nat.sub_add_cancel (show 1 ≤ 2*k by linarith)
  have he : 2*(k-1)+1 = 2*k-1 := by linarith
  have he' : k-1+1 = k := Nat.sub_add_cancel (by linarith)
  have hu := window_exterior (d := k-1) hx (by rwa [he']) (by rwa [he]) (ha.trans hb)
  have hs := (mem_filter.mp hx).1
  have hm : irootExec (N*N) (2*k-1) ≤ N.sqrt := by
    apply order_separation (d := 1) (e := k-1) _ (by rwa [he]) (by linarith)
    rw [show 1+1=2 by rfl,sq]
    exact Nat.lt_succ_sqrt N
  have hv (p : ℕ) (hp : p ∈ innerBand N x ∨ p ∈ outerBand N x) : False := by
    obtain ⟨pp,hl,hN,hdv⟩ := (late_labels hs).mp hp
    exact hl.not_ge ((window_source hx pp hdv hN).2.trans hm)
  have hi := eq_empty_iff_forall_notMem.mpr fun p hp => hv p (.inl hp)
  have ho := eq_empty_iff_forall_notMem.mpr fun p hp => hv p (.inr hp)
  simp [tileValue,external_bank_short hs hu,lateValue,hi,ho]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
