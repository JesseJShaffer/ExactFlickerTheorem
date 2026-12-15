import ContactEnds
import ContactCover
import ContactStack
import ContactTiles
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar

variable {A : Finset ℕ} {N b y H r M x : ℕ}

def contactLane (A : Finset ℕ) (H r : ℕ) := A.filter fun x => x % H = r

theorem contact_lane_space (ha : A ⊆ shellSet N) (hh : 0 < H) (r : ℕ) :
    H * (contactLane A H r).card ≤ 2*N+2*H := by
  let S := contactLane A H r
  let J := Icc (N*N/H) ((N*N+2*N)/H)
  have ht : S.card ≤ J.card := by
    refine card_le_card_of_injOn (fun x => x/H) ?_ ?_
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_Ioc.mp (ha (mem_filter.mp hx).1)
      exact mem_Icc.mpr ⟨Nat.div_le_div_right h1.le,Nat.div_le_div_right h2⟩
    · intro x hx y hy he
      have hv : x % H = y % H := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact (Nat.mod_add_div x H).symm.trans
        ((congrArg₂ (· + ·) hv (congrArg (H * ·) he)).trans (Nat.mod_add_div y H))
  rw [show J = Icc _ _ from rfl,Nat.card_Icc] at ht
  have he : N*N/H ≤ (N*N+2*N)/H := Nat.div_le_div_right (Nat.le_add_right (N*N) (2*N))
  have hb := (Nat.add_le_add_right ht (N*N/H)).trans_eq
    (Nat.sub_add_cancel (he.trans (Nat.le_add_right _ 1)))
  have hv := Nat.lt_mul_div_succ (N*N) hh
  change H * S.card ≤ _
  linarith only [Nat.mul_le_mul_left H hb,hv,Nat.mul_div_le (N*N+2*N) H]

theorem contact_lane_ends (hh : 0 < H) (A : Finset ℕ) (r b y M : ℕ) :
    contactEnds (contactLane A H r) M ⊆ contactLane (contactStack A b y H M) H r := by
  intro x hx
  obtain ⟨he,hf⟩ := mem_filter.mp hx
  obtain ⟨ha,hr⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨H,mem_Icc.mpr ⟨hh,le_rfl⟩,
    mem_sdiff.mpr ⟨ha,?_⟩⟩,hr⟩
  intro h
  obtain ⟨⟨p,s⟩,hk,hx,h1,h2⟩ := contact_interior_iff.mp h
  have hp := (mem_filter.mp (mem_product.mp hk).1).2.pos
  have he := ((contact_lift_iff hh hp).mp hx).2
  have hs : contactColumn A H (p,s) ⊆ contactLane A H r := by
    intro v hv
    obtain ⟨hv,ht⟩ := (contact_lift_iff hh hp).mp hv
    have hu := congrArg (· % H) (ht.trans he.symm)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right H p),Nat.mod_mod_of_dvd _ (dvd_mul_right H p)] at hu
    exact mem_filter.mpr ⟨hv,hu.trans hr⟩
  exact hf.elim (fun ht => ht.not_ge (h1.trans (card_le_card (filter_subset_filter _ hs))))
    fun ht => ht.not_ge (h2.trans (card_le_card (filter_subset_filter _ hs)))

theorem contact_lane_floor (ha : A ⊆ shellSet N) (hh : 0 < H)
    (hm : M*H ≤ N) (b y : ℕ) :
    M*H*A.card ≤ (N+H) * (contactStack A b y H M).card := by
  have hf (r : ℕ) (_hr : r ∈ range H) :
      M*H*(contactLane A H r).card ≤
        (N+H)*(contactLane (contactStack A b y H M) H r).card := by
    have h := card_le_card (contact_lane_ends hh A r b y M)
    rw [contact_ends_exact] at h
    refine le_trans ?_ (Nat.mul_le_mul_left _ h)
    rcases le_total (2*M) (contactLane A H r).card with h|h
    · rw [min_eq_left h]
      linarith only [Nat.mul_le_mul_left M (contact_lane_space ha hh r),Nat.zero_le (M*H)]
    · rw [min_eq_right h]
      exact Nat.mul_le_mul_right _ (hm.trans (Nat.le_add_right ..))
  have hs (T : Finset ℕ) : ∑ r ∈ range H, (contactLane T H r).card = T.card := by
    unfold contactLane
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    exact fun x _ => mem_range.mpr (Nat.mod_lt x hh)
  have h := sum_le_sum hf
  rw [← mul_sum,← mul_sum,hs,hs] at h
  exact h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
