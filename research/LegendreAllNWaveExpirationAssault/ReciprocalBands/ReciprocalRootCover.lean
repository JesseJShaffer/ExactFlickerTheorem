import ReciprocalRootRoom
import ReciprocalRootWindows
import ReciprocalColumnLimit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar

variable {N b y m d : ℕ}

/-- Read the surviving exterior column with its own exact quotient boundaries. -/
def exteriorColumn (N m : ℕ) :=
  ((Ioc (N*N/m) ((N*N+2*N)/m)).filter (fun a => N < a ∧ Nat.Prime a)).image (m*·)

def rootCost (N m : ℕ) :=
  clipBill (N*N/m) ((N*N+2*N)/m) (columnDepth N m)

theorem exterior_cost (hm : 0 < m) (hn : m ≤ N) :
    ((exteriorColumn N m).card:ℚ) ≤ rootCost N m := by
  let D := columnDepth N m
  let L := N*N/m
  let U := (N*N+2*N)/m
  have h1 : 1 ≤ D := Nat.sqrt_pos.mpr (Nat.div_pos hn hm)
  have h2 : D ≤ N := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hs : (Ioc L U).filter (fun a => N < a ∧ Nat.Prime a) ⊆
      (Ioc L U).filter (fun a => 1 ∣ a ∧ isZRough D a) := by
    intro a ha
    obtain ⟨ht,hn',hp⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ht,one_dvd _,?_⟩
    intro p h hd
    have he := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp h).2 hp).mp hd
    exact hn'.not_ge (he ▸ (mem_Icc.mp (mem_filter.mp h).1).2.trans h2)
  have ht := column_gram_limit (show L ≤ U from Nat.div_le_div_right (Nat.le_add_right ..))
    (by norm_num : 0 < 1) h1 le_rfl
  rw [Nat.div_one,Nat.div_one] at ht
  exact le_trans (Nat.cast_le.mpr (card_image_le.trans (card_le_card hs))) ht

theorem window_cover (hb : N < (b+1)^(d+1)) (hy : y^(2*d+1) ≤ N*N)
    (h1 : 1 ≤ y) :
    rootWindow N b y ⊆ (shellSet N).filter Nat.Prime ∪
      (Icc 1 d).biUnion (fun j => (rootColumns b y j).biUnion (exteriorColumn N)) := by
  intro x hx
  have hm := (mem_filter.mp hx).1
  by_cases hp : x.Prime
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,hp⟩)
  obtain ⟨j,hj,m,hd,a,ha,hn,rfl⟩ := window_factor hx hp hb hy h1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have he := (column_size hd).1
  refine mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr
    ⟨m,hd,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hn,ha⟩,rfl⟩⟩⟩)
  · exact (Nat.div_lt_iff_lt_mul he).mpr (by rwa [mul_comm a m])
  exact (Nat.le_div_iff_mul_le he).mpr (by rwa [mul_comm])

theorem window_gram_cover (hb : N < (b+1)^(d+1)) (hy : y^(2*d+1) ≤ N*N)
    (h1 : 1 ≤ y) :
    ((rootWindow N b y).card:ℚ) ≤ (((shellSet N).filter Nat.Prime).card:ℚ) +
      ∑ j ∈ Icc 1 d, ∑ m ∈ rootColumns b y j, rootCost N m := by
  have ht := (card_le_card (window_cover hb hy h1)).trans (card_union_le _ _)
  have hu := ht.trans (Nat.add_le_add_left (card_biUnion_le) _)
  refine le_trans (Nat.cast_le (α := ℚ) |>.mpr hu) ?_
  rw [Nat.cast_add,Nat.cast_sum]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  refine le_trans (Nat.cast_le (α := ℚ) |>.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun m hm =>
    exterior_cost (column_size hm).1 (root_room hy h1 (mem_Icc.mp hj).2 hm).1

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
