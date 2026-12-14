module

public import Goldbach.Research.JhObstruction.JhHeadTurnover
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- The near window is open at twice the source. Its square horizon
    depends only on p, even when the block reaches much farther. -/
def nearHead (p : ℕ) := (2*p-1).sqrt

/-- The extra near cut is also separated from the cube ruler.
    This estimate is uniform in the late source and the block. -/
theorem near_headroom {p U R z : ℕ} (hp : p*p ≤ U)
    (hc : U < (z+1)*(z+1)*(z+1)) (hr : 4*R^4 ≤ z+1) :
    R*nearHead p ≤ z := by
  have ha : nearHead p ^ 2 ≤ 2*p :=
    (Nat.le_sqrt'.mp (le_refl (nearHead p))).trans (Nat.sub_le _ _)
  have hb : nearHead p ^ 4 ≤ 4*U := by
    nlinarith only [Nat.pow_le_pow_left ha 2,hp]
  have hd : (R*nearHead p)^4 < (z+1)^4 := by
    calc
      _ = R^4 * nearHead p ^ 4 := mul_pow _ _ _
      _ ≤ R^4 * (4*U) := Nat.mul_le_mul_left _ hb
      _ = 4*R^4 * U := by ring
      _ ≤ (z+1)*U := Nat.mul_le_mul_right _ hr
      _ < (z+1)*((z+1)*(z+1)*(z+1)) := Nat.mul_lt_mul_of_pos_left hc (Nat.succ_pos _)
      _ = (z+1)^4 := by ring
  exact le_of_not_gt fun he => hd.not_ge (Nat.pow_le_pow_left he 4)

def splitBank (W t h p y : ℕ) :=
  (stepBank W t h p y).filter fun u =>
    2*p ≤ u ∨ u ∈ stepBank W t h p (nearHead p)

theorem near_square_horizon {W t h p u : ℕ} (hu : u ∈ cofactorBand W t h p)
    (hn : u < 2*p) : u ∈ stepBank W t h p (nearHead p) ↔ u.Prime := by
  have hlo := (le_max_left _ _).trans (Finset.mem_Icc.mp hu).1
  constructor
  · intro hh
    by_contra hc
    have hp := Nat.minFac_prime (show u ≠ 1 by linarith)
    have hs := Nat.minFac_sq_le_self (show 0 < u by linarith) hc
    have he : u.minFac ≤ nearHead p := Nat.le_sqrt'.mpr (hs.trans (Nat.le_sub_one_of_lt hn))
    exact (Finset.mem_filter.mp hh).2 _ (Finset.mem_Icc.mpr ⟨hp.two_le,he⟩)
      hp (Nat.minFac_dvd u)
  · intro hp
    refine Finset.mem_filter.mpr ⟨hu,?_⟩
    intro a ha hap hd
    have he := (Nat.prime_dvd_prime_iff_eq hap hp).mp hd
    have hs := Nat.le_sqrt'.mp (Finset.mem_Icc.mp ha).2
    rw [he] at hs
    nlinarith [Nat.sub_add_cancel (show 1 ≤ 2*p by linarith)]

/-- Only the wide side can overcount. Preserve the (p,u) multiplicity. -/
def wideLeaks (W t h p y : ℕ) :=
  (stepBank W t h p y \ pairBank W t h p).filter fun u => 2*p ≤ u

theorem split_no_near_leaks (W t h p y : ℕ) :
    splitBank W t h p y \ pairBank W t h p = wideLeaks W t h p y := by
  ext u
  simp only [wideLeaks,splitBank,Finset.mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hs,hw|hn⟩,hh⟩
    · exact ⟨⟨hs,hh⟩,hw⟩
    · refine ⟨⟨hs,hh⟩,le_of_not_gt fun he => ?_⟩
      have hb := (Finset.mem_filter.mp hs).1
      exact hh (Finset.mem_filter.mpr ⟨hb,(near_square_horizon hb he).mp hn⟩)
  · exact fun ⟨⟨hs,hh⟩,hw⟩ => ⟨⟨hs,Or.inl hw⟩,hh⟩

theorem split_bank_card {W t h p y z : ℕ}
    (hc : (t+h)*W-1 < (z+1)*(z+1)*(z+1)) (hp : z < p) (hy : y ≤ z) :
    (splitBank W t h p y).card = (wideLeaks W t h p y).card + (pairBank W t h p).card := by
  rw [← split_no_near_leaks]
  symm
  apply Finset.card_sdiff_add_card_eq_card
  intro u hu
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · rw [← step_exact hc hp] at hu
    exact step_antitone hy hu
  · rcases le_or_gt (2*p) u with he|he
    · exact Or.inl he
    obtain ⟨hb,hp'⟩ := Finset.mem_filter.mp hu
    exact Or.inr ((near_square_horizon hb he).mpr hp')

def wideSpill (W t h q z y : ℕ) :=
  ∑ p ∈ sourceBank q ((t+h)*W-1), if p ≤ z then 0 else (wideLeaks W t h p y).card

def splitBill (W t h q z y : ℕ) :=
  wideBill (nonsquares (board W t h)) W q ((t+h)*W-1) z
    (fun p => (splitBank W t h p y).card)

theorem split_balance {W t h z y n : ℕ} (hw : W = (generatedStage n).primorial)
    (ht : 1 ≤ t) (hc : (t+h)*W-1 < (z+1)*(z+1)*(z+1)) (hy : y ≤ z) :
    let q := genPrimeAt (n+1)
    headSupply W t h q z + wideSpill W t h q z y =
      blockPure W t h + splitBill W t h q z y := by
  have he := wide_prime_balance (h := h) hw ht (fun _ hx =>
    Nat.le_sub_one_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2) hc
  have hw' : 2 ≤ W := hw.symm ▸ (stage_floor n).1
  dsimp only [headSupply,splitBill,wideSpill] at *
  rw [he,prime_fiber_count (by linarith : 0 < W),add_assoc]
  apply congrArg (blockPure W t h + ·)
  unfold wideBill
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  · simp
  · rename_i hp
    rw [add_comm]
    exact (split_bank_card hc (lt_of_not_ge hp) hy).symm

theorem wide_spill_le (W t h q z y : ℕ) :
    wideSpill W t h q z y ≤ headSpill W t h q z y := by
  apply Finset.sum_le_sum
  intro p _
  split
  · exact le_rfl
  · exact Finset.card_le_card (Finset.filter_subset _ _)

theorem split_improves {W t h z y n : ℕ} (hw : W = (generatedStage n).primorial)
    (ht : 1 ≤ t) (hc : (t+h)*W-1 < (z+1)*(z+1)*(z+1)) (hy : y ≤ z) :
    let q := genPrimeAt (n+1)
    splitBill W t h q z y + headSpill W t h q z y =
      headBill W t h q z y + wideSpill W t h q z y ∧
    splitBill W t h q z y ≤ headBill W t h q z y := by
  have ha := split_balance hw ht hc hy
  have hb := cofactor_head_balance hw ht hc hy
  have hh := wide_spill_le W t h (genPrimeAt (n+1)) z y
  dsimp only at ha hb ⊢
  constructor <;> linarith

end

end ExactFlickerTheorem.Research.FirstWave
