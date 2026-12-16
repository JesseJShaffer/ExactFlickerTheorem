import Goldbach.Research.CubicRSC.OddReturn
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

def returnRoom (N c : ℕ) := ((N-c)^2-1)/(2*(c+1))

def earlyHit (N : ℕ) (a : ℕ × ℕ) := a.1*a.2 + 2*a.1 ≤ N*N+2*N

instance earlyHitRead (N : ℕ) : DecidablePred (earlyHit N) :=
  fun a => inferInstanceAs (Decidable (a.1*a.2 + 2*a.1 ≤ N*N+2*N))

/-- Include every odd split whose short side exceeds c, even with shared factors. -/
def outerSplits (N c : ℕ) := (factorPairs 2 N).filter fun a => c < a.1

def outerAddresses (N c : ℕ) := (outerSplits N c).image fun a => a.1*a.2

def lastOddAddress (N d : ℕ) := d*(2*((N*N+2*N-d)/(2*d))+1)

def topAddress (N δ : ℕ) := area N (δ,Nat.sqrt (δ*(2*N+δ)-1))

def oddRim (N c : ℕ) := (Ioc c N).filter Odd

variable {N c d u x : ℕ}

theorem outer_bounds (h : (d,u) ∈ outerSplits N c) :
    d ∈ oddRim N c ∧ Odd u ∧ d*u ≤ N*N+2*N := by
  obtain ⟨hf,hd⟩ := mem_filter.mp h
  obtain ⟨hs,_,hlt⟩ := mem_factorPairs.mp hf
  obtain ⟨hi,ho⟩ := mem_filter.mp hs
  obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_left.mp ho
  have hu : d*u ≤ N*N+2*N := (mem_Ioc.mp hi).2
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hd,?_⟩,Nat.coprime_two_right.mp hl⟩,
    Nat.coprime_two_right.mp hr,hu⟩
  by_contra! h'
  exact (show d*u < (N+1)*(N+1) by nlinarith only [hu]).not_ge
    (Nat.mul_le_mul h' (h'.trans hlt))

theorem outer_last (h : (d,u) ∈ outerSplits N c) (hr : ¬earlyHit N (d,u)) :
    lastOddAddress N d = d*u := by
  obtain ⟨_,⟨j,rfl⟩,hu⟩ := outer_bounds h
  change ¬ d*(2*j+1)+2*d ≤ N*N+2*N at hr
  have h1 : d ≤ N*N+2*N := by nlinarith only [hu,Nat.zero_le (d*j)]
  have he : (N*N+2*N-d)/(2*d) = j := Nat.div_eq_of_lt_le
    (by nlinarith only [hu,Nat.sub_add_cancel h1])
    (by nlinarith only [hr,Nat.sub_add_cancel h1])
  rw [lastOddAddress,he]

theorem outer_top (h : (d,u) ∈ outerSplits N c) (hr : earlyHit N (d,u)) :
    ∃ δ ∈ Ioc 0 (returnRoom N c), topAddress N δ = d*u := by
  have hf := (mem_filter.mp h).1
  obtain ⟨hc,hd⟩ := mem_Ioc.mp (mem_filter.mp (outer_bounds h).1).1
  have hs : N-d+1 ≤ N-c := by
    linarith only [hc,Nat.sub_add_cancel (hc.le.trans hd),Nat.sub_add_cancel hd]
  obtain ⟨he,ht⟩ := return_top (δ:=(encode N (d,u)).1) (y:=(encode N (d,u)).2) hf rfl hr
  obtain ⟨_,ha,hp,_⟩ := encode_read (dvd_refl 2) hf
  refine ⟨_,mem_Ioc.mpr ⟨hp,(Nat.le_div_iff_mul_le (by positivity : 0 < 2*(c+1))).mpr ?_⟩,?_⟩
  · rw [Nat.mul_comm]
    exact Nat.le_sub_one_of_lt ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hc)).trans_lt
      (ht.trans_le (Nat.pow_le_pow_left hs _)))
  rw [topAddress,←he]
  exact ha

theorem outer_cover (N c : ℕ) :
    outerAddresses N c ⊆ (oddRim N c).image (lastOddAddress N) ∪
      (Ioc 0 (returnRoom N c)).image (topAddress N) := by
  intro x hx
  obtain ⟨⟨d,u⟩,h,rfl⟩ := mem_image.mp hx
  by_cases hr : earlyHit N (d,u)
  · exact mem_union_right _ (mem_image.mpr (outer_top h hr))
  exact mem_union_left _ (mem_image.mpr ⟨d,(outer_bounds h).1,outer_last h hr⟩)

theorem odd_rim_bound (N c : ℕ) : (oddRim N c).card ≤ (N-c+1)/2 := by
  rw [←card_range ((N-c+1)/2)]
  refine card_le_card_of_injOn (fun d => (N-d)/2) ?_ ?_
  · intro d hd
    obtain ⟨hc,hl⟩ := mem_Ioc.mp (mem_filter.mp hd).1
    apply mem_range.mpr
    apply Nat.lt_of_succ_le
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by
      linarith only [Nat.div_mul_le_self (N-d) 2,hc,Nat.sub_add_cancel hl,
        Nat.sub_add_cancel (hc.le.trans hl)])
  intro d hd e he h
  obtain ⟨h1,⟨i,rfl⟩⟩ := mem_filter.mp hd
  obtain ⟨h2,⟨j,rfl⟩⟩ := mem_filter.mp he
  have hi := Nat.sub_add_cancel (mem_Ioc.mp h1).2
  have hj := Nat.sub_add_cancel (mem_Ioc.mp h2).2
  dsimp only at h
  have heq : i = j := by
    have ha := Nat.mod_add_div (N-(2*i+1)) 2
    have hb := Nat.mod_add_div (N-(2*j+1)) 2
    rw [h] at ha
    rcases Nat.mod_two_eq_zero_or_one (N-(2*i+1)) with h3|h3 <;>
      rcases Nat.mod_two_eq_zero_or_one (N-(2*j+1)) with h4|h4 <;>
      apply le_antisymm <;> by_contra! hlt <;> linarith
  rw [heq]

theorem outer_address_price (N c : ℕ) :
    (outerAddresses N c).card ≤ (N-c+1)/2 + returnRoom N c := by
  refine (card_le_card (outer_cover N c)).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans (odd_rim_bound N c)) (card_image_le.trans ?_)))
  simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
