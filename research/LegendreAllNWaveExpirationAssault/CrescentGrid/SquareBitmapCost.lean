import SingletonMirror
import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
variable {N b z x y p q r : ℕ}

def squareShadow (N b z : ℕ) :=
  (gapPrimes b z).biUnion fun p => (shellSet N).filter (fun x => p^2 ∣ x % p^3)

def foldedSingles (N b : ℕ) :=
  (headRows N b).filter fun x => singletonCost N N x = 1

theorem visible_square_slot (x p : ℕ) : p^2 ∣ x ↔ p^2 ∣ x % p^3 := by
  have hv := wave_power_iff (Nat.pow_dvd_pow p (by norm_num : 2 ≤ 3)) (x/p^3) (x%p^3)
  rwa [Nat.div_add_mod'] at hv

theorem visible_square_row (hx : x ∈ shellSet N) (hp : p ∈ gapPrimes b z)
    (h : p^2 ∣ x) : x ∈ squareShadow N b z := by
  exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx,(visible_square_slot x p).mp h⟩⟩

theorem quadratic_slot_unique (hx : x ∈ shellSet N) (hy : y ∈ shellSet N)
    (hq : N < p*q) (hr : N < p*r) (he : p*(q*q) = x) (hf : p*(r*r) = y) :
    x = y := by
  have ht : ∀ i j : ℕ, N < p*i → p*(i*i) ∈ shellSet N →
      p*(j*j) ∈ shellSet N → ¬i < j := by
    intro i j hi ha hc hij
    have h := Nat.mul_le_mul_left p (Nat.mul_le_mul hij hij)
    nlinarith only [h,hi,(mem_Ioc.mp ha).1,(mem_Ioc.mp hc).2,Nat.zero_le p]
  subst x y
  rw [le_antisymm (not_lt.mp (ht r q hr hy hx)) (not_lt.mp (ht q r hq hx hy))]

theorem folded_single_bound (hb : N < (b+1)^3) :
    (foldedSingles N b).card ≤ (gapPrimes b (gridRoot N)).card := by
  have hs (x : ℕ) (hx : x ∈ foldedSingles N b) :
      shellBank N x ∈ gapPrimes b (gridRoot N) ∧
      ∃ q, N < shellBank N x*q ∧ shellBank N x*(q*q) = x := by
    obtain ⟨ha,he⟩ := mem_filter.mp hx
    rcases singleton_exception hb ha with h|h|h
    · exact (by linarith only [he,h])
    · exact (by linarith only [he,h])
    exact h.2
  refine card_le_card_of_injOn (shellBank N) (fun x hx => (hs x hx).1) ?_
  intro x hx y hy he
  obtain ⟨q,hq,hxq⟩ := (hs x hx).2
  obtain ⟨r,hr,hyr⟩ := (hs y hy).2
  rw [←he] at hr hyr
  exact quadratic_slot_unique (mem_filter.mp (mem_filter.mp hx).1).1
    (mem_filter.mp (mem_filter.mp hy).1).1 hq hr hxq hyr

theorem clipped_multiples (hp : 0 < p) :
    ((shellSet N).filter (p ∣ ·)).card ≤ 2*N / p + 1 := by
  let L := N*N
  let U := L + 2*N
  have hc : ((shellSet N).filter (p ∣ ·)).card ≤ (Ioc (L/p) (U/p)).card := by
    refine card_le_card_of_injOn (· / p) ?_ ?_
    · intro x hx
      obtain ⟨hm,hd⟩ := mem_filter.mp hx
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
      exact mem_Ioc.mpr ⟨(Nat.lt_div_iff_mul_lt' hd _).mpr
        ((Nat.mul_div_le ..).trans_lt hl),Nat.div_le_div_right hu⟩
    intro x hx y hy he
    exact (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hy).2))
  rw [Nat.card_Ioc] at hc
  refine hc.trans (Nat.sub_le_iff_le_add.mpr ?_)
  apply (Nat.div_le_iff_le_mul hp).mpr
  unfold U
  have h := Nat.lt_mul_div_succ L hp
  have g := Nat.lt_mul_div_succ (2*N) hp
  rw [Nat.le_sub_iff_add_le (by nlinarith)]
  nlinarith only [h,g]

theorem square_floors (H : ℕ) (h1 : 1 ≤ b) (hz : b ≤ z) :
    (∑ p ∈ Ioc b z, H / p^2) + H / z ≤ H / b := by
  induction z, hz using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [sum_Ioc_succ_top ha,add_assoc]
    refine (Nat.add_le_add_left ?_ _).trans ih
    apply (Nat.le_div_iff_mul_le (h1.trans ha)).mpr
    have hm := Nat.div_mul_le_self H (a+1)
    have hn := Nat.div_mul_le_self H ((a+1)^2)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
    nlinarith only [Nat.mul_le_mul_right a hm,hn,
      Nat.zero_le ((H/(a+1)^2)*(a+1))]

theorem square_shadow_bound (h1 : 1 ≤ b) (hz : b ≤ z) :
    (squareShadow N b z).card + 2*N / z ≤ 2*N / b + (gapPrimes b z).card := by
  have hmm : squareShadow N b z = (gapPrimes b z).biUnion (fun p => (shellSet N).filter (p^2 ∣ ·)) := by
    simp only [squareShadow,←visible_square_slot]
  have h := card_biUnion_le (s := gapPrimes b z)
    (t := fun p => (shellSet N).filter (p^2 ∣ ·))
  have hp : (squareShadow N b z).card ≤ ∑ p ∈ gapPrimes b z, (2*N / p^2 + 1) :=
    (congrArg card hmm).le.trans <| h.trans (sum_le_sum fun _ hm => clipped_multiples (pow_pos (mem_filter.mp hm).2.pos _))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hp
  have he : (∑ p ∈ gapPrimes b z, 2*N / p^2) ≤ ∑ p ∈ Ioc b z, 2*N / p^2 :=
    sum_le_sum_of_subset (filter_subset ..)
  linarith only [hp,he,square_floors (2*N) h1 hz]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
