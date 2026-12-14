import Goldbach.Research.MirroredMUR.ReceivedRadiusLedger

/-! Two reflected physical wave tiles, the integer slack of independently
chosen primes, and the common phase needed at the prescribed midpoint. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)

def lowerPrimeRadii (M : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.filter fun r => (M-r).Prime

def upperPrimeRadii (M : ℕ) (D : Finset ℕ) : Finset ℕ :=
  D.filter fun r => (M+r).Prime

theorem reflected_prime_masks {A M : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) :
    receivedCell A M D (.P_A,.P_A)=lowerPrimeRadii M D ∩ upperPrimeRadii M D := by
  rw [received_prime_radii pos size D fit]
  ext r
  simp only [lowerPrimeRadii,upperPrimeRadii,Finset.mem_inter,Finset.mem_filter]
  tauto

/-- The two chosen endpoint primes can have different radii. The signed
slack in number-line units is their radius difference on this copy. -/
theorem wave_pair_slack {M h W r s : ℕ} (physical : r≤M)
    (left : r∈Finset.Ico h (h+W)) (right : s∈Finset.Ico h (h+W)) :
    pairSlack (2*M) (M-r) (M+s)=(r : ℤ)-s ∧
      |pairSlack (2*M) (M-r) (M+s)|<(W : ℤ) := by
  obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp left
  obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.mp right
  have eq : pairSlack (2*M) (M-r) (M+s)=(r : ℤ)-s := by
    unfold pairSlack
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub physical, Nat.cast_add]
    ring
  have hr_loZ : (h : ℤ) ≤ r := Nat.cast_le.mpr hr_lo
  have hr_hiZ : (r : ℤ) < (h : ℤ) + W := by rw [← Nat.cast_add]; exact Nat.cast_lt.mpr hr_hi
  have hs_loZ : (h : ℤ) ≤ s := Nat.cast_le.mpr hs_lo
  have hs_hiZ : (s : ℤ) < (h : ℤ) + W := by rw [← Nat.cast_add]; exact Nat.cast_lt.mpr hs_hi
  exact ⟨eq, by rw [eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩

private theorem phase_injective_on_tile {h W r s : ℕ} (left : r∈Finset.Ico h (h+W))
    (right : s∈Finset.Ico h (h+W)) (phase : r%W=s%W) : r=s := by
  obtain ⟨hr_lo, hr_hi⟩ := Finset.mem_Ico.mp left
  obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.mp right
  have hr_sub : h + (r - h) = r := Nat.add_sub_of_le hr_lo
  have hs_sub : h + (s - h) = s := Nat.add_sub_of_le hs_lo
  have shifted : r-h ≡ s-h [MOD W] := Nat.ModEq.add_left_cancel' h (by
    rw [hr_sub, hs_sub]
    exact phase)
  change (r-h)%W=(s-h)%W at shifted
  rw [Nat.mod_eq_of_lt (by linarith : r-h<W), Nat.mod_eq_of_lt (by linarith : s-h<W)] at shifted
  linarith

/-- On the very same tile, an occupied common reflected phase is equivalent
to an actual received prime pair. The window may start at an arbitrary radius. -/
theorem wave_pair_iff_shared_phase {A M h W : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2) (tile : D⊆Finset.Ico h (h+W)) :
    (receivedCell A M D (.P_A,.P_A)).Nonempty ↔
      (((lowerPrimeRadii M D).image (·%W)) ∩ ((upperPrimeRadii M D).image (·%W))).Nonempty := by
  rw [reflected_prime_masks pos size D fit]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨l,u⟩ := Finset.mem_inter.mp hr
    exact ⟨r%W,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ l,Finset.mem_image_of_mem _ u⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨l,u⟩ := Finset.mem_inter.mp hx
    obtain ⟨r,hr,rx⟩ := Finset.mem_image.mp l
    obtain ⟨s,hs,sx⟩ := Finset.mem_image.mp u
    have eq := phase_injective_on_tile (tile (Finset.mem_filter.mp hr).1)
      (tile (Finset.mem_filter.mp hs).1) (rx.trans sx.symm)
    exact ⟨r,Finset.mem_inter.mpr ⟨hr,eq ▸ hs⟩⟩

/-- The denominator is the shared physical carrier, which can already be
clipped to the bilateral primorial phases or to one promotion band. -/
theorem wave_pair_of_prime_counts {A M : ℕ} (pos : 0<A) (size : 2≤M) (D : Finset ℕ)
    (fit : ∀ r∈D, r≤M-2)
    (crowd : D.card<(lowerPrimeRadii M D).card+(upperPrimeRadii M D).card) :
    (receivedCell A M D (.P_A,.P_A)).Nonempty := by
  rw [reflected_prime_masks pos size D fit,← Finset.card_pos]
  have total := Finset.card_union_add_card_inter (lowerPrimeRadii M D) (upperPrimeRadii M D)
  have cap : ((lowerPrimeRadii M D) ∪ (upperPrimeRadii M D)).card≤D.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  linarith

/-- A lower prime and any upper prime at a smaller or equal radius supply
a nonnegative bound on the actual previous bitmap. The two primes are odd. -/
theorem bitmap_slack_of_ordered_wave_pair {M P Q k r s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (target : 2*M=P+3+2*k) (stop : 2*M≤Q+1)
    (oddLower : 2<M-r) (lower : (M-r).Prime) (upper : (M+s).Prime) (order : s≤r) :
    bitmapRemainder P k≤r-s := by
  have hrM : r ≤ M := Nat.le_of_lt (Nat.lt_of_sub_pos (by linarith : 0 < M - r))
  have hMr : M - r + r = M := Nat.sub_add_cancel hrM
  have hrs : r - s + s = r := Nat.sub_add_cancel order
  have leftOdd := lower.eq_two_or_odd.resolve_left (by linarith : M-r≠2)
  have rightOdd := upper.eq_two_or_odd.resolve_left (by linarith : M+s≠2)
  have slack : pairSlack (P+3+2*k) (M-r) (M+s)=((r-s : ℕ) : ℤ) := by
    unfold pairSlack
    rw [← target, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hrM, Nat.cast_add, Nat.cast_sub order]
    ring
  have even : Even (pairSlack (P+3+2*k) (M-r) (M+s)) := by
    have hsum_even : ((M - r) + (M + s)) % 2 = 0 := by
      rw [Nat.add_mod, leftOdd, rightOdd]
    have hsub := Nat.sub_add_cancel (show r - s ≤ 2 * M by linarith)
    have hdiff_eq : (M - r) + (M + s) = 2 * M - (r - s) := by linarith
    have hrs_even : (r - s) % 2 = 0 := by
      have hm : ((2 * M - (r - s)) % 2 + (r - s) % 2) % 2 = (2 * M) % 2 := by
        rw [← Nat.add_mod, hsub]
      rw [← hdiff_eq, hsum_even, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at hm
      exact hm
    have hdiv := Nat.div_add_mod (r - s) 2
    rw [hrs_even, Nat.add_zero] at hdiv
    refine ⟨(((r-s)/2 : ℕ) : ℤ),?_⟩
    rw [slack]
    exact_mod_cast (by linarith : r - s = (r - s) / 2 + (r - s) / 2)
  have best := (integer_bitmap_optimum hp h3 next (by linarith : P+3+2*k≤Q+1)).2.2
    _ _ lower upper (by rw [slack]; positivity) even
  rw [slack] at best
  exact_mod_cast best

/-- Even when the cross-wave pair overshoots, a prime on the lower arm
can be used twice, giving a nonnegative bound of twice its radius. -/
theorem bitmap_slack_of_lower_radius {M P Q k r : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (target : 2*M=P+3+2*k) (stop : 2*M≤Q+1)
    (physical : r≤M) (lower : (M-r).Prime) : bitmapRemainder P k≤2*r := by
  have slack : pairSlack (P+3+2*k) (M-r) (M-r)=((2*r : ℕ) : ℤ) := by
    unfold pairSlack
    rw [← target]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub physical]
    ring
  have best := (integer_bitmap_optimum hp h3 next (by linarith : P+3+2*k≤Q+1)).2.2
    _ _ lower lower (by rw [slack]; positivity) ⟨(r : ℤ), by rw [slack, Nat.two_mul, Nat.cast_add]⟩
  rw [slack] at best
  exact_mod_cast best

/-- The fixed 3# subwave at midpoint 156 undershoots by four. At midpoint
54 it overshoots by four. The pair 149 + 163 occurs at the next radius tile. -/
theorem six_wave_phase_examples :
    lowerPrimeRadii 156 (Finset.range 6)={5} ∧ upperPrimeRadii 156 (Finset.range 6)={1} ∧
    pairSlack 312 151 157=4 ∧ lowerPrimeRadii 54 (Finset.range 6)={1} ∧
    upperPrimeRadii 54 (Finset.range 6)={5} ∧ pairSlack 108 53 59= -4 ∧
    (149 : ℕ).Prime ∧ (163 : ℕ).Prime ∧ pairSlack 312 149 163=0 := by
  refine ⟨?_, ?_, rfl, ?_, ?_, rfl, by norm_num1, by norm_num1, rfl⟩
  · ext r; simp only [lowerPrimeRadii, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hp⟩; interval_cases r <;> first | (norm_num at hp; done) | norm_num
    · rintro rfl; norm_num
  · ext r; simp only [upperPrimeRadii, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hp⟩; interval_cases r <;> first | (norm_num at hp; done) | norm_num
    · rintro rfl; norm_num
  · ext r; simp only [lowerPrimeRadii, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hp⟩; interval_cases r <;> first | (norm_num at hp; done) | norm_num
    · rintro rfl; norm_num
  · ext r; simp only [upperPrimeRadii, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hp⟩; interval_cases r <;> first | (norm_num at hp; done) | norm_num
    · rintro rfl; norm_num

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
