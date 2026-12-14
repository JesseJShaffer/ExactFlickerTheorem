import Goldbach.Research.PairedContinuation.DonorStridePacking

/-! Complete the two-earlier-frame reconstruction on the first prime
of a lane and after a long backward gap, using the actual square-root FTDM
owner of the reflected endpoint. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open PairedFTDMWave (firstPulseOwner firstPulseOwner_eq)

/-- Prime endpoints without a predecessor in the selected shifts. The prime
2 is included whenever it qualifies. -/
def boundaryPrimes (E : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 2 E).filter fun p => p.Prime ∧ ¬ ∃ d ∈ D, d ≤ p ∧ (p-d).Prime

/-- Recompute only the reflected endpoint of each boundary prime. This
uses the proper owner through the square root and the prime-self branch. -/
def boundaryDonors (A E : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (boundaryPrimes E D).filter fun p => 2 ≤ E-p ∧ firstPulseOwner A (E-p)=E-p

theorem mem_boundaryDonors {A E p : ℕ} {D : Finset ℕ} (hA : 0 < A) :
    p ∈ boundaryDonors A E D ↔
      p ∈ donors A E ∧ ¬ ∃ d ∈ D, d ≤ p ∧ (p-d).Prime := by
  simp only [boundaryDonors,boundaryPrimes,Finset.mem_filter,Finset.mem_Icc,mem_donors hA]
  constructor
  · rintro ⟨⟨⟨_,pe⟩,pp,none⟩,q2,own⟩
    rw [firstPulseOwner_eq q2] at own
    exact ⟨⟨pe,pp,Nat.prime_def_minFac.mpr ⟨q2,own⟩⟩,none⟩
  · rintro ⟨⟨pe,pp,qp⟩,none⟩
    exact ⟨⟨⟨pp.two_le,pe⟩,pp,none⟩,qp.two_le,by rw [firstPulseOwner_eq qp.two_le,qp.minFac_eq]⟩

/-- Exact census for all endpoint orientations. The two boundary sets
may overlap each other and the union retains each physical address once. -/
theorem donors_eq_crossings_union_boundary {A E : ℕ} (I J : Finset ℕ) (hA : 0 < A) :
    donors A E = reconstructedDonors A E I J ∪ boundaryDonors A E I ∪
      (boundaryDonors A E J).image (E-·) := by
  ext p
  simp only [Finset.mem_union,Finset.mem_image,mem_reconstructedDonors hA,mem_boundaryDonors hA]
  constructor
  · intro hp
    obtain ⟨pe,pp,qp⟩ := (mem_donors hA).mp hp
    by_cases pi : ∃ d ∈ I, d ≤ p ∧ (p-d).Prime
    · by_cases qj : ∃ d ∈ J, d ≤ E-p ∧ (E-p-d).Prime
      · exact Or.inl (Or.inl ⟨hp,pi,qj⟩)
      · have other := (mem_donors (A := A) (F := E) (x := E-p) hA).mpr
          ⟨Nat.sub_le E p,qp,(Nat.sub_sub_self pe).symm ▸ pp⟩
        exact Or.inr ⟨E-p,⟨other,qj⟩,Nat.sub_sub_self pe⟩
    · exact Or.inl (Or.inr ⟨hp,pi⟩)
  · rintro ((⟨hp,_⟩|⟨hp,_⟩)|⟨q,⟨hq,_⟩,rfl⟩)
    · exact hp
    · exact hp
    · obtain ⟨qe,qp,pp⟩ := (mem_donors hA).mp hq
      exact (mem_donors hA).mpr ⟨Nat.sub_le E q,pp,(Nat.sub_sub_self qe).symm ▸ qp⟩

/-- A pointwise bound on the uncovered target addresses, before checking
the reflected endpoints for primality. -/
theorem donors_le_crossings_add_boundary {A E : ℕ} (I J : Finset ℕ) (hA : 0 < A) :
    (donors A E).card ≤ (reconstructedDonors A E I J).card +
      (boundaryPrimes E I).card + (boundaryPrimes E J).card := by
  rw [donors_eq_crossings_union_boundary I J hA]
  calc _ ≤ ((reconstructedDonors A E I J ∪ boundaryDonors A E I).card) +
            ((boundaryDonors A E J).image (E-·)).card := Finset.card_union_le ..
       _ ≤ ((reconstructedDonors A E I J).card + (boundaryDonors A E I).card) +
            (boundaryDonors A E J).card := Nat.add_le_add (Finset.card_union_le ..) Finset.card_image_le
       _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left (Finset.card_filter_le ..) _)
            (Finset.card_filter_le ..)

/-- On a stride W, a boundary prime blocks the next K+1 positions in its
own residue from being starts of other long gaps. Count in the chosen
physical set Z, which may retain only the occupied phases. -/
theorem boundary_stride_packing {E W K : ℕ} {Y Z : Finset ℕ}
    (sub : Y ⊆ boundaryPrimes E ((Finset.Icc 1 K).image (W*·)))
    (land : ∀ p ∈ Y, ∀ k ≤ K, p+W*k ∈ Z) : Y.card*(K+1) ≤ Z.card := by
  by_contra! crowd
  have cap : Z.card < Y.card*(Finset.range (K+1)).card := by simpa using crowd
  obtain ⟨p,hp,j,lo,hi,hq⟩ := stride_collision (W := W) (K := K)
    (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (fun p hp k hk => land p hp k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) cap
  have pp := (Finset.mem_filter.mp (sub hp)).2.1
  have none := (Finset.mem_filter.mp (sub hq)).2.2
  apply none
  exact ⟨W*j,Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨lo,hi⟩,rfl⟩,Nat.le_add_left (W*j) p,by simpa using pp⟩

/-- The numerical cap also counts the first prime of every occupied lane. -/
theorem boundary_stride_size (E W K : ℕ) :
    (boundaryPrimes E ((Finset.Icc 1 K).image (W*·))).card*(K+1) ≤ E+W*K := by
  have bound := boundary_stride_packing (E := E) (W := W) (K := K) (Z := Finset.Icc 1 (E+W*K))
    (fun _ hp => hp)
    (fun p hp k hk => by
      obtain ⟨p₂,pe⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨(Nat.le_succ 1).trans (p₂.trans (Nat.le_add_right p (W * k))),Nat.add_le_add pe (Nat.mul_le_mul_left W hk)⟩)
  simpa using bound

/-- In an arbitrary physical tile, the boundary cost scales with its length.
No assumption on how primes are distributed within the tile is needed. -/
theorem boundary_stride_tile (E W K L U : ℕ) :
    ((boundaryPrimes E ((Finset.Icc 1 K).image (W*·))) ∩ Finset.Icc L U).card*(K+1) ≤
      U+W*K+1-L := by
  have bound := boundary_stride_packing (E := E) (W := W) (K := K)
    (Z := Finset.Icc L (U+W*K)) (fun _ hp => (Finset.mem_inter.mp hp).1)
    (fun p hp k hk => by
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨lo.trans (Nat.le_add_right ..),Nat.add_le_add hi (Nat.mul_le_mul_left W hk)⟩)
  simpa only [Nat.card_Icc] using bound

/-- Count distinct pairs across the nearby target sums. Each certified arm
has its own earlier prime. The address (p+q,p) recovers the pair uniquely. -/
theorem pair_mass_le_reconstructed {A : ℕ} (P T I J : Finset ℕ) (low : ℕ → Finset ℕ)
    (hA : 0 < A) (left : ∀ p ∈ P, p.Prime ∧ ∃ i ∈ I, i ≤ p ∧ (p-i).Prime)
    (right : ∀ p ∈ P, ∀ q ∈ low p, q.Prime ∧ ∃ j ∈ J, j ≤ q ∧ (q-j).Prime)
    (sums : ∀ p ∈ P, ∀ q ∈ low p, p+q ∈ T) :
    ∑ p ∈ P, (low p).card ≤ ∑ F ∈ T, (reconstructedDonors A F I J).card := by
  have bound : (P.sigma low).card ≤ (T.sigma (fun F => reconstructedDonors A F I J)).card := by
    apply Finset.card_le_card_of_injOn (fun t => ⟨t.1+t.2,t.1⟩)
    · intro t ht
      obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp ht
      refine Finset.mem_sigma.mpr ⟨sums _ hp _ hq,(mem_reconstructedDonors hA).mpr ?_⟩
      obtain ⟨pp,pi⟩ := left _ hp
      obtain ⟨qp,qj⟩ := right _ hp _ hq
      exact ⟨(mem_donors hA).mpr ⟨Nat.le_add_right ..,pp,by simpa using qp⟩,pi,by simpa using qj⟩
    · rintro ⟨p,q⟩ _ ⟨b,c⟩ _ eqn
      have hp := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) eqn
      have hs := congrArg (fun t : Σ _ : ℕ, ℕ => t.1) eqn
      change p=b at hp
      change p+q=b+c at hs
      subst b
      exact congrArg (fun q => Sigma.mk p q) (Nat.add_left_cancel hs)
  simpa only [Finset.card_sigma] using bound

/-- Pigeonhole on actual target addresses yields one earlier-frame fold
with more than B different prime summands. -/
theorem rich_reconstructed_frame {A B : ℕ} (P T I J : Finset ℕ) (low : ℕ → Finset ℕ)
    (hA : 0 < A) (left : ∀ p ∈ P, p.Prime ∧ ∃ i ∈ I, i ≤ p ∧ (p-i).Prime)
    (right : ∀ p ∈ P, ∀ q ∈ low p, q.Prime ∧ ∃ j ∈ J, j ≤ q ∧ (q-j).Prime)
    (sums : ∀ p ∈ P, ∀ q ∈ low p, p+q ∈ T)
    (mass : T.card*B < ∑ p ∈ P, (low p).card) :
    ∃ F ∈ T, B < (reconstructedDonors A F I J).card := by
  by_contra! small
  have bound := pair_mass_le_reconstructed P T I J low hA left right sums
  have upper := Finset.sum_le_sum small
  simp only [Finset.sum_const, smul_eq_mul] at upper
  linarith

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
