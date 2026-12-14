import Goldbach.Research.MirroredMUR.ReceivedRadiusLedger
import LegendreClosure.LegendreSingleSquareShellCapstone
import Operations.OMC.SignedOMC5iBER_Arithmetic

/-! Prospective cofactor counts on a selected physical shell. The clipping
set can be built from the opposite prime arm before resolving upper owners. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone
open Operations.OMC.SignedOMC5iBER_Arithmetic (signedOMCComplement)

/-- Possible cofactor slots on a previously selected donor clip. -/
def clippedCofactors (D : Finset ℕ) (wheel S A B q : ℕ) : Finset ℕ :=
  (Finset.Icc (S+1) (B/q)).filter (fun r => A≤q*r ∧ q*r≤B ∧ q*r∈D ∧ r.Coprime wheel)

/-- Wheel eligibility depends only on the prime cofactors that could fall in
this quotient interval. The usual restriction on all wheel divisors is stronger. -/
def cofactorWheelFits (wheel S B q : ℕ) : Prop :=
  ∀ r, r.Prime → S<r → r≤B/q → ¬r∣wheel

theorem cofactorWheelFits_of_small_sources {wheel S : ℕ}
    (small : ∀ p, p.Prime → p∣wheel → p≤S) (B q : ℕ) : cofactorWheelFits wheel S B q :=
  fun r hr above _ hit => (not_le_of_gt above) (small r hr hit)

theorem owner_le_clipped_cofactors {ws z S A B wheel q : ℕ} {T D : Finset ℕ}
    (shell : SingleSquareShell S A B) (cube : B<(z+1)^3) (rough : T⊆bp1RoughSurvivors ws z A B)
    (clip : T⊆D) (source : q∈bp2Primes z S) (wheelFits : cofactorWheelFits wheel S B q) :
    (bp2OwnerFiberOnSubset T q).card≤(clippedCofactors D wheel S A B q).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun n => n/q)
  · intro n hn
    change n/q∈clippedCofactors D wheel S A B q
    obtain ⟨ht,div⟩ := Finset.mem_filter.mp hn
    have closed : n∈bp2ClosedOnSubset T z S := Finset.mem_filter.mpr ⟨ht,q,source,div⟩
    obtain ⟨_,only,above,prime,_,_⟩ :=
      (subset_bp2_zero_self_overlap_and_exact_owner_witness shell cube rough (A_lh := 1) le_rfl).1 n closed
    rw [← only q source div] at above prime
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (rough ht)).1
    have top := Nat.div_le_div_right (c := q) hi
    have product := Nat.mul_div_cancel' div
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨above,top⟩,by simpa only [product] using lo,
      by simpa only [product] using hi,by simpa only [product] using clip ht,
      prime.coprime_iff_not_dvd.mpr (wheelFits _ prime above top)⟩
  · intro n hn m hm eq
    have left := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    have right := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
    exact left.symm.trans ((congrArg (q*·) eq).trans right)

def remainingVoids (T resolved : Finset ℕ) : Finset ℕ :=
  T.filter (fun n => ∀ q∈resolved, ¬q∣n)

def prospectiveVoidMargin (T owners resolved : Finset ℕ) (cap : ℕ → ℕ) : ℤ :=
  ((remainingVoids T resolved).card : ℤ) - ((∑ q∈owners\resolved, cap q : ℕ) : ℤ)

theorem void_margin_release (T owners resolved : Finset ℕ) (cap : ℕ → ℕ) {q : ℕ}
    (next : q∈owners\resolved) :
    prospectiveVoidMargin T owners (insert q resolved) cap = prospectiveVoidMargin T owners resolved cap
      + (cap q : ℤ) - (bp2OwnerFiberOnSubset (remainingVoids T resolved) q).card := by
  classical
  let V := remainingVoids T resolved
  have remove : remainingVoids T (insert q resolved)=V.filter (fun n => ¬q∣n) := by
    ext n
    simp only [V,remainingVoids,Finset.mem_filter,Finset.forall_mem_insert]
    tauto
  have partition := V.card_filter_add_card_filter_not (fun n => q∣n)
  have er : owners\(insert q resolved)=(owners\resolved).erase q := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,ne_eq]; tauto
  have rel := Finset.add_sum_erase (owners\resolved) cap next
  unfold prospectiveVoidMargin
  rw [remove,er]
  change _ = (V.card : ℤ)-_+_-(V.filter (fun n => q∣n)).card
  rw [← partition, ← rel]
  simp only [Nat.cast_add]
  ring

/-- Any stage gives an independently bounded lower count for genuine primes
on exactly this clip. The unresolved owners extend through the square root. -/
theorem void_margin_le_primes {ws z S A B : ℕ} {T : Finset ℕ} (resolved : Finset ℕ) (cap : ℕ → ℕ)
    (shell : SingleSquareShell S A B) (cube : B<(z+1)^3) (rough : T⊆bp1RoughSurvivors ws z A B)
    (bound : ∀ q∈bp2Primes z S\resolved,
      (bp2OwnerFiberOnSubset (remainingVoids T resolved) q).card≤cap q) :
    prospectiveVoidMargin T (bp2Primes z S) resolved cap≤((primesOnSubset T).card : ℤ) := by
  classical
  let V := remainingVoids T resolved
  have sub : V⊆T := Finset.filter_subset ..
  let Q := bp2Primes z S
  let count := fun q => (bp2OwnerFiberOnSubset V q).card
  have removed : ∑ q∈Q\resolved, count q = ∑ q∈Q, count q := by
    apply Finset.sum_subset Finset.sdiff_subset
    intro q hq gone
    have was : q∈resolved := by simpa [hq] using gone
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hv,div⟩ := Finset.mem_filter.mp hn
    exact (Finset.mem_filter.mp hv).2 q was div
  have part := subset_single_square_shell_exact_partition shell (sub.trans rough)
  rw [subset_bp2_card_eq_sum_owner_fibers shell cube (sub.trans rough)] at part
  change V.card=(primesOnSubset V).card+∑ q∈Q, count q at part
  rw [← removed] at part
  have budget : (∑ q∈Q\resolved, count q)≤∑ q∈Q\resolved, cap q := Finset.sum_le_sum bound
  have few : (primesOnSubset V).card≤(primesOnSubset T).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  change (V.card : ℤ)-((∑ q∈Q\resolved, cap q : ℕ) : ℤ)≤_
  rw [sub_le_iff_le_add, ← Nat.cast_add]
  exact Nat.cast_le.mpr (part ▸ Nat.add_le_add few budget)

theorem clipped_void_population {ws z S A B : ℕ} {T D : Finset ℕ} (resolved : Finset ℕ) (wheel : ℕ → ℕ)
    (shell : SingleSquareShell S A B) (cube : B<(z+1)^3) (rough : T⊆bp1RoughSurvivors ws z A B)
    (clip : T⊆D) (fits : ∀ q∈bp2Primes z S\resolved, cofactorWheelFits (wheel q) S B q) :
    prospectiveVoidMargin T (bp2Primes z S) resolved (fun q => (clippedCofactors D (wheel q) S A B q).card)
      ≤ ((primesOnSubset T).card : ℤ) := by
  apply void_margin_le_primes resolved _ shell cube rough
  intro q hq
  have sub : remainingVoids T resolved⊆T := Finset.filter_subset ..
  exact owner_le_clipped_cofactors shell cube (sub.trans rough) (sub.trans clip)
    (Finset.mem_sdiff.mp hq).1 (fits q hq)

/-- A positive shell margin on pre-certified lower donors returns a native FTDM row. -/
theorem received_pair_of_void_margin {width M S A B ws z : ℕ} (pos : 0<width)
    {T D : Finset ℕ} (resolved : Finset ℕ) (wheel : ℕ → ℕ)
    (shell : SingleSquareShell S A B) (cube : B<(z+1)^3) (rough : T⊆bp1RoughSurvivors ws z A B)
    (clip : T⊆D) (fits : ∀ q∈bp2Primes z S\resolved, cofactorWheelFits (wheel q) S B q)
    (donors : ∀ n∈D, M≤n ∧ n≤2*M ∧ (2*M-n).Prime)
    (positive : 0<prospectiveVoidMargin T (bp2Primes z S) resolved
      (fun q => (clippedCofactors D (wheel q) S A B q).card)) :
    ∃ n∈T, 2*M-n∈FlickerFTDMTransmission.frameWinners width (2*M) := by
  have lower := clipped_void_population resolved wheel shell cube rough clip fits
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le positive lower))
  obtain ⟨ht,prime⟩ := Finset.mem_filter.mp hn
  obtain ⟨side,physical,donor⟩ := donors n (clip ht)
  have halfBound : 2*M-n ≤ (2*M)/2 := by
    rw [Nat.mul_div_cancel_left M Nat.zero_lt_two]
    exact Nat.sub_le_iff_le_add.mpr ((two_mul M).le.trans (Nat.add_le_add_left side M))
  exact ⟨n,ht,(ForwardBitmapStepping.mem_frameWinners pos).mpr
    ⟨⟨donor.two_le,halfBound⟩,donor,by rwa [Nat.sub_sub_self physical]⟩⟩

/-- The signed prime donor may lie on either side of the prescribed target.
Its magnitude was tested independently before placing the shell's strikes. -/
theorem signed_pair_of_void_margin {E : ℤ} {S A B ws z : ℕ} {T D : Finset ℕ}
    (resolved : Finset ℕ) (wheel : ℕ → ℕ)
    (shell : SingleSquareShell S A B) (cube : B<(z+1)^3) (rough : T⊆bp1RoughSurvivors ws z A B)
    (clip : T⊆D) (fits : ∀ q∈bp2Primes z S\resolved, cofactorWheelFits (wheel q) S B q)
    (donors : ∀ n∈D, (signedOMCComplement E n).natAbs.Prime)
    (positive : 0<prospectiveVoidMargin T (bp2Primes z S) resolved
      (fun q => (clippedCofactors D (wheel q) S A B q).card)) :
    ∃ n∈T, n.Prime ∧ (signedOMCComplement E n).natAbs.Prime ∧ (n : ℤ)+signedOMCComplement E n=E := by
  have lower := clipped_void_population resolved wheel shell cube rough clip fits
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le positive lower))
  obtain ⟨ht,prime⟩ := Finset.mem_filter.mp hn
  exact ⟨n,ht,prime,donors n (clip ht),by unfold signedOMCComplement; ring⟩

/-- A physical bank may combine lower donors from several earlier even targets.
Any admitted prime then supplies the previous bitmap with the stated integer slack. -/
theorem bitmap_slack_of_void_window {P Q k slots S A B ws z : ℕ} {T D : Finset ℕ}
    (hp : P.Prime) (h3 : 3≤P)
    (next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff P Q)
    (stop : P+3+2*k≤Q+1) (resolved : Finset ℕ) (wheel : ℕ → ℕ)
    (shell : SingleSquareShell S A B) (cube : B<(z+1)^3) (rough : T⊆bp1RoughSurvivors ws z A B)
    (clip : T⊆D) (fits : ∀ q∈bp2Primes z S\resolved, cofactorWheelFits (wheel q) S B q)
    (donors : ∀ n∈D, ∃ p j, p.Prime ∧ j≤slots ∧ p+n+2*j=P+3+2*k)
    (positive : 0<prospectiveVoidMargin T (bp2Primes z S) resolved
      (fun q => (clippedCofactors D (wheel q) S A B q).card)) : bitmapRemainder P k≤2*slots := by
  have lower := clipped_void_population resolved wheel shell cube rough clip fits
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le positive lower))
  obtain ⟨ht,prime⟩ := Finset.mem_filter.mp hn
  obtain ⟨p,j,pPrime,depth,eq⟩ := donors n (clip ht)
  exact ((bitmap_remainder_optimal hp h3 next stop).2 p n j pPrime prime eq).trans
    (Nat.mul_le_mul_left 2 depth)

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
