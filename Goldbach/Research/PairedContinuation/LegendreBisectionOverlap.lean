import Goldbach.Research.PairedContinuation.LegendreShellFactorGeometry
import Goldbach.Research.PairedContinuation.OverlapCredit

/-! The physical owner count across both halves of a square-shell fold. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShellFactorGeometry

open LegendreClosure.LegendreSingleSquareShellCapstone
open FlickerFTDMTransmission (frameWinners)

/-- Both physical endpoints of all selected lower slots. The midpoint is present once. -/
def foldEndpoints (M : ℕ) (C : Finset ℕ) : Finset ℕ := C ∪ C.image (2*M-·)

/-- Two distinct composite addresses block the same radius. -/
def pairedLoss (M : ℕ) (C : Finset ℕ) : Finset ℕ :=
  (lowerCharges C ∩ upperCharges (2*M) C).erase M

/-- One unit of credit per double strike away from the midpoint, on any clipped bank. -/
theorem physical_fold_balance {A M : ℕ} (hA : 0<A) (C : Finset ℕ)
    (window : C ⊆ Finset.Icc 2 M) :
    (C ∩ frameWinners A (2*M)).card + ((foldEndpoints M C).filter (fun n => ¬n.Prime)).card =
      C.card + (pairedLoss M C).card := by
  classical
  let L := lowerCharges C
  let U := upperCharges (2*M) C
  let V := U.image (2*M-·)
  have physical : (foldEndpoints M C).filter (fun n => ¬n.Prime) = L ∪ V := by
    ext n
    simp only [foldEndpoints,L,U,V,lowerCharges,upperCharges,Finset.mem_filter,Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨h,np⟩
      rcases h with hc | ⟨a,ha,rfl⟩
      · exact Or.inl ⟨hc,np⟩
      · exact Or.inr ⟨a,⟨ha,np⟩,rfl⟩
    · rintro (⟨hc,np⟩ | ⟨a,⟨ha,np⟩,rfl⟩)
      · exact ⟨Or.inl hc,np⟩
      · exact ⟨Or.inr ⟨a,ha,rfl⟩,np⟩
  have reflected : V.card = U.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb same
    have aM := (Finset.mem_Icc.mp (window (Finset.mem_filter.mp ha).1)).2
    have bM := (Finset.mem_Icc.mp (window (Finset.mem_filter.mp hb).1)).2
    change 2*M-a=2*M-b at same
    have h1 := Nat.sub_add_cancel (by linarith : a ≤ 2*M)
    have h2 := Nat.sub_add_cancel (by linarith : b ≤ 2*M)
    linarith
  have mid : L ∩ V = (L ∩ U).filter (·=M) := by
    ext n
    simp only [V,Finset.mem_inter,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨hn,a,ha,eqn⟩
      have aM := (Finset.mem_Icc.mp (window (Finset.mem_filter.mp ha).1)).2
      have nM := (Finset.mem_Icc.mp (window (Finset.mem_filter.mp hn).1)).2
      have hsub := Nat.sub_add_cancel (by linarith : a ≤ 2*M)
      rw [eqn] at hsub
      have same : a=n := by linarith
      exact ⟨⟨hn,same ▸ ha⟩,by linarith⟩
    · rintro ⟨⟨hn,hu⟩,same⟩
      exact ⟨hn,n,hu,by rw [same, Nat.two_mul, Nat.add_sub_cancel]⟩
  have erase : (L ∩ U).filter (fun n => ¬n=M) = pairedLoss M C := by
    ext n
    simp [pairedLoss,L,U, and_comm]
  have parts := (L ∩ U).card_filter_add_card_filter_not (·=M)
  rw [erase, ← mid] at parts
  have total := tile_balance hA C (E:=2*M) (by simpa using window)
  change _ + L.card + U.card = C.card + (L ∩ U).card at total
  have union := Finset.card_union_add_card_inter L V
  rw [reflected] at union
  rw [physical]
  linarith

/-- On the cube-rough fold the physical costs are exactly the early rectangles and late
GPF columns. Interference between the halves is the off-diagonal two-arm credit. -/
theorem folded_owner_balance {A M s z l h wheel B : ℕ} (hA : 0<A) (C : Finset ℕ)
    (window : C ⊆ Finset.Icc 2 M) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : foldEndpoints M C ⊆ bp1RoughSurvivors wheel z l h)
    (proper : 2*(s+B) ≤ s^2+1) :
    (C ∩ frameWinners A (2*M)).card + (foldEndpoints M C ∩ earlyAddresses s B).card +
      (factorColumns s z h (foldEndpoints M C \ earlyAddresses s B)).card =
        C.card + (pairedLoss M C).card := by
  have balance := physical_fold_balance hA C window
  have owners := rectangle_column_exact_partition hA shell cube rough proper
  have split : (primesOnSubset (foldEndpoints M C)).card +
      ((foldEndpoints M C).filter (fun n => ¬n.Prime)).card = (foldEndpoints M C).card :=
    (foldEndpoints M C).card_filter_add_card_filter_not Nat.Prime
  linarith

/-- Smaller-even FTDM pairs at E/q provide explicit double strikes on the actual fold.
The midpoint is removed from the credit only. It remains eligible as a prime pair. -/
theorem folded_goldbach_of_lifted_pairs {A M s z l h wheel B : ℕ} (hA : 0<A) (C Q : Finset ℕ)
    (window : C ⊆ Finset.Icc 2 M) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : foldEndpoints M C ⊆ bp1RoughSurvivors wheel z l h)
    (proper : 2*(s+B) ≤ s^2+1) (sources : ∀ q ∈ Q, q.Prime ∧ q ∣ 2*M)
    (budget : (foldEndpoints M C ∩ earlyAddresses s B).card +
        (factorColumns s z h (foldEndpoints M C \ earlyAddresses s B)).card <
      C.card + ∑ q ∈ Q, (liftedRows A (2*M) q (C.erase M)).card) :
    (C ∩ frameWinners A (2*M)).Nonempty := by
  have credited := lifted_credit_bound hA (C.erase M) Q sources
  have included : lowerCharges (C.erase M) ∩ upperCharges (2*M) (C.erase M) ⊆ pairedLoss M C := by
    intro n hn
    obtain ⟨lo,hi⟩ := Finset.mem_inter.mp hn
    obtain ⟨atLo,lp⟩ := Finset.mem_filter.mp lo
    obtain ⟨_,up⟩ := Finset.mem_filter.mp hi
    obtain ⟨off,hc⟩ := Finset.mem_erase.mp atLo
    exact Finset.mem_erase.mpr ⟨off,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hc,lp⟩,
      Finset.mem_filter.mpr ⟨hc,up⟩⟩⟩
  have gains := credited.trans (Finset.card_le_card included)
  have all := folded_owner_balance hA C window shell cube rough proper
  exact Finset.card_pos.mp (by linarith)

/-- Addresses generated from integer rectangles and the remaining prime-factor columns. -/
def ownerEndpoints (s z h B : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (T ∩ earlyAddresses s B) ∪ (factorColumns s z h (T \ earlyAddresses s B)).image
    (fun c => firstMultiplier s c.1 c.2 * c.1)

/-- The local catalog recovers the entire composite bitmap, including its positions. -/
theorem ownerEndpoints_eq {A s z l h wheel B : ℕ} {T : Finset ℕ} (hA : 0<A)
    (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h) (proper : 2*(s+B) ≤ s^2+1) :
    ownerEndpoints s z h B T = T.filter (fun n => ¬n.Prime) := by
  classical
  ext n
  constructor
  · intro hn
    rcases Finset.mem_union.mp hn with head | tail
    · obtain ⟨ht,early⟩ := Finset.mem_inter.mp head
      exact Finset.mem_filter.mpr ⟨ht,early_address_composite proper early⟩
    · obtain ⟨⟨r,e⟩,hc,rfl⟩ := Finset.mem_image.mp tail
      obtain ⟨_,_,rp,_,qp,_,_,_,atSlot⟩ := mem_factorColumns.mp hc
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp atSlot).1,Nat.not_prime_mul qp.ne_one rp.ne_one⟩
  · intro hn
    obtain ⟨ht,np⟩ := Finset.mem_filter.mp hn
    by_cases early : n ∈ earlyAddresses s B
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ht,early⟩)
    have one : {n} ⊆ bp1RoughSurvivors wheel z l h := Finset.singleton_subset_iff.mpr (rough ht)
    have count := rough_column_partition hA shell cube one
    have zero : primesOnSubset {n} = ∅ := by simp [primesOnSubset,np]
    rw [zero,Finset.card_empty,Finset.card_singleton] at count
    obtain ⟨⟨r,e⟩,hc⟩ := Finset.card_pos.mp (show 0 < (factorColumns s z h {n}).card by linarith)
    obtain ⟨big,top,rp,par,qp,bottom,small,pe,slot⟩ := mem_factorColumns.mp hc
    have eqn := Finset.mem_singleton.mp slot
    have late : firstMultiplier s r e*r ∈ T \ earlyAddresses s B := eqn ▸ Finset.mem_sdiff.mpr ⟨ht,early⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r,e),mem_factorColumns.mpr
      ⟨big,top,rp,par,qp,bottom,small,pe,late⟩,eqn⟩)

/-- Read all winning and all doubly struck slots directly from the placed catalog on both wings.
This includes double strikes with different LPFs, without prime tests at the target endpoints. -/
theorem folded_reads_from_owners {A M s z l h wheel B : ℕ} (hA : 0<A) (C : Finset ℕ)
    (window : C ⊆ Finset.Icc 2 M) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : foldEndpoints M C ⊆ bp1RoughSurvivors wheel z l h) (proper : 2*(s+B) ≤ s^2+1) :
    let bad := ownerEndpoints s z h B (foldEndpoints M C)
    C ∩ frameWinners A (2*M) = C.filter (fun a => a ∉ bad ∧ 2*M-a ∉ bad) ∧
      pairedLoss M C = (C.erase M).filter (fun a => a ∈ bad ∧ 2*M-a ∈ bad) := by
  dsimp only
  rw [ownerEndpoints_eq hA shell cube rough proper]
  have ends {a : ℕ} (hc : a ∈ C) : a ∈ foldEndpoints M C ∧ 2*M-a ∈ foldEndpoints M C :=
    ⟨Finset.mem_union_left _ hc,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,hc,rfl⟩)⟩
  constructor
  · ext a
    by_cases hc : a ∈ C
    · obtain ⟨ha,hm⟩ := Finset.mem_Icc.mp (window hc)
      obtain ⟨lo,hi⟩ := ends hc
      simp [hc,ha,hm,lo,hi,ForwardBitmapStepping.mem_frameWinners hA]
    · simp [hc]
  · ext a
    by_cases hc : a ∈ C
    · obtain ⟨lo,hi⟩ := ends hc
      simp [pairedLoss,lowerCharges,upperCharges,hc,lo,hi]
    · simp [pairedLoss,lowerCharges,upperCharges,hc]

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShellFactorGeometry
