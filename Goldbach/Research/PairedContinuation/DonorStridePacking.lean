import Goldbach.Research.PairedContinuation.EarlierFrameCrossings

/-! A prime difference between donors of one FTDM frame makes two new
symmetric frames. Pack physical translates to force such a difference or an
earlier prime advance. The stride can be a primorial or any multiple. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open FlickerFTDMTransmission (frameWinners)

/-- A collision of physical translates makes a positive stride between
two original addresses, even when the admissible offsets have holes. -/
theorem stride_collision {W K : ℕ} {Y O Z : Finset ℕ}
    (clip : ∀ k ∈ O, k ≤ K) (land : ∀ x ∈ Y, ∀ k ∈ O, x+W*k ∈ Z)
    (room : Z.card < Y.card*O.card) :
    ∃ x ∈ Y, ∃ j, 1 ≤ j ∧ j ≤ K ∧ x+W*j ∈ Y := by
  have bound : Z.card < (Y ×ˢ O).card := by simpa only [Finset.card_product] using room
  obtain ⟨⟨x,a⟩,ha,⟨y,b⟩,hb,ne,eqn⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to bound
      (f := fun t : ℕ × ℕ => t.1+W*t.2) (fun t ht =>
        land t.1 (Finset.mem_product.mp ht).1 t.2 (Finset.mem_product.mp ht).2)
  obtain ⟨hx,ao⟩ := Finset.mem_product.mp ha
  obtain ⟨hy,bo⟩ := Finset.mem_product.mp hb
  change x+W*a=y+W*b at eqn
  change x ∈ Y at hx
  change y ∈ Y at hy
  have ak := clip a ao
  have bk := clip b bo
  rcases lt_trichotomy a b with ab|rfl|ba
  · refine ⟨y,hy,b-a,Nat.sub_pos_of_lt ab,(Nat.sub_le b a).trans bk,?_⟩
    have wab := Nat.mul_le_mul_left W ab.le
    have hxy : y+(W*b-W*a)=x := by
      apply Nat.add_right_cancel (m := W*a)
      rw [Nat.add_assoc, Nat.sub_add_cancel wab]
      exact eqn.symm
    rwa [Nat.mul_sub,hxy]
  · exact (ne (Prod.ext (Nat.add_right_cancel eqn) rfl)).elim
  · refine ⟨x,hx,a-b,Nat.sub_pos_of_lt ba,(Nat.sub_le a b).trans ak,?_⟩
    have wba := Nat.mul_le_mul_left W ba.le
    have hyx : x+(W*a-W*b)=y := by
      apply Nat.add_right_cancel (m := W*b)
      rw [Nat.add_assoc, Nat.sub_add_cancel wba]
      exact eqn
    rwa [Nat.mul_sub,hyx]

/-- A dense known frame forces simultaneous positive and negative advances
at the same multiple of W, using the primes in the old bitmap alone. -/
theorem symmetric_frames_of_packed_donors {A F W K L U : ℕ} {Y : Finset ℕ}
    (hA : 0 < A) (old : Y ⊆ donors A F) (tile : ∀ x ∈ Y, L ≤ x ∧ x ≤ U)
    (room : U+W*K+1-L < Y.card*(K+1)) :
    ∃ j, 1 ≤ j ∧ j ≤ K ∧ (donors A (F+W*j)).Nonempty ∧ (donors A (F-W*j)).Nonempty := by
  have cap : (Finset.Icc L (U+W*K)).card < Y.card*(Finset.range (K+1)).card := by
    simpa only [Nat.card_Icc,Finset.card_range] using room
  obtain ⟨x,hx,j,jpos,jle,hy⟩ := stride_collision (W := W) (K := K)
    (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (fun x hx k hk => Finset.mem_Icc.mpr ⟨(tile x hx).1.trans (Nat.le_add_right ..),
      Nat.add_le_add (tile x hx).2 (Nat.mul_le_mul_left W (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))⟩) cap
  have hit := donor_difference_same_frame hA (old hx) (old hy) (Nat.le_add_right x (W*j))
  have diff : x+W*j-x=W*j := Nat.add_sub_cancel_left x (W*j)
  rw [diff] at hit
  exact ⟨j,jpos,jle,⟨x+W*j,hit.1⟩,⟨x,hit.2⟩⟩

/-- A translated old donor supplies a project pair even if its orientation
crosses the midpoint of the new frame. -/
theorem pair_of_donor_advance {A F x d : ℕ} (hA : 0 < A) (old : x ∈ donors A F)
    (advance : (x+d).Prime) : Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (F+d)) := by
  obtain ⟨xf,_,other⟩ := (mem_donors hA).mp old
  have next := (mem_donors (F := F+d) (x := x+d) hA).mpr
    ⟨Nat.add_le_add_right xf d,advance,(Nat.add_sub_add_right F d x).symm ▸ other⟩
  apply (FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach hA _).mp
  rcases Finset.mem_union.mp next with win|opposite
  · exact ⟨x+d,win⟩
  · obtain ⟨y,win,_⟩ := Finset.mem_image.mp opposite
    exact ⟨y,win⟩

/-- A blank run on a stride requires a different physical composite for
every donor and every positive selected step. -/
theorem advance_of_composite_catalog {A F W K : ℕ} {Y Q : Finset ℕ}
    (hA : 0 < A) (old : Y ⊆ donors A F)
    (catalog : ∀ x ∈ Y, ∀ j, 1 ≤ j → j ≤ K → ¬ (x+W*j).Prime → x+W*j ∈ Q)
    (room : Q.card < Y.card*K) :
    ∃ x ∈ Y, ∃ j, 1 ≤ j ∧ j ≤ K ∧ (x+W*j).Prime := by
  by_contra! missing
  have cap : Q.card < Y.card*(Finset.Icc 1 K).card := by simpa using room
  obtain ⟨x,hx,j,jpos,jle,hy⟩ := stride_collision (W := W)
    (fun k hk => (Finset.mem_Icc.mp hk).2)
    (fun x hx k hk => catalog x hx k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      (missing x hx k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)) cap
  exact missing x hx j jpos jle ((mem_donors hA).mp (old hy)).2.1

/-- An old prime donor on a primorial stride clears every smaller proper
source when it exceeds those sources. Prime seeds below z retain their
native self case on the original frame. -/
theorem head_clear_on_donor_stride {A W z x : ℕ} (xp : x.Prime) (above : z ≤ x)
    (covers : ∀ q, q.Prime → q < z → q ∣ W) (j : ℕ) : earlierOwnersClear A z (x+W*j) := by
  apply (earlierOwnersClear_iff (xp.two_le.trans (Nat.le_add_right ..))).mpr
  intro q qz qp hit
  have qShift := (covers q qp qz).trans (dvd_mul_right W j)
  have qx := (Nat.dvd_add_left qShift).mp hit
  have eqn := (Nat.prime_dvd_prime_iff_eq qp xp).mp qx
  exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le qz above) eqn)

/-- In the subcubic band the obstruction catalog consists entirely of
actual two-prime products including the square diagonal. A strict count
gives a Goldbach advance within the specified stride range. -/
theorem stride_advance_of_square_tail {A F W K z L H : ℕ} {Y : Finset ℕ}
    (hA : 0 < A) (old : Y ⊆ donors A F) (hz : 0 < z) (floor : H/z < z^2)
    (covers : ∀ q, q.Prime → q < z → q ∣ W) (above : ∀ x ∈ Y, z ≤ x)
    (clip : ∀ x ∈ Y, ∀ j, 1 ≤ j → j ≤ K → L ≤ x+W*j ∧ x+W*j ≤ H)
    (room : (upperProducts z L H).card < Y.card*K) :
    ∃ j, 1 ≤ j ∧ j ≤ K ∧ Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (F+W*j)) := by
  obtain ⟨x,hx,j,jpos,jle,prime⟩ := advance_of_composite_catalog hA old (W := W)
    (fun x hx j jpos jle hc => by
      have xp := ((mem_donors hA).mp (old hx)).2.1
      obtain ⟨lo,hi⟩ := clip x hx j jpos jle
      exact composite_mem_upperProducts (A := A) hz lo hi (xp.two_le.trans (Nat.le_add_right ..)) floor
        (head_clear_on_donor_stride xp (above x hx) covers j) hc) room
  exact ⟨j,jpos,jle,pair_of_donor_advance hA (old hx) prime⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
