import Goldbach.Research.PairedContinuation.CofactorWindow
import Goldbach.Research.SemiprimeDifference

/-! Both arms of all the smaller FTDM pairs witnessed by a semiprime complement. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners)

/-- Every arm of the witnessed even fits in the lower half of the original
target. The first inequality is sharp when the outside prime and one factor are three. -/
theorem witness_size {p u v : ℕ} (hp : 3 ≤ p) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    3*(u+v) ≤ p+u*v+6 ∧ 2*(u+v) ≤ p+u*v := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hv
  constructor <;> nlinarith [Nat.zero_le (j*k)]

/-- The even sum of the factors lies in the known even prefix through B
whenever the outer target lies below 3B. -/
theorem witness_in_even_prefix {B p u v : ℕ} (hp : 3 ≤ p) (hu : 3 ≤ u) (hv : 3 ≤ v)
    (hB : B%2=0) (hF : (u+v)%2=0) (hE : p+u*v < 3*B) : u+v ≤ B := by
  have h1 := (witness_size hp hu hv).1
  have hB2 : 2 * (B / 2) = B := by linarith [Nat.div_add_mod B 2]
  have hF2 : 2 * ((u + v) / 2) = u + v := by linarith [Nat.div_add_mod (u + v) 2]
  have hlt : (u + v) / 2 < B / 2 + 1 := by linarith
  have hle : (u + v) / 2 ≤ B / 2 := Nat.lt_succ_iff.mp hlt
  linarith

theorem shift_from_witness {p u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    (p+u*v) - (u+v) = p+((u-1)*(v-1)-1) := by
  have h := SemiprimeDifference.product_sub_shifted_predecessors hu hv
  have hlt : (u - 1) * (v - 1) - 1 < u * v := Nat.sub_pos_iff_lt.mp (by linarith)
  have hsum : p + u * v = p + ((u - 1) * (v - 1) - 1) + (u + v) := by
    linarith [Nat.sub_add_cancel hlt.le]
  rw [hsum, Nat.add_sub_cancel]

/-- Compressed unordered FTDM winners are expanded to the set of physical
prime summands. A diagonal appears just once in this set. -/
def donors (A F : ℕ) : Finset ℕ :=
  frameWinners A F ∪ (frameWinners A F).image (F-·)

theorem mem_donors {A F x : ℕ} (hA : 0 < A) :
    x ∈ donors A F ↔ x ≤ F ∧ x.Prime ∧ (F-x).Prime := by
  simp only [donors, Finset.mem_union, Finset.mem_image, mem_frameWinners hA]
  constructor
  · rintro (⟨⟨_,hx⟩,hp,hq⟩ | ⟨a,⟨⟨_,ha⟩,hp,hq⟩,rfl⟩)
    · exact ⟨hx.trans (Nat.div_le_self F 2),hp,hq⟩
    · exact ⟨Nat.sub_le F a,hq,by rwa [Nat.sub_sub_self (ha.trans (Nat.div_le_self F 2))]⟩
  · rintro ⟨hx,hp,hq⟩
    by_cases hm : x ≤ F/2
    · exact Or.inl ⟨⟨hp.two_le,hm⟩,hp,hq⟩
    · have href : F-(F-x)=x := Nat.sub_sub_self hx
      have hlt : F / 2 + 1 ≤ x := Nat.succ_le_of_lt (Nat.lt_of_not_ge hm)
      have hmod : F % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt F (by norm_num : 0 < 2))
      have hfx : F - x ≤ F / 2 := by linarith [Nat.div_add_mod F 2, Nat.sub_add_cancel hx]
      exact Or.inr ⟨F-x,⟨⟨hq.two_le,hfx⟩,hq,by rwa [href]⟩,href⟩

theorem factors_are_donors {A u v : ℕ} (hA : 0 < A) (hu : u.Prime) (hv : v.Prime) :
    u ∈ donors A (u+v) ∧ v ∈ donors A (u+v) := by
  constructor <;> apply (mem_donors hA).mpr <;> simp [hu,hv]

/-- The bank merges coincident lower coordinates from different smaller evens. -/
def bank (A : ℕ) (centers : Finset ℕ) : Finset ℕ := centers.biUnion (donors A)

theorem mem_return {A E x : ℕ} {centers : Finset ℕ} (hA : 0 < A)
    (fit : ∀ F ∈ centers, F ≤ E/2) (hx : x ∈ bank A centers) :
    x ∈ frameWinners A E ↔ (E-x).Prime := by
  obtain ⟨F,hF,hd⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hXF,hp,_⟩ := (mem_donors hA).mp hd
  rw [mem_frameWinners hA]
  exact ⟨fun h => h.2.2,fun h => ⟨⟨hp.two_le,hXF.trans (fit F hF)⟩,hp,h⟩⟩

/-- A divisor of the target shift sees exactly the former opposite arm.
This includes its prime-self case when the shifted arm becomes a proper multiple. -/
theorem phase_of_shift {F E x q : ℕ} (hx : x ≤ F) (hF : F ≤ E) (hq : q ∣ E-F) :
    q ∣ E-x ↔ q ∣ F-x := by
  rw [show E-x = (E-F)+(F-x) by
    linarith [Nat.sub_add_cancel hx, Nat.sub_add_cancel hF, Nat.sub_add_cancel (hx.trans hF)]]
  exact Nat.dvd_add_right hq

/-- Price every losing returned address by an independently placed upper
LPF/GPF product, squares included. The input may be any clipped part of the bank. -/
theorem return_product_budget {A E z L H : ℕ} {centers C : Finset ℕ}
    (hA : 0 < A) (hz : 0 < z) (floor : H/z < z^2)
    (fit : ∀ F ∈ centers, F ≤ E/2) (sub : C ⊆ bank A centers)
    (screen : ∀ x ∈ C, L ≤ E-x ∧ E-x ≤ H ∧ earlierOwnersClear A z (E-x)) :
    C.card ≤ (C.filter fun x => x ∈ frameWinners A E).card + (upperProducts z L H).card := by
  have h := frame_product_budget (E := E) (L := L) (H := H) (l := L) (u := H)
    C hA hz floor (by
      intro x hx
      obtain ⟨F,hF,hd⟩ := Finset.mem_biUnion.mp (sub hx)
      obtain ⟨hxf,hp,_⟩ := (mem_donors hA).mp hd
      obtain ⟨hl,hh,head⟩ := screen x hx
      exact ⟨hp,hxf.trans (fit F hF),hl,hh,hl,hh,head⟩)
  exact h.trans (Nat.add_le_add_left (Finset.card_filter_le ..) _)

/-- Physical smaller endpoints of unordered product-product pairs on the
translated even. Both products must occur in the same clipped catalog. -/
def pairedProducts (Q : Finset ℕ) (T : ℕ) : Finset ℕ :=
  Q.filter fun n => n ≤ T/2 ∧ T-n ∈ Q

/-- Every plotted product really is composite. Its owner may equal its cofactor. -/
theorem catalog_composite {z L H n : ℕ} (h : n ∈ upperProducts z L H) : ¬ n.Prime := by
  obtain ⟨q,hq,hi⟩ := Finset.mem_biUnion.mp h
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
  have hp := (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).mp
    (Finset.mem_filter.mp hq).2
  have hqr := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  exact Nat.not_prime_mul hp.ne_one (by linarith [hp.two_le])

/-- On a screened smaller pair a double loss is exactly a single physical
hit in the reflected product-pair catalog. -/
theorem double_loss_iff {A E F a z L H : ℕ} (hA : 0 < A) (hF : F ≤ E/2)
    (old : a ∈ frameWinners A F) (hz : 0 < z) (floor : H/z < z^2)
    (screen : ∀ n ∈ [E-(F-a),E-a], L ≤ n ∧ n ≤ H ∧ earlierOwnersClear A z n) :
    (a ∉ frameWinners A E ∧ F-a ∉ frameWinners A E) ↔
      E-(F-a) ∈ pairedProducts (upperProducts z L H) (2*E-F) := by
  obtain ⟨⟨ha2,ham⟩,hp,hq⟩ := (mem_frameWinners hA).mp old
  have hq2 := hq.two_le
  have get {n : ℕ} (hn : n ∈ [E-(F-a),E-a]) (h2 : 2 ≤ n) :
      n ∈ upperProducts z L H ↔ ¬ n.Prime := by
    obtain ⟨hl,hh,head⟩ := screen n hn
    exact ⟨catalog_composite,composite_mem_upperProducts hz hl hh h2 floor head⟩
  have hEdiv : 2 * (E / 2) ≤ E := Nat.mul_div_le E 2
  have hFdiv : 2 * (F / 2) ≤ F := Nat.mul_div_le F 2
  have haF : a ≤ F := by linarith
  have hFE : F ≤ E := by linarith
  have hFsub : F - a + a = F := Nat.sub_add_cancel haF
  have hEFasub : E - (F - a) + (F - a) = E := Nat.sub_add_cancel ((Nat.sub_le F a).trans hFE)
  have hEasub : E - a + a = E := Nat.sub_add_cancel (haF.trans hFE)
  have h2EFsub : 2 * E - F + F = 2 * E := Nat.sub_add_cancel (by linarith)
  have hsub1 : 2 * E - F - (E - (F - a)) = E - a := by
    rw [show 2 * E - F = (E - a) + (E - (F - a)) by linarith]
    exact Nat.add_sub_cancel _ _
  have hmid : E - (F - a) ≤ (2 * E - F) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  simp only [pairedProducts, Finset.mem_filter, hsub1, hmid, true_and,
    get (n := E-a) (by simp) (by linarith), get (n := E-(F-a)) (by simp) (by linarith),
    mem_frameWinners hA, hp, hq, ha2, hq2, haF.trans hF, (Nat.sub_le F a).trans hF,
    and_self, true_and]
  exact and_comm

/-- If neither arm of a smaller prime pair returns, its two new complements
form an unordered product-product pair on 2E-F. Different smaller pairs at
the same F pay distinct rows, including when their two arms coincide. -/
theorem paired_return_budget {A E F z L H : ℕ} {S : Finset ℕ}
    (hA : 0 < A) (hF : F ≤ E/2) (hz : 0 < z) (floor : H/z < z^2)
    (old : S ⊆ frameWinners A F)
    (screen : ∀ a ∈ S, ∀ n ∈ [E-(F-a),E-a],
      L ≤ n ∧ n ≤ H ∧ earlierOwnersClear A z n) :
    S.card ≤ (S.filter fun a => a ∈ frameWinners A E ∨ F-a ∈ frameWinners A E).card +
      (pairedProducts (upperProducts z L H) (2*E-F)).card := by
  let good := fun a => a ∈ frameWinners A E ∨ F-a ∈ frameWinners A E
  let bad := S.filter fun a => ¬ good a
  have bound : bad.card ≤ (pairedProducts (upperProducts z L H) (2*E-F)).card := by
    apply Finset.card_le_card_of_injOn (fun a => E-(F-a))
    · intro a ha
      obtain ⟨haS,hn⟩ := Finset.mem_filter.mp ha
      exact (double_loss_iff hA hF (old haS) hz floor (screen a haS)).mp
        ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩
    · intro a ha b hb eqn
      have h₁ := ((mem_frameWinners hA).mp (old (Finset.mem_filter.mp ha).1)).1.2
      have h₂ := ((mem_frameWinners hA).mp (old (Finset.mem_filter.mp hb).1)).1.2
      change E-(F-a)=E-(F-b) at eqn
      have haF : a ≤ F := h₁.trans (Nat.div_le_self F 2)
      have hbF : b ≤ F := h₂.trans (Nat.div_le_self F 2)
      have hFE : F ≤ E := hF.trans (Nat.div_le_self E 2)
      linarith [Nat.sub_add_cancel haF, Nat.sub_add_cancel hbF,
        Nat.sub_add_cancel ((Nat.sub_le F a).trans hFE),
        Nat.sub_add_cancel ((Nat.sub_le F b).trans hFE)]
  have split := Finset.card_filter_add_card_filter_not (s := S) good
  change _+bad.card=S.card at split
  exact split ▸ Nat.add_le_add_left bound _

/-- At a fixed smaller even, distinct unordered pairs have disjoint summands.
Each successful pair therefore yields a distinct physical winner at E. -/
theorem paired_floor_on_target {A E F z L H : ℕ} {S : Finset ℕ}
    (hA : 0 < A) (hF : F ≤ E/2) (hz : 0 < z) (floor : H/z < z^2)
    (old : S ⊆ frameWinners A F)
    (screen : ∀ a ∈ S, ∀ n ∈ [E-(F-a),E-a],
      L ≤ n ∧ n ≤ H ∧ earlierOwnersClear A z n) :
    S.card ≤ (frameWinners A E).card + (pairedProducts (upperProducts z L H) (2*E-F)).card := by
  let good := S.filter fun a => a ∈ frameWinners A E ∨ F-a ∈ frameWinners A E
  let pick := fun a => if a ∈ frameWinners A E then a else F-a
  have recover (a : ℕ) (ha : a ∈ good) : min (pick a) (F-pick a)=a := by
    have hm := ((mem_frameWinners hA).mp (old (Finset.mem_filter.mp ha).1)).1.2
    have hF2 : 2 * (F / 2) ≤ F := Nat.mul_div_le F 2
    have haF : a ≤ F := by linarith
    have hle : a ≤ F - a := by linarith [Nat.sub_add_cancel haF]
    dsimp [pick]
    split
    · exact min_eq_left hle
    · rw [Nat.sub_sub_self haF]
      exact min_eq_right hle
  have h : good.card ≤ (frameWinners A E).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro a ha
      have hits := (Finset.mem_filter.mp ha).2
      change (if a ∈ frameWinners A E then a else F-a) ∈ frameWinners A E
      split
      · assumption
      · exact hits.resolve_left (by assumption)
    · intro a ha b hb he
      rw [← recover a ha,← recover b hb,he]
  exact (paired_return_budget hA hF hz floor old screen).trans (Nat.add_le_add_right h _)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
