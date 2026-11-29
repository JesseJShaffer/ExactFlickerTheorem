import Goldbach.Research.MirroredMUR.RailStrikeCrossing
import Goldbach.Research.TernaryContinuance.PeanoOffset
import Goldbach.Research.Support.PureNatBertrand

/-! The least even remainder at a prescribed target. The last occupied shift
is read from its incoming prime bitmap. On each earlier prime donor, one
predecessor lookup gives the best attainable lower summand. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open ForwardBitmapStepping (shiftedOverlapHits oddSlot prime_offset_hits unique_step
  goldbach_of_shifted_hit forward_eq_frameWinners)
open FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open TernaryContinuance (OffsetAt offset_iff_pair)

def floorPrime (n : ℕ) : ℕ := Nat.findGreatest Nat.Prime n

theorem floorPrime_spec {n : ℕ} (hn : 3≤n) :
    (floorPrime n).Prime ∧ 3≤floorPrime n ∧ floorPrime n≤n ∧
      ∀ q, q.Prime → q≤n → q≤floorPrime n :=
  ⟨Nat.findGreatest_spec hn Nat.prime_three, Nat.le_findGreatest hn Nat.prime_three,
    Nat.findGreatest_le _,fun _ hp le => Nat.le_findGreatest le hp⟩

def lastBitmapShift (P s : ℕ) : ℕ :=
  Nat.findGreatest (fun t => (shiftedOverlapHits P t).Nonempty) s

def bitmapRemainder (P s : ℕ) : ℕ := 2*(s-lastBitmapShift P s)

def donorRemainder (E u : ℕ) : ℕ := E-u-floorPrime (E-u)

theorem legal_bitmap_iff_pair {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    (shiftedOverlapHits P s).Nonempty ↔ Nonempty (GoldbachPrimePair (P+3+2*s)) := by
  refine ⟨goldbach_of_shifted_hit (hp.eq_two_or_odd.resolve_left (by omega)) h3,?_⟩
  intro pair
  obtain ⟨a,ha⟩ := (frameWinners_nonempty_iff_goldbach (A := 1) Nat.one_pos _).mpr pair
  rw [← forward_eq_frameWinners Nat.one_pos hp h3 next stop] at ha
  obtain ⟨j,hj,_⟩ := Finset.mem_image.mp ha
  exact ⟨j,(Finset.mem_filter.mp hj).1⟩

private theorem last_shift_hit {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    (shiftedOverlapHits P (lastBitmapShift P s)).Nonempty :=
  Nat.findGreatest_spec (P := fun t => (shiftedOverlapHits P t).Nonempty) (Nat.zero_le s) ⟨0,prime_offset_hits hp h3 next
    (by omega : P+3+2*0≤Q+1) (show (oddSlot 0).Prime from Nat.prime_three)⟩

/-- Each step starts with 3+P, so its last occupied shift already attains the
global optimum, even when compared with pairs on older steps. -/
theorem bitmap_remainder_optimal {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    (∃ a b, a.Prime ∧ b.Prime ∧ a≤b ∧ a+b+bitmapRemainder P s=P+3+2*s) ∧
    ∀ a b k : ℕ, a.Prime → b.Prime → a+b+2*k=P+3+2*s → bitmapRemainder P s≤2*k := by
  have le : lastBitmapShift P s≤s := Nat.findGreatest_le _
  obtain ⟨w⟩ := (legal_bitmap_iff_pair hp h3 next (by omega : P+3+2*lastBitmapShift P s≤Q+1)).mp
    (last_shift_hit hp h3 next stop)
  have hs := w.h_sum
  refine ⟨⟨w.p₁,w.p₂,w.hp₁,w.hp₂,w.h_le,by unfold bitmapRemainder; omega⟩,?_⟩
  intro a b k pa pb sum
  by_cases inStep : k≤s
  · have pair : Nonempty (GoldbachPrimePair (P+3+2*(s-k))) := by
      rcases le_total a b with ord | ord
      · exact ⟨⟨a,b,pa,pb,ord,by omega⟩⟩
      · exact ⟨⟨b,a,pb,pa,ord,by omega⟩⟩
    have hit := (legal_bitmap_iff_pair hp h3 next (by omega)).mpr pair
    have enough : s-k≤lastBitmapShift P s := Nat.le_findGreatest (Nat.sub_le s k) hit
    unfold bitmapRemainder
    omega
  · unfold bitmapRemainder
    omega

theorem bitmap_remainder_zero_iff {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    bitmapRemainder P s=0 ↔ (shiftedOverlapHits P s).Nonempty := by
  have le : lastBitmapShift P s≤s := Nat.findGreatest_le _
  constructor
  · intro zero
    unfold bitmapRemainder at zero
    have eq : lastBitmapShift P s=s := by omega
    exact eq ▸ last_shift_hit hp h3 next stop
  · intro hit
    have hi : s≤lastBitmapShift P s := Nat.le_findGreatest (le_refl s) hit
    unfold bitmapRemainder
    omega

/-- A local bound using just the named donor and a smaller predecessor gap.
The optimal remainder is no larger for any choice of the earlier prime u. -/
theorem donor_remainder_bound {P Q s u : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1)
    (pu : u.Prime) (u3 : 3≤u) (up : u≤P) :
    let E := P+3+2*s
    (floorPrime (E-u)).Prime ∧ floorPrime (E-u)≤P ∧
      u+floorPrime (E-u)+donorRemainder E u=E ∧ donorRemainder E u%2=0 ∧
      bitmapRemainder P s≤donorRemainder E u := by
  intro E
  have e : E=P+3+2*s := rfl
  obtain ⟨pf,lf,uf,_⟩ := floorPrime_spec (by omega : 3≤E-u)
  have inPrefix : floorPrime (E-u)≤P := by
    by_contra! above
    exact next.2.2 _ above (by omega) pf
  have oddP := hp.eq_two_or_odd.resolve_left (by omega : P≠2)
  have oddU := pu.eq_two_or_odd.resolve_left (by omega : u≠2)
  have oddF := pf.eq_two_or_odd.resolve_left (by omega : floorPrime (E-u)≠2)
  have sum : u+floorPrime (E-u)+donorRemainder E u=E := by unfold donorRemainder; omega
  have parity : donorRemainder E u%2=0 := by omega
  have best := (bitmap_remainder_optimal hp h3 next stop).2 u (floorPrime (E-u))
    (donorRemainder E u/2) pu pf (by omega)
  exact ⟨pf,inPrefix,sum,parity,by omega⟩

/-- Minimizing the individual gap tails is exact. Both prime summands are
already in the old bitmap. The statements include the midpoint. -/
theorem minimum_attained_by_donor {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    let E := P+3+2*s
    ∃ u, u.Prime ∧ 3≤u ∧ u≤P ∧ donorRemainder E u=bitmapRemainder P s := by
  intro E
  have e : E=P+3+2*s := rfl
  obtain ⟨⟨a,b,pa,pb,ord,sum⟩,_⟩ := bitmap_remainder_optimal hp h3 next stop
  have small : bitmapRemainder P s≤2*s := by unfold bitmapRemainder; omega
  have parity : bitmapRemainder P s%2=0 := by unfold bitmapRemainder; omega
  have oddP := hp.eq_two_or_odd.resolve_left (by omega : P≠2)
  have a3 : 3≤a := by
    have lo := pa.two_le
    rcases pa.eq_two_or_odd with ha | ha <;> rcases pb.eq_two_or_odd with hb | hb <;> omega
  have bp : b≤P := by
    by_contra! above
    exact next.2.2 _ above (by omega) pb
  have hi := (donor_remainder_bound hp h3 next stop pb (a3.trans ord) bp).2.2.2.2
  change bitmapRemainder P s≤donorRemainder E b at hi
  have floor := (floorPrime_spec (by omega : 3≤E-b)).2.2.2 a pa (by omega)
  refine ⟨b,pb,a3.trans ord,bp,le_antisymm ?_ hi⟩
  unfold donorRemainder
  omega

/-- A bound certified without finding a binary hit at the prescribed shift.
Bertrand is used at the small offset c, with 3 as the first odd seed. -/
theorem anchor_remainder_bound {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    let c := oddSlot s
    bitmapRemainder P s≤c-floorPrime c ∧ 2*(c-floorPrime c)<c := by
  intro c
  have hc : c=3+2*s := rfl
  have h := (donor_remainder_bound hp h3 next stop hp h3 (le_refl P)).2.2.2.2
  rw [donorRemainder, show P+3+2*s-P=c by omega] at h
  obtain ⟨q,prime,lo,hi⟩ :=
    Goldbach.Research.Support.PureNatBertrand.exists_prime_lt_and_le_two_mul_pureNat (c/2) (by omega)
  have inside := (floorPrime_spec (by omega : 3≤c)).2.2.2 q prime (by omega)
  exact ⟨h,by omega⟩

/-- The compromise is available at every even target, with its least Peano offset.
The bound is expressed in terms of the actual incoming step. -/
theorem even_remainder_envelope (A B : ℕ) {M : ℕ} (hm : 3≤M) :
    ∃ P Q s, P.Prime ∧ 3≤P ∧ IsNextPrimeAboveCutoff P Q ∧ 2*M=P+3+2*s ∧ 2*M≤Q+1 ∧
      OffsetAt A B M (s-lastBitmapShift P s) ∧
      (∀ t, OffsetAt A B M t → s-lastBitmapShift P s≤t) ∧
      bitmapRemainder P s≤oddSlot s-floorPrime (oddSlot s) ∧ 2*bitmapRemainder P s<oddSlot s := by
  obtain ⟨P,⟨hp,h3,Q,s,next,sum,stop⟩,_⟩ := unique_step (E := 2*M) (by omega) (by omega)
  have legal : P+3+2*s≤Q+1 := by omega
  obtain ⟨⟨a,b,pa,pb,ord,pair⟩,optimal⟩ := bitmap_remainder_optimal hp h3 next legal
  obtain ⟨le,half⟩ := anchor_remainder_bound hp h3 next legal
  refine ⟨P,Q,s,hp,h3,next,sum,stop,(offset_iff_pair ..).mpr
    ⟨a,b,pa,pb,ord,by unfold bitmapRemainder at pair; omega⟩,?_,le,by omega⟩
  intro t ht
  obtain ⟨v,u,pv,pu,_,eq⟩ := (offset_iff_pair ..).mp ht
  have bound := optimal v u t pv pu (by omega)
  unfold bitmapRemainder at bound
  omega

/-- The slack is an integer in physical address units. A pair above the
target has negative slack. The backward bitmap uses nonnegative even slack. -/
def pairSlack (E p q : ℕ) : ℤ := (E : ℤ)-p-q

theorem integer_bitmap_optimum {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    let E := P+3+2*s
    let X : ℤ := bitmapRemainder P s
    (0≤X ∧ Even X) ∧ (∃ p q, p.Prime ∧ q.Prime ∧ p≤q ∧ pairSlack E p q=X) ∧
      ∀ p q, p.Prime → q.Prime → 0≤pairSlack E p q → Even (pairSlack E p q) →
        X≤pairSlack E p q := by
  intro E X
  obtain ⟨⟨p,q,pp,pq,order,sum⟩,best⟩ := bitmap_remainder_optimal hp h3 next stop
  have hx : X=(bitmapRemainder P s : ℤ) := rfl
  have e : E=P+3+2*s := rfl
  refine ⟨⟨by omega,⟨((s-lastBitmapShift P s : ℕ) : ℤ),by dsimp [X,bitmapRemainder]; omega⟩⟩,
    ⟨p,q,pp,pq,order,by unfold pairSlack; omega⟩,?_⟩
  rintro a b pa pb nonneg ⟨t,twice⟩
  have valid : a+b+2*t.toNat=P+3+2*s := by unfold pairSlack at nonneg twice; omega
  have bound := best a b t.toNat pa pb valid
  unfold pairSlack at *
  omega

/-- As proportions the two available denominators are the physical
primorial wavelength W and the even target E. Both conversions are exact. -/
def slackFraction (X : ℤ) (scale : ℕ) : ℚ := (X : ℚ)/scale

theorem exact_slack_units (X : ℤ) {W E : ℕ} (hW : 0<W) (hE : 0<E) :
    slackFraction X W * W=(X : ℚ) ∧ slackFraction X E * E=(X : ℚ) ∧
      slackFraction X W=slackFraction X E * E / W := by
  have wn : (W : ℚ)≠0 := by exact_mod_cast hW.ne'
  have en : (E : ℚ)≠0 := by exact_mod_cast hE.ne'
  simp [slackFraction,wn,en]

theorem slack_fraction_bound_iff (X : ℤ) {scale : ℕ} (pos : 0<scale) (b : ℚ) :
    slackFraction X scale≤b ↔ (X : ℚ)≤b*scale :=
  div_le_iff₀ (by exact_mod_cast pos)

theorem below_first_even_slot {P s : ℕ} :
    bitmapRemainder P s<2 ↔ bitmapRemainder P s=0 := by unfold bitmapRemainder; omega

/-- The exact discrete threshold in units of any positive wavelength or target. -/
theorem normalized_crossing_iff {P Q s scale : ℕ} (pos : 0<scale) (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    slackFraction (bitmapRemainder P s) scale < 2/(scale : ℚ) ↔ (shiftedOverlapHits P s).Nonempty := by
  rw [slackFraction,div_lt_div_iff_of_pos_right (by exact_mod_cast pos : (0 : ℚ)<scale),
    ← bitmap_remainder_zero_iff hp h3 next stop, ← below_first_even_slot]
  norm_cast

/-- The least even slack is at most half the observed prime gap and
strictly less than a quarter of the target at every legal step. -/
theorem bitmap_gap_and_target_bounds {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    2*bitmapRemainder P s≤Q-P ∧ 4*bitmapRemainder P s<P+3+2*s := by
  obtain ⟨r,pr,above,top⟩ :=
    Goldbach.Research.Support.PureNatBertrand.exists_prime_lt_and_le_two_mul_pureNat P (by omega)
  have qr : Q≤r := by
    by_contra! earlier
    exact next.2.2 _ above earlier pr
  have odd := next.1.eq_two_or_odd.resolve_left (by have := next.2.1; omega : Q≠2)
  obtain ⟨le,half⟩ := anchor_remainder_bound hp h3 next stop
  dsimp only [oddSlot] at le half
  omega

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
