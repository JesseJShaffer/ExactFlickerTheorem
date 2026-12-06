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
  refine ⟨goldbach_of_shifted_hit (hp.eq_two_or_odd.resolve_left (by linarith)) h3,?_⟩
  intro pair
  obtain ⟨a,ha⟩ := (frameWinners_nonempty_iff_goldbach (A := 1) Nat.one_pos _).mpr pair
  rw [← forward_eq_frameWinners Nat.one_pos hp h3 next stop] at ha
  obtain ⟨j,hj,_⟩ := Finset.mem_image.mp ha
  exact ⟨j,(Finset.mem_filter.mp hj).1⟩

private theorem last_shift_hit {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    (shiftedOverlapHits P (lastBitmapShift P s)).Nonempty :=
  Nat.findGreatest_spec (P := fun t => (shiftedOverlapHits P t).Nonempty) (Nat.zero_le s) ⟨0,prime_offset_hits hp h3 next
    (by linarith : P+3+2*0≤Q+1) (show (oddSlot 0).Prime from Nat.prime_three)⟩

/-- Each step starts with 3+P, so its last occupied shift already attains the
global optimum, even when compared with pairs on older steps. -/
theorem bitmap_remainder_optimal {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    (∃ a b, a.Prime ∧ b.Prime ∧ a≤b ∧ a+b+bitmapRemainder P s=P+3+2*s) ∧
    ∀ a b k : ℕ, a.Prime → b.Prime → a+b+2*k=P+3+2*s → bitmapRemainder P s≤2*k := by
  have le : lastBitmapShift P s≤s := Nat.findGreatest_le _
  have hsub : s - lastBitmapShift P s + lastBitmapShift P s = s := Nat.sub_add_cancel le
  obtain ⟨w⟩ := (legal_bitmap_iff_pair hp h3 next (by linarith : P+3+2*lastBitmapShift P s≤Q+1)).mp
    (last_shift_hit hp h3 next stop)
  have hs := w.h_sum
  refine ⟨⟨w.p₁,w.p₂,w.hp₁,w.hp₂,w.h_le,by unfold bitmapRemainder; linarith⟩,?_⟩
  intro a b k pa pb sum
  by_cases inStep : k≤s
  · have hsub_k : s - k + k = s := Nat.sub_add_cancel inStep
    have pair : Nonempty (GoldbachPrimePair (P+3+2*(s-k))) := by
      rcases le_total a b with ord | ord
      · exact ⟨⟨a,b,pa,pb,ord,by linarith⟩⟩
      · exact ⟨⟨b,a,pb,pa,ord,by linarith⟩⟩
    have hit := (legal_bitmap_iff_pair hp h3 next (by linarith)).mpr pair
    have enough : s-k≤lastBitmapShift P s := Nat.le_findGreatest (Nat.sub_le s k) hit
    unfold bitmapRemainder
    linarith
  · have hsk : s < k := Nat.lt_of_not_ge inStep
    unfold bitmapRemainder
    linarith

theorem bitmap_remainder_zero_iff {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    bitmapRemainder P s=0 ↔ (shiftedOverlapHits P s).Nonempty := by
  have le : lastBitmapShift P s≤s := Nat.findGreatest_le _
  have hsub : s - lastBitmapShift P s + lastBitmapShift P s = s := Nat.sub_add_cancel le
  constructor
  · intro zero
    unfold bitmapRemainder at zero
    have eq : lastBitmapShift P s=s := by linarith
    exact eq ▸ last_shift_hit hp h3 next stop
  · intro hit
    have hi : s≤lastBitmapShift P s := Nat.le_findGreatest (le_refl s) hit
    unfold bitmapRemainder
    linarith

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
  have hEu : E - u + u = E := Nat.sub_add_cancel (by linarith)
  obtain ⟨pf,lf,uf,_⟩ := floorPrime_spec (by linarith : 3≤E-u)
  have inPrefix : floorPrime (E-u)≤P := by
    by_contra! above
    exact next.2.2 _ above (by linarith) pf
  have oddP := hp.eq_two_or_odd.resolve_left (by linarith : P≠2)
  have oddU := pu.eq_two_or_odd.resolve_left (by linarith : u≠2)
  have oddF := pf.eq_two_or_odd.resolve_left (by linarith : floorPrime (E-u)≠2)
  have sum : u+floorPrime (E-u)+donorRemainder E u=E := by
    unfold donorRemainder
    have hsubF : E - u - floorPrime (E - u) + floorPrime (E - u) = E - u := Nat.sub_add_cancel uf
    linarith
  have parity : donorRemainder E u%2=0 := by
    have hEmod : E % 2 = 0 := by
      have h := Nat.add_mod (P + 3) (2 * s) 2
      rw [← e, Nat.add_mod P 3 2, oddP, Nat.mul_mod_right] at h
      exact h
    have hsum_mod := congrArg (· % 2) sum
    rw [hEmod, Nat.add_mod, Nat.add_mod u, oddU, oddF] at hsum_mod
    rcases Nat.mod_two_eq_zero_or_one (donorRemainder E u) with h0 | h1
    · exact h0
    · rw [h1] at hsum_mod; norm_num at hsum_mod
  have h2d : 2 * (donorRemainder E u / 2) = donorRemainder E u :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero parity)
  have best := (bitmap_remainder_optimal hp h3 next stop).2 u (floorPrime (E-u))
    (donorRemainder E u/2) pu pf (by linarith)
  exact ⟨pf,inPrefix,sum,parity,h2d ▸ best⟩

/-- Minimizing the individual gap tails is exact. Both prime summands are
already in the old bitmap. The statements include the midpoint. -/
theorem minimum_attained_by_donor {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    let E := P+3+2*s
    ∃ u, u.Prime ∧ 3≤u ∧ u≤P ∧ donorRemainder E u=bitmapRemainder P s := by
  intro E
  have e : E=P+3+2*s := rfl
  obtain ⟨⟨a,b,pa,pb,ord,sum⟩,_⟩ := bitmap_remainder_optimal hp h3 next stop
  have small : bitmapRemainder P s≤2*s := Nat.mul_le_mul_left 2 (Nat.sub_le s (lastBitmapShift P s))
  have parity : bitmapRemainder P s%2=0 := Nat.mul_mod_right 2 (s - lastBitmapShift P s)
  have oddP := hp.eq_two_or_odd.resolve_left (by linarith : P≠2)
  have a3 : 3≤a := by
    rcases pa.eq_two_or_odd with rfl | ha
    · rcases pb.eq_two_or_odd with rfl | hb
      · linarith
      · have hm := congrArg (· % 2) sum
        rw [Nat.add_mod, Nat.add_mod 2, hb, parity, Nat.add_mod (P + 3),
          Nat.add_mod P, oddP, Nat.mul_mod_right] at hm
        norm_num at hm
    · rcases eq_or_lt_of_le pa.two_le with h2 | hlt
      · rw [← h2] at ha; norm_num at ha
      · exact hlt
  have bp : b≤P := by
    by_contra! above
    exact next.2.2 _ above (by linarith) pb
  have hi := (donor_remainder_bound hp h3 next stop pb (a3.trans ord) bp).2.2.2.2
  change bitmapRemainder P s≤donorRemainder E b at hi
  have hEb : E - b + b = E := Nat.sub_add_cancel (by linarith)
  obtain ⟨_, _, hfp_le, hfp_max⟩ := floorPrime_spec (by linarith : 3≤E-b)
  have floor := hfp_max a pa (by linarith)
  refine ⟨b,pb,a3.trans ord,bp,le_antisymm ?_ hi⟩
  unfold donorRemainder
  have hsubF : E - b - floorPrime (E - b) + floorPrime (E - b) = E - b := Nat.sub_add_cancel hfp_le
  linarith

/-- A bound certified without finding a binary hit at the prescribed shift.
Bertrand is used at the small offset c, with 3 as the first odd seed. -/
theorem anchor_remainder_bound {P Q s : ℕ} (hp : P.Prime) (h3 : 3≤P)
    (next : IsNextPrimeAboveCutoff P Q) (stop : P+3+2*s≤Q+1) :
    let c := oddSlot s
    bitmapRemainder P s≤c-floorPrime c ∧ 2*(c-floorPrime c)<c := by
  intro c
  have hc : c=3+2*s := rfl
  have h := (donor_remainder_bound hp h3 next stop hp h3 (le_refl P)).2.2.2.2
  rw [donorRemainder, show P+3+2*s-P=c by rw [hc, Nat.add_assoc, Nat.add_sub_cancel_left]] at h
  have hdm : 2 * (c / 2) + c % 2 = c := Nat.div_add_mod c 2
  have hml : c % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt c (by norm_num : 0 < 2))
  obtain ⟨q,prime,lo,hi⟩ :=
    Goldbach.Research.Support.PureNatBertrand.exists_prime_lt_and_le_two_mul_pureNat (c/2) (by linarith)
  obtain ⟨_, _, hfp_le, hfp_max⟩ := floorPrime_spec (by linarith : 3≤c)
  have inside := hfp_max q prime (hi.trans (Nat.mul_div_le c 2))
  have hlo : c / 2 + 1 ≤ q := Nat.succ_le_of_lt lo
  have hsub : c - floorPrime c + floorPrime c = c := Nat.sub_add_cancel hfp_le
  exact ⟨h,by linarith⟩

/-- The compromise is available at every even target, with its least Peano offset.
The bound is expressed in terms of the actual incoming step. -/
theorem even_remainder_envelope (A B : ℕ) {M : ℕ} (hm : 3≤M) :
    ∃ P Q s, P.Prime ∧ 3≤P ∧ IsNextPrimeAboveCutoff P Q ∧ 2*M=P+3+2*s ∧ 2*M≤Q+1 ∧
      OffsetAt A B M (s-lastBitmapShift P s) ∧
      (∀ t, OffsetAt A B M t → s-lastBitmapShift P s≤t) ∧
      bitmapRemainder P s≤oddSlot s-floorPrime (oddSlot s) ∧ 2*bitmapRemainder P s<oddSlot s := by
  obtain ⟨P,⟨hp,h3,Q,s,next,sum,stop⟩,_⟩ :=
    unique_step (E := 2*M) (by linarith) (Nat.mul_mod_right 2 M)
  have legal : P+3+2*s≤Q+1 := by linarith
  obtain ⟨⟨a,b,pa,pb,ord,pair⟩,optimal⟩ := bitmap_remainder_optimal hp h3 next legal
  obtain ⟨le,half⟩ := anchor_remainder_bound hp h3 next legal
  refine ⟨P,Q,s,hp,h3,next,sum,stop,(offset_iff_pair ..).mpr
    ⟨a,b,pa,pb,ord,by unfold bitmapRemainder at pair; linarith⟩,?_,le,by linarith⟩
  intro t ht
  obtain ⟨v,u,pv,pu,_,eq⟩ := (offset_iff_pair ..).mp ht
  have bound := optimal v u t pv pu (eq.trans sum)
  unfold bitmapRemainder at bound
  linarith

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
  refine ⟨⟨Nat.cast_nonneg (bitmapRemainder P s),⟨((s-lastBitmapShift P s : ℕ) : ℤ),
      by dsimp only [X,bitmapRemainder]; rw [Nat.two_mul,Nat.cast_add]⟩⟩,
    ⟨p,q,pp,pq,order,by
      unfold pairSlack
      have hsumZ : (p : ℤ) + (q : ℤ) + X = (E : ℤ) := by
        rw [hx, e, ← Nat.cast_add, ← Nat.cast_add, sum]
      linarith⟩,?_⟩
  rintro a b pa pb nonneg ⟨t,twice⟩
  unfold pairSlack at nonneg twice ⊢
  have ht0 : 0 ≤ t := by linarith
  have ht : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
  have valid : a+b+2*t.toNat=P+3+2*s := by
    have hZ : ((a + b + 2 * t.toNat : ℕ) : ℤ) = ((P + 3 + 2 * s : ℕ) : ℤ) := by
      rw [← e, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ht]
      linarith
    exact Nat.cast_injective hZ
  have bound := best a b t.toNat pa pb valid
  have boundZ : X ≤ 2 * (t.toNat : ℤ) := by
    have h1 : (bitmapRemainder P s : ℤ) ≤ ((2 * t.toNat : ℕ) : ℤ) := Nat.cast_le.mpr bound
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    rw [hx]
    exact h1
  linarith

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
    bitmapRemainder P s<2 ↔ bitmapRemainder P s=0 := by
  unfold bitmapRemainder
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (s - lastBitmapShift P s) with h0 | hp
    · rw [h0]
    · have hp1 : 1 ≤ s - lastBitmapShift P s := Nat.succ_le_of_lt hp
      linarith
  · intro h
    linarith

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
    Goldbach.Research.Support.PureNatBertrand.exists_prime_lt_and_le_two_mul_pureNat P (by linarith)
  have qr : Q≤r := by
    by_contra! earlier
    exact next.2.2 _ above earlier pr
  have odd := next.1.eq_two_or_odd.resolve_left (by have := next.2.1; linarith : Q≠2)
  have hQne : Q ≠ 2 * P := by
    intro h
    rw [h, Nat.mul_mod_right] at odd
    norm_num at odd
  have hQ1 : Q + 1 ≤ 2 * P := Nat.succ_le_of_lt (lt_of_le_of_ne (qr.trans top) hQne)
  have hsubQP : Q - P + P = Q := Nat.sub_add_cancel (le_of_lt next.2.1)
  obtain ⟨le,half⟩ := anchor_remainder_bound hp h3 next stop
  dsimp only [oddSlot] at le half
  exact ⟨Nat.lt_succ_iff.mp (show 2 * bitmapRemainder P s < (Q - P) + 1 by linarith), by linarith⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
