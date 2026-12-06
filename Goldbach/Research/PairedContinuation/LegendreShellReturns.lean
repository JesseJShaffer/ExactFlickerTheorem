import Goldbach.Research.PairedContinuation.WitnessCommonPivots
import Goldbach.Research.PairedContinuation.SemiprimeWitnessPacking
import LegendreClosure.LegendreSingleSquareShellCapstone

/-! Stage 11 shell placements restricted to actual earlier FTDM prime addresses. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open LegendreClosure.LegendreSingleSquareShellCapstone
open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners)

/-- Stage 11's native owner fibers give an exact Goldbach count on the image
of any clipped old donor bank inside one shell. -/
theorem returned_shell_count {A E wheel z s l h : ℕ} {C X : Finset ℕ}
    (hA : 0 < A) (fit : ∀ F ∈ C, F ≤ E/2) (old : X ⊆ bank A C)
    (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : X.image (E-·) ⊆ bp1RoughSurvivors wheel z l h) :
    X.card = (X.filter fun x => x ∈ frameWinners A E).card +
      ∑ q ∈ bp2Primes z s, (bp2OwnerFiberOnSubset (X.image (E-·)) q).card := by
  classical
  have bound {x} (hx : x ∈ X) : x ≤ E := by
    obtain ⟨F,hF,hd⟩ := Finset.mem_biUnion.mp (old hx)
    exact ((mem_donors hA).mp hd).1.trans ((fit F hF).trans (Nat.div_le_self E 2))
  have inject : Set.InjOn (E-·) (X : Set ℕ) := by
    intro x hx y hy he
    change E-x=E-y at he
    rw [← Nat.sub_sub_self (bound hx), he, Nat.sub_sub_self (bound hy)]
  let ok := X.filter fun x => x ∈ frameWinners A E
  have restricted : Set.InjOn (E-·) (ok : Set ℕ) :=
    fun x hx y hy he => inject (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 he
  have primes : primesOnSubset (X.image (E-·)) = ok.image (E-·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨image,hp⟩ := Finset.mem_filter.mp hn
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp image
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
        ⟨hx,(mem_return hA fit (old hx)).mpr hp⟩,rfl⟩
    · intro hn
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hX,hwin⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hX,(mem_frameWinners hA).mp hwin |>.2.2⟩
  have hpart := subset_single_square_shell_exact_partition shell rough
  rwa [Finset.card_image_of_injOn inject, primes, Finset.card_image_of_injOn restricted,
    subset_bp2_card_eq_sum_owner_fibers shell cube rough] at hpart

/-- At the high end of the LPF range, a whole open shell accepts exactly
one odd cofactor. The condition is equivalent to j²+4j < 2s for s=q+j. -/
theorem near_owner_shell_iff {q r j : ℕ} (oq : q%2=1) (orr : r%2=1)
    (near : (j+1)^2 ≤ 2*q) :
    ((q+j)^2 < q*r ∧ q*r < (q+j+1)^2) ↔ r=q+2*j+2 := by
  constructor
  · rintro ⟨lo,hi⟩
    have low : q+2*j < r := by
      by_contra! h
      have b := Nat.mul_le_mul_left q h
      nlinarith
    have high : r < q+2*j+4 := by
      by_contra! h
      have b := Nat.mul_le_mul_left q h
      nlinarith
    have hq2 : 2*(q/2)+1 = q := by linarith [Nat.div_add_mod q 2]
    have hr2 : 2*(r/2)+1 = r := by linarith [Nat.div_add_mod r 2]
    have hlo : q/2+j+1 ≤ r/2 := Nat.succ_le_of_lt (show q/2+j < r/2 by linarith)
    have hhi : r/2 ≤ q/2+j+1 := Nat.lt_succ_iff.mp (show r/2 < (q/2+j+1)+1 by linarith)
    linarith
  · rintro rfl
    constructor <;> nlinarith

/-- A near-owner obstruction in shell s is read from the existing FTDM pair
at 2(s+1) and lies one specific square offset below the upper shell boundary. -/
theorem near_owner_on_smaller_frame {A q r j : ℕ} (hA : 0 < A) (qp : q.Prime) (rp : r.Prime)
    (oq : q%2=1) (orr : r%2=1) (near : (j+1)^2 ≤ 2*q)
    (location : (q+j)^2 < q*r ∧ q*r < (q+j+1)^2) :
    q ∈ frameWinners A (2*(q+j+1)) ∧ q*r+(j+1)^2=(q+j+1)^2 := by
  obtain rfl := (near_owner_shell_iff oq orr near).mp location
  constructor
  · apply (mem_frameWinners hA).mpr
    exact ⟨⟨qp.two_le,by rw [Nat.mul_div_cancel_left _ Nat.zero_lt_two]; linarith⟩,
      qp,by rwa [show 2*(q+j+1)-q=q+2*j+2 from Nat.sub_eq_of_eq_add (by linarith)]⟩
  · ring

/-- Complete near and far owner replay. At q=s-j, the physical cofactor is
read on the earlier even 2(s+m). The two inequalities retain both endpoints. -/
theorem shell_cofactor_frames_iff {A q r j : ℕ} (hA : 0 < A) (qp : q.Prime)
    (oq : q%2=1) (orr : r%2=1) :
    ((q+j)^2 < q*r ∧ q*r < (q+j+1)^2 ∧ r.Prime) ↔
      ∃ m, j^2 < (2*q)*m ∧ (2*q)*m ≤ j^2+2*(q+j) ∧
        r=q+2*j+2*m ∧ q ∈ frameWinners A (2*(q+j+m)) := by
  constructor
  · rintro ⟨hl,hh,rp⟩
    have low : q+2*j < r := by
      by_contra! h
      have := Nat.mul_le_mul_left q h
      nlinarith
    let m := (r-(q+2*j))/2
    have eqn : r=q+2*j+2*m := by
      have hq2 : 2*(q/2)+1 = q := by linarith [Nat.div_add_mod q 2]
      have hr2 : 2*(r/2)+1 = r := by linarith [Nat.div_add_mod r 2]
      have hle2 : q/2+j ≤ r/2 := by linarith
      have hm : m = r/2-(q/2+j) := by
        dsimp [m]
        rw [show r-(q+2*j) = 2*(r/2-(q/2+j)) from
          Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hle2]),
          Nat.mul_div_cancel_left _ Nat.zero_lt_two]
      linarith [Nat.sub_add_cancel hle2]
    rw [eqn] at hl hh
    exact ⟨m,by nlinarith,by nlinarith,eqn,(mem_frameWinners hA).mpr
      ⟨⟨qp.two_le,by rw [Nat.mul_div_cancel_left _ Nat.zero_lt_two]; linarith⟩,
        qp,by rwa [show 2*(q+j+m)-q=r from Nat.sub_eq_of_eq_add (by linarith)]⟩⟩
  · rintro ⟨m,hl,hh,rfl,old⟩
    have rp := ((mem_frameWinners hA).mp old).2.2
    exact ⟨by nlinarith,by nlinarith,
      by rwa [show 2*(q+j+m)-q=q+2*j+2*m from Nat.sub_eq_of_eq_add (by linarith)] at rp⟩

theorem cofactor_first_last_offsets {q j m : ℕ} (hq : 0 < q) :
    (j^2 < (2*q)*m ∧ (2*q)*m ≤ j^2+2*(q+j)) ↔
      j^2/(2*q)+1 ≤ m ∧ m ≤ (j^2+2*(q+j))/(2*q) := by
  have pos : 0 < 2*q := Nat.mul_pos Nat.zero_lt_two hq
  rw [Nat.le_div_iff_mul_le pos, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul pos]
  simp only [Nat.mul_comm (2*q) m]

/-- Upper bound on every earlier frame index required by a rough shell. -/
theorem earlier_frame_horizon {q r b H : ℕ} (hb : 3 ≤ b) (bq : b ≤ q)
    (order : q ≤ r) (physical : q*r ≤ H) :
    q+r ≤ H/b+b ∧ q+r < q*r := by
  have budget := (WitnessPacking.witness_sum_at_floor bq (bq.trans order)).trans
    (Nat.add_le_add_right physical _)
  have hble : b ≤ q+r := bq.trans (Nat.le_add_right q r)
  have eqn : (q+r-b)*b + b^2 = b*(q+r) := by
    rw [sq,← Nat.add_mul, Nat.sub_add_cancel hble,Nat.mul_comm]
  have h := (Nat.le_div_iff_mul_le (show 0 < b by linarith)).mpr
    (show (q+r-b)*b ≤ H by linarith)
  exact ⟨by linarith [Nat.sub_add_cancel hble],
    by linarith [Nat.mul_le_mul_right r (hb.trans bq)]⟩

/-- Generate physical upper obstructions from wavelengths and earlier even
frames, retaining both clipped cofactor endpoints. -/
def earlierOwnerPositions (A s q : ℕ) : Finset ℕ :=
  let j := s-q
  ((Finset.Icc (j^2/(2*q)+1) ((j^2+2*s)/(2*q))).filter fun m =>
    q ∈ frameWinners A (2*(s+m))).image fun m => q*(q+2*j+2*m)

theorem mem_earlierOwnerPositions {A s q n : ℕ} (hA : 0 < A) (qp : q.Prime)
    (oq : q%2=1) (qs : q ≤ s) :
    n ∈ earlierOwnerPositions A s q ↔
      s^2 < n ∧ n < (s+1)^2 ∧ ∃ r, r.Prime ∧ q*r=n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le qs
  simp only [earlierOwnerPositions,Nat.add_sub_cancel_left,Finset.mem_image,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨m,⟨range,old⟩,rfl⟩
    let r := q+2*j+2*m
    have odd : r%2=1 := by
      dsimp [r]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, oq]
    have h := (shell_cofactor_frames_iff hA qp oq odd).mpr
      ⟨m,((cofactor_first_last_offsets qp.pos).mpr range).1,
        ((cofactor_first_last_offsets qp.pos).mpr range).2,rfl,old⟩
    exact ⟨h.1,h.2.1,r,h.2.2,rfl⟩
  · rintro ⟨lo,hi,r,rp,rfl⟩
    have odd : r%2=1 := by
      apply Nat.odd_iff.mp (rp.odd_of_ne_two ?_)
      rintro rfl
      have := qp.two_le
      nlinarith
    obtain ⟨m,h₁,h₂,re,old⟩ := (shell_cofactor_frames_iff hA qp oq odd).mp ⟨lo,hi,rp⟩
    exact ⟨m,⟨(cofactor_first_last_offsets qp.pos).mp ⟨h₁,h₂⟩,old⟩,by rw [re]⟩

/-- Exact equality with Stage 11's native owner fiber on any rough subwindow,
using its quotient-retaining wave/shear witness. -/
theorem native_owner_eq_earlier_positions {A s q z l h wheel : ℕ} {T : Finset ℕ}
    (hA : 0 < A) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h) (hq : q ∈ bp2Primes z s) (oq : q%2=1) :
    bp2OwnerFiberOnSubset T q = T ∩ earlierOwnerPositions A s q := by
  classical
  obtain ⟨qi,qp⟩ := Finset.mem_filter.mp hq
  have qs := (Finset.mem_Ioc.mp qi).2
  ext n
  constructor
  · intro hn
    obtain ⟨ht,div⟩ := Finset.mem_filter.mp hn
    have closed : n ∈ bp2ClosedOnSubset T z s := Finset.mem_filter.mpr ⟨ht,q,hq,div⟩
    obtain ⟨_,uniq,_,rp,prod,_⟩ :=
      (subset_bp2_zero_self_overlap_and_exact_owner_witness shell cube rough hA).1 n closed
    have owner := uniq q hq div
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (rough ht)).1
    exact Finset.mem_inter.mpr ⟨ht,(mem_earlierOwnerPositions hA qp oq qs).mpr
      ⟨shell.1.trans_le hl,hh.trans_lt shell.2.2,n/n.minFac,rp,by rwa [owner]⟩⟩
  · intro hn
    obtain ⟨ht,hr⟩ := Finset.mem_inter.mp hn
    obtain ⟨_,_,r,_,prod⟩ := (mem_earlierOwnerPositions hA qp oq qs).mp hr
    exact Finset.mem_filter.mpr ⟨ht,r,prod.symm⟩

/-- A strict count using earlier bitmaps alone supplies a prime on the
selected Stage 11 shell addresses. Taking T to be the whole rough shell gives
the local Legendre conclusion. -/
theorem shell_prime_of_earlier_frames {A s z l h wheel : ℕ} {T : Finset ℕ}
    (hA : 0 < A) (hz : 2 ≤ z) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h)
    (room : (∑ q ∈ bp2Primes z s, (T ∩ earlierOwnerPositions A s q).card) < T.card) :
    ∃ n ∈ T, n.Prime := by
  apply prime_in_subset_of_owner_budget_lt shell cube rough
  convert room using 1
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨qi,qp⟩ := Finset.mem_filter.mp hq
  have lower := (Finset.mem_Ioc.mp qi).1
  exact congrArg Finset.card (native_owner_eq_earlier_positions hA shell cube rough hq
    (Nat.odd_iff.mp (qp.odd_of_ne_two (Nat.ne_of_gt (hz.trans_lt lower)))))

/-- The very same shell count produces a pair at prescribed E when its
addresses are the reflected older FTDM donor bank. -/
theorem returned_winner_of_earlier_frames {A E s z l h wheel : ℕ} {C X : Finset ℕ}
    (hA : 0 < A) (hz : 2 ≤ z) (fit : ∀ F ∈ C, F ≤ E/2) (old : X ⊆ bank A C)
    (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : X.image (E-·) ⊆ bp1RoughSurvivors wheel z l h)
    (room : (∑ q ∈ bp2Primes z s, ((X.image (E-·)) ∩ earlierOwnerPositions A s q).card) <
      (X.image (E-·)).card) : ∃ x ∈ X, x ∈ frameWinners A E := by
  obtain ⟨n,hn,hp⟩ := shell_prime_of_earlier_frames hA hz shell cube rough room
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
  exact ⟨x,hx,(mem_return hA fit (old hx)).mpr hp⟩

/-- Between the first eligible cube and the first mixed cubic product, the
only extra obstruction to the prime/semiprime catalog is the single cube a³. -/
theorem next_source_cube_exception {a b n : ℕ} (hn : 2 ≤ n)
    (rough : ∀ p, p.Prime → p ∣ n → a ≤ p)
    (next : ∀ p, p.Prime → a ≤ p → p ≠ a → b ≤ p)
    (mixed : n < a^2*b) (four : n < a^4) :
    n.Prime ∨ (∃ r, n.minFac.Prime ∧ r.Prime ∧ n.minFac ≤ r ∧ n=n.minFac*r) ∨ n=a^3 := by
  by_cases prime : n.Prime
  · exact Or.inl prime
  right
  let q := n.minFac
  let r := n/q
  have qp : q.Prime := Nat.minFac_prime (by linarith)
  have qdv : q ∣ n := Nat.minFac_dvd n
  have qr : q*r=n := Nat.mul_div_cancel' qdv
  have order : q ≤ r := Nat.minFac_le_div (by linarith) prime
  by_cases rp : r.Prime
  · exact Or.inl ⟨r,qp,rp,order,qr.symm⟩
  right
  have aq := rough q qp qdv
  have r₂ := qp.two_le.trans order
  let d := r.minFac
  let t := r/d
  have dp : d.Prime := Nat.minFac_prime (by linarith)
  have ddv : d ∣ r := Nat.minFac_dvd r
  have dt : d*t=r := Nat.mul_div_cancel' ddv
  have order₂ : d ≤ t := Nat.minFac_le_div (by linarith) rp
  have rdv : r ∣ n := ⟨q,by rw [Nat.mul_comm r q,qr]⟩
  have ad := rough d dp (ddv.trans rdv)
  have t₂ := dp.two_le.trans order₂
  have adj : q ≤ d := Nat.minFac_le_of_dvd dp.two_le (ddv.trans rdv)
  have mult : q*d*t=n := by rw [Nat.mul_assoc,dt,qr]
  have budget : a^2*t ≤ n := by
    rw [← mult,sq]
    exact Nat.mul_le_mul_right t (Nat.mul_le_mul aq ad)
  have tp : t.Prime := by
    by_contra tc
    have tdv : t ∣ n := (show t ∣ r from ⟨d,by rw [Nat.mul_comm t d,dt]⟩).trans rdv
    have atp := rough t.minFac (Nat.minFac_prime (by linarith)) ((Nat.minFac_dvd t).trans tdv)
    have tsq := (Nat.pow_le_pow_left atp 2).trans (Nat.minFac_sq_le_self (by linarith) tc)
    have hfour : a^4 ≤ n := calc
      a^4 = a^2*a^2 := by ring
      _ ≤ a^2*t := Nat.mul_le_mul_left _ tsq
      _ ≤ n := budget
    exact Nat.not_lt_of_ge hfour four
  have below : t < b := by
    by_contra! h
    exact Nat.not_lt_of_ge ((Nat.mul_le_mul_left (a^2) h).trans budget) mixed
  have only {p : ℕ} (pp : p.Prime) (hs : a ≤ p) (small : p ≤ t) : p=a := by
    by_contra h
    exact Nat.not_lt_of_ge ((next p pp hs h).trans small) below
  have hq := only qp aq (adj.trans order₂)
  have hd := only dp ad order₂
  have ht := only tp (ad.trans order₂) (Nat.le_refl _)
  rw [← mult,hq,hd,ht]
  ring

/-- An old complete shell gives an odd prime below N with explicit slack. -/
theorem odd_prime_below_of_legendre (leg : LegendreConjectureTarget) {N : ℕ} (hN : 3 ≤ N) :
    ∃ p, p.Prime ∧ p%2=1 ∧ p ≤ N ∧ N-p ≤ 4*N.sqrt := by
  have lo := Nat.sqrt_le' N
  have hi := Nat.lt_succ_sqrt' N
  by_cases small : N.sqrt < 3
  · refine ⟨3,Nat.prime_three,rfl,hN,Nat.sub_le_iff_le_add.mpr ?_⟩
    have hs : N.sqrt ≤ 2 := Nat.lt_succ_iff.mp small
    have hs2 : N.sqrt^2 ≤ 2*N.sqrt := by
      rw [sq]
      exact Nat.mul_le_mul_right N.sqrt hs
    have hsq : (N.sqrt+1)^2 = N.sqrt^2+2*N.sqrt+1 := by ring
    linarith
  · have h3 : 3 ≤ N.sqrt := Nat.le_of_not_lt small
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ N.sqrt by linarith)
    have ha1 : 1 ≤ a := by linarith
    obtain ⟨p,pl,ph,pp⟩ := leg a ha1
    have ha2 : 2 ≤ a := by linarith
    have older : 4 ≤ a*a := by nlinarith [Nat.mul_self_le_mul_self ha2]
    have pN : p ≤ N := by rw [ha] at lo; nlinarith
    refine ⟨p,pp,Nat.odd_iff.mp (pp.odd_of_ne_two (by linarith)),pN,?_⟩
    rw [ha] at hi ⊢
    exact Nat.sub_le_iff_le_add.mpr (by nlinarith)

/-- Two localized prime placements shrink the additive defect at every even
target to fourth-root scale. This theorem assumes the universal Stage 11 input. -/
theorem even_defect_of_legendre (leg : LegendreConjectureTarget) {E : ℕ}
    (size : 6 ≤ E) (even : E%2=0) :
    ∃ p q X, p.Prime ∧ q.Prime ∧ X%2=0 ∧ E=p+q+X ∧ X ≤ 4*(3+4*(E-3).sqrt).sqrt := by
  have hE3 : E-3+3 = E := Nat.sub_add_cancel (by linarith)
  obtain ⟨q,qp,qo,qle,qgap⟩ := odd_prime_below_of_legendre leg (show 3 ≤ E-3 by linarith)
  have hEq : E-q+q = E := Nat.sub_add_cancel (by linarith)
  obtain ⟨p,pp,po,ple,pgap⟩ := odd_prime_below_of_legendre leg (show 3 ≤ E-q by linarith)
  have hE3q : E-3-q+q = E-3 := Nat.sub_add_cancel qle
  have hroot := Nat.sqrt_le_sqrt (show E-q ≤ 3+4*(E-3).sqrt by linarith)
  have hsum : E = p+q+(E-q-p) := by linarith [Nat.sub_add_cancel ple]
  have hXeven : (E-q-p)%2 = 0 := by
    have hE2 : 2*(E/2) = E := by linarith [Nat.div_add_mod E 2]
    have hp2 : 2*(p/2)+1 = p := by linarith [Nat.div_add_mod p 2]
    have hq2 : 2*(q/2)+1 = q := by linarith [Nat.div_add_mod q 2]
    have hle2 : p/2+q/2+1 ≤ E/2 := by linarith [Nat.zero_le (E-q-p)]
    rw [show E-q-p = 2*(E/2-(p/2+q/2+1)) by linarith [Nat.sub_add_cancel hle2]]
    exact Nat.mul_mod_right 2 _
  exact ⟨p,q,E-q-p,pp,qp,hXeven,hsum,pgap.trans (Nat.mul_le_mul_left 4 hroot)⟩

/-- At an incoming source the two cofactor endpoints retain their own
quotient and remainder carry on a physical step W of the shell index. -/
theorem shell_offset_carries {q : ℕ} (hq : 0 < q) (j W : ℕ) :
    let d := 2*q
    let lo := j^2
    let hi := j^2+2*(q+j)
    let step := W*(2*j+W)
    (j+W)^2/d = lo/d + step/d + (if d ≤ lo%d + step%d then 1 else 0) ∧
    ((j+W)^2+2*(q+j+W))/d =
      hi/d + (step+2*W)/d + (if d ≤ hi%d + (step+2*W)%d then 1 else 0) := by
  dsimp only
  have low : (j+W)^2=j^2+W*(2*j+W) := by ring
  have high : (j+W)^2+2*(q+j+W)=(j^2+2*(q+j))+(W*(2*j+W)+2*W) := by ring
  have hq₂ : 0 < 2*q := Nat.mul_pos Nat.zero_lt_two hq
  rw [low, Nat.add_div (a := j^2) (b := W*(2*j+W)) hq₂]
  refine ⟨rfl,?_⟩
  rw [← low,high,Nat.add_div hq₂]

/-- On a primorial multiple W=2qk, an old owner's raw cofactor interval
gains exactly W/q=2k places. The older bitmap filters the new prime cofactors. -/
theorem locked_shell_offset_growth {q : ℕ} (hq : 0 < q) (j k : ℕ) :
    let W := 2*q*k
    let t := k*(2*j+W)
    let low := fun b : ℕ => b^2/(2*q)+1
    let high := fun b : ℕ => (b^2+2*(q+b))/(2*q)
    low (j+W)=low j+t ∧ high (j+W)=high j+t+2*k ∧
      (Finset.Icc (low (j+W)) (high (j+W))).card =
        (Finset.Icc (low j) (high j)).card+2*k := by
  intro W t low high
  have hq₂ : 0 < 2*q := Nat.mul_pos Nat.zero_lt_two hq
  have moveL : (j+W)^2=j^2+(2*q)*t := by dsimp [W,t]; ring
  have moveH : (j+W)^2+2*(q+(j+W))=(j^2+2*(q+j))+(2*q)*(t+2*k) := by dsimp [W,t]; ring
  have hl : low (j+W)=low j+t := by
    dsimp [low]; rw [moveL,Nat.add_mul_div_left _ _ hq₂]; linarith
  have hh : high (j+W)=high j+t+2*k := by
    dsimp [high]; rw [moveH,Nat.add_mul_div_left _ _ hq₂]; linarith
  refine ⟨hl,hh,?_⟩
  rw [hl,hh,Nat.card_Icc,Nat.card_Icc]
  have prior : low j ≤ high j + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (c := 2*q) (Nat.le_add_right (j^2) (2*(q+j)))) 1
  have h2 : low j + t ≤ high j + t + 2*k + 1 := by linarith
  linarith [Nat.sub_add_cancel prior, Nat.sub_add_cancel h2]

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
