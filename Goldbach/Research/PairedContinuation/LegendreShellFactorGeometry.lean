import Goldbach.Research.PairedContinuation.LegendrePrimorialFrameShield
import Mathlib.Tactic.Primality

/-! Half-gap and greatest-factor coordinates in a single open square shell. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShellFactorGeometry

open WitnessReturn
open LegendreClosure.LegendreSingleSquareShellCapstone

/-- The first square strictly above the translated lower boundary, in center coordinates. -/
def firstCenter (s u : ℕ) : ℕ := (s^2+u^2).sqrt+1

def shellAddress (s u : ℕ) : ℕ := (firstCenter s u)^2-u^2

/-- An integer half-gap selects at most one center in the open shell. -/
theorem center_forced {s u n t : ℕ} (lo : s^2 < n) (hi : n < (s+1)^2)
    (relation : n+u^2=t^2) : firstCenter s u = t := by
  cases t with
  | zero =>
    have h0 : n + u^2 = 0 := by simpa using relation
    exact False.elim (Nat.not_lt_zero _ (h0 ▸ lt_of_lt_of_le lo (Nat.le_add_right n (u^2))))
  | succ c =>
    have sc : s ≤ c := by
      by_contra! contra
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.succ_le_of_lt contra) 2)
        (relation ▸ lt_of_lt_of_le lo (Nat.le_add_right n (u^2)))
    have root : c = (s^2+u^2).sqrt :=
      Nat.eq_sqrt'.mpr ⟨by nlinarith, relation ▸ Nat.add_lt_add_right lo (u^2)⟩
    unfold firstCenter
    rw [← root]

/-- The maximum possible half-gap of the first B factor frames. -/
def halfGapLimit (s B : ℕ) : ℕ := (2*s*B+B^2-1).sqrt

/-- Physical endpoints of all rectangles with integral half-gap and center at most s+B.
The prime tests on either factor can be applied after constructing these addresses. -/
def earlyAddresses (s B : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (halfGapLimit s B)).filter fun u =>
    firstCenter s u ≤ s+B ∧ shellAddress s u < (s+1)^2).image (shellAddress s)

theorem mem_earlyAddresses {s B n : ℕ} : n ∈ earlyAddresses s B ↔
    s^2 < n ∧ n < (s+1)^2 ∧ ∃ m ∈ Finset.Icc 1 B, ∃ u : ℕ, n+u^2=(s+m)^2 := by
  constructor
  · intro hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨_,bound,hi⟩ := Finset.mem_filter.mp hu
    have next : s^2+u^2 < (firstCenter s u)^2 := Nat.lt_succ_sqrt' _
    have ule : u^2 ≤ (firstCenter s u)^2 :=
      Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_left (u^2) (s^2)) next)
    have hsub : (firstCenter s u)^2 - u^2 + u^2 = (firstCenter s u)^2 := Nat.sub_add_cancel ule
    have lower : s^2 < shellAddress s u := by unfold shellAddress; linarith
    have big : s < firstCenter s u := by
      by_contra! h
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_left h 2)
        (lt_of_le_of_lt (Nat.le_add_right (s^2) (u^2)) next)
    have hsub_s : s + (firstCenter s u - s) = firstCenter s u := Nat.add_sub_of_le (Nat.le_of_lt big)
    refine ⟨lower,hi,firstCenter s u-s,
      Finset.mem_Icc.mpr ⟨by linarith [Nat.succ_le_of_lt big],by linarith⟩,u,?_⟩
    rw [hsub_s]
    unfold shellAddress
    exact hsub
  · rintro ⟨lo,hi,m,hm,u,rel⟩
    obtain ⟨positive,bound⟩ := Finset.mem_Icc.mp hm
    have center := center_forced lo hi rel
    have upos : 1 ≤ u := by
      by_contra! hu
      have rel0 : n = (s + m)^2 := by simpa [Nat.lt_one_iff.mp hu] using rel
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.add_le_add_left positive s) 2) (rel0 ▸ hi)
    have width := Nat.pow_le_pow_left (Nat.add_le_add_left bound s) 2
    have lim : u ≤ halfGapLimit s B := by
      apply Nat.le_sqrt'.mpr
      have hlt : u^2 < 2*s*B+B^2 := by nlinarith
      exact Nat.le_sub_one_of_lt hlt
    have addr : shellAddress s u = n := by
      unfold shellAddress
      rw [center]
      exact Nat.sub_eq_of_eq_add (by linarith)
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨upos,lim⟩,
      by rw [center]; exact Nat.add_le_add_left bound s,addr ▸ hi⟩,addr⟩

/-- The entire initial segment of frames costs at most one physical address per half-gap. -/
theorem early_address_cap (s B : ℕ) : (earlyAddresses s B).card ≤ halfGapLimit s B := by
  unfold earlyAddresses
  exact Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset ..)).trans
    (le_of_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])))

/-- Before the trivial factorization 1*n can enter, every rectangle address is composite. -/
theorem early_address_composite {s B n : ℕ} (proper : 2*(s+B) ≤ s^2+1)
    (hit : n ∈ earlyAddresses s B) : ¬n.Prime := by
  obtain ⟨lo,_,m,hm,u,rel⟩ := mem_earlyAddresses.mp hit
  obtain ⟨_,mb⟩ := Finset.mem_Icc.mp hm
  let t := s+m
  change n+u^2=t^2 at rel
  have ut : u<t := by
    by_contra! le
    have hsq := Nat.pow_le_pow_left le 2
    linarith
  let a := t-u
  have sum : a+u=t := Nat.sub_add_cancel (Nat.le_of_lt ut)
  have prod : n=a*(t+u) := by rw [← sum] at rel ⊢; nlinarith
  have tb : t ≤ s+B := Nat.add_le_add_left mb s
  have left : a ≠ 1 := by
    intro seed
    rw [seed,one_mul] at prod
    linarith [Nat.succ_le_of_lt lo]
  have right : t+u ≠ 1 := fun h1 => left (by linarith [Nat.succ_le_of_lt ut, Nat.zero_le u])
  rw [prod]
  exact Nat.not_prime_mul left right

/-- This bound applies to any selected species, phase mask, or set of reflected addresses. -/
theorem remaining_population (T : Finset ℕ) (s B : ℕ) :
    T.card ≤ (T \ earlyAddresses s B).card + halfGapLimit s B := by
  have split := Finset.card_sdiff_add_card_inter T (earlyAddresses s B)
  have loss := (Finset.card_le_card (Finset.inter_subset_right (s₁:=T) (s₂:=earlyAddresses s B))).trans
    (early_address_cap s B)
  exact split ▸ Nat.add_le_add_left loss _

/-- A linear number of initial frames has a uniform geometric cost at the 420 scale. -/
theorem scaled_halfGap_cap {s B : ℕ} (fit : 1000*B ≤ s) : 20*halfGapLimit s B ≤ s := by
  have sq : (halfGapLimit s B)^2 ≤ 2*s*B+B^2 :=
    (Nat.sqrt_le' _).trans (Nat.sub_le ..)
  have quadratic := Nat.mul_le_mul_right B (show 2*B ≤ s by linarith)
  have budget := Nat.mul_le_mul_right s fit
  by_contra! large
  have bad := Nat.pow_lt_pow_left large (by norm_num : 2≠0)
  nlinarith

/-- A physical phase mask clipped to the open square shell. -/
def shellPhases (s W : ℕ) (C : Finset ℕ) : Finset ℕ :=
  (Finset.Ico (s^2+1) ((s+1)^2)).filter fun n => n%W ∈ C

theorem complete_phase_supply {W : ℕ} (C : Finset ℕ) (bounded : ∀ a ∈ C, a<W) (s : ℕ) :
    (2*s/W)*C.card ≤ (shellPhases s W C).card := by
  rw [← FrameShield.phases_in_wave_blocks C bounded (s^2+1) (2*s/W)]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨clip,pass⟩ := Finset.mem_filter.mp hn
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp clip
  have wd := Nat.div_mul_le_self (2*s) W
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,by nlinarith⟩,pass⟩

/-- Choose the frame depth from the measured phase density of the current primorial or
factorial block. This retains at least half the one-block-per-s lower bound on each rail. -/
theorem adaptive_phase_exclusion {s W B : ℕ} (C : Finset ℕ) (bounded : ∀ a ∈ C, a<W)
    (pos : 0<W) (fit : W≤s) (bs : B≤s) (budget : 12*W^2*B ≤ s*C.card^2) :
    s*C.card ≤ 2*W*((shellPhases s W C) \ earlyAddresses s B).card := by
  let D := halfGapLimit s B
  have sq : D^2 ≤ 2*s*B+B^2 := (Nat.sqrt_le' _).trans (Nat.sub_le ..)
  have bsmall := Nat.mul_le_mul_right B bs
  have sqcost : D^2 ≤ 3*s*B := by nlinarith
  have cost : 2*W*D ≤ s*C.card := by
    by_contra! bad
    have badSquare := Nat.pow_lt_pow_left bad (by norm_num : 2≠0)
    have bound := Nat.mul_le_mul_left (4*W^2) sqcost
    have available := Nat.mul_le_mul_left s budget
    nlinarith
  have full : s ≤ (2*s/W)*W := by
    have rem := Nat.mod_lt (2*s) pos
    have whole := Nat.div_add_mod (2*s) W
    rw [Nat.mul_comm W] at whole
    linarith
  have head := complete_phase_supply C bounded s
  have take := remaining_population (shellPhases s W C) s B
  change _ ≤ _ + D at take
  have scaled := Nat.mul_le_mul_left W (head.trans take)
  have block := Nat.mul_le_mul_right C.card full
  nlinarith

/-- Physical addresses on one of the twelve rails which clear the source primes 5 and 7. -/
noncomputable def railHead420 (s rail : ℕ) : Finset ℕ :=
  shellPhases s 420 (FrameShield.phaseBank {5,7} rail FrameShield.unitsAt)

/-- Every complete 420-wave contributes 24 prefix units on a given rail. -/
theorem rail_head_420_supply (s : ℕ) {rail : ℕ} (hr : rail < 12) :
    24*(s/210) ≤ (railHead420 s rail).card := by
  classical
  let C := FrameShield.phaseBank {5,7} rail FrameShield.unitsAt
  have bounded : ∀ a ∈ C, a < 420 := by
    intro a ha
    have lt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    norm_num at lt
    exact lt
  have bank : C.card = 24 := by
    apply Eq.trans (FrameShield.phaseBank_card {5,7} hr _ ?_ ?_)
    · norm_num [FrameShield.unitsAt,Finset.card_erase_of_mem]
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl <;> norm_num
    · exact fun _ _ _ ha => Finset.mem_range.mp (Finset.mem_erase.mp ha).2
  have supply := complete_phase_supply C bounded s
  have hdiv : 2*s/420 = s/210 := by
    rw [show (420 : ℕ) = 2 * 210 by norm_num, Nat.mul_div_mul_left s 210 Nat.zero_lt_two]
  rw [bank, hdiv, Nat.mul_comm] at supply
  exact supply

/-- On every shell from index 210, at least s/140 addresses per active rail clear 5 and 7
and exclude the first floor(s/1000) factor frames. Both parameters refer to physical addresses. -/
theorem linear_frame_exclusion_on_420 {s rail : ℕ} (large : 210 ≤ s) (hr : rail < 12) :
    s ≤ 140*((railHead420 s rail) \ earlyAddresses s (s/1000)).card := by
  have supply := rail_head_420_supply s hr
  have keep := remaining_population (railHead420 s rail) s (s/1000)
  have cap := scaled_halfGap_cap (Nat.mul_div_le s 1000)
  have hdiv := Nat.div_add_mod s 210
  have hmod := Nat.mod_lt s (by norm_num : 0 < 210)
  have hq : 1 ≤ s / 210 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 210)).mpr (by linarith)
  linarith

/-- The first multiplier of prescribed parity strictly beyond the lower endpoint divided by r. -/
def firstMultiplier (s r parity : ℕ) : ℕ :=
  let b := s^2/r
  b+1+(b+1+parity)%2

/-- At a divisor r above the shell root, at most one multiplier of each parity can occur. -/
theorem multiplier_forced {s q r : ℕ} (large : s < r) (lo : s^2 < q*r) (hi : q*r < (s+1)^2) :
    firstMultiplier s r (q%2) = q := by
  have pos : 0 < r := lt_of_le_of_lt (Nat.zero_le s) large
  have low : s^2/r < q := (Nat.div_lt_iff_lt_mul pos).mpr lo
  have top : s^2 < (s^2/r+1)*r := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have two : q ≤ s^2/r+2 := by
    by_contra! h
    have jump := Nat.mul_le_mul_right r (Nat.succ_le_of_lt h)
    nlinarith
  change s^2/r+1+(s^2/r+1+q%2)%2=q
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt low) with hq1 | hq2
  · rw [← hq1]
    have h0 : (s^2/r + 1 + (s^2/r + 1) % 2) % 2 = 0 := by
      rw [Nat.add_mod (s^2/r + 1) ((s^2/r + 1) % 2) 2, Nat.mod_mod]
      rcases Nat.mod_two_eq_zero_or_one (s^2/r + 1) with h | h <;> rw [h]
    rw [h0, Nat.add_zero]
  · have hq2' : s^2/r + 2 = q := le_antisymm (Nat.succ_le_of_lt hq2) two
    rw [← hq2']
    have h1 : (s^2/r + 1 + (s^2/r + 2) % 2) % 2 = 1 := by
      rw [Nat.add_mod_right, Nat.add_mod (s^2/r + 1) (s^2/r % 2) 2, Nat.add_mod (s^2/r) 1 2, Nat.mod_mod]
      rcases Nat.mod_two_eq_zero_or_one (s^2/r) with h | h <;> rw [h]
    rw [h1]

/-- A large greatest factor can occur at only one odd multiplier, even for composite multipliers. -/
theorem same_parity_column_unique {s q a r : ℕ} (large : s < r) (parity : q%2=a%2)
    (ql : s^2 < q*r) (qh : q*r < (s+1)^2) (al : s^2 < a*r) (ah : a*r < (s+1)^2) : q = a := by
  rw [← multiplier_forced large ql qh, parity, multiplier_forced large al ah]

/-- Starting at shell 4 the seed-2 row also has a unique column among all semiprimes. -/
theorem prime_column_unique {s q a r : ℕ} (hs : 4 ≤ s) (large : s < r) (qp : q.Prime) (ap : a.Prime)
    (ql : s^2 < q*r) (qh : q*r < (s+1)^2) (al : s^2 < a*r) (ah : a*r < (s+1)^2) : q = a := by
  have seed {p : ℕ} (pp : p.Prime) (twice : s^2 < 2*r) (inside : p*r < (s+1)^2) : p=2 := by
    have big : 2*s < r := by nlinarith [Nat.mul_le_mul_left s hs]
    have two := pp.two_le
    by_contra! ne
    have jump := Nat.mul_le_mul_right r (Nat.succ_le_of_lt (lt_of_le_of_ne two ne.symm))
    nlinarith
  by_cases eq : q=2
  · subst q
    exact (seed ap ql ah).symm
  by_cases ea : a=2
  · subst a
    exact seed qp al qh
  exact same_parity_column_unique large ((Nat.odd_iff.mp (qp.odd_of_ne_two eq)).trans
    (Nat.odd_iff.mp (ap.odd_of_ne_two ea)).symm) ql qh al ah

/-- Two ordered factors inside an open square shell straddle its lower square root. -/
theorem factors_straddle {s q r : ℕ} (order : q ≤ r) (lo : s^2 < q*r) (hi : q*r < (s+1)^2) :
    q ≤ s ∧ s < r := by
  constructor
  · by_contra! big
    have step := Nat.mul_le_mul (Nat.succ_le_of_lt big) ((Nat.succ_le_of_lt big).trans order)
    nlinarith
  · by_contra! small
    have step := Nat.mul_le_mul (order.trans small) small
    nlinarith

/-- Columns are the larger prime and the parity of its smaller multiplier. Both choices,
including the seed 2, use the quotient and remainder at the actual shell boundary. -/
def factorColumns (s z h : ℕ) (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.Ioc s (h/(z+1))).filter Nat.Prime).product (Finset.range 2)).filter fun c =>
    let q := firstMultiplier s c.1 c.2
    q.Prime ∧ z < q ∧ q ≤ s ∧ q%2=c.2 ∧ q*c.1 ∈ T

theorem mem_factorColumns {s z h r e : ℕ} {T : Finset ℕ} :
    (r,e) ∈ factorColumns s z h T ↔ s < r ∧ r*(z+1) ≤ h ∧ r.Prime ∧ e < 2 ∧
      (firstMultiplier s r e).Prime ∧ z < firstMultiplier s r e ∧ firstMultiplier s r e ≤ s ∧
      firstMultiplier s r e % 2 = e ∧ firstMultiplier s r e*r ∈ T := by
  constructor
  · intro hc
    obtain ⟨pair,checks⟩ := Finset.mem_filter.mp hc
    obtain ⟨col,par⟩ := Finset.mem_product.mp pair
    obtain ⟨rg,rp⟩ := Finset.mem_filter.mp col
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp rg
    exact ⟨lo,(Nat.le_div_iff_mul_le (Nat.zero_lt_succ z)).mp hi,rp,Finset.mem_range.mp par,checks⟩
  · rintro ⟨lo,hi,rp,par,checks⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨lo,(Nat.le_div_iff_mul_le (Nat.zero_lt_succ z)).mpr hi⟩,rp⟩,
      Finset.mem_range.mpr par⟩,checks⟩

/-- A catalog of actual two-prime species suffices even when the selected addresses extend
beyond the cube-rough carrier. The two-parity columns count every composite exactly once. -/
theorem species_column_partition {s z h : ℕ} {T : Finset ℕ}
    (clip : ∀ n ∈ T, s^2 < n ∧ n < (s+1)^2 ∧ n ≤ h)
    (species : ∀ n ∈ T, ¬n.Prime → ∃ q r, q.Prime ∧ r.Prime ∧ z < q ∧ q ≤ r ∧ n=q*r) :
    T.card = (primesOnSubset T).card + (factorColumns s z h T).card := by
  classical
  let X := T.filter fun n => ¬n.Prime
  have bij : (factorColumns s z h T).card = X.card := by
    refine Finset.card_bij (fun c _ => firstMultiplier s c.1 c.2*c.1) ?_ ?_ ?_
    · rintro ⟨r,e⟩ hc
      obtain ⟨_,_,rp,_,qp,_,_,_,ht⟩ := mem_factorColumns.mp hc
      exact Finset.mem_filter.mpr ⟨ht, Nat.not_prime_mul qp.ne_one rp.ne_one⟩
    · rintro ⟨r,e⟩ hc ⟨v,f⟩ hd eqn
      obtain ⟨big,_,rp,_,_,_,_,qe,_⟩ := mem_factorColumns.mp hc
      obtain ⟨_,_,vp,_,fp,_,small,qf,_⟩ := mem_factorColumns.mp hd
      have div : r ∣ firstMultiplier s v f*v := eqn ▸ dvd_mul_left ..
      have rv : r=v := by
        rcases rp.dvd_mul.mp div with left | right
        · have hrf := (Nat.prime_dvd_prime_iff_eq rp fp).mp left
          exact False.elim (Nat.not_lt_of_ge (hrf.symm ▸ small) big)
        · exact (Nat.prime_dvd_prime_iff_eq rp vp).mp right
      subst v
      have mult := Nat.eq_of_mul_eq_mul_right rp.pos eqn
      exact Prod.ext rfl (qe.symm.trans ((congrArg (·%2) mult).trans qf))
    · intro n hn
      obtain ⟨ht,comp⟩ := Finset.mem_filter.mp hn
      obtain ⟨q,r,qp,rp,low,order,rfl⟩ := species n ht comp
      obtain ⟨lo,hi,top⟩ := clip _ ht
      obtain ⟨small,big⟩ := factors_straddle order lo hi
      have mult := multiplier_forced big lo hi
      refine ⟨(r,q%2),mem_factorColumns.mpr ?_,?_⟩
      · rw [mult]
        refine ⟨big,?_,rp,Nat.mod_lt _ Nat.zero_lt_two,qp,low,small,rfl,ht⟩
        exact (Nat.mul_le_mul_left r low).trans (by simpa only [Nat.mul_comm r q] using top)
      · change firstMultiplier s r (q%2)*r=q*r
        rw [mult]
  rw [bij]
  exact (T.card_filter_add_card_filter_not Nat.Prime).symm

/-- Inside the cube guard the two-factor species certificate follows from the native
wave/shear owner and its prime cofactor. The formula counts the actual prime population. -/
theorem rough_column_partition {A s z l h wheel : ℕ} {T : Finset ℕ} (hA : 0<A)
    (shell : SingleSquareShell s l h) (cube : h < (z+1)^3) (rough : T ⊆ bp1RoughSurvivors wheel z l h) :
    T.card = (primesOnSubset T).card + (factorColumns s z h T).card := by
  classical
  have clip (n : ℕ) (hn : n ∈ T) : s^2<n ∧ n<(s+1)^2 ∧ n≤h := by
    obtain ⟨low,high⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (rough hn)).1
    exact ⟨shell.1.trans_le low,high.trans_lt shell.2.2,high⟩
  apply species_column_partition clip
  intro n hn comp
  have row := Finset.mem_filter.mp (rough hn)
  have qp := Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le Nat.one_lt_two row.2.1))
  have qv := Nat.minFac_dvd n
  have zq : z < n.minFac := by
    by_contra! low
    exact row.2.2.2 n.minFac qp low qv
  have qs : n.minFac ≤ s := by
    have sq := (gate1_minFac_sq_le_of_composite row.2.1 comp).1
    have high := (clip n hn).2.1
    by_contra! big
    have step := Nat.mul_le_mul big big
    nlinarith
  have closed : n ∈ bp2ClosedOnSubset T z s := Finset.mem_filter.mpr ⟨hn,n.minFac,
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨zq,qs⟩,qp⟩,qv⟩
  obtain ⟨_,_,large,rp,product,_⟩ := (subset_bp2_zero_self_overlap_and_exact_owner_witness
    shell cube rough hA).1 n closed
  exact ⟨n.minFac,n/n.minFac,qp,rp,zq,qs.trans (Nat.le_of_lt large),product.symm⟩

/-- Exact counts from the two orientations. The early set consists entirely of composites
and the later columns are restricted to its complement. All primes in T are retained. -/
theorem rectangle_column_exact_partition {A s z l h wheel B : ℕ} {T : Finset ℕ} (hA : 0<A)
    (shell : SingleSquareShell s l h) (cube : h < (z+1)^3) (rough : T ⊆ bp1RoughSurvivors wheel z l h)
    (proper : 2*(s+B) ≤ s^2+1) : T.card = (primesOnSubset T).card +
      (T ∩ earlyAddresses s B).card + (factorColumns s z h (T \ earlyAddresses s B)).card := by
  classical
  have same : primesOnSubset (T \ earlyAddresses s B) = primesOnSubset T := by
    ext n
    constructor
    · intro hn
      obtain ⟨part,hp⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp part).1,hp⟩
    · intro hn
      obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht,fun h => early_address_composite proper h hp⟩,hp⟩
  have parts := rough_column_partition hA shell cube ((Finset.sdiff_subset (t:=earlyAddresses s B)).trans rough)
  rw [same] at parts
  have split := Finset.card_sdiff_add_card_inter T (earlyAddresses s B)
  linarith

/-- Outside the initial rectangles, each odd prime-factor column comes from a strictly
later FTDM frame, still at its exact address q*r in the current shell. -/
theorem column_after_initial_frames {A s B q r : ℕ} (hA : 0 < A)
    (qp : q.Prime) (rp : r.Prime) (oq : q%2=1) (orr : r%2=1) (order : q ≤ r)
    (lo : s^2 < q*r) (hi : q*r < (s+1)^2) (free : q*r ∉ earlyAddresses s B) :
    2*(s+B) < q+r ∧ q ∈ FlickerFTDMTransmission.frameWinners A (q+r) := by
  obtain ⟨_,_,sum,identity,_⟩ := WitnessPacking.odd_factor_coordinates oq orr order
  let t := (q+r)/2
  let u := (r-q)/2
  change t^2=q*r+u^2 at identity
  change 2*t=q+r at sum
  have big : s < t := by
    by_contra! le
    exact Nat.not_lt_of_ge (Nat.pow_le_pow_left le 2)
      (identity.symm ▸ lt_of_lt_of_le lo (Nat.le_add_right (q*r) (u^2)))
  constructor
  · by_contra! short
    apply free
    have hsub : s + (t - s) = t := Nat.add_sub_of_le (Nat.le_of_lt big)
    exact mem_earlyAddresses.mpr ⟨lo,hi,t-s,
      Finset.mem_Icc.mpr ⟨by linarith [Nat.succ_le_of_lt big],by linarith⟩,u,
      by rw [hsub]; exact identity.symm⟩
  · exact (ForwardBitmapStepping.mem_frameWinners hA).mpr
      ⟨⟨qp.two_le,(Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by linarith)⟩,qp,by simpa using rp⟩

/-- At a fixed late half-sum, the factor half-gaps are confined to a short physical band. -/
theorem late_frame_capacity {s B t : ℕ} {U : Finset ℕ} (late : s+B < t)
    (placed : ∀ u ∈ U, ∃ n, s^2<n ∧ n<(s+1)^2 ∧ n+u^2=t^2) :
    U.card ≤ 1 + 2*s/(2*(2*s*B+B^2).sqrt+1) := by
  apply WitnessPacking.square_coordinate_cap
  · intro u hu
    obtain ⟨n,_,hi,rel⟩ := placed u hu
    have step := Nat.pow_le_pow_left (Nat.succ_le_of_lt late) 2
    have low : 2*s*B+B^2 ≤ u^2 := by nlinarith
    simpa using Nat.sqrt_le_sqrt low
  · intro u hu v hv
    obtain ⟨n,nl,_,nu⟩ := placed u hu
    obtain ⟨a,_,ah,av⟩ := placed v hv
    nlinarith

/-- Many late products at distinct physical addresses force many distinct witnessed half-sums. -/
theorem distinct_frame_budget {s B : ℕ} {T : Finset ℕ} (center gap : ℕ → ℕ)
    (placed : ∀ n ∈ T, s^2<n ∧ n<(s+1)^2 ∧ n+(gap n)^2=(center n)^2)
    (late : ∀ n ∈ T, s+B<center n) :
    T.card ≤ (T.image center).card*(1 + 2*s/(2*(2*s*B+B^2).sqrt+1)) := by
  classical
  let span := 1 + 2*s/(2*(2*s*B+B^2).sqrt+1)
  have per (t : ℕ) (present : t ∈ T.image center) : (T.filter (fun n => center n=t)).card ≤ span := by
    let row := T.filter fun n => center n=t
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp present
    have inject : Set.InjOn gap (row : Set ℕ) := by
      intro x hx y hy same
      obtain ⟨xt,cx⟩ := Finset.mem_filter.mp hx
      obtain ⟨yt,cy⟩ := Finset.mem_filter.mp hy
      have one := (placed x xt).2.2
      have two := (placed y yt).2.2
      rw [cx,same] at one
      rw [cy] at two
      exact Nat.add_right_cancel (one.trans two.symm)
    change row.card ≤ span
    rw [← Finset.card_image_of_injOn inject]
    apply late_frame_capacity (late n hn)
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨xt,cx⟩ := Finset.mem_filter.mp hx
    obtain ⟨lo,hi,relation⟩ := placed x xt
    exact ⟨x,lo,hi,by rwa [cx] at relation⟩
  calc T.card = ∑ t ∈ T.image center, (T.filter (fun n => center n=t)).card :=
         Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem center hx)
       _ ≤ ∑ _ ∈ T.image center, span := Finset.sum_le_sum per
       _ = _ := by simp only [Finset.sum_const,smul_eq_mul,span]

/-- A surplus after charging the early rectangles and the remaining GPF columns produces
a prime. The two candidate banks are computed on different physical coordinates. -/
theorem prime_of_rectangle_and_column_budget {A s z l h wheel B : ℕ} {T : Finset ℕ}
    (hA : 0<A) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h)
    (room : halfGapLimit s B + (factorColumns s z h (T \ earlyAddresses s B)).card < T.card) :
    ∃ n ∈ T \ earlyAddresses s B, n.Prime := by
  have keep := remaining_population T s B
  have parts := rough_column_partition hA shell cube ((Finset.sdiff_subset (t:=earlyAddresses s B)).trans rough)
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0 < (primesOnSubset (T \ earlyAddresses s B)).card by linarith)
  exact ⟨n,(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2⟩

/-- Apply the two-coordinate deficit on the reflected complement of a known FTDM prime bank. -/
theorem goldbach_of_rectangle_and_column_budget {A E s z l h wheel B : ℕ} {C X : Finset ℕ}
    (hA : 0<A) (fit : ∀ F ∈ C, F ≤ E/2) (old : X ⊆ bank A C)
    (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : X.image (E-·) ⊆ bp1RoughSurvivors wheel z l h)
    (room : ((X.image (E-·)) ∩ earlyAddresses s B).card +
      (factorColumns s z h ((X.image (E-·)) \ earlyAddresses s B)).card <
      (X.image (E-·)).card) : ∃ x ∈ X, x ∈ FlickerFTDMTransmission.frameWinners A E := by
  let T := X.image (E-·)
  have parts := rough_column_partition hA shell cube ((Finset.sdiff_subset (t:=earlyAddresses s B)).trans rough)
  have split := Finset.card_sdiff_add_card_inter T (earlyAddresses s B)
  change (T \ _).card = (primesOnSubset (T \ _)).card + _ at parts
  change (T ∩ _).card + _ < T.card at room
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0 < (primesOnSubset (T \ earlyAddresses s B)).card by linarith)
  obtain ⟨part,hp⟩ := Finset.mem_filter.mp hn
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp part).1
  exact ⟨x,hx,(mem_return hA fit (old hx)).mpr hp⟩

/-- A reflected pair strictly inside shell 100000, on every positive FTDM width.
The Lucas witnesses check both prime endpoints independently of the numerical ledger. -/
theorem square_shell_100000_pair {A : ℕ} (hA : 0 < A) :
    10000002647 ∈ FlickerFTDMTransmission.frameWinners A 20000200000 ∧
    100000^2 < (10000002647 : ℕ) ∧ (10000197353 : ℕ) < (100000+1)^2 := by
  have left : Nat.Prime 10000002647 := by
    primality (cert := .witnesses [
      .lucas { root := 5, primeFactors := [2,6299,793777] },
      .lucas { root := 2, primeFactors := [2,47,67] },
      .lucas { root := 5, primeFactors := [2,3,23,719] }])
  have right : Nat.Prime 10000197353 := by
    primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2,89,163,199,433] }])
  refine ⟨(ForwardBitmapStepping.mem_frameWinners hA).mpr ⟨⟨by norm_num,by norm_num⟩,left,?_⟩,
    by norm_num,by norm_num⟩
  exact right

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShellFactorGeometry
