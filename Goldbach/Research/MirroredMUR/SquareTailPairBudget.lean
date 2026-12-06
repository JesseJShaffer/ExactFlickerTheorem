import Goldbach.Research.MirroredMUR.ShellClockPrediction

/-! Predict every loss after the one-square cutoff from a single earlier
native FTDM pair table. Count each earlier lower factor at most once per arm. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

def oddShellHead (S : ℕ) : Finset ℕ :=
  (Finset.Ioo (S^2) ((S+1)^2)).filter fun n =>
    n%2=1 ∧ scheduledHeadHits (shellSourceCutoff S) n = ∅

def earlierTailSources (width S : ℕ) : Finset ℕ :=
  (FlickerFTDMTransmission.frameWinners width (2*(S+1))).filter fun q =>
    shellSourceCutoff S < q ∧ q ≤ S ∧ q%2=1

def tailProduct (S q : ℕ) : ℕ := q*(2*(S+1)-q)

def earlierTailAddresses (width S : ℕ) : Finset ℕ :=
  (earlierTailSources width S).image (tailProduct S)

theorem canonical_cutoff_subcubic {S : ℕ} (large : 4 ≤ S) :
    (S+1)^2 ≤ (shellSourceCutoff S+1)^3 := by
  by_cases small : S < 9
  · have small_cube (n k : ℕ) (lo : 4 ≤ n) (hi : n < 9) (cap : k < 5)
        (sqr : k*k ≤ 2*n+3) : (n+1)^2 ≤ (n+1-k+1)^3 := by
      interval_cases n <;> interval_cases k <;> norm_num at *
    exact small_cube S _ large small (Nat.sqrt_lt.mpr (by linarith)) (Nat.sqrt_le _)
  let k := (2*S+3).sqrt
  have sqr : k*k ≤ 2*S+3 := Nat.sqrt_le _
  have hS9 : 9 ≤ S := Nat.le_of_not_lt small
  have twice : 2*k ≤ S+2 := by
    by_contra! off
    have hlow : S+3 ≤ 2*k := Nat.succ_le_of_lt off
    have lower := Nat.mul_le_mul hlow hlow
    have quad := Nat.mul_le_mul_right S hS9
    nlinarith only [lower, quad, sqr, large]
  have sum : shellSourceCutoff S+k=S+1 := by
    unfold shellSourceCutoff
    change S+1-k+k=S+1
    exact Nat.sub_add_cancel (by linarith)
  let z := shellSourceCutoff S+1
  have enough : 4 ≤ z := by dsimp [z]; linarith
  have half : S+1 ≤ 2*z := by dsimp [z]; linarith
  have sqBound := Nat.mul_le_mul half half
  have cubeBound := Nat.mul_le_mul_right (z*z) enough
  change (S+1)^2 ≤ z^3
  nlinarith only [sqBound,cubeBound]

private theorem tail_near {S q : ℕ} (large : 3 ≤ S) (above : shellSourceCutoff S < q)
    (top : q ≤ S) : (S-q)*((S-q)+2) < 2*q := by
  obtain ⟨band, cap⟩ := canonical_shell_band large
  let t := (2*S+3).sqrt-2
  change t*(t+4) < 2*S at band
  change shellSourceCutoff S = S-(t+1) at cap
  have small : S-q ≤ t := by
    have hq : S-(t+1)+1 ≤ q := Nat.succ_le_of_lt (cap ▸ above)
    have hS : S ≤ S-(t+1)+(t+1) := Nat.le_add_of_sub_le le_rfl
    exact Nat.sub_le_iff_le_add.mpr (by linarith)
  have mono := Nat.mul_le_mul small (Nat.add_le_add_right small 4)
  have center := Nat.sub_add_cancel top
  nlinarith only [mono, band, center]

/-- The lower factors from one earlier Goldbach target give exactly the
composite part of the scheduled head, for the entire physical square shell. -/
theorem earlier_tail_addresses_eq {width S : ℕ} (pos : 0 < width) (large : 4 ≤ S) :
    earlierTailAddresses width S = (oddShellHead S).filter (fun n => ¬n.Prime) := by
  classical
  have cube := canonical_cutoff_subcubic large
  have s3 : 3 ≤ S := by linarith
  ext n
  constructor
  · intro member
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨win, above, top, oq⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, pp, rp⟩ := (ForwardBitmapStepping.mem_frameWinners pos).mp win
    let j := S-q
    have center : q+j=S := Nat.add_sub_of_le top
    have near : j*(j+2)<2*q := tail_near s3 above top
    have rank := (only_first_shell_rise near).mpr rfl
    have eq : 2*(S+1)-q = q+2*j+2*1 := Nat.sub_eq_of_eq_add (by linarith)
    have clip := (shell_rise_iff_physical_clip q j 1).mp rank
    rw [center, ← eq] at clip
    have clear := (head_clear_product_iff_cofactor_prime pp above (by rw [eq]; linarith : q ≤ 2*(S+1)-q)
      (clip.2.trans_le cube)).mpr rp
    have parity : (2*(S+1)-q)%2=1 := by
      rw [eq, show q+2*j+2*1 = q+2*(j+1) by ring, Nat.add_mul_mod_self_left, oq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr clip,
      by rw [tailProduct, Nat.mul_mod, oq, parity],
      (scheduled_head_empty ..).mpr clear⟩, Nat.not_prime_mul pp.ne_one rp.ne_one⟩
  · intro member
    obtain ⟨hh, composite⟩ := Finset.mem_filter.mp member
    obtain ⟨clip, on, head⟩ := Finset.mem_filter.mp hh
    obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp clip
    obtain ⟨_, cap⟩ := canonical_shell_band s3
    let t := (2*S+3).sqrt-2
    change shellSourceCutoff S = S-(t+1) at cap
    obtain ⟨q,j,pp,oq,hit,center,small⟩ := missed_shell_owner s3 lo hi on composite (cap ▸ head)
    have above : shellSourceCutoff S < q := by
      rw [cap]
      by_cases h : t+1 ≤ S
      · linarith [Nat.sub_add_cancel h]
      · rw [Nat.sub_eq_zero_of_le (Nat.lt_of_not_ge h).le]
        exact pp.pos
    have top : q ≤ S := by linarith
    have near : j*(j+2) < 2*q := by
      simpa only [show S-q=j from Nat.sub_eq_of_eq_add (by linarith)] using tail_near s3 above top
    have sq : q*q ≤ n := by
      have le := Nat.mul_le_mul top top
      nlinarith only [lo, le]
    have pulse : onsetPulse q n=1 := by rw [onsetPulse_eq pp.pos, ite_eq_left ⟨sq,hit⟩]
    have q3 : 3 ≤ q := Nat.succ_le_of_lt (lt_of_le_of_ne pp.two_le fun h => by
      rw [← h, Nat.mod_self] at oq; exact Nat.zero_ne_one oq)
    have frame := (shell_owner_iff_earlier_frame pos pp q3 above
      (hi.trans_le cube)).mp ⟨center ▸ lo, center ▸ hi, (scheduled_head_empty ..).mp head, pulse⟩
    obtain ⟨h, rank, win, _, address⟩ := frame
    obtain rfl := (only_first_shell_rise near).mp rank
    rw [← center] at win
    refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨win,above,top,oq⟩, ?_⟩
    rw [address,tailProduct,show 2*(S+1)-q=q+2*j+2*1 from Nat.sub_eq_of_eq_add (by linarith)]

/-- Below the midpoint the product fixes the lower factor uniquely,
including a query at a position outside the list of actual sources. -/
theorem tail_product_injective {S q r : ℕ} (left : q ≤ S) (right : r ≤ S)
    (eq : tailProduct S q = tailProduct S r) : q = r := by
  have factor (x : ℕ) (h : x ≤ S) : tailProduct S x+(S+1-x)^2=(S+1)^2 := by
    have one := Nat.sub_add_cancel (by linarith : x ≤ S+1)
    have two := Nat.sub_add_cancel (by linarith : x ≤ 2*(S+1))
    unfold tailProduct
    nlinarith [congrArg (x*·) two, congrArg (·^2) one]
  have equal : (S+1-q)^2=(S+1-r)^2 := by linarith [factor q left, factor r right]
  have roots := congrArg Nat.sqrt equal
  simp only [Nat.sqrt_eq'] at roots
  linarith [Nat.sub_add_cancel (show q ≤ S+1 by linarith),
    Nat.sub_add_cancel (show r ≤ S+1 by linarith)]

theorem earlier_tail_card (width S : ℕ) :
    (earlierTailAddresses width S).card = (earlierTailSources width S).card := by
  apply Finset.card_image_of_injOn
  intro q hq r hr eq
  exact tail_product_injective (Finset.mem_filter.mp hq).2.2.1 (Finset.mem_filter.mp hr).2.2.1 eq

/-- A single earlier pair count pays the entire shell tail, exactly. -/
theorem shell_head_balance {width S : ℕ} (pos : 0 < width) (large : 4 ≤ S) :
    (shortShellForecast S).card+(earlierTailSources width S).card = (oddShellHead S).card := by
  rw [← earlier_tail_card, earlier_tail_addresses_eq pos large]
  have allPrimes : (oddShellHead S).filter Nat.Prime = shortShellForecast S := by
    rw [short_shell_forecast_eq_primes (by linarith)]
    ext n
    simp only [oddShellHead, Finset.mem_filter]
    constructor
    · rintro ⟨⟨clip,_⟩, pp⟩
      exact ⟨clip,pp⟩
    · rintro ⟨clip,pp⟩
      have lo := (Finset.mem_Ioo.mp clip).1
      exact ⟨⟨clip, pp.eq_two_or_odd.resolve_left (by nlinarith),
        (scheduled_head_empty ..).mpr (prime_clears_head pp _)⟩,pp⟩
  rw [← allPrimes, Finset.card_filter_add_card_filter_not]

/-- The deficit between the earlier two-arm count and the current one-arm
head has to be strictly positive at every shell for Legendre. -/
theorem legendre_iff_earlier_head_excess {width : ℕ} (pos : 0 < width) :
    LegendreClosure.LegendreSingleSquareShellCapstone.LegendreConjectureTarget ↔
      ∀ S ≥ 4, (earlierTailSources width S).card < (oddShellHead S).card := by
  rw [legendre_iff_short_forecast_nonempty]
  constructor
  · intro leg S large
    have existsPrime := Finset.card_pos.mpr (leg S (by linarith))
    have balance := shell_head_balance pos large
    linarith
  · intro room S large
    by_cases four : 4 ≤ S
    · apply Finset.card_pos.mp
      have strict := room S four
      have balance := shell_head_balance pos four
      linarith
    · obtain rfl : S = 3 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge four)) large
      rw [short_shell_forecast_eq_primes le_rfl]
      exact ⟨11, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by norm_num,by norm_num⟩,by norm_num⟩⟩

def pairedShellHead (E L U : ℕ) (C : Finset ℕ) : Finset ℕ :=
  C.filter fun a => a ∈ oddShellHead L ∧ E-a ∈ oddShellHead U

/-- On an arbitrary clipped head the two earlier product lists determine
the winners row by row, retaining a double strike at its physical address. -/
theorem folded_tail_forecast {E L U width : ℕ} (pos : 0 < width) (l4 : 4 ≤ L) (u4 : 4 ≤ U)
    (C : Finset ℕ) (oriented : ∀ a ∈ C, 2 ≤ a ∧ a ≤ E/2) :
    let D := pairedShellHead E L U C
    let low := D ∩ earlierTailAddresses width L
    let high := D.filter (fun a => E-a ∈ earlierTailAddresses width U)
    D \ (low ∪ high) = D ∩ FlickerFTDMTransmission.frameWinners width E := by
  classical
  intro D low high
  ext a
  simp only [low, high, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
    earlier_tail_addresses_eq pos l4, earlier_tail_addresses_eq pos u4, ForwardBitmapStepping.mem_frameWinners pos]
  by_cases mem : a ∈ D
  · obtain ⟨ca,left,right⟩ := Finset.mem_filter.mp mem
    have ok := oriented a ca
    simp only [mem,left,right,ok,true_and,not_or,not_not]
  · simp [mem]

/-- Exact two-arm mass balance with positive overlap credit. All debits are
products from the earlier pair tables and can be predicted before this fold. -/
theorem folded_tail_balance {E L U width : ℕ} (pos : 0 < width) (l4 : 4 ≤ L) (u4 : 4 ≤ U)
    (C : Finset ℕ) (oriented : ∀ a ∈ C, 2 ≤ a ∧ a ≤ E/2) :
    let D := pairedShellHead E L U C
    let low := D ∩ earlierTailAddresses width L
    let high := D.filter (fun a => E-a ∈ earlierTailAddresses width U)
    (D ∩ FlickerFTDMTransmission.frameWinners width E).card+low.card+high.card =
      D.card+(low ∩ high).card := by
  classical
  intro D low high
  have sub : low ∪ high ⊆ D := Finset.union_subset
    (fun _ ha => (Finset.mem_inter.mp ha).1) (Finset.filter_subset _ D)
  have total := Finset.card_sdiff_add_card_eq_card sub
  have overlap := Finset.card_union_add_card_inter low high
  have forecast : D \ (low ∪ high) = D ∩ FlickerFTDMTransmission.frameWinners width E :=
    folded_tail_forecast pos l4 u4 C oriented
  rw [forecast] at total
  linarith

/-- Any clipped head population in excess of the two earlier native pair
counts forces that many winners at the prescribed target. -/
theorem paired_earlier_budget {E L U width : ℕ} (pos : 0 < width) (l4 : 4 ≤ L) (u4 : 4 ≤ U)
    (C : Finset ℕ) (oriented : ∀ a ∈ C, 2 ≤ a ∧ a ≤ E/2) :
    (pairedShellHead E L U C).card ≤ (C ∩ FlickerFTDMTransmission.frameWinners width E).card +
      (earlierTailSources width L).card + (earlierTailSources width U).card := by
  classical
  let winners := C ∩ FlickerFTDMTransmission.frameWinners width E
  let lower := earlierTailAddresses width L
  let upper := (earlierTailAddresses width U).image (E-·)
  have cover : pairedShellHead E L U C ⊆ (winners ∪ lower) ∪ upper := by
    intro a ha
    obtain ⟨ca,hl,hu⟩ := Finset.mem_filter.mp ha
    have legal := oriented a ca
    by_cases lp : a.Prime
    · by_cases up : (E-a).Prime
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨ca,(ForwardBitmapStepping.mem_frameWinners pos).mpr ⟨legal,lp,up⟩⟩))
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨E-a, (earlier_tail_addresses_eq pos u4).symm ▸
          Finset.mem_filter.mpr ⟨hu,up⟩, Nat.sub_sub_self (legal.2.trans (Nat.div_le_self E 2))⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      change a ∈ earlierTailAddresses width L
      rw [earlier_tail_addresses_eq pos l4]
      exact Finset.mem_filter.mpr ⟨hl,lp⟩
  have charge := Finset.card_le_card cover
  have union1 := Finset.card_union_le winners lower
  have union2 := Finset.card_union_le (winners ∪ lower) upper
  have ucard : upper.card ≤ (earlierTailSources width U).card :=
    Finset.card_image_le.trans_eq (earlier_tail_card ..)
  have lcard : lower.card = (earlierTailSources width L).card := earlier_tail_card ..
  change _ ≤ winners.card+_+_
  linarith

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
