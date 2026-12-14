import Goldbach.Research.PairedContinuation.LegendreShellReturns

/-! Exact exclusion of earlier semiprime frames on one rail of each open square shell. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn

open LegendreClosure.LegendreSingleSquareShellCapstone

/-- One rail whose first possible offset is at least four. -/
def shellVoidRail (s : ℕ) : ℕ := if s % 6 < 3 then 11 else 5

def firstVoidOffset (s : ℕ) : ℕ := 6 - s % 3

/-- The product rail of two odd factors prime to 3 is determined by their half-sum. -/
def cofactorProductRail (t : ℕ) : ℕ :=
  if t % 6 = 0 then 11 else if t % 6 = 3 then 5 else if t % 2 = 0 then 7 else 1

theorem product_rail_of_even_frame {q r t : ℕ} (oq : q % 2 = 1) (orr : r % 2 = 1)
    (uq : q % 3 ≠ 0) (ur : r % 3 ≠ 0) (frame : q+r=2*t) :
    (q*r)%12 = cofactorProductRail t := by
  have units {x : ℕ} (o : x%2=1) (u : x%3≠0) :
      x%12=1 ∨ x%12=5 ∨ x%12=7 ∨ x%12=11 := by
    have hlt : x % 12 < 12 := Nat.mod_lt x (by norm_num)
    have h2 : (x % 12) % 2 = 1 := (Nat.mod_mod_of_dvd x (show 2 ∣ 12 from ⟨6, rfl⟩)).trans o
    have h3 : (x % 12) % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd x (show 3 ∣ 12 from ⟨4, rfl⟩)]
    match hr : x % 12 with
    | 1 => exact Or.inl rfl
    | 5 => exact Or.inr (Or.inl rfl)
    | 7 => exact Or.inr (Or.inr (Or.inl rfl))
    | 11 => exact Or.inr (Or.inr (Or.inr rfl))
    | 0 | 2 | 4 | 6 | 8 | 10 => rw [hr] at h2; norm_num at h2
    | 3 | 9 => rw [hr] at h3; exact absurd rfl h3
    | n + 12 => exact False.elim (by rw [hr] at hlt; linarith)
  have ht : t % 6 = ((q % 12 + r % 12) % 12) / 2 := by
    rw [← Nat.add_mod, frame,
      show (2 * t) % 12 = 2 * (t % 6) from Nat.mul_mod_mul_left 2 t 6,
      Nat.mul_div_cancel_left (t % 6) Nat.zero_lt_two]
  have reduce : cofactorProductRail t = cofactorProductRail (t % 6) := by
    unfold cofactorProductRail
    rw [Nat.mod_mod, Nat.mod_mod_of_dvd t (show 2 ∣ 6 from ⟨3, rfl⟩)]
  rw [Nat.mul_mod, reduce, ht]
  rcases units oq uq with h|h|h|h <;> rcases units orr ur with g|g|g|g <;>
    rw [h, g] <;> rfl

/-- On the selected rail exactly one residue class of positive offsets can strike. -/
theorem selected_rail_iff_offset {s m : ℕ} (hm : 0 < m) :
    cofactorProductRail (s+m) = shellVoidRail s ↔
      ∃ k : ℕ, m = firstVoidOffset s + 6*k := by
  have reduce (t : ℕ) : cofactorProductRail t = cofactorProductRail (t % 6) := by
    unfold cofactorProductRail
    rw [Nat.mod_mod, Nat.mod_mod_of_dvd t (show 2 ∣ 6 from ⟨3, rfl⟩)]
  have mod6 (n : ℕ) :
      n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by
    have hlt : n % 6 < 6 := Nat.mod_lt n (by norm_num)
    match hr : n % 6 with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | k + 6 => exact False.elim (by rw [hr] at hlt; linarith)
  have hmod : cofactorProductRail (s+m) = shellVoidRail s ↔
      m % 6 = firstVoidOffset s % 6 := by
    rw [reduce (s + m), Nat.add_mod]
    unfold shellVoidRail firstVoidOffset
    rw [← Nat.mod_mod_of_dvd s (show 3 ∣ 6 from ⟨2, rfl⟩)]
    rcases mod6 s with hs | hs | hs | hs | hs | hs <;>
      rcases mod6 m with hm6 | hm6 | hm6 | hm6 | hm6 | hm6 <;>
      rw [hs, hm6] <;> simp [cofactorProductRail]
  rw [hmod]
  constructor
  · intro hit
    have hdiv := Nat.div_add_mod m 6
    have hs3_lt : s % 3 < 3 := Nat.mod_lt s (by norm_num)
    match hr : s % 3 with
    | 0 =>
      have hfo : firstVoidOffset s = 6 := by simp [firstVoidOffset, hr]
      rw [hfo] at hit ⊢
      norm_num at hit
      have hq : 1 ≤ m / 6 := by
        by_contra! h0
        have : m / 6 = 0 := Nat.lt_one_iff.mp h0
        linarith
      refine ⟨m / 6 - 1, ?_⟩
      have hsub := Nat.sub_add_cancel hq
      linarith
    | 1 =>
      have hfo : firstVoidOffset s = 5 := by simp [firstVoidOffset, hr]
      rw [hfo] at hit ⊢
      norm_num at hit
      exact ⟨m / 6, by linarith⟩
    | 2 =>
      have hfo : firstVoidOffset s = 4 := by simp [firstVoidOffset, hr]
      rw [hfo] at hit ⊢
      norm_num at hit
      exact ⟨m / 6, by linarith⟩
    | k + 3 => exact False.elim (by rw [hr] at hs3_lt; linarith)
  · rintro ⟨k, rfl⟩
    exact Nat.add_mul_mod_self_left (firstVoidOffset s) 6 k

/-- Every FTDM owner on the selected rail has an admitted offset and retains its physical
address and both quotient bounds. Multiples of 3 cannot land on the selected rail. -/
theorem selected_earlier_owner {A s q n : ℕ} (qs : q ≤ s)
    (onRail : n%12 = shellVoidRail s) (hit : n ∈ earlierOwnerPositions A s q) :
    ∃ m k : ℕ, m=firstVoidOffset s+6*k ∧
      (s-q)^2 < 2*q*m ∧ 2*q*m ≤ (s-q)^2+2*s ∧
      q ∈ FlickerFTDMTransmission.frameWinners A (2*(s+m)) ∧ n=q*(q+2*(s-q)+2*m) := by
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨clip,bitmap⟩ := Finset.mem_filter.mp hm
  have range := Finset.mem_Icc.mp clip
  have mpos : 0 < m := (Nat.zero_lt_succ _).trans_le range.1
  let r := q+2*(s-q)+2*m
  change (q*r)%12 = shellVoidRail s at onRail
  have coprime : (q*r)%2=1 ∧ (q*r)%3≠0 := by
    rw [← Nat.mod_mod_of_dvd (q*r) (show 2 ∣ 12 from ⟨6, rfl⟩),
        ← Nat.mod_mod_of_dvd (q*r) (show 3 ∣ 12 from ⟨4, rfl⟩)]
    unfold shellVoidRail at onRail
    split at onRail <;> rw [onRail] <;> exact ⟨by norm_num, by norm_num⟩
  have odd (x y : ℕ) (h : (x*y)%2=1) : x%2=1 := by
    by_contra! h'
    have zero : x%2=0 := (Nat.mod_two_eq_zero_or_one x).resolve_right h'
    simp [Nat.mul_mod,zero] at h
  have unit (x y : ℕ) (h : (x*y)%3≠0) : x%3≠0 := by
    intro d
    exact h (by rw [Nat.mul_mod,d]; simp)
  have oq := odd q r coprime.1
  have hqs : q+(s-q)=s := Nat.add_sub_of_le qs
  have dec := product_rail_of_even_frame oq (odd r q (Nat.mul_comm q r ▸ coprime.1))
    (unit q r coprime.2) (unit r q (Nat.mul_comm q r ▸ coprime.2))
    (show q+r=2*(s+m) by dsimp [r]; linarith)
  obtain ⟨k,hk⟩ := (selected_rail_iff_offset mpos).mp (dec.symm.trans onRail)
  have qpos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by rw [hq0] at oq; norm_num at oq
  have bound := (cofactor_first_last_offsets (j := s-q) qpos).mpr
    (show (s-q)^2/(2*q)+1 ≤ m ∧ m ≤ ((s-q)^2+2*(q+(s-q)))/(2*q) by
      rw [hqs]; exact range)
  exact ⟨m,k,hk,bound.1,by simpa only [hqs] using bound.2,bitmap,rfl⟩

/-- A source that reaches this rail must lie far enough below the shell index. -/
theorem selected_owner_cutoff {A s q n : ℕ} (qs : q ≤ s)
    (onRail : n%12 = shellVoidRail s) (hit : n ∈ earlierOwnerPositions A s q) :
    2*q*firstVoidOffset s ≤ (s-q)^2+2*s := by
  obtain ⟨m,k,h,_,upper,_,_⟩ := selected_earlier_owner qs onRail hit
  exact (Nat.mul_le_mul_left (2*q) (show firstVoidOffset s ≤ m by rw [h]; exact Nat.le_add_right _ _)).trans upper

/-- A source with 6q ≥ s has at most one physical strike on the selected rail. -/
theorem selected_owner_unique {A s q x y : ℕ} (qs : q ≤ s) (large : s ≤ 6*q)
    (rx : x%12 = shellVoidRail s) (ry : y%12 = shellVoidRail s)
    (hx : x ∈ earlierOwnerPositions A s q) (hy : y ∈ earlierOwnerPositions A s q) : x=y := by
  obtain ⟨m,i,mi,ml,mh,_,xe⟩ := selected_earlier_owner qs rx hx
  obtain ⟨v,j,vj,vl,vh,_,ye⟩ := selected_earlier_owner qs ry hy
  have eqn : m=v := by
    rcases lt_trichotomy i j with h|h|h
    · have scaled := Nat.mul_le_mul_left (2*q) (show m+6 ≤ v by linarith [Nat.succ_le_of_lt h])
      nlinarith
    · rw [mi,vj,h]
    · have scaled := Nat.mul_le_mul_left (2*q) (show v+6 ≤ m by linarith [Nat.succ_le_of_lt h])
      nlinarith
  simp only [xe,ye,eqn]

/-- The native Stage 11 strict-count receiver can omit all sources beyond the rail cutoff. -/
theorem prime_of_selected_void_budget {A s z l h wheel : ℕ} {T : Finset ℕ}
    (hA : 0 < A) (hz : 2 ≤ z) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h) (rail : ∀ n ∈ T, n%12 = shellVoidRail s)
    (room : (∑ q ∈ (bp2Primes z s).filter (fun q => 2*q*firstVoidOffset s ≤ (s-q)^2+2*s),
      (T ∩ earlierOwnerPositions A s q).card) < T.card) : ∃ n ∈ T, n.Prime := by
  classical
  apply shell_prime_of_earlier_frames hA hz shell cube rough
  rw [Finset.sum_filter] at room
  convert room using 1
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs with cut
  · rfl
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨ht,hit⟩ := Finset.mem_inter.mp hn
    have qs := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    exact cut (selected_owner_cutoff qs (rail n ht) hit)

/-- Quotient slots surviving small proper divisors of the cofactor, before looking at its
primality or testing its target address. The square root of the whole shell is not needed here. -/
def cofactorVoidOffsets (s q v : ℕ) : Finset ℕ :=
  let j := s-q
  (Finset.Icc (j^2/(2*q)+1) ((j^2+2*s)/(2*q))).filter fun m =>
    m%6 = firstVoidOffset s%6 ∧
    ∀ d ∈ Finset.Icc 2 v, d < q+2*j+2*m → ¬d ∣ q+2*j+2*m

/-- An upper bound using only raw cofactor slots and a freely chosen proper-divisor horizon. -/
theorem prime_of_cofactor_void_budget {A s z l h wheel : ℕ} {level : ℕ → ℕ} {T : Finset ℕ}
    (hA : 0 < A) (hz : 2 ≤ z) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h) (rail : ∀ n ∈ T, n%12 = shellVoidRail s)
    (room : (∑ q ∈ (bp2Primes z s).filter (fun q => 2*q*firstVoidOffset s ≤ (s-q)^2+2*s),
      (cofactorVoidOffsets s q (level q)).card) < T.card) : ∃ n ∈ T, n.Prime := by
  classical
  apply prime_of_selected_void_budget hA hz shell cube rough rail
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) room
  intro q hq
  obtain ⟨qi,qp⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
  have qs := (Finset.mem_Ioc.mp qi).2
  have sub : T ∩ earlierOwnerPositions A s q ⊆
      (cofactorVoidOffsets s q (level q)).image (fun m => q*(q+2*(s-q)+2*m)) := by
    intro n hn
    obtain ⟨ht,hit⟩ := Finset.mem_inter.mp hn
    obtain ⟨m,k,hk,low,high,bitmap,address⟩ := selected_earlier_owner qs (rail n ht) hit
    have hqs : q+(s-q)=s := Nat.add_sub_of_le qs
    have bounds := (cofactor_first_last_offsets (j := s-q) qp.pos).mp
      ⟨low,by simpa only [hqs] using high⟩
    rw [hqs] at bounds
    have rp := ((ForwardBitmapStepping.mem_frameWinners hA).mp bitmap).2.2
    rw [show 2*(s+m)-q=q+2*(s-q)+2*m from Nat.sub_eq_of_eq_add (by linarith)] at rp
    refine Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr bounds,by rw [hk,Nat.add_mul_mod_self_left],?_⟩,address.symm⟩
    intro d hd lt div
    have ge := (Finset.mem_Icc.mp hd).1
    rcases rp.eq_one_or_self_of_dvd d div with h|h <;> linarith
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- The full positive surplus lower-bounds the prime population, even when the cofactor
screen is too shallow to determine every individual owner. -/
theorem cofactor_void_population_bound {A s z l h wheel : ℕ} {level : ℕ → ℕ} {T : Finset ℕ}
    (hA : 0 < A) (hz : 2 ≤ z) (shell : SingleSquareShell s l h) (cube : h < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors wheel z l h) (rail : ∀ n ∈ T, n%12 = shellVoidRail s) :
    T.card ≤ (primesOnSubset T).card +
      ∑ q ∈ (bp2Primes z s).filter (fun q => 2*q*firstVoidOffset s ≤ (s-q)^2+2*s),
        (cofactorVoidOffsets s q (level q)).card := by
  classical
  let C := T.filter (fun n => ¬n.Prime)
  have sub : C ⊆ T := Finset.filter_subset ..
  have budget : C.card ≤ ∑ q ∈ (bp2Primes z s).filter
      (fun q => 2*q*firstVoidOffset s ≤ (s-q)^2+2*s), (cofactorVoidOffsets s q (level q)).card := by
    by_contra! excess
    obtain ⟨n,hn,hp⟩ := prime_of_cofactor_void_budget hA hz shell cube (sub.trans rough)
      (fun n hn => rail n (sub hn)) excess
    exact (Finset.mem_filter.mp hn).2 hp
  have split : (primesOnSubset T).card+C.card = T.card := T.card_filter_add_card_filter_not Nat.Prime
  rw [← split]
  exact Nat.add_le_add_left budget _

/-- On row q the cofactor screen is complete by the square root of the physical quotient. -/
theorem cofactor_void_at_quotient_sqrt {q r H : ℕ} (qpos : 0 < q) (r2 : 2 ≤ r)
    (physical : q*r ≤ H) :
    (∀ d ∈ Finset.Icc 2 (H/q).sqrt, d < r → ¬d ∣ r) ↔ r.Prime := by
  constructor
  · intro clear
    by_contra composite
    have bound : r ≤ H/q := (Nat.le_div_iff_mul_le qpos).mpr (by rwa [Nat.mul_comm])
    have dp := Nat.minFac_prime (show r ≠ 1 from fun h1 => by linarith)
    have cut := (gate1_minFac_sq_le_of_composite r2 composite).2.trans (Nat.sqrt_le_sqrt bound)
    have div := Nat.minFac_dvd r
    have lt : r.minFac < r := lt_of_le_of_ne (Nat.le_of_dvd (by linarith) div)
      (fun e => composite (e ▸ dp))
    exact clear r.minFac (Finset.mem_Icc.mpr ⟨dp.two_le,cut⟩) lt div
  · intro rp d hd lt div
    have d2 := (Finset.mem_Icc.mp hd).1
    rcases rp.eq_one_or_self_of_dvd d div with h|h <;> linarith

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessReturn
