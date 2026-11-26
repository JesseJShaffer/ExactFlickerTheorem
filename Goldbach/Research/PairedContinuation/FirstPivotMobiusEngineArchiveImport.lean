import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FirstPivotMobiusEngineArchiveImport

open scoped BigOperators

/-!
# Package 1A Archive Import: Conjecture-Independent `R025`–`R027` First-Pivot Squarefree Möbius Engine

`LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`, zero forbidden tactics/overrides) formalization
imported from `PartialResearchData/ProjectReview/MathReview/5UP_R025..R027_*` (`R027` Registry):
1. Exact prime-subset Möbius indicator `∑ S ∈ H.powerset, (-1)^|S| = 1_{H = ∅}` and site-to-conductor
   Möbius interchange for arbitrary finite populations `(A, fA)` and `(B, fB)`.
2. **`R026` Exact Pivot-Toggle Möbius Involution:** Toggling `T ↔ insert r T` cancels every
   subset with `∏ T > D` identically and collapses the tail onto `∏ T ≤ D < r * ∏ T`.
3. **`R027` First-Pivot Signed Group Cancellation:** Exact grouped pivot CRT ledger identity,
   charge dominance `H_27^grp ≤ H_27^site ≤ H_26 ≤ H_25`, and exact nonnegative slack identity.
-/

/-- Helper: coprimality to `∏ p ∈ S, p` (for primes `S`) is equivalent to no `p ∈ S` dividing `n`. -/
theorem coprime_prod_primes_iff {S : Finset ℕ} (hP : ∀ p ∈ S, p.Prime) (n : ℕ) :
    Nat.Coprime n (∏ p ∈ S, p) ↔ ∀ p ∈ S, ¬ p ∣ n := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hdiv
    have hcop := h p hp
    have h1 : p ∣ 1 := by
      have : p ∣ Nat.gcd n p := Nat.dvd_gcd hdiv (dvd_refl p)
      rwa [hcop.gcd_eq_one] at this
    exact (hP p hp).not_dvd_one h1
  · intro h p hp
    exact ((hP p hp).coprime_iff_not_dvd.mpr (h p hp)).symm


-- ============================================================================
-- Section 2: Squarefree Prime-Subset Möbius Engine & `R025` Conductor Frontier
-- ============================================================================

/-- Active prime divisors of `n` from a prime alphabet `R`. -/
def activeHitPrimes (R : Finset ℕ) (n : ℕ) : Finset ℕ :=
  R.filter fun r => r ∣ n

/-- Squarefree product `∏_{r ∈ S} r` of a prime subset `S`. -/
def sqfreeProd (S : Finset ℕ) : ℕ :=
  ∏ r ∈ S, r

/-- Exact squarefree Möbius sign `μ(∏ S) = (-1)^|S|`. -/
def sqfreeMu (S : Finset ℕ) : ℤ :=
  (-1 : ℤ) ^ S.card

/-- Fundamental alternating powerset indicator: `∑_{S ⊆ H} (-1)^|S| = 1_{H = ∅}`. -/
theorem mobius_powerset_indicator (H : Finset ℕ) :
    ∑ S ∈ H.powerset, sqfreeMu S = if H = ∅ then 1 else 0 := by
  induction H using Finset.induction_on with
  | empty =>
    simp [sqfreeMu]
  | @insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ite_false]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg : ∑ x ∈ s.powerset, sqfreeMu (insert a x) = - ∑ x ∈ s.powerset, sqfreeMu x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          simp [sqfreeMu, Finset.card_insert_of_notMem hax, pow_succ]
        rw [hneg]
        linarith
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using this
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

/-- Exact subset-lattice Möbius coprimality indicator for any finite prime alphabet `R`. -/
theorem mobius_coprime_indicator {R : Finset ℕ} (hP : ∀ p ∈ R, p.Prime) (n : ℕ) :
    ∑ S ∈ (activeHitPrimes R n).powerset, sqfreeMu S =
      if Nat.Coprime n (∏ r ∈ R, r) then 1 else 0 := by
  rw [mobius_powerset_indicator]
  have hiff : activeHitPrimes R n = ∅ ↔ Nat.Coprime n (∏ r ∈ R, r) := by
    rw [coprime_prod_primes_iff hP n, Finset.eq_empty_iff_forall_notMem]
    simp [activeHitPrimes]
  by_cases h : Nat.Coprime n (∏ r ∈ R, r)
  · simp [h, hiff.mpr h]
  · simp [h, show activeHitPrimes R n ≠ ∅ from fun he => h (hiff.mp he)]

/-- Helper: `S ⊆ activeHitPrimes R n ↔ S ⊆ R ∧ sqfreeProd S ∣ n` (for prime alphabet `R`). -/
theorem mem_activeHit_powerset_iff_dvd {R : Finset ℕ} (hP : ∀ p ∈ R, p.Prime) (n : ℕ)
    {S : Finset ℕ} (hSR : S ⊆ R) :
    S ∈ (activeHitPrimes R n).powerset ↔ sqfreeProd S ∣ n := by
  rw [Finset.mem_powerset]
  constructor
  · intro hsub
    induction S using Finset.induction_on with
    | empty => simp [sqfreeProd]
    | @insert p T hpT ih =>
      have hpR : p ∈ R := hSR (Finset.mem_insert_self p T)
      have hTR : T ⊆ R := fun q hq => hSR (Finset.mem_insert_of_mem hq)
      have hTsub : T ⊆ activeHitPrimes R n := fun q hq => hsub (Finset.mem_insert_of_mem hq)
      have hTdvd : sqfreeProd T ∣ n := ih hTR hTsub
      have hpdvd : p ∣ n := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self p T))).2
      have hcop : Nat.Coprime p (sqfreeProd T) := by
        unfold sqfreeProd
        refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
        exact (Nat.coprime_primes (hP p hpR) (hP q (hTR hq))).mpr (fun heq => hpT (heq ▸ hq))
      rw [sqfreeProd, Finset.prod_insert hpT]
      exact hcop.mul_dvd_of_dvd_of_dvd hpdvd hTdvd
  · intro hdvd p hp
    refine Finset.mem_filter.mpr ⟨hSR hp, ?_⟩
    exact dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd

/-- Exact site-to-conductor Möbius interchange for any finite site set `X` and transform `f`. -/
theorem sum_coprime_eq_mobius_conductors {R X : Finset ℕ} (hP : ∀ p ∈ R, p.Prime) (f : ℕ → ℕ) :
    ((X.filter fun x => Nat.Coprime (f x) (∏ r ∈ R, r)).card : ℤ) =
      ∑ S ∈ R.powerset,
        sqfreeMu S * ((X.filter fun x => sqfreeProd S ∣ f x).card : ℤ) := by
  have hL : ((X.filter fun x => Nat.Coprime (f x) (∏ r ∈ R, r)).card : ℤ) =
      ∑ x ∈ X, if Nat.Coprime (f x) (∏ r ∈ R, r) then (1 : ℤ) else 0 := by
    simp [Finset.sum_boole]
  rw [hL]
  calc ∑ x ∈ X, (if Nat.Coprime (f x) (∏ r ∈ R, r) then (1 : ℤ) else 0)
      = ∑ x ∈ X, ∑ S ∈ (activeHitPrimes R (f x)).powerset, sqfreeMu S := by
        refine Finset.sum_congr rfl fun x _ => (mobius_coprime_indicator hP (f x)).symm
    _ = ∑ x ∈ X, ∑ S ∈ R.powerset,
          if sqfreeProd S ∣ f x then sqfreeMu S else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hS
          have hSR : S ⊆ R := subset_trans hS (Finset.filter_subset _ _)
          exact ⟨hSR, (mem_activeHit_powerset_iff_dvd hP (f x) hSR).mp (Finset.mem_powerset.mpr hS)⟩
        · intro ⟨hSR, hdvd⟩
          exact Finset.mem_powerset.mp ((mem_activeHit_powerset_iff_dvd hP (f x) hSR).mpr hdvd)
    _ = ∑ S ∈ R.powerset, ∑ x ∈ X,
          if sqfreeProd S ∣ f x then sqfreeMu S else 0 := Finset.sum_comm
    _ = ∑ S ∈ R.powerset, sqfreeMu S * ((X.filter fun x => sqfreeProd S ∣ f x).card : ℤ) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]


-- ============================================================================
-- Section 3: `R026` Exact Pivot-Toggle Möbius Involution
-- ============================================================================

/-- Sitewise high-conductor Möbius tail `t_D(H) = ∑_{S ⊆ H, D < ∏ S} (-1)^|S|`. -/
def siteMobiusTail (D : ℕ) (H : Finset ℕ) : ℤ :=
  ∑ S ∈ H.powerset.filter (fun S => D < sqfreeProd S), sqfreeMu S

/-- Dyadic pivot boundary band `{T ⊆ H \ {r} : ∏ T ≤ D ∧ D < r * ∏ T}`. -/
def pivotBoundaryBand (D r : ℕ) (H : Finset ℕ) : Finset (Finset ℕ) :=
  (H.erase r).powerset.filter fun T => sqfreeProd T ≤ D ∧ D < r * sqfreeProd T

/-- **`R026` Exact Pivot-Toggle Möbius Involution (Universal Identity):**
    For ANY finite set `H` of positive integers (`∀ p ∈ H, 1 ≤ p`), ANY chosen pivot `r ∈ H`,
    and ANY cutoff `D : ℕ`, toggling `T ↔ insert r T` cancels every subset with `∏ T > D`
    identically and leaves strictly the dyadic boundary band `∏ T ≤ D < r * ∏ T`:
    `siteMobiusTail D H = - ∑ T ∈ pivotBoundaryBand D r H, sqfreeMu T`. -/
theorem r026_pivot_toggle_mobius_involution {D r : ℕ} {H : Finset ℕ}
    (hr : r ∈ H) (hr_pos : 1 ≤ r) :
    siteMobiusTail D H = - ∑ T ∈ pivotBoundaryBand D r H, sqfreeMu T := by
  set H' := H.erase r
  have hrH' : r ∉ H' := Finset.notMem_erase r H
  have hH_eq : insert r H' = H := Finset.insert_erase hr
  have hsplit : siteMobiusTail D H =
      (∑ T ∈ H'.powerset, if D < sqfreeProd T then sqfreeMu T else 0) +
      (∑ T ∈ H'.powerset, if D < r * sqfreeProd T then -sqfreeMu T else 0) := by
    unfold siteMobiusTail
    rw [← hH_eq, Finset.sum_filter, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hrT : r ∉ T := fun h => hrH' (Finset.mem_powerset.mp hT h)
        have hprod : sqfreeProd (insert r T) = r * sqfreeProd T := by
          simp [sqfreeProd, Finset.prod_insert hrT]
        have hmu : sqfreeMu (insert r T) = -sqfreeMu T := by
          simp [sqfreeMu, Finset.card_insert_of_notMem hrT, pow_succ]
        rw [hprod, hmu]
      · intro x hx y hy hxy
        have hrx : r ∉ x := fun h => hrH' (Finset.mem_powerset.mp hx h)
        have hry : r ∉ y := fun h => hrH' (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase r) hxy
        simpa [Finset.erase_insert hrx, Finset.erase_insert hry] using this
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
      exact hrH' (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self r y))
  rw [hsplit, ← Finset.sum_add_distrib]
  have hcancel : ∀ T ∈ H'.powerset,
      (if D < sqfreeProd T then sqfreeMu T else 0) +
      (if D < r * sqfreeProd T then -sqfreeMu T else 0) =
      if sqfreeProd T ≤ D ∧ D < r * sqfreeProd T then -sqfreeMu T else 0 := by
    intro T _
    by_cases h1 : D < sqfreeProd T
    · have h2 : D < r * sqfreeProd T := by
        calc D < sqfreeProd T := h1
          _ = 1 * sqfreeProd T := (one_mul _).symm
          _ ≤ r * sqfreeProd T := Nat.mul_le_mul_right _ hr_pos
      simp [h1, h2]
    · have hle : sqfreeProd T ≤ D := Nat.le_of_not_lt h1
      by_cases h2 : D < r * sqfreeProd T
      · simp [h1, hle, h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl hcancel, ← Finset.sum_filter, Finset.sum_neg_distrib]
  rfl

/-- `R026` negative source charge on a single site: count of `μ(T) = +1` terms in `pivotBoundaryBand`. -/
def siteNegSourceCharge (D r : ℕ) (H : Finset ℕ) : ℕ :=
  ((pivotBoundaryBand D r H).filter fun T => sqfreeMu T = 1).card

/-- `R026` positive cofactor charge on a single site: count of `μ(T) = -1` terms in `pivotBoundaryBand`. -/
def sitePosCofactorCharge (D r : ℕ) (H : Finset ℕ) : ℕ :=
  ((pivotBoundaryBand D r H).filter fun T => sqfreeMu T = -1).card

/-- Helper: `sqfreeMu S` is always `1` or `-1`. -/
theorem sqfreeMu_eq_one_or_neg_one (S : Finset ℕ) : sqfreeMu S = 1 ∨ sqfreeMu S = -1 := by
  unfold sqfreeMu
  rcases Nat.even_or_odd S.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; rw [hk, ← two_mul, pow_mul]; norm_num
  · right; rw [hk, pow_add, pow_mul]; norm_num

/-- Exact signed decomposition of `siteMobiusTail D H` into `sitePosCofactorCharge - siteNegSourceCharge`. -/
theorem r026_site_tail_eq_pos_sub_neg {D r : ℕ} {H : Finset ℕ}
    (hr : r ∈ H) (hr_pos : 1 ≤ r) :
    siteMobiusTail D H =
      (sitePosCofactorCharge D r H : ℤ) - (siteNegSourceCharge D r H : ℤ) := by
  rw [r026_pivot_toggle_mobius_involution hr hr_pos]
  set B := pivotBoundaryBand D r H
  have hsum : ∑ T ∈ B, sqfreeMu T =
      ((B.filter fun T => sqfreeMu T = 1).card : ℤ) -
      ((B.filter fun T => sqfreeMu T = -1).card : ℤ) := by
    have hpart : ∀ T ∈ B, sqfreeMu T =
        (if sqfreeMu T = 1 then (1 : ℤ) else 0) + (if sqfreeMu T = -1 then (-1 : ℤ) else 0) := by
      intro T _
      rcases sqfreeMu_eq_one_or_neg_one T with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
    have h1 : (∑ T ∈ B, if sqfreeMu T = 1 then (1 : ℤ) else 0) =
        ((B.filter fun T => sqfreeMu T = 1).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (∑ T ∈ B, if sqfreeMu T = -1 then (-1 : ℤ) else 0) =
        - ((B.filter fun T => sqfreeMu T = -1).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1, h2]; ring
  rw [hsum]
  unfold sitePosCofactorCharge siteNegSourceCharge
  ring

/-- `R026` beats `R025` sitewise: every `μ(T) = +1` boundary term injects into a `μ(insert r T) = -1`
    high-conductor term of `H`, so `siteNegSourceCharge ≤ #high_neg_divisors` and
    `sitePosCofactorCharge ≤ #high_pos_divisors`. -/
theorem r026_site_charges_le_r025 {D r : ℕ} {H : Finset ℕ} (hr : r ∈ H) :
    siteNegSourceCharge D r H ≤
      ((H.powerset.filter fun S => D < sqfreeProd S ∧ sqfreeMu S = -1).card) ∧
    sitePosCofactorCharge D r H ≤
      ((H.powerset.filter fun S => D < sqfreeProd S ∧ sqfreeMu S = 1).card) := by
  have hrH' : r ∉ H.erase r := Finset.notMem_erase r H
  constructor
  · refine Finset.card_le_card_of_injOn (insert r) ?_ ?_
    · intro T hT
      obtain ⟨hBand, hmu1⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTpow, _, hDlt⟩ := Finset.mem_filter.mp hBand
      have hTsub : T ⊆ H.erase r := Finset.mem_powerset.mp hTpow
      have hrT : r ∉ T := fun h => hrH' (hTsub h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hr
        · exact Finset.erase_subset r H (hTsub hxT)
      · simpa [sqfreeProd, Finset.prod_insert hrT] using hDlt
      · simp [sqfreeMu, Finset.card_insert_of_notMem hrT, pow_succ] at hmu1 ⊢
        simpa [sqfreeMu] using hmu1
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : r ∉ T₁ := fun h => hrH' (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).1 h)
      have h2 : r ∉ T₂ := fun h => hrH' (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1 h)
      have := congrArg (fun t => t.erase r) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · refine Finset.card_le_card_of_injOn (insert r) ?_ ?_
    · intro T hT
      obtain ⟨hBand, hmuNeg⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTpow, _, hDlt⟩ := Finset.mem_filter.mp hBand
      have hTsub : T ⊆ H.erase r := Finset.mem_powerset.mp hTpow
      have hrT : r ∉ T := fun h => hrH' (hTsub h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hr
        · exact Finset.erase_subset r H (hTsub hxT)
      · simpa [sqfreeProd, Finset.prod_insert hrT] using hDlt
      · have hmu_ins : sqfreeMu (insert r T) = -sqfreeMu T := by
          simp [sqfreeMu, Finset.card_insert_of_notMem hrT, pow_succ]
        rw [hmu_ins, hmuNeg]; norm_num
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : r ∉ T₁ := fun h => hrH' (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).1 h)
      have h2 : r ∉ T₂ := fun h => hrH' (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1 h)
      have := congrArg (fun t => t.erase r) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this

-- ============================================================================
-- Section 4: `R027` First-Pivot Signed Group Cancellation Master Chain
-- ============================================================================

/-- Subadditivity of `max 0 (∑ f)` over any finite set. -/
theorem max_zero_sum_le_sum_max_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    max 0 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, max 0 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : 0 ≤ max 0 (f a) := le_max_left 0 (f a)
    have h2 : 0 ≤ ∑ i ∈ t, max 0 (f i) := Finset.sum_nonneg fun i _ => le_max_left 0 (f i)
    have h3 : f a ≤ max 0 (f a) := le_max_right 0 (f a)
    have h4 : ∑ i ∈ t, f i ≤ ∑ i ∈ t, max 0 (f i) := le_trans (le_max_right 0 _) ih
    exact max_le (add_nonneg h1 h2) (add_le_add h3 h4)

/-- Subadditivity of `max 0 (-(∑ f))` over any finite set. -/
theorem max_zero_neg_sum_le_sum_max_zero_neg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    max 0 (-(∑ i ∈ s, f i)) ≤ ∑ i ∈ s, max 0 (-(f i)) := by
  simpa [Finset.sum_neg_distrib] using max_zero_sum_le_sum_max_zero s (fun i => -f i)

/-- Low-conductor main Möbius sum `V_D` for general finite populations `(A, fA)` and `(B, fB)`. -/
def lowConductorMain (R : Finset ℕ) (D : ℕ) (A B : Finset ℕ) (fA fB : ℕ → ℕ) : ℤ :=
  ∑ S ∈ R.powerset.filter (fun S => sqfreeProd S ≤ D),
    sqfreeMu S *
      (((A.filter fun a => sqfreeProd S ∣ fA a).card : ℤ) -
       ((B.filter fun b => sqfreeProd S ∣ fB b).card : ℤ))

/-- `R025` unsigned one-sided high-conductor charge `H_25`. -/
def chargeR025 (R : Finset ℕ) (D : ℕ) (A B : Finset ℕ) (fA fB : ℕ → ℕ) : ℤ :=
  (∑ a ∈ A, ((activeHitPrimes R (fA a)).powerset.filter
      fun S => D < sqfreeProd S ∧ sqfreeMu S = -1).card : ℤ) +
  (∑ b ∈ B, ((activeHitPrimes R (fB b)).powerset.filter
      fun S => D < sqfreeProd S ∧ sqfreeMu S = 1).card : ℤ)

/-- Least active prime pivot of `n` inside `R` (`0` if no prime in `R` divides `n`). -/
def leastActivePivot (R : Finset ℕ) (n : ℕ) : ℕ :=
  if h : (activeHitPrimes R n).Nonempty then (activeHitPrimes R n).min' h else 0

/-- `R026` pivot-paired charge `H_26` summed sitewise using each site's least active pivot. -/
def chargeR026 (R : Finset ℕ) (D : ℕ) (A B : Finset ℕ) (fA fB : ℕ → ℕ) : ℤ :=
  (∑ a ∈ A, if h : (activeHitPrimes R (fA a)).Nonempty then
      (siteNegSourceCharge D ((activeHitPrimes R (fA a)).min' h) (activeHitPrimes R (fA a)) : ℤ)
    else 0) +
  (∑ b ∈ B, if h : (activeHitPrimes R (fB b)).Nonempty then
      (sitePosCofactorCharge D ((activeHitPrimes R (fB b)).min' h) (activeHitPrimes R (fB b)) : ℤ)
    else 0)

/-- `R027` sitewise signed charge `H_27^site = ∑_a (-t_D(a))_+ + ∑_b (t_D(b))_+`. -/
def chargeR027Site (R : Finset ℕ) (D : ℕ) (A B : Finset ℕ) (fA fB : ℕ → ℕ) : ℤ :=
  (∑ a ∈ A, max 0 (-siteMobiusTail D (activeHitPrimes R (fA a)))) +
  (∑ b ∈ B, max 0 (siteMobiusTail D (activeHitPrimes R (fB b))))

/-- Least-pivot fiber of population `X` at pivot `r ∈ R`. -/
def pivotFiber (R X : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  X.filter fun x => leastActivePivot R (f x) = r

/-- Exact grouped signed tail `T_X(r; D) = ∑_{x ∈ X_r} t_D(f x)`. -/
def groupedPivotTail (R X : Finset ℕ) (f : ℕ → ℕ) (D r : ℕ) : ℤ :=
  ∑ x ∈ pivotFiber R X f r, siteMobiusTail D (activeHitPrimes R (f x))

/-- `R027` First-Pivot Signed Group Charge `H_27^grp = ∑_{r ∈ R} [(-T_A(r))_+ + (T_B(r))_+]`. -/
def chargeR027Group (R : Finset ℕ) (D : ℕ) (A B : Finset ℕ) (fA fB : ℕ → ℕ) : ℤ :=
  ∑ r ∈ R, (max 0 (-groupedPivotTail R A fA D r) + max 0 (groupedPivotTail R B fB D r))

/-- Helper: site with empty `activeHitPrimes` has zero `siteMobiusTail` whenever `1 ≤ D`. -/
theorem siteMobiusTail_empty_eq_zero {D : ℕ} (hD : 1 ≤ D) :
    siteMobiusTail D ∅ = 0 := by
  unfold siteMobiusTail
  have hemp : (∅ : Finset ℕ).powerset.filter (fun S => D < sqfreeProd S) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro S hS
    have hS0 : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp hS)
    subst hS0
    simp only [sqfreeProd, Finset.prod_empty]
    lia
  rw [hemp, Finset.sum_empty]

/-- Exact split of coprime survivor difference into `lowConductorMain + ∑_A t_D - ∑_B t_D`. -/
theorem exact_low_plus_site_tails {R A B : Finset ℕ} (hP : ∀ p ∈ R, p.Prime)
    (D : ℕ) (fA fB : ℕ → ℕ) :
    ((A.filter fun a => Nat.Coprime (fA a) (∏ r ∈ R, r)).card : ℤ) -
    ((B.filter fun b => Nat.Coprime (fB b) (∏ r ∈ R, r)).card : ℤ) =
      lowConductorMain R D A B fA fB +
      (∑ a ∈ A, siteMobiusTail D (activeHitPrimes R (fA a))) -
      (∑ b ∈ B, siteMobiusTail D (activeHitPrimes R (fB b))) := by
  have hsingle : ∀ (X : Finset ℕ) (f : ℕ → ℕ),
      ((X.filter fun x => Nat.Coprime (f x) (∏ r ∈ R, r)).card : ℤ) =
      (∑ S ∈ R.powerset.filter (fun S => sqfreeProd S ≤ D),
        sqfreeMu S * ((X.filter fun x => sqfreeProd S ∣ f x).card : ℤ)) +
      (∑ x ∈ X, siteMobiusTail D (activeHitPrimes R (f x))) := by
    intro X f
    rw [sum_coprime_eq_mobius_conductors hP f]
    rw [← Finset.sum_filter_add_sum_filter_not R.powerset (fun S => sqfreeProd S ≤ D)]
    congr 1
    have hhi : ∑ S ∈ R.powerset.filter (fun S => ¬ sqfreeProd S ≤ D),
        sqfreeMu S * ((X.filter fun x => sqfreeProd S ∣ f x).card : ℤ) =
        ∑ x ∈ X, ∑ S ∈ R.powerset.filter (fun S => D < sqfreeProd S),
          if sqfreeProd S ∣ f x then sqfreeMu S else 0 := by
      calc ∑ S ∈ R.powerset.filter (fun S => ¬ sqfreeProd S ≤ D),
            sqfreeMu S * ((X.filter fun x => sqfreeProd S ∣ f x).card : ℤ)
          = ∑ S ∈ R.powerset.filter (fun S => D < sqfreeProd S),
              ∑ x ∈ X, if sqfreeProd S ∣ f x then sqfreeMu S else 0 := by
            refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = _ := Finset.sum_comm
    rw [hhi]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold siteMobiusTail
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro ⟨⟨hSR, hD⟩, hdvd⟩
      exact ⟨Finset.mem_powerset.mp ((mem_activeHit_powerset_iff_dvd hP (f x) hSR).mpr hdvd), hD⟩
    · intro ⟨hSub, hD⟩
      have hSR : S ⊆ R := subset_trans hSub (Finset.filter_subset _ _)
      exact ⟨⟨hSR, hD⟩, (mem_activeHit_powerset_iff_dvd hP (f x) hSR).mp (Finset.mem_powerset.mpr hSub)⟩
  rw [hsingle A fA, hsingle B fB]
  have hlow : lowConductorMain R D A B fA fB =
      (∑ S ∈ R.powerset.filter (fun S => sqfreeProd S ≤ D),
        sqfreeMu S * ((A.filter fun a => sqfreeProd S ∣ fA a).card : ℤ)) -
      (∑ S ∈ R.powerset.filter (fun S => sqfreeProd S ≤ D),
        sqfreeMu S * ((B.filter fun b => sqfreeProd S ∣ fB b).card : ℤ)) := by
    unfold lowConductorMain
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => mul_sub _ _ _
  rw [hlow]
  ring

/-- Exact partition of site tails by least active pivot `r ∈ R` (for `1 ≤ D`). -/
theorem sum_site_tails_eq_sum_groupedPivotTail {R X : Finset ℕ}
    (_hP : ∀ p ∈ R, p.Prime) {D : ℕ} (hD : 1 ≤ D) (f : ℕ → ℕ) :
    ∑ x ∈ X, siteMobiusTail D (activeHitPrimes R (f x)) =
      ∑ r ∈ R, groupedPivotTail R X f D r := by
  have hzero : ∀ x ∈ X, leastActivePivot R (f x) ∉ R →
      siteMobiusTail D (activeHitPrimes R (f x)) = 0 := by
    intro x _ hnot
    unfold leastActivePivot at hnot
    by_cases hne : (activeHitPrimes R (f x)).Nonempty
    · exfalso
      simp only [hne, dite_true] at hnot
      exact hnot (Finset.filter_subset _ _ (Finset.min'_mem _ hne))
    · have hemp : activeHitPrimes R (f x) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hemp]
      exact siteMobiusTail_empty_eq_zero hD
  calc ∑ x ∈ X, siteMobiusTail D (activeHitPrimes R (f x))
      = ∑ x ∈ X.filter (fun x => leastActivePivot R (f x) ∈ R),
          siteMobiusTail D (activeHitPrimes R (f x)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx => ?_
        by_cases hm : leastActivePivot R (f x) ∈ R
        · simp [hm]
        · simp [hm, hzero x hx hm]
    _ = ∑ r ∈ R, ∑ x ∈ (X.filter (fun x => leastActivePivot R (f x) ∈ R)).filter
          (fun x => leastActivePivot R (f x) = r),
          siteMobiusTail D (activeHitPrimes R (f x)) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun x hx => (Finset.mem_filter.mp hx).2) _
    _ = ∑ r ∈ R, groupedPivotTail R X f D r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        unfold groupedPivotTail pivotFiber
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hx, _⟩, heq⟩ => ⟨hx, heq⟩, fun ⟨hx, heq⟩ => ⟨⟨hx, heq ▸ hr⟩, heq⟩⟩

/-- **`R027` Exact Grouped Pivot CRT Ledger Identity:**
    Each grouped tail `T_X(r; D)` equals the alternating CRT count over subsets `T ⊆ {t ∈ R : r < t}`
    in the dyadic boundary band `∏ T ≤ D < r * ∏ T`! -/
theorem r027_grouped_pivot_tail_eq_crt_ledger {R X : Finset ℕ}
    (hP : ∀ p ∈ R, p.Prime) (D : ℕ) {r : ℕ} (hr : r ∈ R) (f : ℕ → ℕ) :
    groupedPivotTail R X f D r =
      - ∑ T ∈ ((R.filter (fun t => r < t)).powerset.filter
          fun T => sqfreeProd T ≤ D ∧ D < r * sqfreeProd T),
          sqfreeMu T *
            (((pivotFiber R X f r).filter fun x => sqfreeProd T ∣ f x).card : ℤ) := by
  have hr1 : 1 ≤ r := (hP r hr).one_le
  unfold groupedPivotTail
  have hsite : ∀ x ∈ pivotFiber R X f r,
      siteMobiusTail D (activeHitPrimes R (f x)) =
      - ∑ T ∈ ((R.filter (fun t => r < t)).powerset.filter
          fun T => sqfreeProd T ≤ D ∧ D < r * sqfreeProd T),
          if sqfreeProd T ∣ f x then sqfreeMu T else 0 := by
    intro x hx
    have hpiv : leastActivePivot R (f x) = r := (Finset.mem_filter.mp hx).2
    have hne : (activeHitPrimes R (f x)).Nonempty := by
      by_contra hempty
      unfold leastActivePivot at hpiv
      simp only [hempty, dite_false] at hpiv
      exact (hP r hr).ne_zero hpiv.symm
    have hmin : (activeHitPrimes R (f x)).min' hne = r := by
      unfold leastActivePivot at hpiv
      simpa only [hne, dite_true] using hpiv
    have hr_in : r ∈ activeHitPrimes R (f x) := hmin ▸ Finset.min'_mem _ hne
    rw [r026_pivot_toggle_mobius_involution hr_in hr1]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [pivotBoundaryBand, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro ⟨hTsub, hband⟩
      have hTgt : T ⊆ R.filter (fun t => r < t) := by
        intro t ht
        have ht' := hTsub ht
        have hne_r : t ≠ r := (Finset.mem_erase.mp ht').1
        have hmem_hit : t ∈ activeHitPrimes R (f x) := (Finset.mem_erase.mp ht').2
        have hle_t : r ≤ t := hmin ▸ Finset.min'_le _ t hmem_hit
        exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ hmem_hit, lt_of_le_of_ne hle_t hne_r.symm⟩
      have hSR : T ⊆ R := subset_trans hTgt (Finset.filter_subset _ _)
      have hhit : T ⊆ activeHitPrimes R (f x) := subset_trans hTsub (Finset.erase_subset _ _)
      have hdvd : sqfreeProd T ∣ f x :=
        (mem_activeHit_powerset_iff_dvd hP (f x) hSR).mp (Finset.mem_powerset.mpr hhit)
      exact ⟨⟨hTgt, hband⟩, hdvd⟩
    · intro ⟨⟨hTgt, hband⟩, hdvd⟩
      have hSR : T ⊆ R := subset_trans hTgt (Finset.filter_subset _ _)
      have hhit : T ⊆ activeHitPrimes R (f x) :=
        Finset.mem_powerset.mp ((mem_activeHit_powerset_iff_dvd hP (f x) hSR).mpr hdvd)
      refine ⟨fun t ht => Finset.mem_erase.mpr ⟨?_, hhit ht⟩, hband⟩
      exact ne_of_gt (Finset.mem_filter.mp (hTgt ht)).2
  rw [Finset.sum_congr rfl hsite, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **`R025 ≤ R026 ≤ R027_site ≤ R027_grp` Charge Dominance Chain:**
    Proves `chargeR027Group ≤ chargeR027Site ≤ chargeR026 ≤ chargeR025`. -/
theorem r027_charge_hierarchy {R A B : Finset ℕ} (hP : ∀ p ∈ R, p.Prime)
    {D : ℕ} (hD : 1 ≤ D) (fA fB : ℕ → ℕ) :
    chargeR027Group R D A B fA fB ≤ chargeR027Site R D A B fA fB ∧
    chargeR027Site R D A B fA fB ≤ chargeR026 R D A B fA fB ∧
    chargeR026 R D A B fA fB ≤ chargeR025 R D A B fA fB := by
  refine ⟨?_, ?_, ?_⟩
  · -- `chargeR027Group ≤ chargeR027Site` by subadditivity across disjoint least-pivot fibers
    unfold chargeR027Group chargeR027Site
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · calc ∑ r ∈ R, max 0 (-groupedPivotTail R A fA D r)
          ≤ ∑ r ∈ R, ∑ a ∈ pivotFiber R A fA r,
              max 0 (-siteMobiusTail D (activeHitPrimes R (fA a))) := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact max_zero_neg_sum_le_sum_max_zero_neg _ _
        _ = ∑ r ∈ R, ∑ a ∈ (A.filter (fun a => leastActivePivot R (fA a) ∈ R)).filter
              (fun a => leastActivePivot R (fA a) = r),
              max 0 (-siteMobiusTail D (activeHitPrimes R (fA a))) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext a; simp only [pivotFiber, Finset.mem_filter]
            exact ⟨fun ⟨ha, heq⟩ => ⟨⟨ha, heq ▸ hr⟩, heq⟩, fun ⟨⟨ha, _⟩, heq⟩ => ⟨ha, heq⟩⟩
        _ = ∑ a ∈ A.filter (fun a => leastActivePivot R (fA a) ∈ R),
              max 0 (-siteMobiusTail D (activeHitPrimes R (fA a))) :=
            Finset.sum_fiberwise_of_maps_to (fun a ha => (Finset.mem_filter.mp ha).2) _
        _ ≤ ∑ a ∈ A, max 0 (-siteMobiusTail D (activeHitPrimes R (fA a))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro a _ _; exact le_max_left 0 _
    · calc ∑ r ∈ R, max 0 (groupedPivotTail R B fB D r)
          ≤ ∑ r ∈ R, ∑ b ∈ pivotFiber R B fB r,
              max 0 (siteMobiusTail D (activeHitPrimes R (fB b))) := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact max_zero_sum_le_sum_max_zero _ _
        _ = ∑ r ∈ R, ∑ b ∈ (B.filter (fun b => leastActivePivot R (fB b) ∈ R)).filter
              (fun b => leastActivePivot R (fB b) = r),
              max 0 (siteMobiusTail D (activeHitPrimes R (fB b))) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext b; simp only [pivotFiber, Finset.mem_filter]
            exact ⟨fun ⟨hb, heq⟩ => ⟨⟨hb, heq ▸ hr⟩, heq⟩, fun ⟨⟨hb, _⟩, heq⟩ => ⟨hb, heq⟩⟩
        _ = ∑ b ∈ B.filter (fun b => leastActivePivot R (fB b) ∈ R),
              max 0 (siteMobiusTail D (activeHitPrimes R (fB b))) :=
            Finset.sum_fiberwise_of_maps_to (fun b hb => (Finset.mem_filter.mp hb).2) _
        _ ≤ ∑ b ∈ B, max 0 (siteMobiusTail D (activeHitPrimes R (fB b))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro b _ _; exact le_max_left 0 _
  · -- `chargeR027Site ≤ chargeR026`
    unfold chargeR027Site chargeR026
    refine add_le_add (Finset.sum_le_sum fun a _ => ?_) (Finset.sum_le_sum fun b _ => ?_)
    · by_cases hne : (activeHitPrimes R (fA a)).Nonempty
      · simp only [hne, dite_true]
        set r := (activeHitPrimes R (fA a)).min' hne
        have hr_hit : r ∈ activeHitPrimes R (fA a) := Finset.min'_mem _ hne
        have hr1 : 1 ≤ r := (hP r (Finset.filter_subset _ _ hr_hit)).one_le
        rw [r026_site_tail_eq_pos_sub_neg hr_hit hr1]
        have hpos_nn : (0 : ℤ) ≤ sitePosCofactorCharge D r (activeHitPrimes R (fA a)) := Nat.cast_nonneg _
        have hneg_nn : (0 : ℤ) ≤ siteNegSourceCharge D r (activeHitPrimes R (fA a)) := Nat.cast_nonneg _
        exact max_le hneg_nn (by linarith)
      · simp only [hne, dite_false]
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, siteMobiusTail_empty_eq_zero hD]
        simp
    · by_cases hne : (activeHitPrimes R (fB b)).Nonempty
      · simp only [hne, dite_true]
        set r := (activeHitPrimes R (fB b)).min' hne
        have hr_hit : r ∈ activeHitPrimes R (fB b) := Finset.min'_mem _ hne
        have hr1 : 1 ≤ r := (hP r (Finset.filter_subset _ _ hr_hit)).one_le
        rw [r026_site_tail_eq_pos_sub_neg hr_hit hr1]
        have hpos_nn : (0 : ℤ) ≤ sitePosCofactorCharge D r (activeHitPrimes R (fB b)) := Nat.cast_nonneg _
        have hneg_nn : (0 : ℤ) ≤ siteNegSourceCharge D r (activeHitPrimes R (fB b)) := Nat.cast_nonneg _
        exact max_le hpos_nn (by linarith)
      · simp only [hne, dite_false]
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, siteMobiusTail_empty_eq_zero hD]
        simp
  · -- `chargeR026 ≤ chargeR025`
    unfold chargeR026 chargeR025
    refine add_le_add (Finset.sum_le_sum fun a _ => ?_) (Finset.sum_le_sum fun b _ => ?_)
    · by_cases hne : (activeHitPrimes R (fA a)).Nonempty
      · simp only [hne, dite_true]
        exact_mod_cast (r026_site_charges_le_r025 (D := D) (Finset.min'_mem _ hne)).1
      · simp only [hne, dite_false]; exact Nat.cast_nonneg _
    · by_cases hne : (activeHitPrimes R (fB b)).Nonempty
      · simp only [hne, dite_true]
        exact_mod_cast (r026_site_charges_le_r025 (D := D) (Finset.min'_mem _ hne)).2
      · simp only [hne, dite_false]; exact Nat.cast_nonneg _

/-- Exact nonnegative remaining gap between `S_0 - U_0` and `V_D - H_27^grp` (`R027`). -/
theorem r027_exact_gap_identity {R A B : Finset ℕ} (hP : ∀ p ∈ R, p.Prime)
    {D : ℕ} (hD : 1 ≤ D) (fA fB : ℕ → ℕ) :
    (((A.filter fun a => Nat.Coprime (fA a) (∏ r ∈ R, r)).card : ℤ) -
     ((B.filter fun b => Nat.Coprime (fB b) (∏ r ∈ R, r)).card : ℤ)) -
    (lowConductorMain R D A B fA fB - chargeR027Group R D A B fA fB) =
      ∑ r ∈ R, (max 0 (groupedPivotTail R A fA D r) + max 0 (-groupedPivotTail R B fB D r)) := by
  rw [exact_low_plus_site_tails hP D fA fB,
      sum_site_tails_eq_sum_groupedPivotTail hP hD fA,
      sum_site_tails_eq_sum_groupedPivotTail hP hD fB]
  unfold chargeR027Group
  have hstep : (lowConductorMain R D A B fA fB +
        ∑ r ∈ R, groupedPivotTail R A fA D r -
        ∑ r ∈ R, groupedPivotTail R B fB D r) -
      (lowConductorMain R D A B fA fB -
        ∑ r ∈ R, (max 0 (-groupedPivotTail R A fA D r) + max 0 (groupedPivotTail R B fB D r))) =
      ∑ r ∈ R, ((groupedPivotTail R A fA D r + max 0 (-groupedPivotTail R A fA D r)) +
        (max 0 (groupedPivotTail R B fB D r) - groupedPivotTail R B fB D r)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hstep]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpos_id : ∀ t : ℤ, t + max 0 (-t) = max 0 t := by
    intro t
    by_cases ht : 0 ≤ t
    · rw [max_eq_left (by linarith), max_eq_right ht]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hneg_id : ∀ t : ℤ, max 0 t - t = max 0 (-t) := by
    intro t
    by_cases ht : 0 ≤ t
    · rw [max_eq_right ht, max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [hpos_id, hneg_id]


#print axioms mobius_powerset_indicator
#print axioms mobius_coprime_indicator
#print axioms sum_coprime_eq_mobius_conductors
#print axioms r026_pivot_toggle_mobius_involution
#print axioms r026_site_tail_eq_pos_sub_neg
#print axioms r026_site_charges_le_r025
#print axioms exact_low_plus_site_tails
#print axioms sum_site_tails_eq_sum_groupedPivotTail
#print axioms r027_grouped_pivot_tail_eq_crt_ledger
#print axioms r027_charge_hierarchy
#print axioms r027_exact_gap_identity

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FirstPivotMobiusEngineArchiveImport
