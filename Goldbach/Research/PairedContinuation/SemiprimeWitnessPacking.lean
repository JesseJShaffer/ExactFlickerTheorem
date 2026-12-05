import Goldbach.Research.PairedContinuation.SignedWaveSum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Multiplicity of the smaller even witnessed by products in one physical window. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessPacking

/-- A channeled least-factor floor moves the largest possible witnessed even.
At b=u this gives equality. -/
theorem witness_sum_at_floor {b u v : ℕ} (hu : b ≤ u) (hv : b ≤ v) :
    b*(u+v) ≤ u*v+b^2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hv
  nlinarith [Nat.zero_le (i*j)]

/-- Encode the two odd factors by their actual half-sum and half-difference.
The zero-gap row represents a square. -/
theorem odd_factor_coordinates {u v : ℕ} (hu : u%2=1) (hv : v%2=1) (h : u ≤ v) :
    let c := (u+v)/2
    let d := (v-u)/2
    c-d=u ∧ c+d=v ∧ 2*c=u+v ∧ c^2=u*v+d^2 ∧ signedWave d c = (u*v : ℕ) := by
  dsimp only
  let c := (u+v)/2
  let d := (v-u)/2
  have hu2 : u = 2 * (u / 2) + 1 := by linarith [Nat.div_add_mod u 2]
  have hv2 : v = 2 * (v / 2) + 1 := by linarith [Nat.div_add_mod v 2]
  have huv2 : u / 2 ≤ v / 2 := by linarith
  have hsub2 : v / 2 - u / 2 + u / 2 = v / 2 := Nat.sub_add_cancel huv2
  have hc : c = u / 2 + v / 2 + 1 := by
    dsimp [c]
    rw [show u + v = 2 * (u / 2 + v / 2 + 1) by linarith]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hd : d = v / 2 - u / 2 := by
    dsimp [d]
    rw [show v - u = 2 * (v / 2 - u / 2) by linarith [Nat.sub_add_cancel h]]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hl : c = u+d := by linarith
  have hr : v = c+d := by linarith
  have hs : 2*c=u+v := by linarith
  have hsquare : c^2=u*v+d^2 := by rw [hr,hl]; ring
  refine ⟨by change c-d=u; rw [hl, Nat.add_sub_cancel],hr.symm,hs,hsquare,?_⟩
  change signedWave (d : ℤ) (c : ℤ) = (↑(u*v) : ℤ)
  rw [signedWave_eq]
  have he : (c : ℤ)^2=(u : ℤ)*v+(d : ℤ)^2 := by exact_mod_cast hsquare
  push_cast
  nlinarith

/-- The physical diameter bound also applies when only prime translates of
the coordinates are allowed inside the resulting interval. -/
theorem square_coordinate_distance {x y b span : ℕ} (hb : b ≤ x) (hxy : x ≤ y)
    (hs : y^2 ≤ x^2+span) : y-x ≤ span/(2*b+1) := by
  by_cases he : y=x
  · simp [he]
  have hstep : 2*b+1 ≤ y+x := by
    linarith [Nat.succ_le_of_lt (lt_of_le_of_ne hxy (Ne.symm he))]
  have hmul := Nat.mul_le_mul_left (y-x) hstep
  have hdiff : (y-x)*(y+x)+x^2=y^2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hxy
    rw [hk,Nat.add_sub_cancel_left]
    ring
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos (2 * b))).mpr (by linarith)

/-- Squares of distinct coordinates above b advance by at least 2b+1 per unit.
The floor and the extra first point both apply to a clipped endpoint. -/
theorem square_coordinate_cap (s : Finset ℕ) {b span : ℕ}
    (base : ∀ x ∈ s, b ≤ x)
    (spread : ∀ x ∈ s, ∀ y ∈ s, x^2 ≤ y^2+span) :
    s.card ≤ 1+span/(2*b+1) := by
  by_cases hn : s.Nonempty
  · let m := s.min' hn
    have hm : m ∈ s := s.min'_mem hn
    have hsub : s ⊆ Finset.Icc m (m+span/(2*b+1)) := by
      intro x hx
      have hmx : m ≤ x := s.min'_le x hx
      apply Finset.mem_Icc.mpr
      refine ⟨hmx,?_⟩
      have hdiv := square_coordinate_distance (base m hm) hmx (spread x hx m hm)
      linarith [Nat.sub_add_cancel hmx]
    have bound := Finset.card_le_card hsub
    rw [Nat.card_Icc] at bound
    generalize span/(2*b+1)=k at bound ⊢
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at bound
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem fiber_budget (T : Finset (ℕ × ℕ)) (keys : Finset ℕ) (key : ℕ × ℕ → ℕ)
    (k : ℕ) (covers : ∀ t ∈ T, key t ∈ keys)
    (bound : ∀ i ∈ keys, (T.filter fun t => key t=i).card ≤ k) :
    T.card ≤ keys.card*k := by
  calc
    T.card = _ := Finset.card_eq_sum_card_fiberwise covers
    _ ≤ ∑ _ ∈ keys, k := Finset.sum_le_sum bound
    _ = _ := by simp

/-- With the greatest factor fixed, the quotient advances by at least one
and the physical product by at least sqrt(L). This counts distinct return
addresses even when the smaller-even representations overlap. -/
theorem greatest_factor_supply (T : Finset (ℕ × ℕ)) {L H : ℕ} (hL : 0 < L)
    (row : ∀ t ∈ T, t.1 ≤ t.2 ∧ L ≤ t.1*t.2 ∧ t.1*t.2 ≤ H) :
    T.card ≤ (T.image Prod.snd).card*(1+(H-L)/L.sqrt) := by
  apply fiber_budget T (T.image Prod.snd) Prod.snd
  · exact fun t ht => Finset.mem_image_of_mem _ ht
  · intro v hv
    obtain ⟨t,ht,htv⟩ := Finset.mem_image.mp hv
    have vr : L.sqrt ≤ v := by
      obtain ⟨hle,hl,_⟩ := row t ht
      have := Nat.sqrt_le_sqrt (hl.trans (Nat.mul_le_mul_right t.2 hle))
      simpa [htv] using this
    let f := T.filter fun a => a.2=v
    let s := f.image Prod.fst
    have mem {x : ℕ} (hx : x ∈ s) : L ≤ x*v ∧ x*v ≤ H := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨haT,hv'⟩ := Finset.mem_filter.mp ha
      simpa [hv'] using (row a haT).2
    have hinj : Set.InjOn Prod.fst (f : Set (ℕ × ℕ)) := by
      intro a ha b hb eqn
      exact Prod.ext eqn ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hn : s.Nonempty := ⟨t.1,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht,htv⟩)⟩
    let m := s.min' hn
    have hm : m ∈ s := s.min'_mem hn
    have sub : s ⊆ Finset.Icc m (m+(H-L)/L.sqrt) := by
      intro x hx
      have hmx : m ≤ x := s.min'_le x hx
      have idn : (x-m)*v+m*v=x*v := by rw [← Nat.add_mul,Nat.sub_add_cancel hmx]
      have scale := Nat.mul_le_mul_left (x-m) vr
      have low := (mem hm).1
      have high := (mem hx).2
      have hLH : L ≤ H := low.trans ((Nat.mul_le_mul_right v hmx).trans high)
      have hd : x-m ≤ (H-L)/L.sqrt :=
        (Nat.le_div_iff_mul_le (Nat.sqrt_pos.mpr hL)).mpr (by linarith [Nat.sub_add_cancel hLH])
      exact Finset.mem_Icc.mpr ⟨hmx, by linarith [Nat.sub_add_cancel hmx]⟩
    change f.card ≤ _
    rw [← Finset.card_image_of_injOn hinj]
    change s.card ≤ _
    have bound := Finset.card_le_card sub
    rw [Nat.card_Icc] at bound
    generalize (H-L)/L.sqrt=k at bound ⊢
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at bound
    linarith

/-- Split short gaps by d and the remaining rows by c. The second projection
counts the distinct witnessed evens 2c even when several products share one. -/
theorem window_packing (T : Finset (ℕ × ℕ)) (L H D : ℕ)
    (clip : ∀ t ∈ T, L+t.2^2 ≤ t.1^2 ∧ t.1^2 ≤ H+t.2^2) :
    T.card ≤ D*(1+(H-L)/(2*L.sqrt+1)) +
      ((T.filter fun t => D ≤ t.2).image Prod.fst).card*(1+(H-L)/(2*D+1)) := by
  let near := T.filter fun t => t.2<D
  let far := T.filter fun t => D≤t.2
  have hnear : near.card ≤ D*(1+(H-L)/(2*L.sqrt+1)) := by
    apply (show (Finset.range D).card=D by simp) ▸
      fiber_budget near (Finset.range D) Prod.snd _ _ _
    · intro t ht
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    · intro d _
      let f := near.filter fun t => t.2=d
      have row {x : ℕ} (hx : x ∈ f.image Prod.fst) :
          L+d^2 ≤ x^2 ∧ x^2 ≤ H+d^2 := by
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨ht',hd⟩ := Finset.mem_filter.mp ht
        simpa [hd] using clip t (Finset.mem_filter.mp ht').1
      have hinj : Set.InjOn Prod.fst (f : Set (ℕ × ℕ)) := by
        intro a ha b hb eqn
        exact Prod.ext eqn ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      change f.card ≤ _
      rw [← Finset.card_image_of_injOn hinj]
      apply square_coordinate_cap
      · intro x hx
        have hL : L ≤ x^2 := (Nat.le_add_right _ _).trans (row hx).1
        simpa using Nat.sqrt_le_sqrt hL
      · intro x hx y hy
        have hLH : L ≤ H := by linarith [(row hx).1, (row hx).2]
        linarith [(row hx).2, (row hy).1, Nat.sub_add_cancel hLH]
  have hfar : far.card ≤ (far.image Prod.fst).card*(1+(H-L)/(2*D+1)) := by
    apply fiber_budget far (far.image Prod.fst) Prod.fst
    · exact fun t ht => Finset.mem_image_of_mem _ ht
    · intro c _
      let f := far.filter fun t => t.1=c
      have row {y : ℕ} (hy : y ∈ f.image Prod.snd) :
          D ≤ y ∧ L+y^2 ≤ c^2 ∧ c^2 ≤ H+y^2 := by
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨ht',hc⟩ := Finset.mem_filter.mp ht
        obtain ⟨htT,hD⟩ := Finset.mem_filter.mp ht'
        exact ⟨hD,by simpa [hc] using clip t htT⟩
      have hinj : Set.InjOn Prod.snd (f : Set (ℕ × ℕ)) := by
        intro a ha b hb eqn
        exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) eqn
      change f.card ≤ _
      rw [← Finset.card_image_of_injOn hinj]
      apply square_coordinate_cap
      · exact fun _ hy => (row hy).1
      · intro x hx y hy
        have hLH : L ≤ H := by linarith [(row hx).2.1, (row hx).2.2]
        linarith [(row hx).2.1, (row hy).2.2, Nat.sub_add_cancel hLH]
  have split := Finset.card_filter_add_card_filter_not (s := T) (fun t => t.2<D)
  simp only [Nat.not_lt] at split
  change near.card+far.card=T.card at split
  exact split ▸ Nat.add_le_add hnear hfar

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WitnessPacking
