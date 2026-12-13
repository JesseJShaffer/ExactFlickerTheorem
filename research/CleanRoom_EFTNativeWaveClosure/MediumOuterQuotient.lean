module

public import EulerHeadRecursion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SingleSumDiffOfSquaresAndPrimorialBirthBridge
  (primeFactorsList_length_le_of_lt_pow)

@[expose] public section

/-- Retain repetitions on both sides of the first future label. -/
def headPart (q x : ℕ) : ℕ := (x.primeFactorsList.filter (fun p => !(Nat.ble q p))).prod
def futurePart (q x : ℕ) : ℕ := (x.primeFactorsList.filter (fun p => Nat.ble q p)).prod

private theorem split_depths (q : ℕ) (l : List ℕ) :
    (l.filter (fun p => !(Nat.ble q p))).prod * (l.filter (fun p => Nat.ble q p)).prod = l.prod := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    cases h : Nat.ble q p <;> simp [h,← ih] <;> ring

theorem head_future_product {x : ℕ} (q : ℕ) (hx : 0 < x) :
    headPart q x * futurePart q x = x :=
  (split_depths q x.primeFactorsList).trans (Nat.prod_primeFactorsList hx.ne')

private theorem part_prime_iff {x p : ℕ} (f : ℕ → Bool) (hx : 0 < x) :
    p ∈ (x.primeFactorsList.filter f).prod.primeFactors ↔
      p.Prime ∧ p ∣ x ∧ f p = true := by
  let l := x.primeFactorsList.filter f
  have hall : ∀ a ∈ l, Nat.Prime a := fun a ha =>
    Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter ha)
  have he := Nat.primeFactorsList_unique (n := l.prod) rfl hall
  have hp0 : l.prod ≠ 0 := by
    by_contra hz
    have hnil : l.prod.primeFactorsList = [] :=
      (Nat.primeFactorsList_eq_nil _).mpr (.inl hz)
    have he' : l = [] := List.length_eq_zero_iff.mp (he.length_eq.trans (by rw [hnil]; rfl))
    simp [he'] at hz
  change p ∈ l.prod.primeFactors ↔ _
  rw [Nat.mem_primeFactors_of_ne_zero hp0,← Nat.mem_primeFactorsList hp0,← he.mem_iff]
  simp only [l,List.mem_filter,Nat.mem_primeFactorsList hx.ne',and_assoc]

theorem head_part_support {x p q : ℕ} (hx : 0 < x) :
    p ∈ (headPart q x).primeFactors ↔ p.Prime ∧ p ∣ x ∧ p < q := by
  rw [headPart,part_prime_iff _ hx]
  simp [← Nat.not_le,← Nat.ble_eq]

theorem future_part_support {x p q : ℕ} (hx : 0 < x) :
    p ∈ (futurePart q x).primeFactors ↔ p.Prime ∧ p ∣ x ∧ q ≤ p := by
  rw [futurePart,part_prime_iff _ hx]
  simp

theorem future_part_marks {x N : ℕ} (q : ℕ) (hl : N*N < x) :
    futureLabels q (sharpFrontierSources N x) =
      (futurePart q x).primeFactors.filter (fun a => a ≤ N) := by
  have hx := Nat.zero_lt_of_lt hl
  rw [futureLabels,sharpFrontierSources,← full_fold_proper_support hx hl.le]
  ext a
  simp only [Finset.mem_filter,Nat.mem_primeFactors_of_ne_zero hx.ne',future_part_support hx]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.1.1.2,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.1⟩,h.2⟩,h.1.2.2⟩⟩

/-- A factor beyond N leaves the entire proper bank on the other
side, with at most one future label under the medium size gate. -/
theorem outer_medium_axis {x N p q b : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hp : p ∈ sharpFrontierSources N x)
    (hpq : p < q) (hroom : N < p*(q*q))
    (hb : b.Prime) (hbn : N < b) (hd : b ∣ x) :
    x/b ≤ N ∧ sharpFrontierSources N x = (x/b).primeFactors ∧
    (futureLabels q (sharpFrontierSources N x)).card ≤ 1 := by
  have hx := Nat.zero_lt_of_lt hl
  have he := Nat.mul_div_cancel' hd
  have hw : x/b ≤ N := by
    by_contra! h
    exact hu.not_ge ((Nat.mul_le_mul hbn h).trans_eq he)
  have hw0 : 0 < x/b := Nat.pos_of_mul_pos_left (he.symm ▸ hx : 0 < b*(x/b))
  have hs : sharpFrontierSources N x = (x/b).primeFactors := by
    rw [sharpFrontierSources,← full_fold_proper_support hx hl.le]
    ext a
    simp only [Finset.mem_filter,Nat.mem_primeFactors_of_ne_zero hx.ne',
      Nat.mem_primeFactors_of_ne_zero hw0.ne']
    constructor
    · rintro ⟨⟨ha,hax⟩,hn⟩
      refine ⟨ha,(ha.dvd_mul.mp (show a ∣ b*(x/b) by rw [he]; exact hax)).resolve_left ?_⟩
      intro hab
      exact (hn.trans_lt hbn).ne ((Nat.prime_dvd_prime_iff_eq ha hb).mp hab)
    · rintro ⟨ha,hw'⟩
      exact ⟨⟨ha,hw'.trans (Nat.div_dvd_of_dvd hd)⟩,(Nat.le_of_dvd hw0 hw').trans hw⟩
  refine ⟨hw,hs,?_⟩
  by_contra! hc
  obtain ⟨A,ha,h2⟩ := Finset.exists_subset_card_eq (show 2 ≤
    (futureLabels q (sharpFrontierSources N x)).card from hc)
  have hq : q*q ≤ ∏ a ∈ A, a := by
    rw [← pow_two,← h2,← Finset.prod_const]
    exact Finset.prod_le_prod fun a h => (Finset.mem_filter.mp (ha h)).2
  have hn : p ∉ A := fun h => hpq.not_ge (Finset.mem_filter.mp (ha h)).2
  have hi : insert p A ⊆ (x/b).primeFactors := by
    rw [← hs]
    exact Finset.insert_subset hp (ha.trans (Finset.filter_subset _ _))
  have hh := Nat.le_of_dvd hw0 ((Finset.prod_dvd_prod_of_subset _ _ id hi).trans
    (Nat.prod_primeFactors_dvd _))
  simp only [Finset.prod_insert hn,id_eq] at hh
  exact hroom.not_ge (((Nat.mul_le_mul_left _ hq).trans hh).trans hw)

theorem multiple_credit_interior {x N p q y : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hp : p ∈ sharpFrontierSources N x)
    (hroom : N < (y+1)*(q*q))
    (hc : 0 < multipleFutureCredit q y (sharpFrontierSources N x) p) :
    ∀ b : ℕ, b.Prime → b ∣ x → b ≤ N := by
  intro b hb hd
  by_contra! hn
  unfold multipleFutureCredit at hc
  split at hc
  next h =>
    have hh := (outer_medium_axis hl hu hp h.2.1
      (hroom.trans_le (Nat.mul_le_mul_right _ h.1)) hb hn hd).2.2
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero] at hc
    exact (lt_irrefl _ hc)
  next => exact (lt_irrefl _ hc)


/-- Exact reduction on the long medium product. The cofactor is
either a single exterior prime, a square, or a pair of distinct
proper primes. These three cases have scores one, zero, minus one. -/
theorem medium_long_trichotomy {N x q : ℕ} (hN : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1))
    (hw : headPart q x ≤ N) (ht : N < headPart q x*q)
    (hc : x < headPart q x*q^3) :
    let v := futurePart q x
    let h := (futureLabels q (sharpFrontierSources N x)).card
    (v.Prime ∧ N < v ∧ h = 0) ∨
    (∃ a : ℕ, a.Prime ∧ q ≤ a ∧ a ≤ N ∧ v = a*a ∧ h = 1) ∨
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ q ≤ a ∧ q ≤ b ∧
      a ≤ N ∧ b ≤ N ∧ a ≠ b ∧ v = a*b ∧ h = 2) := by
  intro v h
  let w := headPart q x
  have hx := Nat.zero_lt_of_lt hl
  have hprod : w*v = x := head_future_product q hx
  have hv : N < v := lt_of_not_ge fun hn =>
    hl.not_ge (hprod.symm.trans_le (Nat.mul_le_mul hw hn))
  have hv0 : 0 < v := Nat.zero_lt_of_lt hv
  have hv3 : v < q^3 :=
    lt_of_not_ge fun he => hc.not_ge ((Nat.mul_le_mul_left w he).trans_eq hprod)
  have hs : ∀ a : ℕ, a.Prime → a ∣ v → q ≤ a := by
    intro a ha hd
    exact ((future_part_support hx).mp
      ((Nat.mem_primeFactors_of_ne_zero hv0.ne').mpr ⟨ha,hd⟩)).2.2
  have hcount : v.primeFactorsList.length ≤ 2 :=
    primeFactorsList_length_le_of_lt_pow hv0 hs hv3
  have hmarks : h = (v.primeFactors.filter (fun a => a ≤ N)).card := by
    rw [show h = (futureLabels q (sharpFrontierSources N x)).card from rfl,
      future_part_marks q hl]
  have hfull := Nat.prod_primeFactorsList hv0.ne'
  cases he : v.primeFactorsList with
  | nil =>
    rw [he,List.prod_nil] at hfull
    exact False.elim (hv.not_ge (hfull.symm.trans_le hN))
  | cons a tail =>
    have ha := Nat.prime_of_mem_primeFactorsList
      (show a ∈ v.primeFactorsList by rw [he]; simp)
    cases tail with
    | nil =>
      simp only [he,List.prod_cons,List.prod_nil,mul_one] at hfull
      have hp : v.Prime := hfull ▸ ha
      left
      refine ⟨hp,hv,?_⟩
      rw [hmarks,hp.primeFactors]
      simpa using hv
    | cons b t =>
      have hb := Nat.prime_of_mem_primeFactorsList
        (show b ∈ v.primeFactorsList by rw [he]; simp)
      have hn : t = [] := by
        rw [he,List.length_cons,List.length_cons] at hcount
        exact List.length_eq_zero_iff.mp (by linarith)
      subst t
      simp only [he,List.prod_cons,List.prod_nil,mul_one] at hfull
      have ha' := hs a ha ⟨b,hfull.symm⟩
      have hb' := hs b hb ⟨a,hfull.symm.trans (Nat.mul_comm _ _)⟩
      have hsmall {c d : ℕ} (hcd : c*d = v) (hqd : q ≤ d) : c ≤ N := by
        by_contra! hc'
        apply hu.not_ge
        calc
          (N+1)*(N+1) ≤ c*(w*d) := Nat.mul_le_mul hc'
            (ht.trans_le (Nat.mul_le_mul_left w hqd))
          _ = w*(c*d) := by ring
          _ = x := by rw [hcd,hprod]
      have han := hsmall hfull hb'
      have hbn := hsmall ((Nat.mul_comm _ _).trans hfull) ha'
      have h2 : h = ({a,b} : Finset ℕ).card := by
        rw [hmarks,← hfull,Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
          ha.primeFactors,hb.primeFactors]
        simp only [Finset.singleton_union]
        rw [Finset.filter_true_of_mem]
        intro c hmem
        rcases Finset.mem_insert.mp hmem with heq | hm
        · exact heq.symm ▸ han
        · exact (Finset.mem_singleton.mp hm).symm ▸ hbn
      by_cases heq : a = b
      · subst b
        exact .inr (.inl ⟨a,ha,ha',han,hfull.symm,by simpa using h2⟩)
      · exact .inr (.inr ⟨a,b,ha,hb,ha',hb',han,hbn,heq,hfull.symm,by simpa [heq] using h2⟩)

/-- On the other side of the cut the product of the medium labels
has bounded total depth. Repeated labels remain in the count. -/
theorem medium_short_depth {N x q y k : ℕ}
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) (hy : y ≤ N)
    (hc : ∀ a ∈ sharpFrontierSources N x, y < a)
    (hroom : (N+1)*(N+1) ≤ (y+1)^(k+1)*q^3)
    (hshort : headPart q x*q^3 ≤ x) :
    (headPart q x).primeFactorsList.length ≤ k := by
  have hx := Nat.zero_lt_of_lt hl
  have h0 : 0 < headPart q x :=
    Nat.pos_of_mul_pos_right ((head_future_product q hx).symm ▸ hx :
      0 < headPart q x * futurePart q x)
  have hlow : ∀ a : ℕ, a.Prime → a ∣ headPart q x → y+1 ≤ a := by
    intro a ha hd
    rcases le_or_gt a N with hn|hn
    · apply hc a
      rw [sharpFrontierSources,← full_fold_proper_support hx hl.le]
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ha,
        hd.trans ⟨futurePart q x,(head_future_product q hx).symm⟩,hx.ne'⟩,hn⟩
    · exact hy.trans_lt hn
  exact primeFactorsList_length_le_of_lt_pow h0 hlow
    (lt_of_not_ge fun h => hu.not_ge
      ((hroom.trans (Nat.mul_le_mul_right _ h)).trans hshort))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
