module

public import PhaseFourCyclicTransportAndBlockTelescoping

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- The square-cutoff roughness predicate is attached to the actual cofactor. -/
def roughAt (X b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ b → X ≤ p

/-- An old head through primes below `X` leaves only primes in the first bank. -/
theorem rough_bank_is_prime {X b : ℕ}
    (hX : 2 ≤ X) (hlo : X ≤ b) (hhi : b < X*X)
    (rough : roughAt X b) : b.Prime := by
  have hb2 : 2 ≤ b := hX.trans hlo
  by_contra composite
  obtain ⟨p, pp, root, hit⟩ := (cofactor_first_strike_iff hb2).mpr composite
  have pge := rough p pp hit
  have sq := Nat.mul_le_mul pge pge
  have psq := Nat.le_sqrt.mp root
  nlinarith

/-- A discarded cofactor has a prime owner strictly before the bank edge. -/
def discardedBefore (X b : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p < X ∧ p ∣ b

noncomputable instance (X b : ℕ) : Decidable (discardedBefore X b) :=
  Classical.propDecidable _
theorem bank_prime_iff_not_discarded {X b : ℕ}
    (hX : 2 ≤ X) (hlo : X ≤ b) (hhi : b < X*X) :
    b.Prime ↔ ¬ discardedBefore X b := by
  constructor
  · intro bp ⟨p, pp, small, hit⟩
    have eq := (Nat.prime_dvd_prime_iff_eq pp bp).mp hit
    linarith
  · intro clear
    apply rough_bank_is_prime hX hlo hhi
    intro p pp hit
    by_contra below
    exact clear ⟨p, pp, Nat.lt_of_not_ge below, hit⟩

/-- The cofactor bank at 433 has no higher prime leak in its open square. -/
theorem discarded_433_iff_prime {b : ℕ}
    (hlo : 433 ≤ b) (hhi : b ≤ 187241) :
    ¬ discardedBefore 433 b ↔ b.Prime := by
  have hsquare : b < 433*433 := by nlinarith
  exact (bank_prime_iff_not_discarded (by norm_num) hlo hsquare).symm
theorem minFac_of_ordered_primes {a b : ℕ}
    (ap : a.Prime) (bp : b.Prime) (hab : a ≤ b) :
    Nat.minFac (a*b) = a := by
  have hle : Nat.minFac (a*b) ≤ a :=
    Nat.minFac_le_of_dvd ap.two_le (dvd_mul_right a b)
  have hne : a*b ≠ 1 := by nlinarith [ap.two_le, bp.two_le]
  have hge : a ≤ Nat.minFac (a*b) :=
    ((Nat.le_minFac).2 (by
      intro p pp hit
      rcases (Nat.Prime.dvd_mul pp).mp hit with hpa | hpb
      · exact (Nat.prime_dvd_prime_iff_eq pp ap).mp hpa ▸ le_refl a
      · exact hab.trans ((Nat.prime_dvd_prime_iff_eq pp bp).mp hpb ▸ le_refl b))).resolve_left hne
  exact le_antisymm hle hge

/-- The first-owner equivalence requires the lower bank factor itself to
be prime. For composite lower factors the unqualified statement is false. -/
theorem discarded_433_first_owner {a b : ℕ}
    (ap : a.Prime) (ha : 2311 ≤ a) (hab : a ≤ b)
    (hhi : b ≤ 187241) :
    Nat.minFac (a*b) = a ↔
      ¬ discardedBefore 433 b := by
  have hb433 : 433 ≤ b := by linarith
  rw [discarded_433_iff_prime hb433 hhi]
  constructor
  · intro hmin
    by_contra bcomp
    have hb2 : 2 ≤ b := by linarith
    obtain ⟨p, pp, root, hit⟩ := (cofactor_first_strike_iff hb2).mpr bcomp
    have psq : p*p ≤ b := Nat.le_sqrt.mp root
    have plt : p < a := by nlinarith [pp.two_le]
    have pdvd : p ∣ a*b := dvd_mul_of_dvd_right hit a
    have ple : Nat.minFac (a*b) ≤ p :=
      Nat.minFac_le_of_dvd pp.two_le pdvd
    linarith
  · intro bp
    exact minFac_of_ordered_primes ap bp hab

/-- A head-clear composite strictly below the cubic onset is a semiprime.
The smaller factor is the first proper owner and both factors lie in the
old prime bank. -/
theorem rough_cubic_composite_two_bank_primes {X n : ℕ}
    (hX : 2 ≤ X) (hlo : X*X ≤ n) (hhi : n < X*X*X)
    (rough : roughAt X n) (composite : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ X ≤ a ∧ a ≤ b ∧
      b < X*X ∧ n = a*b := by
  have hn2 : 2 ≤ n := by nlinarith [hX]
  obtain ⟨a, ap, root, adiv⟩ := (cofactor_first_strike_iff hn2).mpr composite
  obtain ⟨b, eq⟩ := adiv
  have age : X ≤ a := rough a ap ⟨b, eq⟩
  have apos : 0 < a := ap.pos
  have aleb : a ≤ b := by
    have sq : a*a ≤ a*b := by simpa only [eq] using (Nat.le_sqrt.mp root)
    exact (Nat.mul_le_mul_left_iff apos).mp sq
  have bge : X ≤ b := age.trans aleb
  have blt : b < X*X := by
    have lower : X*b ≤ a*b := Nat.mul_le_mul_right b age
    have upper : a*b < X*(X*X) := by
      simpa only [eq, mul_assoc] using hhi
    exact (Nat.mul_lt_mul_left (lt_of_lt_of_le (by norm_num : 0 < 2) hX)).mp
      (lt_of_le_of_lt lower upper)
  have bdvd : b ∣ n := by rw [eq]; exact ⟨a, by ring⟩
  have brough : roughAt X b := by
    intro p pp hit
    exact rough p pp (dvd_trans hit bdvd)
  exact ⟨a, b, ap, rough_bank_is_prime hX bge blt brough,
    age, aleb, blt, eq⟩

/-- Sorted prime pairs have unique factors on every physical product row. -/
theorem ordered_prime_pair_unique {n a b c d : ℕ}
    (ap : a.Prime) (_bp : b.Prime) (cp : c.Prime) (dp : d.Prime)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hn1 : n = a*b) (hn2 : n = c*d) :
    a = c ∧ b = d := by
  have adiv : a ∣ c*d := by rw [← hn2, hn1]; exact ⟨b, by ring⟩
  rcases (Nat.Prime.dvd_mul ap).mp adiv with hac | had
  · have ac := (Nat.prime_dvd_prime_iff_eq ap cp).mp hac
    subst c
    have bd : b=d := by
      have product : a*b=a*d := by rw [← hn1, hn2]
      nlinarith [ap.pos]
    exact ⟨rfl, bd⟩
  · have ad := (Nat.prime_dvd_prime_iff_eq ap dp).mp had
    subst d
    have bc : b=c := by
      have product : a*b=c*a := by rw [← hn1, hn2]
      nlinarith [ap.pos]
    have ac : a=c := by nlinarith [hab, hcd, bc]
    exact ⟨ac, by simpa [ac] using bc⟩
def phaseFourPrimeBank (X : ℕ) : Finset ℕ :=
  (Finset.Ico X (X*X)).filter Nat.Prime
noncomputable def phaseFourRoughWindow (X L U : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc L U).filter (roughAt X)
def phaseFourPairWindow (X L U : ℕ) : Finset (ℕ × ℕ) :=
  ((phaseFourPrimeBank X).product (phaseFourPrimeBank X)).filter
    (fun ab => ab.1 ≤ ab.2 ∧ L < ab.1*ab.2 ∧ ab.1*ab.2 ≤ U)
theorem phaseFour_pair_image_eq_composite
    (X L U : ℕ) (hX : 2 ≤ X) (hL : X*X ≤ L)
    (hU : U < X*X*X) :
    (phaseFourPairWindow X L U).image (fun ab => ab.1*ab.2) =
      (phaseFourRoughWindow X L U).filter (fun n => ¬ n.Prime) := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hprod, hab, hlow, hup⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
    obtain ⟨hai, ap⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbi, bp⟩ := Finset.mem_filter.mp hb
    have haX : X ≤ a := (Finset.mem_Ico.mp hai).1
    have hbX : X ≤ b := (Finset.mem_Ico.mp hbi).1
    have hr : roughAt X (a*b) := by
      intro p pp hit
      rcases (Nat.Prime.dvd_mul pp).mp hit with hpa | hpb
      · exact (Nat.prime_dvd_prime_iff_eq pp ap).mp hpa ▸ haX
      · exact (Nat.prime_dvd_prime_iff_eq pp bp).mp hpb ▸ hbX
    exact Finset.mem_filter.mpr ⟨
      (show a*b ∈ phaseFourRoughWindow X L U from
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlow,hup⟩,hr⟩),
      Nat.not_prime_mul (by nlinarith [haX]) (by nlinarith [hbX])⟩
  · intro hn
    obtain ⟨hrw, nonprime⟩ := Finset.mem_filter.mp hn
    change n ∈ (Finset.Ioc L U).filter (roughAt X) at hrw
    obtain ⟨hi, rough⟩ := Finset.mem_filter.mp hrw
    obtain ⟨hlow, hup⟩ := Finset.mem_Ioc.mp hi
    have hnlo : X*X ≤ n := hL.trans (Nat.le_of_lt hlow)
    have hnhi : n < X*X*X := lt_of_le_of_lt hup hU
    obtain ⟨a,b,ap,bp,haX,hab,hbhi,heq⟩ :=
      rough_cubic_composite_two_bank_primes hX hnlo hnhi rough nonprime
    apply Finset.mem_image.mpr
    refine ⟨(a,b), ?_, heq.symm⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨haX, lt_of_le_of_lt hab hbhi⟩,ap⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨haX.trans hab,hbhi⟩,bp⟩
    · exact ⟨hab,heq ▸ hlow,heq ▸ hup⟩
theorem phaseFour_pair_product_injective
    (X L U : ℕ) :
    Set.InjOn (fun ab : ℕ × ℕ => ab.1*ab.2)
      (phaseFourPairWindow X L U : Set (ℕ × ℕ)) := by
  intro x hx y hy heq
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  obtain ⟨hxp,hxa,_,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyp,hyc,_,_⟩ := Finset.mem_filter.mp hy
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hxp
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hyp
  have ap := (Finset.mem_filter.mp ha).2
  have bp := (Finset.mem_filter.mp hb).2
  have cp := (Finset.mem_filter.mp hc).2
  have dp := (Finset.mem_filter.mp hd).2
  change a*b = c*d at heq
  obtain ⟨hac,hbd⟩ := ordered_prime_pair_unique ap bp cp dp
    hxa hyc rfl heq
  exact Prod.ext hac hbd

/-- The clipped rough count is split exactly between primes and the
unique sorted product rows from the old prime bank. -/
theorem phaseFour_prime_count_eq_rough_sub_pairs
    (X L U : ℕ) (hX : 2 ≤ X) (hL : X*X ≤ L)
    (hU : U < X*X*X) :
    ((phaseFourRoughWindow X L U).filter Nat.Prime).card =
      (phaseFourRoughWindow X L U).card -
        (phaseFourPairWindow X L U).card := by
  classical
  have himage := (Finset.card_image_iff).mpr
    (phaseFour_pair_product_injective X L U)
  rw [phaseFour_pair_image_eq_composite X L U hX hL hU] at himage
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := phaseFourRoughWindow X L U) Nat.Prime
  rw [← himage]
  rw [← hsplit]
  exact Nat.add_sub_cancel_right _ _ |>.symm

/-- Each ordered prime owner contributes one clipped cofactor window;
the sum counts physical product rows once. -/
theorem phaseFour_pair_count_eq_cofactor_sum (X L U : ℕ) :
    (phaseFourPairWindow X L U).card =
      ∑ a ∈ phaseFourPrimeBank X,
        ((phaseFourPrimeBank X).filter
          (fun b => a ≤ b ∧ L < a*b ∧ a*b ≤ U)).card := by
  classical
  simp only [phaseFourPairWindow, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  change (∑ ab ∈ phaseFourPrimeBank X ×ˢ phaseFourPrimeBank X,
      if ab.1 ≤ ab.2 ∧ L < ab.1*ab.2 ∧ ab.1*ab.2 ≤ U
      then (1 : ℕ) else 0) = _
  rw [Finset.sum_product]
def phaseFourRawCofWindow (X a L U : ℕ) : Finset ℕ :=
  (Finset.Ico X (X*X)).filter
    (fun b => a ≤ b ∧ L < a*b ∧ a*b ≤ U)
theorem phaseFour_bank_cofactor_eq_kept (X a L U : ℕ) (hX : 2 ≤ X) :
    (phaseFourPrimeBank X).filter
      (fun b => a ≤ b ∧ L < a*b ∧ a*b ≤ U) =
    (phaseFourRawCofWindow X a L U).filter
      (fun b => ¬ discardedBefore X b) := by
  classical
  ext b
  change (b ∈ ((Finset.Ico X (X*X)).filter Nat.Prime).filter
      (fun b => a ≤ b ∧ L < a*b ∧ a*b ≤ U)) ↔
    (b ∈ ((Finset.Ico X (X*X)).filter
      (fun b => a ≤ b ∧ L < a*b ∧ a*b ≤ U)).filter
      (fun b => ¬ discardedBefore X b))
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨⟨hlo,hhi⟩,bp⟩,window⟩
    exact ⟨⟨⟨hlo,hhi⟩,window⟩,
      (bank_prime_iff_not_discarded hX hlo hhi).mp bp⟩
  · rintro ⟨⟨⟨hlo,hhi⟩,window⟩,clear⟩
    exact ⟨⟨⟨hlo,hhi⟩,
      (bank_prime_iff_not_discarded hX hlo hhi).mpr clear⟩,window⟩
theorem phaseFour_cofactor_debit_eq_raw_sub_discarded
    (X a L U : ℕ) (hX : 2 ≤ X) :
    ((phaseFourPrimeBank X).filter
      (fun b => a ≤ b ∧ L < a*b ∧ a*b ≤ U)).card =
    (phaseFourRawCofWindow X a L U).card -
      ((phaseFourRawCofWindow X a L U).filter
        (discardedBefore X)).card := by
  classical
  rw [phaseFour_bank_cofactor_eq_kept X a L U hX]
  have h := Finset.card_filter_add_card_filter_not
    (s := phaseFourRawCofWindow X a L U) (discardedBefore X)
  rw [← h]
  exact Nat.add_sub_cancel_left _ _ |>.symm
theorem phaseFour_prime_count_exact_bank_debit
    (X L U : ℕ) (hX : 2 ≤ X) (hL : X*X ≤ L)
    (hU : U < X*X*X) :
    ((phaseFourRoughWindow X L U).filter Nat.Prime).card =
      (phaseFourRoughWindow X L U).card -
        ∑ a ∈ phaseFourPrimeBank X,
          ((phaseFourPrimeBank X).filter
            (fun b => a ≤ b ∧ L < a*b ∧ a*b ≤ U)).card := by
  rw [← phaseFour_pair_count_eq_cofactor_sum]
  exact phaseFour_prime_count_eq_rough_sub_pairs X L U hX hL hU
theorem phaseFour_prime_count_exact_discarded_debit
    (X L U : ℕ) (hX : 2 ≤ X) (hL : X*X ≤ L)
    (hU : U < X*X*X) :
    ((phaseFourRoughWindow X L U).filter Nat.Prime).card =
      (phaseFourRoughWindow X L U).card -
        ∑ a ∈ phaseFourPrimeBank X,
          ((phaseFourRawCofWindow X a L U).card -
            ((phaseFourRawCofWindow X a L U).filter
              (discardedBefore X)).card) := by
  rw [phaseFour_prime_count_exact_bank_debit X L U hX hL hU]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact phaseFour_cofactor_debit_eq_raw_sub_discarded X a L U hX

/-- The #013 peeled super-wave retains both the physical slot and the
quotient/remainder pair at each prime-power strike. -/
theorem peeled_superwave_coordinates
    (A K T s r q : ℕ) (_hA : 0 < A) (_hK : 0 < K)
    (hs : s < K) (hr : r < A) (hq : 0 < q)
    (_hsource : q ∣ A*K) :
    let t := T*K+s
    let x := t*A+r
    let u := x/q
    let rem := x%q
    t = T*K+s ∧ x = T*(A*K)+(s*A+r) ∧
      x = q*u+rem ∧ rem < q ∧ r < A ∧ s < K := by
  dsimp
  refine ⟨rfl, by ring, ?_, Nat.mod_lt _ hq, hr, hs⟩
  exact (Nat.mod_add_div _ _).symm.trans (by ring)

/-- The raw six-phase column is zero on a full complete super-wave. The
owner mask is deliberately absent from this statement. -/
theorem raw_complete_six_phase_zero (f : ℕ → ℤ)
    (hperiod : ∀ j, f (j+6) = f j)
    (hzero : ∑ j ∈ Finset.range 6, f j = 0)
    (T : ℕ) :
    ∑ j ∈ Finset.Ico (6*T) (6*(T+1)), f j = 0 := by
  have shift : ∀ j < 6, f (6*T+j) = f j := by
    intro j hj
    induction T with
    | zero => simp
    | succ T ih =>
        have h := hperiod (6*T+j)
        convert h.trans ih using 1; ring
  calc
    _ = ∑ j ∈ Finset.range 6, f (6*T+j) := by
      simpa only [Nat.Ico_zero_eq_range, zero_add,
        show 6*(T+1)=6+6*T by ring]
        using (Finset.sum_Ico_add f 0 6 (6*T)).symm
    _ = ∑ j ∈ Finset.range 6, f j :=
      Finset.sum_congr rfl (fun j hj => shift j (Finset.mem_range.mp hj))
    _ = 0 := hzero

/-- On the canonical source-hit list inside a complete physical `6*q`
tile, every quotient is retained and its six raw signs cancel. -/
theorem raw_complete_six_q_hits_zero (f : ℕ → ℤ)
    (hperiod : ∀ j, f (j+6) = f j)
    (hzero : ∑ j ∈ Finset.range 6, f j = 0)
    (q T : ℕ) (hq : 0 < q) :
    (∑ k ∈ Finset.Ico (6*T) (6*(T+1)),
      if q ∣ q*k then f ((q*k)/q) else 0) = 0 := by
  simpa only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hq]
    using raw_complete_six_phase_zero f hperiod hzero T

/-- Exact physical partition: the kept owner ledger is the raw ledger less
the discarded ledger, with complete tiles and boundary slivers retained. -/
theorem physical_tile_four_term_conservation
    (rawComplete rawSliver discardComplete discardSliver : ℤ) :
    (rawComplete + rawSliver) - (discardComplete + discardSliver) =
      rawComplete + rawSliver - discardComplete - discardSliver := by ring

/-- A nonempty tail beyond both `j>W` and `a>W` forces the cubic horizon. -/
theorem moving_horizon_cubic {W U : ℕ}
    (hW : 0 < W) (h : W*W ≤ U/(W+1)) : W^3 < U := by
  have hmul : (W*W)*(W+1) ≤ U :=
    (Nat.le_div_iff_mul_le (Nat.zero_lt_succ W)).mp h
  nlinarith

/-- A compact common-divisor schedule for the 21 physical corridor slots. -/
def corridorDivisor (u : ℕ) : ℕ :=
  if 2 ∣ u then 2 else if 3 ∣ u then 3 else if 5 ∣ u then 5 else
  if 7 ∣ u then 7 else if 11 ∣ u then 11 else 211
theorem corridor_divisor_schedule {u : ℕ}
    (hu : 200 ≤ u ∧ u ≤ 220) :
    2 ≤ corridorDivisor u ∧ corridorDivisor u ≤ 211 ∧
      corridorDivisor u ∣ u ∧ corridorDivisor u ∣ 487410 := by
  obtain ⟨hlo, hhi⟩ := hu
  interval_cases u <;> norm_num [corridorDivisor] at *

/-- Every translated corridor slot has a strict displayed factor. -/
theorem compact_corridor_all_composite {k u : ℕ}
    (hk : 1 ≤ k) (hu : 200 ≤ u ∧ u ≤ 220) :
    ¬ (487410*k+u).Prime := by
  obtain ⟨h2, hbound, hit, hstride⟩ := corridor_divisor_schedule hu
  have hdiv : corridorDivisor u ∣ 487410*k+u :=
    dvd_add (dvd_mul_of_dvd_left hstride k) hit
  intro prime
  rcases prime.eq_one_or_self_of_dvd (corridorDivisor u) hdiv with one | self
  · linarith
  · have hlt : corridorDivisor u < 487410*k+u := by
      nlinarith [hk, hu.1]
    linarith
theorem compact_corridor_base_escape : (211 : ℕ).Prime := by norm_num
theorem compact_corridor_owner_change :
    211 ∣ 487410*3+211 ∧ Nat.minFac (487410*3+211) = 29 ∧
      Nat.minFac (487410*3+211) ≠ 211 := by norm_num

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
